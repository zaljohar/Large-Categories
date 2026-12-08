import MLEST.UniformTopos.FPowerReadout

/-! A marked rank and its first power have the same points in the
full auxiliary diagram as in the stage at which they are marked. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.UniformTopos.FWindow
open AuxLaw (atom)

variable {A : Type}

structure GlobalRankFacts (r : Membership A) : Prop where
  stageLabel : ∀ i x, r 5 i x → r 2 x x
  memberLabels : ∀ x y, r 7 x y → r 2 x x ∧ r 2 y y
  rankStable : ∀ i u x, r 14 i u → r 7 x u → r 5 i x
  powerStable : ∀ i p x, r 15 i p → r 7 x p → r 5 i x
  exactPower : ∀ i u p x, r 14 i u → r 15 i p → r 2 x x →
    (r 7 x p ↔ ∀ y, r 7 y x → r 7 y u)

/-- All of the guards and quantifiers range over auxiliary nodes.
Label sort separates genuine inputs from diagram bookkeeping. -/
def globalRankLaw : Formula Empty :=
  let stage := .all 0 <| .all 1 <| .impl (atom 5 0 1) (atom 2 1 1)
  let typed := .all 0 <| .all 1 <| .impl (atom 7 0 1) (.conj (atom 2 0 0) (atom 2 1 1))
  let rank := .all 0 <| .all 1 <| .all 2 <|
    .impl (atom 14 0 1) <| .impl (atom 7 2 1) (atom 5 0 2)
  let stable := .all 0 <| .all 1 <| .all 2 <|
    .impl (atom 15 0 1) <| .impl (atom 7 2 1) (atom 5 0 2)
  let power := .all 0 <| .all 1 <| .all 2 <| .all 3 <|
    .impl (atom 14 0 1) <| .impl (atom 15 0 2) <| .impl (atom 2 3 3) <|
      .iff (atom 7 3 2) (.all 4 (.impl (atom 7 4 3) (atom 7 4 1)))
  .conj stage (.conj typed (.conj rank (.conj stable power)))

theorem globalRankLaw_low : globalRankLaw.belowLevel 16 := by
  simp [globalRankLaw,atom,Formula.belowLevel]

theorem globalRankLaw_correct [Nonempty A] (r : Membership A) :
    AuxValid r globalRankLaw ↔ GlobalRankFacts r := by
  constructor
  · intro h
    have read := h (Classical.choice inferInstance)
    simp [globalRankLaw,atom,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] at read
    exact ⟨read.1,read.2.1,read.2.2.1,read.2.2.2.1,read.2.2.2.2⟩
  · intro H _
    simpa [globalRankLaw,atom,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] using
      (And.intro H.stageLabel (And.intro H.memberLabels
        (And.intro H.rankStable (And.intro H.powerStable H.exactPower))))

end MLEST.HUInfinity.ER

namespace MLEST.HUInfinity.LargeArrayData

open MLEST.Reference Cardinal
open MLEST.HUInfinity.ER

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ τ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) (rank power : I → A)

private theorem global_label_view {x : G.Node} (hx : G.auxiliaryMembership 2 x x) :
    ∃ a, x = G.labelNode a := by
  rcases x with (node | _)
  · cases node with
    | label a => exact ⟨a,rfl⟩
    | index _ => exact False.elim hx
    | code _ => exact False.elim hx
  · exact False.elim hx

private theorem global_member_view {x y : G.Node} (h : G.auxiliaryMembership 7 x y) :
    ∃ a b, x = G.labelNode a ∧ y = G.labelNode b ∧ m 1 a b := by
  rcases x with (left | _)
  · rcases y with (right | _)
    · cases left <;> cases right
      all_goals first | exact False.elim h | exact ⟨_,_,rfl,rfl,h⟩
    · cases left <;> exact False.elim h
  · rcases y with (right | _)
    · cases right <;> simp [auxiliaryMembership] at h
    · exact False.elim h

theorem ground_globalRank
    (high : I → ClosedStage m κ τ)
    (sameHull : ∀ i, (high i).hull = (G.stage i).hull)
    (keepRank : ∀ i, rank i ∈ (G.stage i).hull)
    (keepPower : ∀ i, power i ∈ (G.stage i).hull)
    (rankSmall : ∀ i, #{x : A // m 1 x (rank i)} < τ)
    (powerSmall : ∀ i, #{x : A // m 1 x (power i)} < τ)
    (exactPower : ∀ i, Rep m 1 (power i) (fun a => Sub m 1 a (rank i))) :
    AuxValid (G.withRankMarks rank power) globalRankLaw := by
  apply (globalRankLaw_correct _).mpr
  have retained (label : I → A) (keep : ∀ i, label i ∈ (G.stage i).hull)
      (small : ∀ i, #{x : A // m 1 x (label i)} < τ)
      (i : I) (x : G.Node) (hx : G.auxiliaryMembership 7 x (G.labelNode (label i))) :
      G.auxiliaryMembership 5 (G.indexNode i) x := by
    obtain ⟨a,b,rfl,hb,hm⟩ := G.global_member_view hx
    have bEq : label i = b := LargeArrayData.Atom.label.inj (Sum.inl.inj hb)
    have labelKeep : label i ∈ (high i).hull := by
      rw [sameHull]
      exact keep i
    have h := (high i).smallMembers (label i) labelKeep (small i) a (bEq.symm ▸ hm)
    rw [sameHull] at h
    exact h
  constructor
  · intro i x hx
    obtain ⟨j,a,rfl,rfl⟩ := G.stage_view (show G.auxiliaryMembership 5 i x from hx)
    trivial
  · intro x y hx
    obtain ⟨a,b,rfl,rfl,_⟩ := G.global_member_view (show G.auxiliaryMembership 7 x y from hx)
    exact ⟨trivial,trivial⟩
  · rintro _ _ x ⟨i,rfl,rfl⟩ hx
    exact retained rank keepRank rankSmall i x hx
  · rintro _ _ x ⟨i,rfl,rfl⟩ hx
    exact retained power keepPower powerSmall i x hx
  · rintro _ _ _ x ⟨i,rfl,rfl⟩ ⟨j,hj,rfl⟩ hx
    have ij := G.indexNode_inj hj
    subst j
    obtain ⟨a,rfl⟩ := G.global_label_view (show G.auxiliaryMembership 2 x x from hx)
    constructor
    · intro hp y hy
      obtain ⟨b,c,rfl,hc,hyc⟩ := G.global_member_view
        (show G.auxiliaryMembership 7 y (G.labelNode a) from hy)
      have ac : a = c := LargeArrayData.Atom.label.inj (Sum.inl.inj hc)
      exact (exactPower i a).mp hp b (ac.symm ▸ hyc)
    · intro sub
      exact (exactPower i a).mpr (fun b hb => sub (G.labelNode b) hb)

end MLEST.HUInfinity.LargeArrayData

namespace MLEST.HUInfinity.ER.CountableDiagram

open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.UniformTopos.FWindow

variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names)

theorem globalRankFacts (H : AuxValid m globalRankLaw) : GlobalRankFacts D.r := by
  let : Nonempty D.B := D.inhabited
  exact (globalRankLaw_correct D.r).mp ((D.transfer _ _ globalRankLaw_low).mp H)

omit [Nonempty A] in
theorem globalRank_into_stage (H : GlobalRankFacts D.r) {i : Int} {u x : D.B}
    (marker : D.r 14 (D.c i) u) (member : D.r 7 x u) :
    D.r 5 (D.c i) x :=
  H.rankStable _ _ _ marker member

omit [Nonempty A] in
theorem globalPower_into_stage (H : GlobalRankFacts D.r) {i : Int} {p x : D.B}
    (marker : D.r 15 (D.c i) p) (member : D.r 7 x p) :
    D.r 5 (D.c i) x :=
  H.powerStable _ _ _ marker member

/-- Carry a protected rank's points from the auxiliary diagram to their
stage subtype by the identity on underlying labels. -/
def globalRankStageEquiv (H : GlobalRankFacts D.r) (i : Int) (u : D.Stage i)
    (marker : D.r 14 (D.c i) u.val) :
    {x : D.Stage i // D.first i 1 x u} ≃ {x : D.B // D.r 7 x u.val} where
  toFun x := ⟨x.val.val,x.property.2⟩
  invFun x := ⟨⟨x.val,D.globalRank_into_stage H marker x.property⟩,rfl,x.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Passing from the label sort to a protected rank introduces no new
restriction on the rank's members. -/
def globalRankLabelEquiv (H : GlobalRankFacts D.r) (u : D.B) :
    {x : {a : D.B // D.r 2 a a} // D.r 7 x.val u} ≃ {x : D.B // D.r 7 x u} where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,(H.memberLabels _ _ x.property).1⟩,x.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

omit [Nonempty A] in
/-- The global first power is the actual stage first power, even when
testing its members against all auxiliary labels. -/
theorem stagePower_iff_globalSubset (H : GlobalRankFacts D.r) (i : Int)
    (u p x : D.Stage i) (rankMarker : D.r 14 (D.c i) u.val)
    (powerMarker : D.r 15 (D.c i) p.val) :
    D.first i 1 x p ↔ ∀ y : D.B, D.r 7 y x.val → D.r 7 y u.val := by
  exact (and_iff_right (by rfl : (1 : Nat) = 1)).trans
    (H.exactPower _ _ _ _ rankMarker powerMarker (H.stageLabel _ _ x.property))

variable (L : ReadoutLaws (eraseRankMarks m))
variable (W : RankWindow (D.evenStages.eraseMarks.frame L))

/-- Transfer the protected rank points of the original even-stage
MLEST readout to their global auxiliary labels. -/
def windowCarrierGlobalEquiv (H : GlobalRankFacts D.r)
    (marker : D.r 14 (D.c 0) W.upper.val) :
    {x : D.evenStages.eraseMarks.Upper // W.Carrier x} ≃
      {x : D.B // D.r 7 x W.upper.val} where
  toFun x := ⟨x.val.val,x.property.2⟩
  invFun x := ⟨⟨x.val,D.globalRank_into_stage H marker x.property⟩,rfl,x.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Every global point of the lower power is an interpreted set label,
through the same lower-to-upper inclusion used by the MLEST frame. -/
def windowSetsGlobalEquiv (H : GlobalRankFacts D.r)
    (marker : D.r 15 (D.c (-2)) W.lowerPower.val) :
    {x : D.evenStages.eraseMarks.Upper // W.IsSet x} ≃
      {x : D.B // D.r 7 x W.lowerPower.val} where
  toFun x := ⟨x.val.val,x.property.2⟩
  invFun x :=
    let lower : D.evenStages.eraseMarks.Lower :=
      ⟨x.val,D.globalPower_into_stage H marker x.property⟩
    ⟨(D.evenStages.eraseMarks.frame L).inc lower,rfl,x.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

end MLEST.HUInfinity.ER.CountableDiagram

#print axioms MLEST.HUInfinity.LargeArrayData.ground_globalRank
#print axioms MLEST.HUInfinity.ER.CountableDiagram.globalRankFacts
#print axioms MLEST.HUInfinity.ER.CountableDiagram.stagePower_iff_globalSubset
#print axioms MLEST.HUInfinity.ER.CountableDiagram.windowCarrierGlobalEquiv
#print axioms MLEST.HUInfinity.ER.CountableDiagram.windowSetsGlobalEquiv

namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic
open AuxLaw (atom)

variable {A : Type}

/-- Ordinary first extensionality and exact finite representations on
the global label sort. -/
structure GroundLabelAlgebra (r : Membership A) : Prop where
  extensional : ∀ a b, r 2 a a → r 2 b b →
    (∀ x, r 7 x a ↔ r 7 x b) → a = b
  finite : ∀ l : List A, (∀ x ∈ l, r 2 x x) →
    ∃ a, r 2 a a ∧ Rep r 7 a (fun x => x ∈ l)

private def globalExtLaw : Formula Empty :=
  .all 0 <| .all 1 <| .impl (atom 2 0 0) <| .impl (atom 2 1 1) <|
    .impl (.all 2 (.iff (atom 7 2 0) (atom 7 2 1))) (.eq (.var 0) (.var 1))

private theorem globalExtLaw_low : globalExtLaw.belowLevel 8 := by
  simp [globalExtLaw,atom,Formula.belowLevel]

private theorem globalExtLaw_read [Nonempty A] (r : Membership A) :
    AuxValid r globalExtLaw ↔ ∀ a b, r 2 a a → r 2 b b →
      (∀ x, r 7 x a ↔ r 7 x b) → a = b := by
  constructor
  · intro H
    simpa [globalExtLaw,atom,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put]
      using H (Classical.choice inferInstance)
  · intro H _
    simpa [globalExtLaw,atom,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put]
      using H

private def finitePointFormula {P : Type} : List P → Formula P
  | [] => .neg (.eq (.var 0) (.var 0))
  | a :: l => .disj (.eq (.var 0) (.par a)) (finitePointFormula l)

private def finiteLabelGuards {P : Type} : List P → Formula P
  | [] => .eq (.var 0) (.var 0)
  | a :: l => .conj (.mem 2 (.par a) (.par a)) (finiteLabelGuards l)

private theorem finitePointFormula_eval {P : Type} (r : Membership A) (l : List P) (ρ : P → A)
    (v : Nat → A) :
    (mapFormula ρ (finitePointFormula l)).eval r v ↔ v 0 ∈ l.map ρ := by
  induction l <;> simp_all [finitePointFormula,mapFormula,mapTerm,Formula.eval,Term.eval]

private theorem finiteLabelGuards_eval {P : Type} (r : Membership A) (l : List P) (ρ : P → A)
    (v : Nat → A) :
    (mapFormula ρ (finiteLabelGuards l)).eval r v ↔ ∀ a ∈ l.map ρ, r 2 a a := by
  induction l <;> simp_all [finiteLabelGuards,mapFormula,mapTerm,Formula.eval,Term.eval]

private def globalFiniteLaw {P : Type} (l : List P) : Formula P :=
  .impl (finiteLabelGuards l) <| .ex 1 <| .conj (.mem 2 (.var 1) (.var 1)) <|
    .all 0 (.iff (.mem 7 (.var 0) (.var 1)) (finitePointFormula l))

private theorem globalFiniteLaw_low {P : Type} (l : List P) :
    (globalFiniteLaw l).belowLevel 8 := by
  have G : (finiteLabelGuards l).belowLevel 8 := by
    induction l <;> simp_all [finiteLabelGuards,Formula.belowLevel]
  have P : (finitePointFormula l).belowLevel 8 := by
    clear G
    induction l <;> simp_all [finitePointFormula,Formula.belowLevel]
  simp [globalFiniteLaw,Formula.belowLevel,G,P]

private theorem globalFiniteLaw_read {P : Type} (r : Membership A) (l : List P)
    (ρ : P → A) (v : Nat → A) :
    (mapFormula ρ (globalFiniteLaw l)).eval r v ↔
      ((∀ a ∈ l.map ρ, r 2 a a) → ∃ a, r 2 a a ∧ Rep r 7 a (fun x => x ∈ l.map ρ)) := by
  simp [globalFiniteLaw,mapFormula,mapTerm,Formula.eval,Term.eval,put,Rep,
    finitePointFormula_eval,finiteLabelGuards_eval]

namespace CountableDiagram

variable [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names)

/-- Extensionality of the auxiliary first relation restricted to its
label sort is inherited from the first ground. -/
theorem globalLabel_ext (H : GlobalRankFacts D.r) (G : GroundLabelAlgebra m) :
    Ext (fun n (x y : {a : D.B // D.r 2 a a}) => n = 1 ∧ D.r 7 x.val y.val) 1 := by
  let : Nonempty D.B := D.inhabited
  have ext := (globalExtLaw_read D.r).mp
    ((D.transfer _ _ globalExtLaw_low).mp ((globalExtLaw_read m).mpr G.extensional))
  intro a b same
  apply Subtype.ext
  apply ext a.val b.val a.property b.property
  intro x
  constructor
  · intro hx
    exact ((same ⟨x,(H.memberLabels _ _ hx).1⟩).mp ⟨rfl,hx⟩).2
  · intro hx
    exact ((same ⟨x,(H.memberLabels _ _ hx).1⟩).mpr ⟨rfl,hx⟩).2

/-- Each finite list receives an exact first code in the global label
sort, by transferring its finite membership formula. -/
theorem globalLabel_firstFinite (G : GroundLabelAlgebra m) :
    FirstFiniteSets (fun n (x y : {a : D.B // D.r 2 a a}) => n = 1 ∧ D.r 7 x.val y.val) := by
  let : Countable D.B := D.countable
  let : Nonempty D.B := D.inhabited
  intro l
  have ground : SchemaValid m (globalFiniteLaw l) := fun ρ v =>
    (globalFiniteLaw_read m l ρ v).mpr (G.finite _)
  let value : {a : D.B // D.r 2 a a} → D.B := Subtype.val
  let v : Nat → D.B := fun _ => Classical.choice inferInstance
  have moved := (D.transfer_schema _ _ (globalFiniteLaw_low l)).mp ground
  have typed : ∀ a ∈ l.map value, D.r 2 a a := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact x.property
  obtain ⟨a,ha,rep⟩ := ((globalFiniteLaw_read D.r l value v).mp (moved value v)) typed
  refine ⟨⟨a,ha⟩,fun x => ?_⟩
  simp only [true_and]
  refine (rep x.val).trans ⟨?_,fun h => List.mem_map.mpr ⟨x,h,rfl⟩⟩
  intro h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
  exact (Subtype.ext eq : y = x) ▸ hy

end CountableDiagram
end MLEST.HUInfinity.ER

namespace MLEST.HUInfinity.LargeArrayData

open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.HUInfinity.ER

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal}
variable (G : LargeArrayData I m κ δ) (rank power : I → A)

theorem ground_globalLabelAlgebra (finite : FirstFiniteSets m) :
    GroundLabelAlgebra (G.withRankMarks rank power) := by
  constructor
  · intro a b ha hb tests
    obtain ⟨a',rfl⟩ := G.global_label_view (show G.auxiliaryMembership 2 a a from ha)
    obtain ⟨b',rfl⟩ := G.global_label_view (show G.auxiliaryMembership 2 b b from hb)
    exact congrArg G.labelNode (G.ext1 a' b' (fun x => tests (G.labelNode x)))
  · intro l hl
    have decode (s : List G.Node) (typed : ∀ x ∈ s, (G.withRankMarks rank power) 2 x x) :
        ∃ source : List A, s = source.map G.labelNode := by
      induction s with
      | nil => exact ⟨[],rfl⟩
      | cons a s ih =>
        obtain ⟨x,rfl⟩ := G.global_label_view
          (show G.auxiliaryMembership 2 a a from typed a (by simp))
        obtain ⟨t,rfl⟩ := ih (fun z hz => typed z (List.mem_cons_of_mem _ hz))
        exact ⟨x :: t,rfl⟩
    obtain ⟨source,rfl⟩ := decode l hl
    obtain ⟨b,rep⟩ := finite source
    refine ⟨G.labelNode b,trivial,fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨a,c,rfl,eq,ha⟩ := G.global_member_view
        (show G.auxiliaryMembership 7 x (G.labelNode b) from hx)
      have bc : b = c := LargeArrayData.Atom.label.inj (Sum.inl.inj eq)
      exact List.mem_map.mpr ⟨a,(rep a).mp (bc.symm ▸ ha),rfl⟩
    · intro hs
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
      exact (rep a).mpr ha

end MLEST.HUInfinity.LargeArrayData

#print axioms MLEST.HUInfinity.LargeArrayData.ground_globalLabelAlgebra
#print axioms MLEST.HUInfinity.ER.CountableDiagram.globalLabel_ext
#print axioms MLEST.HUInfinity.ER.CountableDiagram.globalLabel_firstFinite
