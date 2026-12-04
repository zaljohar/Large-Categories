import MLEST.CountableAuxiliaryShift

/-! First actual auxiliary-to-stage extraction: reify the basic structural
laws of the ground arrays and transfer them to the countable shifted
model. The resulting two adjacent carriers are nested, nonempty,
extensional first-membership structures, with a first-membership
isomorphism from the upper to the lower carrier. Assignment and
separation laws are intentionally not claimed by this module. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language

variable {A B : Type}

/-- A parameter-free law. `sat` supplies a dummy valuation; the laws below
bind all variables. For the transfer theorem only positivity is required. -/
def AuxValid (m : Membership A) (p : MLEST.Formula Empty) : Prop :=
  ∀ x : A, (mapFormula (Empty.elim : Empty → A) p).sat m x

theorem auxValid_up [Nonempty A] [L.Structure A] [L.Structure B]
    (e : L.ElementaryEmbedding A B) (p : MLEST.Formula Empty) :
    AuxValid (membershipOf B) p ↔ AuxValid (membershipOf A) p := by
  have he : (e ∘ (Empty.elim : Empty → A)) = (Empty.elim : Empty → B) :=
    funext (fun x => x.elim)
  simpa only [AuxValid,map_comp,he] using elem_all_sat e (mapFormula (Empty.elim : Empty → A) p)

theorem auxValid_down {m : Membership A} {r : Membership B} (e : A → B)
    (H : ∀ q : MLEST.Formula A, ∀ n, q.belowLevel n →
      ((∀ x, (mapFormula e q).sat r x) ↔ ∀ x, q.sat m x))
    (p : MLEST.Formula Empty) (n : Nat) (hp : p.belowLevel n) :
    AuxValid r p ↔ AuxValid m p := by
  have he : (e ∘ (Empty.elim : Empty → A)) = (Empty.elim : Empty → B) :=
    funext (fun x => x.elim)
  simpa only [AuxValid,map_comp,he] using
    H (mapFormula (Empty.elim : Empty → A) p) n ((map_below _ _ _).mpr hp)

namespace AuxLaw

def atom (n x y : Nat) : MLEST.Formula Empty := .mem n (.var x) (.var y)
def equal (x y : Nat) : MLEST.Formula Empty := .eq (.var x) (.var y)

def nested : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.impl (atom 4 0 1) (.impl (atom 5 0 2) (atom 5 1 2)))))

def nonemptyStage : MLEST.Formula Empty :=
  .all 0 (.impl (atom 1 0 0) (.ex 1 (atom 5 0 1)))

def extStage : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.impl (atom 5 0 1) (.impl (atom 5 0 2)
    (.impl (.all 3 (.impl (atom 5 0 3) (.iff (atom 7 3 1) (atom 7 3 2)))) (equal 1 2))))))

def codeExt : MLEST.Formula Empty :=
  .all 0 (.all 1 (.impl (atom 3 0 0) (.impl (atom 3 1 1)
    (.impl (.all 2 (.iff (atom 8 2 0) (atom 8 2 1))) (equal 0 1)))))

def codeSubset : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.impl (atom 6 0 1) (.impl (atom 8 2 1) (atom 5 0 2)))))

-- All five laws have no auxiliary shift-graph atom (relation zero).
theorem nested_low : nested.belowLevel 14 := by
  simp [nested,atom,equal,MLEST.Formula.belowLevel]
theorem nonemptyStage_low : nonemptyStage.belowLevel 14 := by
  simp [nonemptyStage,atom,equal,MLEST.Formula.belowLevel]
theorem extStage_low : extStage.belowLevel 14 := by
  simp [extStage,atom,equal,MLEST.Formula.belowLevel]
theorem codeExt_low : codeExt.belowLevel 14 := by
  simp [codeExt,atom,equal,MLEST.Formula.belowLevel]
theorem codeSubset_low : codeSubset.belowLevel 14 := by
  simp [codeSubset,atom,equal,MLEST.Formula.belowLevel]

variable (m : Membership A) [Nonempty A]

theorem nested_correct : AuxValid m nested ↔
    ∀ i k x, m 4 i k → m 5 i x → m 5 k x := by
  constructor
  · intro h
    simpa [nested,atom,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [nested,atom,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem nonemptyStage_correct : AuxValid m nonemptyStage ↔
    ∀ i, m 1 i i → ∃ x, m 5 i x := by
  constructor
  · intro h
    simpa [nonemptyStage,atom,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put]
      using h (Classical.choice inferInstance)
  · intro h x
    simpa [nonemptyStage,atom,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem extStage_correct : AuxValid m extStage ↔
    ∀ i a b, m 5 i a → m 5 i b →
      (∀ x, m 5 i x → (m 7 x a ↔ m 7 x b)) → a = b := by
  constructor
  · intro h
    simpa [extStage,atom,equal,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put]
      using h (Classical.choice inferInstance)
  · intro h x
    simpa [extStage,atom,equal,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem codeExt_correct : AuxValid m codeExt ↔
    ∀ s t, m 3 s s → m 3 t t → (∀ x, m 8 x s ↔ m 8 x t) → s = t := by
  constructor
  · intro h
    simpa [codeExt,atom,equal,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put]
      using h (Classical.choice inferInstance)
  · intro h x
    simpa [codeExt,atom,equal,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem codeSubset_correct : AuxValid m codeSubset ↔
    ∀ i s x, m 6 i s → m 8 x s → m 5 i x := by
  constructor
  · intro h
    simpa [codeSubset,atom,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put]
      using h (Classical.choice inferInstance)
  · intro h x
    simpa [codeSubset,atom,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

end AuxLaw

namespace GroundArrayData
variable (G : GroundArrayData)
local notation "r" => G.auxiliaryMembership

instance nodeNonempty : Nonempty G.Node := ⟨G.indexNode 0⟩

/-- A stage test determines the two sorts, and a genuine old-stage label. -/
theorem stage_view {i x : G.Node} (h : r 5 i x) :
    ∃ (n : Nat) (a : (groundStage G.seed n).A),
      i = G.indexNode n ∧ x = G.labelNode (groundLabel G.seed n a) := by
  cases i with
  | inr l =>
    cases x <;> simp [auxiliaryMembership] at h
  | inl i =>
    cases i with
    | index n =>
      cases x with
      | inr l => simp [auxiliaryMembership] at h
      | inl x =>
        cases x with
        | index k => simp [auxiliaryMembership] at h
        | code s => simp [auxiliaryMembership] at h
        | label x =>
          obtain ⟨a,ha⟩ := h
          exact ⟨n,a,rfl,congrArg G.labelNode ha.symm⟩
    | label a => cases x <;> simp [auxiliaryMembership] at h
    | code s => cases x <;> simp [auxiliaryMembership] at h

/-- Sort tests used by the code and index laws. -/
theorem index_view {i : G.Node} (h : r 1 i i) : ∃ n, i = G.indexNode n := by
  cases i with
  | inr l => simp [auxiliaryMembership] at h
  | inl a => cases a with
    | index n => exact ⟨n,rfl⟩
    | label x => simp [auxiliaryMembership] at h
    | code s => simp [auxiliaryMembership] at h

theorem code_view {s : G.Node} (h : r 3 s s) : ∃ t, s = G.codeNode t := by
  cases s with
  | inr l => simp [auxiliaryMembership] at h
  | inl a => cases a with
    | index n => simp [auxiliaryMembership] at h
    | label x => simp [auxiliaryMembership] at h
    | code t => exact ⟨t,rfl⟩

theorem order_view {i k : G.Node} (h : r 4 i k) :
    ∃ n l, i = G.indexNode n ∧ k = G.indexNode l ∧ n < l := by
  cases i with
  | inr l => cases k <;> simp [auxiliaryMembership] at h
  | inl a =>
    cases a with
    | index n =>
      cases k with
      | inr l => simp [auxiliaryMembership] at h
      | inl k => cases k with
        | index l => exact ⟨n,l,rfl,rfl,h⟩
        | label x => simp [auxiliaryMembership] at h
        | code s => simp [auxiliaryMembership] at h
    | label x => cases k <;> simp [auxiliaryMembership] at h
    | code s => cases k <;> simp [auxiliaryMembership] at h

theorem reservoir_view {i s : G.Node} (h : r 6 i s) :
    ∃ n t, i = G.indexNode n ∧ s = G.codeNode t ∧ G.hasCodeAt n t := by
  cases i with
  | inr l => cases s <;> simp [auxiliaryMembership] at h
  | inl a =>
    cases a with
    | index n =>
      cases s with
      | inr l => simp [auxiliaryMembership] at h
      | inl s => cases s with
        | index k => simp [auxiliaryMembership] at h
        | label x => simp [auxiliaryMembership] at h
        | code t => exact ⟨n,t,rfl,rfl,h⟩
    | label x => cases s <;> simp [auxiliaryMembership] at h
    | code t => cases s <;> simp [auxiliaryMembership] at h

theorem incident_view {x : G.Node} {s : G.Code} (h : r 8 x (G.codeNode s)) :
    ∃ a, x = G.labelNode a ∧ a ∈ s.val := by
  cases x with
  | inr l => simp [codeNode,auxiliaryMembership] at h
  | inl a => cases a with
    | index n => simp [codeNode,auxiliaryMembership] at h
    | label x => exact ⟨x,rfl,h⟩
    | code t => simp [codeNode,auxiliaryMembership] at h

theorem ground_nested : AuxValid r AuxLaw.nested := by
  apply (AuxLaw.nested_correct r).mpr
  intro i k x hik hx
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨i,a,hi,rfl⟩ := G.stage_view hx
  have he : n = i := G.indexNode_inj hi
  subst i
  exact labelledCarrier_mono G.seed hnl.le ⟨a,rfl⟩

theorem ground_nonempty_stage : AuxValid r AuxLaw.nonemptyStage := by
  apply (AuxLaw.nonemptyStage_correct r).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := G.index_view hi
  let a := Classical.choice (groundStage G.seed n).inhabited
  exact ⟨G.labelNode (groundLabel G.seed n a),⟨a,rfl⟩⟩

theorem ground_ext_stage : AuxValid r AuxLaw.extStage := by
  apply (AuxLaw.extStage_correct r).mpr
  intro i a b ha hb h
  obtain ⟨n,a',rfl,rfl⟩ := G.stage_view ha
  obtain ⟨k,b',hk,rfl⟩ := G.stage_view hb
  have he : n = k := G.indexNode_inj hk
  subst k
  have hab : a' = b' := (groundStage G.seed n).ext1 a' b' (fun x => by
    have hx := h (G.labelNode (groundLabel G.seed n x)) ⟨x,rfl⟩
    change labelledFirst G.seed (groundLabel G.seed n x) (groundLabel G.seed n a') ↔
      labelledFirst G.seed (groundLabel G.seed n x) (groundLabel G.seed n b') at hx
    rwa [labelledFirst_correct,labelledFirst_correct] at hx)
  rw [hab]

theorem ground_code_ext : AuxValid r AuxLaw.codeExt := by
  apply (AuxLaw.codeExt_correct r).mpr
  intro s t hs ht h
  obtain ⟨s',rfl⟩ := G.code_view hs
  obtain ⟨t',rfl⟩ := G.code_view ht
  have he : s' = t' := G.code_ext s' t' (fun x => h (G.labelNode x))
  rw [he]

theorem ground_code_subset : AuxValid r AuxLaw.codeSubset := by
  apply (AuxLaw.codeSubset_correct r).mpr
  intro i s x hs hx
  obtain ⟨n,t,rfl,rfl,ht⟩ := G.reservoir_view hs
  obtain ⟨a,rfl,ha⟩ := G.incident_view hx
  exact G.code_subset_stage n t ht ha

end GroundArrayData

/-- The entire ground positive sentence diagram, not merely the five
sample laws, is retained for subsequent schema reification. -/
structure CountableStageDiagram (G : GroundArrayData) where
  B : Type
  inhabited : Nonempty B
  countable : Countable B
  m : Membership B
  j : B ≃ B
  c : Int → B
  distinct : Function.Injective c
  shift : ∀ i, j (c i) = c (i-1)
  preserves : ∀ n x y, 1 ≤ n → (m n x y ↔ m n (j x) (j y))
  sort : ∀ i, m 1 (c i) (c i)
  ordered : ∀ i k, i < k → m 4 (c i) (c k)
  transfer : ∀ p : MLEST.Formula Empty, ∀ n, p.belowLevel n →
    (AuxValid G.auxiliaryMembership p ↔ AuxValid m p)

theorem GroundArrayData.exists_countable_stage_diagram (G : GroundArrayData) :
    Nonempty (CountableStageDiagram G) := by
  obtain ⟨B,hB,hcount,m,j,c,hc,hs,hpres,hsort,hord,D,str,e,he,hall,⟨f⟩⟩ :=
    G.exists_countable_auxiliary_shift
  refine ⟨⟨B,hB,hcount,m,j,c,hc,hs,hpres,hsort,hord,?_⟩⟩
  letI : L.Structure G.Node := structureOf G.auxiliaryMembership
  letI : L.Structure D := str
  intro p n hp
  have h₁ := auxValid_up f p
  rw [membership_structure] at h₁
  exact h₁.symm.trans (auxValid_down e hall p n hp)

namespace CountableStageDiagram
variable {G : GroundArrayData} (D : CountableStageDiagram G)

abbrev Stage (i : Int) := {a : D.B // D.m 5 (D.c i) a}

def first (i : Int) : Membership (D.Stage i) := fun n x a => n = 1 ∧ D.m 7 x.val a.val

theorem nonempty (i : Int) : Nonempty (D.Stage i) := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.nonemptyStage_correct D.m).mp
    ((D.transfer _ _ AuxLaw.nonemptyStage_low).mp G.ground_nonempty_stage)
  obtain ⟨a,ha⟩ := h (D.c i) (D.sort i)
  exact ⟨⟨a,ha⟩⟩

theorem nested (i k : Int) (h : i < k) {a : D.B} (ha : D.m 5 (D.c i) a) : D.m 5 (D.c k) a := by
  letI : Nonempty D.B := D.inhabited
  have H := (AuxLaw.nested_correct D.m).mp ((D.transfer _ _ AuxLaw.nested_low).mp G.ground_nested)
  exact H _ _ _ (D.ordered i k h) ha

def inc (i k : Int) (h : i < k) (a : D.Stage i) : D.Stage k := ⟨a.val,D.nested i k h a.property⟩

theorem shift_stage (i : Int) (a : D.B) :
    D.m 5 (D.c i) a ↔ D.m 5 (D.c (i-1)) (D.j a) := by
  have h := D.preserves 5 (D.c i) a (by omega)
  rw [D.shift i] at h
  exact h

def stageShift (i : Int) : D.Stage i ≃ D.Stage (i-1) where
  toFun a := ⟨D.j a.val,(D.shift_stage i a.val).mp a.property⟩
  invFun b := ⟨D.j.symm b.val,(D.shift_stage i (D.j.symm b.val)).mpr (by simpa using b.property)⟩
  left_inv a := Subtype.ext (D.j.symm_apply_apply a.val)
  right_inv b := Subtype.ext (D.j.apply_symm_apply b.val)

theorem first_transport (i : Int) (x a : D.Stage i) :
    D.first i 1 x a ↔ D.first (i-1) 1 (D.stageShift i x) (D.stageShift i a) := by
  change (1 = 1 ∧ D.m 7 x.val a.val) ↔ (1 = 1 ∧ D.m 7 (D.j x.val) (D.j a.val))
  exact and_congr Iff.rfl (D.preserves 7 _ _ (by omega))

theorem first_ext (i : Int) : Ext (D.first i) 1 := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.extStage_correct D.m).mp ((D.transfer _ _ AuxLaw.extStage_low).mp G.ground_ext_stage)
  intro a b hab
  apply Subtype.ext
  apply h (D.c i) a.val b.val a.property b.property
  intro x hx
  simpa [first] using hab ⟨x,hx⟩

theorem stage_countable (i : Int) : Countable (D.Stage i) := by
  letI : Countable D.B := D.countable
  infer_instance

theorem code_ext : ∀ s t, D.m 3 s s → D.m 3 t t →
    (∀ x, D.m 8 x s ↔ D.m 8 x t) → s = t := by
  letI : Nonempty D.B := D.inhabited
  exact (AuxLaw.codeExt_correct D.m).mp ((D.transfer _ _ AuxLaw.codeExt_low).mp G.ground_code_ext)

theorem code_subset : ∀ i s x, D.m 6 i s → D.m 8 x s → D.m 5 i x := by
  letI : Nonempty D.B := D.inhabited
  exact (AuxLaw.codeSubset_correct D.m).mp ((D.transfer _ _ AuxLaw.codeSubset_low).mp G.ground_code_subset)

end CountableStageDiagram
end MLEST.Reference
