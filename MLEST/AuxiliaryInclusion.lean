import MLEST.AuxiliaryUC

/-! Transfer of first-stage universal sets and powersets, including their
preservation by literal inclusion (not only by the shifting bijection).
The endpoint combines these with the earlier unrestricted UC draft.
This is an intermediate theorem; it does not include comprehension or
conditional uniformity, nor does it assert the expanded model theorem. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic
variable {A : Type}

/-- Exact universal and powerset predicates at a named auxiliary stage. -/
def AuxUniversal (m : Membership A) (i a : A) : Prop :=
  ∀ x, m 5 i x → m 7 x a

def AuxPower (m : Membership A) (i a p : A) : Prop :=
  ∀ x, m 5 i x → (m 7 x p ↔ ∀ y, m 5 i y → m 7 y x → m 7 y a)

namespace AuxLaw

-- Variables 7 and 8 are local to these predicates. Call sites use 0..3.
def stageUniversal (i a : Nat) : MLEST.Formula Empty :=
  .all 7 (.impl (atom 5 i 7) (atom 7 7 a))

def stagePower (i a p : Nat) : MLEST.Formula Empty :=
  .all 7 (.impl (atom 5 i 7) (.iff (atom 7 7 p)
    (.all 8 (.impl (atom 5 i 8) (.impl (atom 7 8 7) (atom 7 8 a))))))

def universalExists : MLEST.Formula Empty :=
  .all 0 (.impl (atom 1 0 0) (.ex 1 (.conj (atom 5 0 1) (stageUniversal 0 1))))

def universalUp : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.impl (atom 4 0 1) (.impl (atom 5 0 2)
    (.impl (stageUniversal 0 2) (stageUniversal 1 2))))))

def powerExists : MLEST.Formula Empty :=
  .all 0 (.all 1 (.impl (atom 5 0 1) (.ex 2 (.conj (atom 5 0 2) (stagePower 0 1 2)))))

def powerUp : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.impl (atom 4 0 1)
    (.impl (atom 5 0 2) (.impl (atom 5 0 3)
      (.impl (stagePower 0 2 3) (stagePower 1 2 3))))))))

theorem universalExists_low : universalExists.belowLevel 9 := by
  simp [universalExists,stageUniversal,atom,MLEST.Formula.belowLevel]
theorem universalUp_low : universalUp.belowLevel 9 := by
  simp [universalUp,stageUniversal,atom,MLEST.Formula.belowLevel]
theorem powerExists_low : powerExists.belowLevel 9 := by
  simp [powerExists,stagePower,atom,MLEST.Formula.belowLevel]
theorem powerUp_low : powerUp.belowLevel 9 := by
  simp [powerUp,stagePower,atom,MLEST.Formula.belowLevel]

variable (m : Membership A) [Nonempty A]

theorem universalExists_correct : AuxValid m universalExists ↔
    ∀ i, m 1 i i → ∃ a, m 5 i a ∧ AuxUniversal m i a := by
  constructor
  · intro h
    simpa [universalExists,stageUniversal,atom,AuxUniversal,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [universalExists,stageUniversal,atom,AuxUniversal,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem universalUp_correct : AuxValid m universalUp ↔
    ∀ i k a, m 4 i k → m 5 i a → AuxUniversal m i a → AuxUniversal m k a := by
  constructor
  · intro h
    simpa [universalUp,stageUniversal,atom,AuxUniversal,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [universalUp,stageUniversal,atom,AuxUniversal,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem powerExists_correct : AuxValid m powerExists ↔
    ∀ i a, m 5 i a → ∃ p, m 5 i p ∧ AuxPower m i a p := by
  constructor
  · intro h
    simpa [powerExists,stagePower,atom,AuxPower,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [powerExists,stagePower,atom,AuxPower,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem powerUp_correct : AuxValid m powerUp ↔
    ∀ i k a p, m 4 i k → m 5 i a → m 5 i p → AuxPower m i a p → AuxPower m k a p := by
  constructor
  · intro h
    simpa [powerUp,stagePower,atom,AuxPower,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [powerUp,stagePower,atom,AuxPower,mapFormula,mapTerm,
      MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put] using h

end AuxLaw

/-- These are elementary preservation statements with literal parameters.
They need no claim that arbitrary metatheoretic subsets are preserved. -/
theorem Copy.lift_universal {A B : Type} {m : Membership A} {r : Membership B}
    (C : Copy m r 2) (a : A) (h : ∀ x, m 1 x a) : ∀ x, r 1 x (C.f a) := by
  let p : MLEST.Formula A := .mem 1 (.var 0) (.par a)
  have hp : p.belowLevel 2 := by simp [p,MLEST.Formula.belowLevel]
  have hall : ∀ x, p.sat m x := h
  intro x
  exact C.all p hp hall x

/-- Formula with a free variable 0 and bound variable 1. The parameters
are literal objects and cannot be captured by this binder. -/
def powersQuery (a p : A) : MLEST.Formula A :=
  .iff (.mem 1 (.var 0) (.par p))
    (.all 1 (.impl (.mem 1 (.var 1) (.var 0)) (.mem 1 (.var 1) (.par a))))

theorem powersQuery_low (a p : A) : (powersQuery a p).belowLevel 2 := by
  simp [powersQuery,MLEST.Formula.belowLevel]

theorem powersQuery_correct (m : Membership A) (a p x : A) :
    (powersQuery a p).sat m x ↔ (m 1 x p ↔ Sub m 1 x a) := by
  simp [powersQuery,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put,Sub]

theorem Copy.lift_power {A B : Type} {m : Membership A} {r : Membership B}
    (C : Copy m r 2) (a p : A) (h : Rep m 1 p (fun x => Sub m 1 x a)) :
    Rep r 1 (C.f p) (fun x => Sub r 1 x (C.f a)) := by
  have hall : ∀ x, (powersQuery a p).sat m x := fun x => (powersQuery_correct m a p x).mpr (h x)
  intro x
  have hh := C.all (powersQuery a p) (powersQuery_low a p) hall x
  change (powersQuery (C.f a) (C.f p)).sat r x at hh
  exact (powersQuery_correct r _ _ x).mp hh

namespace GroundArrayData
variable (G : GroundArrayData)
local notation "r" => G.auxiliaryMembership

/-- A node representing an element at a particular ground stage. -/
def atNode (i : Nat) (a : (groundStage G.seed i).A) : G.Node :=
  G.labelNode (groundLabel G.seed i a)

theorem atNode_stage (i : Nat) (a : (groundStage G.seed i).A) : r 5 (G.indexNode i) (G.atNode i a) :=
  ⟨a,rfl⟩

theorem atNode_view {i : Nat} {x : G.Node} (hx : r 5 (G.indexNode i) x) :
    ∃ a : (groundStage G.seed i).A, x = G.atNode i a := by
  obtain ⟨n,a,hn,hx'⟩ := G.stage_view hx
  have he := G.indexNode_inj hn
  subst n
  exact ⟨a,hx'⟩

theorem atNode_mem (i : Nat) (x a : (groundStage G.seed i).A) :
    r 7 (G.atNode i x) (G.atNode i a) ↔ (groundStage G.seed i).m 1 x a :=
  labelledFirst_correct G.seed i x a

theorem atNode_between (i k : Nat) (h : i < k) (a : (groundStage G.seed i).A) :
    G.atNode k ((pathBetween G.seed i k h).copy.f a) = G.atNode i a :=
  congrArg G.labelNode (groundLabel_between G.seed i k h a)

theorem atNode_universal (i : Nat) (a : (groundStage G.seed i).A) :
    AuxUniversal r (G.indexNode i) (G.atNode i a) ↔ ∀ x, (groundStage G.seed i).m 1 x a := by
  constructor
  · intro h x
    exact (G.atNode_mem i x a).mp (h _ (G.atNode_stage i x))
  · intro h x hx
    obtain ⟨b,rfl⟩ := G.atNode_view hx
    exact (G.atNode_mem i b a).mpr (h b)

theorem atNode_power (i : Nat) (a p : (groundStage G.seed i).A) :
    AuxPower r (G.indexNode i) (G.atNode i a) (G.atNode i p) ↔
      Rep (groundStage G.seed i).m 1 p (fun x => Sub (groundStage G.seed i).m 1 x a) := by
  constructor
  · intro h x
    have hx := h (G.atNode i x) (G.atNode_stage i x)
    apply (G.atNode_mem i x p).symm.trans
    apply hx.trans
    constructor
    · intro H y hy
      exact (G.atNode_mem i y a).mp (H _ (G.atNode_stage i y) ((G.atNode_mem i y x).mpr hy))
    · intro H y hy hyx
      obtain ⟨b,rfl⟩ := G.atNode_view hy
      exact (G.atNode_mem i b a).mpr (H b ((G.atNode_mem i b x).mp hyx))
  · intro h x hx
    obtain ⟨b,rfl⟩ := G.atNode_view hx
    apply (G.atNode_mem i b p).trans
    apply (h b).trans
    constructor
    · intro H y hy hyb
      obtain ⟨c,rfl⟩ := G.atNode_view hy
      exact (G.atNode_mem i c a).mpr (H c ((G.atNode_mem i c b).mp hyb))
    · intro H y hy
      exact (G.atNode_mem i y a).mp (H _ (G.atNode_stage i y) ((G.atNode_mem i y b).mpr hy))

theorem ground_universal_exists : AuxValid r AuxLaw.universalExists := by
  apply (AuxLaw.universalExists_correct r).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := G.index_view hi
  obtain ⟨a,ha⟩ := (groundStage G.seed n).universal
  exact ⟨G.atNode n a,G.atNode_stage n a,(G.atNode_universal n a).mpr ha⟩

theorem ground_universal_up : AuxValid r AuxLaw.universalUp := by
  apply (AuxLaw.universalUp_correct r).mpr
  intro i k a hik ha h
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨x,rfl⟩ := G.atNode_view ha
  have hu := (G.atNode_universal n x).mp h
  have hv := (pathBetween G.seed n l hnl).copy.lift_universal x hu
  have hh := (G.atNode_universal l _).mpr hv
  rw [G.atNode_between n l hnl x] at hh
  exact hh

theorem ground_power_exists : AuxValid r AuxLaw.powerExists := by
  apply (AuxLaw.powerExists_correct r).mpr
  intro i a ha
  obtain ⟨n,x,rfl,rfl⟩ := G.stage_view ha
  obtain ⟨p,hp⟩ := G.powers n x
  exact ⟨G.atNode n p,G.atNode_stage n p,(G.atNode_power n x p).mpr hp⟩

theorem ground_power_up : AuxValid r AuxLaw.powerUp := by
  apply (AuxLaw.powerUp_correct r).mpr
  intro i k a p hik ha hp h
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨x,rfl⟩ := G.atNode_view ha
  obtain ⟨y,rfl⟩ := G.atNode_view hp
  have h₀ := (G.atNode_power n x y).mp h
  have h₁ := (pathBetween G.seed n l hnl).copy.lift_power x y h₀
  have h₂ := (G.atNode_power l _ _).mpr h₁
  rw [G.atNode_between n l hnl x,G.atNode_between n l hnl y] at h₂
  exact h₂

end GroundArrayData

namespace CountableStageDiagram
variable {G : GroundArrayData} (D : CountableStageDiagram G)

theorem stage_universal (i : Int) (a : D.Stage i) :
    AuxUniversal D.m (D.c i) a.val ↔ ∀ x, D.first i 1 x a := by
  constructor
  · intro h x
    exact ⟨rfl,h x.val x.property⟩
  · intro h x hx
    exact (h ⟨x,hx⟩).2

theorem stage_power (i : Int) (a p : D.Stage i) :
    AuxPower D.m (D.c i) a.val p.val ↔ Rep (D.first i) 1 p (fun x => Sub (D.first i) 1 x a) := by
  constructor
  · intro h x
    have hx := h x.val x.property
    constructor
    · intro hm y hy
      exact ⟨rfl,hx.mp hm.2 y.val y.property hy.2⟩
    · intro hs
      refine ⟨rfl,hx.mpr ?_⟩
      intro y hy hym
      exact (hs ⟨y,hy⟩ ⟨rfl,hym⟩).2
  · intro h x hx
    let x' : D.Stage i := ⟨x,hx⟩
    constructor
    · intro hm y hy hym
      have hh := (h x').mp ⟨rfl,hm⟩
      exact (hh ⟨y,hy⟩ ⟨rfl,hym⟩).2
    · intro hs
      have hh : Sub (D.first i) 1 x' a := fun y hy => ⟨rfl,hs y.val y.property hy.2⟩
      exact ((h x').mpr hh).2

/-- Discharge the precise universal and powerset inclusion hypotheses
of the earlier conditional second-level certification. -/
theorem inclusionClosure : InclusionClosure D.frame := by
  letI : Nonempty D.B := D.inhabited
  have hu := (AuxLaw.universalExists_correct D.m).mp
    ((D.transfer _ _ AuxLaw.universalExists_low).mp G.ground_universal_exists)
  have huu := (AuxLaw.universalUp_correct D.m).mp
    ((D.transfer _ _ AuxLaw.universalUp_low).mp G.ground_universal_up)
  have hp := (AuxLaw.powerExists_correct D.m).mp
    ((D.transfer _ _ AuxLaw.powerExists_low).mp G.ground_power_exists)
  have hpu := (AuxLaw.powerUp_correct D.m).mp
    ((D.transfer _ _ AuxLaw.powerUp_low).mp G.ground_power_up)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨v,hv,huv⟩ := hu (D.c (-1)) (D.sort (-1))
    exact ⟨⟨v,hv⟩,(D.stage_universal (-1) ⟨v,hv⟩).mp huv⟩
  · intro v hv
    let v' := D.inc (-1) 0 (by decide) v
    exact (D.stage_universal 0 v').mp
      (huu _ _ v.val (D.ordered (-1) 0 (by decide)) v.property ((D.stage_universal (-1) v).mpr hv))
  · intro a
    obtain ⟨p,hp',h⟩ := hp (D.c (-1)) a.val a.property
    exact ⟨⟨p,hp'⟩,(D.stage_power (-1) a ⟨p,hp'⟩).mp h⟩
  · intro a p h
    let a' := D.inc (-1) 0 (by decide) a
    let p' := D.inc (-1) 0 (by decide) p
    exact (D.stage_power 0 a' p').mp
      (hpu _ _ a.val p.val (D.ordered (-1) 0 (by decide)) a.property p.property
        ((D.stage_power (-1) a p).mpr h))

theorem frame_uv2 : UVAt D.frame.membership 2 :=
  D.frame.uv2_of_inclusion (D.first_ext 0) D.inclusionClosure

theorem frame_up2 : UPAt D.frame.membership 2 :=
  D.frame.up2_of_inclusion (D.first_ext 0) D.inclusionClosure

end CountableStageDiagram

/-- Intermediate endpoint on ONE concrete extracted frame. No extra
mathematical hypotheses occur in this declaration. It is not a model of
all second-level axioms until comprehension and uniformity are supplied. -/
theorem exists_countable_frame_with_uv_up_uc :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ Ext F.membership 2 ∧
        UVAt F.membership 2 ∧ UPAt F.membership 2 ∧ UCAt F.membership 2 := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,
    D.stage_countable (-1),D.frame,D.frame_extensional.1,D.frame_extensional.2,
    D.frame_uv2,D.frame_up2,D.frame_uc2⟩

end MLEST.Reference
