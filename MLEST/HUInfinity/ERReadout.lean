import MLEST.HUInfinity.ERCollection
import MLEST.AuxiliaryCompositionTable

/-!
Exact readout for the Erdős–Rado auxiliary diagram.

The structural and assignment premises below are actual finite sentences
of the frozen auxiliary language.  The table premise is the unchanged
`MixedTableSyntax.tableLaw`, whose finite query has already been related
to the frozen category and functor predicates.  No premise asserts the
existence of a composition table in the extracted membership structure.

This module proves the readout implication.  It does not assert that a
large ground array satisfying `ReadoutLaws` has been constructed, and it
does not discharge the Erdős–Rado premise used to construct the diagram.
-/
noncomputable section
namespace MLEST.HUInfinity.ER
open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.Reference.MixedTableSyntax

variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}

/-- Precisely the ground laws used by this readout.  Each field is a
frozen first-order auxiliary law, not an extracted-model conclusion. -/
structure ReadoutLaws (m : Membership A) : Prop where
  collection : CollectionLaws m
  nonemptyStage : AuxValid m AuxLaw.nonemptyStage
  codeSubset : AuxValid m AuxLaw.codeSubset
  assignTotal : AuxValid m AuxLaw.assignTotal
  assignSingle : AuxValid m AuxLaw.assignSingle
  assignInjective : AuxValid m AuxLaw.assignInjective
  assignOnto : AuxValid m AuxLaw.assignOnto
  assignReserved : AuxValid m AuxLaw.assignReserved
  table : SchemaValid m tableLaw

namespace CountableDiagram
variable (D : CountableDiagram m names)

/-- Universal closure supplies open-formula transfer from the diagram's
parameter-free transfer theorem. -/
theorem transfer_open (p : MLEST.Formula Empty) (n : Nat)
    (hp : p.belowLevel n) : OpenValid m p ↔ OpenValid D.r p := by
  letI : Nonempty D.B := D.inhabited
  exact (auxValid_closeAll _ p).symm.trans
    ((D.transfer (closeAll p) n ((closeAll_low p n).mpr hp)).trans
      (auxValid_closeAll _ p))

/-- Literal parameters range independently over the shifted diagram.
They are abstracted into ordinary variables before elementary transfer. -/
theorem transfer_schema {P : Type} [Countable P] (p : MLEST.Formula P)
    (n : Nat) (hp : p.belowLevel n) : SchemaValid m p ↔ SchemaValid D.r p := by
  letI : Nonempty D.B := D.inhabited
  obtain ⟨tag,hi⟩ := Countable.exists_injective_nat P
  exact (schemaValid_abstract _ p tag hi).trans
    ((D.transfer_open (abstractFormula tag p) n
      ((abstractFormula_low tag p n).mpr hp)).trans
      (schemaValid_abstract _ p tag hi).symm)

abbrev Stage (i : Int) := {a : D.B // D.r 5 (D.c i) a}
abbrev Upper := D.Stage 0
abbrev Lower := D.Stage (-1)

def first (i : Int) : Membership (D.Stage i) :=
  fun n x a => n = 1 ∧ D.r 7 x.val a.val

variable (Laws : ReadoutLaws m)

include Laws in
theorem stage_nonempty (i : Int) : Nonempty (D.Stage i) := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.nonemptyStage_correct D.r).mp
    ((D.transfer _ _ AuxLaw.nonemptyStage_low).mp Laws.nonemptyStage)
  obtain ⟨a,ha⟩ := h (D.c i) (D.sort i)
  exact ⟨⟨a,ha⟩⟩

include Laws in
theorem nested (i k : Int) (h : i < k) {a : D.B}
    (ha : D.r 5 (D.c i) a) : D.r 5 (D.c k) a := by
  letI : Nonempty D.B := D.inhabited
  have H := (AuxLaw.nested_correct D.r).mp
    ((D.transfer _ _ AuxLaw.nested_low).mp Laws.collection.nested)
  exact H _ _ _ (D.ordered i k h) ha

def inc (i k : Int) (h : i < k) (a : D.Stage i) : D.Stage k :=
  ⟨a.val,D.nested Laws i k h a.property⟩

theorem shift_stage (i : Int) (a : D.B) :
    D.r 5 (D.c i) a ↔ D.r 5 (D.c (i-1)) (D.j a) := by
  have h := D.preserves 5 (D.c i) a (by omega)
  rw [D.shift i] at h
  exact h

def stageShift (i : Int) : D.Stage i ≃ D.Stage (i-1) where
  toFun a := ⟨D.j a.val,(D.shift_stage i a.val).mp a.property⟩
  invFun b := ⟨D.j.symm b.val,
    (D.shift_stage i (D.j.symm b.val)).mpr (by simpa using b.property)⟩
  left_inv a := Subtype.ext (D.j.symm_apply_apply a.val)
  right_inv b := Subtype.ext (D.j.apply_symm_apply b.val)

theorem first_transport (i : Int) (x a : D.Stage i) :
    D.first i 1 x a ↔
      D.first (i-1) 1 (D.stageShift i x) (D.stageShift i a) := by
  change (1 = 1 ∧ D.r 7 x.val a.val) ↔
    (1 = 1 ∧ D.r 7 (D.j x.val) (D.j a.val))
  exact and_congr Iff.rfl (D.preserves 7 _ _ (by omega))

include Laws in
theorem first_ext (i : Int) : Ext (D.first i) 1 := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.extStage_correct D.r).mp
    ((D.transfer _ _ AuxLaw.extStage_low).mp Laws.collection.extStage)
  intro a b hab
  apply Subtype.ext
  apply h (D.c i) a.val b.val a.property b.property
  intro x hx
  simpa [first] using hab ⟨x,hx⟩

theorem stage_countable (i : Int) : Countable (D.Stage i) := by
  letI : Countable D.B := D.countable
  infer_instance

include Laws in
theorem code_ext : ∀ s t, D.r 3 s s → D.r 3 t t →
    (∀ x, D.r 8 x s ↔ D.r 8 x t) → s = t := by
  letI : Nonempty D.B := D.inhabited
  exact (AuxLaw.codeExt_correct D.r).mp
    ((D.transfer _ _ AuxLaw.codeExt_low).mp Laws.collection.codeExt)

include Laws in
theorem code_subset : ∀ i s x, D.r 6 i s → D.r 8 x s → D.r 5 i x := by
  letI : Nonempty D.B := D.inhabited
  exact (AuxLaw.codeSubset_correct D.r).mp
    ((D.transfer _ _ AuxLaw.codeSubset_low).mp Laws.codeSubset)

include Laws in
theorem has_assigned (a : D.Upper) :
    ∃ s, D.r 6 (D.c (-1)) s ∧ D.r 3 s s ∧
      AuxAssign D.r (D.c (-1)) (D.c 0) a.val s := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.assignTotal_correct D.r).mp
    ((D.transfer _ _ AuxLaw.assignTotal_low).mp Laws.assignTotal)
  exact h _ _ _ (D.ordered (-1) 0 (by decide)) a.property

def assigned (a : D.Upper) : D.B := Classical.choose (D.has_assigned Laws a)

theorem assigned_spec (a : D.Upper) :
    D.r 6 (D.c (-1)) (D.assigned Laws a) ∧
      D.r 3 (D.assigned Laws a) (D.assigned Laws a) ∧
        AuxAssign D.r (D.c (-1)) (D.c 0) a.val (D.assigned Laws a) :=
  Classical.choose_spec (D.has_assigned Laws a)

def assignedSet (a : D.Upper) : Set D.Lower :=
  {x | D.r 8 x.val (D.assigned Laws a)}

theorem assignedSet_injective : Function.Injective (D.assignedSet Laws) := by
  letI : Nonempty D.B := D.inhabited
  intro a b he
  have hcode : D.assigned Laws a = D.assigned Laws b := by
    apply D.code_ext Laws _ _ (D.assigned_spec Laws a).2.1
      (D.assigned_spec Laws b).2.1
    intro x
    constructor
    · intro hx
      have hstage := D.code_subset Laws _ _ _ (D.assigned_spec Laws a).1 hx
      have hm : (⟨x,hstage⟩ : D.Lower) ∈ D.assignedSet Laws a := hx
      rw [he] at hm
      exact hm
    · intro hx
      have hstage := D.code_subset Laws _ _ _ (D.assigned_spec Laws b).1 hx
      have hm : (⟨x,hstage⟩ : D.Lower) ∈ D.assignedSet Laws b := hx
      rw [← he] at hm
      exact hm
  have h := (AuxLaw.assignInjective_correct D.r).mp
    ((D.transfer _ _ AuxLaw.assignInjective_low).mp Laws.assignInjective)
  apply Subtype.ext
  exact h _ _ _ _ _ (D.assigned_spec Laws a).2.2
    (hcode.symm ▸ (D.assigned_spec Laws b).2.2)

theorem reservoir_represented (s : D.B) (hs : D.r 6 (D.c (-1)) s) :
    ∃ a : D.Upper, D.assigned Laws a = s := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.assignOnto_correct D.r).mp
    ((D.transfer _ _ AuxLaw.assignOnto_low).mp Laws.assignOnto)
  have hsingle := (AuxLaw.assignSingle_correct D.r).mp
    ((D.transfer _ _ AuxLaw.assignSingle_low).mp Laws.assignSingle)
  obtain ⟨x,hx,hxs⟩ := h _ _ _ (D.ordered (-1) 0 (by decide)) hs
  let a : D.Upper := ⟨x,hx⟩
  exact ⟨a,hsingle _ _ _ _ _ (D.assigned_spec Laws a).2.2 hxs⟩

/-- Both adjacent carriers and the reserved assignment are extracted from
the same shifted auxiliary diagram. -/
def frame : ShiftFrame D.Upper D.Lower where
  firstA := D.first 0
  firstB := D.first (-1)
  j := D.stageShift 0
  inc := D.inc Laws (-1) 0 (by decide)
  b := D.assignedSet Laws
  bInj := D.assignedSet_injective Laws
  transport := D.first_transport 0
  reserved := by
    letI : Nonempty D.B := D.inhabited
    intro a
    let b := D.inc Laws (-1) 0 (by decide) a
    have h := (AuxLaw.assignReserved_correct D.r).mp
      ((D.transfer _ _ AuxLaw.assignReserved_low).mp Laws.assignReserved)
    ext x
    change D.r 8 x.val (D.assigned Laws b) ↔
      (1 = 1 ∧ D.r 7 x.val a.val)
    exact (h _ _ _ _ a.property (D.assigned_spec Laws b).2.2 x.val).trans
      ⟨fun hx => ⟨rfl,hx.2⟩,fun hx => ⟨x.property,hx.2⟩⟩

theorem frame_extensional :
    Ext (D.frame Laws).membership 1 ∧ Ext (D.frame Laws).membership 2 := by
  refine ⟨?_,(D.frame Laws).ext2⟩
  intro a b h
  apply D.first_ext Laws 0
  intro x
  exact ((D.frame Laws).mem1 x a).symm.trans
    ((h x).trans ((D.frame Laws).mem1 x b))

/-- The small-representative theorem from `ERCollection` supplies the
fixed-subset law of this concrete frame. -/
theorem frame_fixedSubsetRep : (D.frame Laws).FixedSubsetRep := by
  rintro s ⟨a,rfl⟩ hfixed
  let t := D.assigned Laws a
  have hmem (x : D.B) (hx : D.r 8 x t) : D.j x = x := by
    have hx' := D.code_subset Laws _ _ _ (D.assigned_spec Laws a).1 hx
    exact congrArg Subtype.val (hfixed ⟨x,hx'⟩ hx)
  obtain ⟨q,hq,hqe,_,hqfix⟩ :=
    D.fixed_code_representative Laws.collection t
      (D.assigned_spec Laws a).2.1 (D.assigned_spec Laws a).1 hmem
  let b : D.Lower := ⟨q,hq⟩
  refine ⟨b,?_,?_⟩
  · ext x
    change (1 = 1 ∧ D.r 7 x.val q) ↔ D.r 8 x.val t
    exact ⟨fun h => (hqe _).mpr ⟨x.property,h.2⟩,
      fun h => ⟨rfl,((hqe _).mp h).2⟩⟩
  · apply Subtype.ext
    exact hqfix

theorem frame_uc2 : UCAt (D.frame Laws).membership 2 :=
  (D.frame Laws).uc2_of_fixedSubsetRep (D.frame_fixedSubsetRep Laws)

def tableParams : P → D.B := fun i => if i = 0 then D.c (-1) else D.c 0

@[simp] theorem tableParams_zero : D.tableParams 0 = D.c (-1) := by
  simp [tableParams]
@[simp] theorem tableParams_one : D.tableParams 1 = D.c 0 := by
  simp [tableParams]

theorem frame_table_test (a : D.Upper) (b : D.Lower) :
    (∃ s, AuxAssign D.r (D.c (-1)) (D.c 0) a.val s ∧ D.r 8 b.val s) ↔
      b ∈ (D.frame Laws).b a := by
  letI : Nonempty D.B := D.inhabited
  have hu := (AuxLaw.assignSingle_correct D.r).mp
    ((D.transfer _ _ AuxLaw.assignSingle_low).mp Laws.assignSingle)
  constructor
  · rintro ⟨s,hs,hm⟩
    have he := hu _ _ _ _ _ hs (D.assigned_spec Laws a).2.2
    change D.r 8 b.val (D.assigned Laws a)
    exact he ▸ hm
  · intro h
    exact ⟨D.assigned Laws a,(D.assigned_spec Laws a).2.2,h⟩

def frameReading : Reading (D.frame Laws).toStageTableData D.r D.tableParams where
  upper := Subtype.val
  lower := Subtype.val
  upper_inj := Subtype.val_injective
  lower_inj := Subtype.val_injective
  upper_guard := fun y => by
    rw [tableParams_one]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩
  lower_guard := fun y => by
    rw [tableParams_zero]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩
  firstU := fun a b => by
    change D.r 7 a.val b.val ↔ (1 = 1 ∧ D.r 7 a.val b.val)
    simp
  firstL := fun a b => by
    change D.r 7 a.val b.val ↔ (1 = 1 ∧ D.r 7 a.val b.val)
    simp
  assigned := fun a b => by
    simpa only [tableParams_zero,tableParams_one,ShiftFrame.toStageTableData]
      using D.frame_table_test Laws a b

/-- The actual frozen mixed-table query receives an upper-reservoir code
by transfer of the ground law. -/
theorem upper_table_code : ∃ s, D.r 6 (D.c 0) s ∧
    ∀ a : D.Upper, D.r 8 a.val s ↔ a ∈ (D.frame Laws).mixedTable := by
  letI : Nonempty D.Lower := D.stage_nonempty Laws (-1)
  let b : D.Lower := Classical.choice inferInstance
  let w : Nat → D.B := fun _ => D.c 0
  have H := (D.transfer_schema tableLaw 104 tableLaw_low).mp Laws.table D.tableParams w
  have ho : D.r 4 (D.tableParams 0) (D.tableParams 1) := by
    simpa only [tableParams_zero,tableParams_one] using D.ordered (-1) 0 (by decide)
  have hb : D.r 5 (D.tableParams 0) b.val := by
    simpa only [tableParams_zero] using b.property
  obtain ⟨s,hs,hd⟩ := (tableLaw_correct D.r D.tableParams w).mp H ho b.val hb
  refine ⟨s,by simpa only [tableParams_one] using hs,?_⟩
  intro a
  have ha : D.r 5 (D.tableParams 1) a.val := by
    simpa only [tableParams_one] using a.property
  refine (hd a.val ha).trans ?_
  exact (D.frameReading Laws).table_correct
    (put (put (put w 5 b.val) 0 s) 4 a.val) a b
    (by simp [put,frameReading]) (by simp [put,frameReading])

/-- Shift the represented upper code and invert the lower assignment.
This produces one exact table for the unchanged composition predicate. -/
theorem frame_hasCompositionTable : HasCompositionTable (D.frame Laws).membership := by
  obtain ⟨s,hs,ht⟩ := D.upper_table_code Laws
  have hs' : D.r 6 (D.c (-1)) (D.j s) := by
    have h := (D.preserves 6 (D.c 0) s (by omega)).mp hs
    simpa only [D.shift 0,show (0 : Int) - 1 = -1 by decide] using h
  obtain ⟨Γ,hΓ⟩ := D.reservoir_represented Laws (D.j s) hs'
  refine ⟨Γ,?_⟩
  intro z
  change D.r 8 (D.j z.val) (D.assigned Laws Γ) ↔ _
  rw [hΓ]
  exact (D.preserves 8 z.val s (by omega)).symm.trans
    ((ht z).trans ((D.frame Laws).mixedTable_correct z))

end CountableDiagram
end MLEST.HUInfinity.ER
