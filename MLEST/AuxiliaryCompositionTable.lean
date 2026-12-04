import MLEST.MixedTableQuery
import MLEST.SetCategoryModel

/-! Transfer the *computed* table from the ground arrays. The existential
reservoir law is a finite formula of the positive auxiliary language.
No table axiom is assumed of the extracted frame. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic
open MixedTableSyntax

namespace MixedTableSyntax

def tableLaw : QF :=
  .impl (.mem 4 lo hi) (.all 5 (.impl (lGuard 5)
    (.ex 0 (.conj (.mem 6 hi (.var 0))
      (.all 4 (.impl (uGuard 4)
        (.iff (.mem 8 (.var 4) (.var 0)) (tableQuery.compile (fun _ => 4) (fun _ => 5)))))))))

theorem tableLaw_low : tableLaw.belowLevel 104 := by
  simp [tableLaw,lGuard,uGuard,MLEST.Formula.belowLevel,Query.compile_low]

theorem tableLaw_correct {Y : Type} (m : Membership Y) (ρ : P → Y) (w : Nat → Y) :
    (mapFormula ρ tableLaw).eval m w ↔
      (m 4 (ρ 0) (ρ 1) → ∀ b, m 5 (ρ 0) b →
        ∃ s, m 6 (ρ 1) s ∧ ∀ z, m 5 (ρ 1) z →
          (m 8 z s ↔ (mapFormula ρ (tableQuery.compile (fun _ => 4) (fun _ => 5))).eval m
            (put (put (put w 5 b) 0 s) 4 z))) := by
  simp [tableLaw,lGuard,uGuard,lo,hi,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put]

/-- The two free slots are filled by one label of each stage. All other
variables are bound by the table query, with capture avoided by the compiler. -/
theorem Reading.table_correct {A B Y : Type} {F : StageTableData A B}
    {m : Membership Y} {ρ : P → Y} (R : Reading F m ρ)
    (w : Nat → Y) (a : A) (b : B) (h4 : w 4 = R.upper a) (h5 : w 5 = R.lower b) :
    (mapFormula ρ (tableQuery.compile (fun _ => 4) (fun _ => 5))).eval m w ↔ a ∈ F.mixedTable := by
  exact (R.compile_correct tableQuery _ _ (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
    (fun _ => a) (fun _ => b) w (fun _ => h4) (fun _ => h5)).trans (tableQuery_correct F a b)

end MixedTableSyntax

namespace GroundArrayData
variable (G : GroundArrayData)
local notation "r" => G.auxiliaryMembership

def groundTableData (i k : Nat) (h : i < k) : StageTableData (groundStage G.seed k).A (groundStage G.seed i).A :=
  ⟨(groundStage G.seed k).m,(groundStage G.seed i).m,(G.b k ⟨i,h⟩).b⟩

theorem ground_table_test (i k : Nat) (h : i < k)
    (a : (groundStage G.seed k).A) (b : (groundStage G.seed i).A) :
    (∃ s, AuxAssign r (G.indexNode i) (G.indexNode k) (G.atNode k a) s ∧ r 8 (G.atNode i b) s) ↔
      b ∈ (G.b k ⟨i,h⟩).b a := by
  let s := G.codeNode (G.assignedCode k ⟨i,h⟩ a)
  have ha : AuxAssign r (G.indexNode i) (G.indexNode k) (G.atNode k a) s :=
    (G.assign_nodes _ _ _ _).mpr ⟨h,a,rfl,rfl⟩
  have hh : r 8 (G.atNode i b) s ↔ b ∈ (G.b k ⟨i,h⟩).b a :=
    labelSet_mem G.seed i _ b
  have hu := (AuxLaw.assignSingle_correct r).mp G.ground_assign_single
  constructor
  · rintro ⟨t,ht,hm⟩
    have he := hu _ _ _ _ _ ht ha
    exact hh.mp (he ▸ hm)
  · intro hb
    exact ⟨s,ha,hh.mpr hb⟩

def groundReading (i k : Nat) (h : i < k) (ρ : P → G.Node)
    (h0 : ρ 0 = G.indexNode i) (h1 : ρ 1 = G.indexNode k) :
    Reading (G.groundTableData i k h) r ρ where
  upper := G.atNode k
  lower := G.atNode i
  upper_inj := G.atNode_injective k
  lower_inj := G.atNode_injective i
  upper_guard := fun y => by rw [h1]; exact G.atNode_guard k y
  lower_guard := fun y => by rw [h0]; exact G.atNode_guard i y
  firstU := G.atNode_mem k
  firstL := G.atNode_mem i
  assigned := fun a b => by rw [h0,h1]; exact G.ground_table_test i k h a b

/-- The reservoir law holds on the ground arrays because their recursion
reserved this precise table before choosing the current reservoir. -/
theorem ground_tableLaw : SchemaValid r tableLaw := by
  intro ρ w
  apply (tableLaw_correct r ρ w).mpr
  intro hord b hb
  obtain ⟨i,k,h0,h1,hik⟩ := G.order_view hord
  have hb' : r 5 (G.indexNode i) b := by simpa only [h0] using hb
  obtain ⟨d,hd⟩ := (G.atNode_guard i b).mp hb'
  let s := G.codeNode (G.tableCode k ⟨i,hik⟩)
  have hs : r 6 (G.indexNode k) s :=
    G.codeNode_at k (incomingTable G.seed k ⟨i,hik⟩ (G.b k ⟨i,hik⟩)) (G.tables k ⟨i,hik⟩)
  refine ⟨s,by simpa only [h1] using hs,?_⟩
  intro z hz
  have hz' : r 5 (G.indexNode k) z := by simpa only [h1] using hz
  obtain ⟨a,ha⟩ := (G.atNode_guard k z).mp hz'
  let R := G.groundReading i k hik ρ h0 h1
  have hdef : r 8 z s ↔ a ∈ (G.groundTableData i k hik).mixedTable := by
    rw [← ha]
    exact labelSet_mem G.seed k _ a
  refine hdef.trans (R.table_correct (put (put (put w 5 b) 0 s) 4 z) a d ?_ ?_).symm
  · simpa [put,R,groundReading] using ha.symm
  · simpa [put,R,groundReading] using hd.symm

end GroundArrayData

namespace CountableStageDiagram
variable {G : GroundArrayData} (D : CountableStageDiagram G)

def tableParams : P → D.B := fun i => if i = 0 then D.c (-1) else D.c 0

@[simp] theorem tableParams_zero : D.tableParams 0 = D.c (-1) := by simp [tableParams]
@[simp] theorem tableParams_one : D.tableParams 1 = D.c 0 := by simp [tableParams]

theorem frame_table_test (a : D.Upper) (b : D.Lower) :
    (∃ s, AuxAssign D.m (D.c (-1)) (D.c 0) a.val s ∧ D.m 8 b.val s) ↔
      b ∈ D.frame.b a := by
  letI : Nonempty D.B := D.inhabited
  have hu := (AuxLaw.assignSingle_correct D.m).mp
    ((D.transfer _ _ AuxLaw.assignSingle_low).mp G.ground_assign_single)
  constructor
  · rintro ⟨s,hs,hm⟩
    have he := hu _ _ _ _ _ hs (D.assigned_spec a).2.2
    change D.m 8 b.val (D.assigned a)
    exact he ▸ hm
  · intro h
    exact ⟨D.assigned a,(D.assigned_spec a).2.2,h⟩

def frameReading : Reading D.frame.toStageTableData D.m D.tableParams where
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
    change D.m 7 a.val b.val ↔ (1 = 1 ∧ D.m 7 a.val b.val)
    simp
  firstL := fun a b => by
    change D.m 7 a.val b.val ↔ (1 = 1 ∧ D.m 7 a.val b.val)
    simp
  assigned := fun a b => by simpa only [tableParams_zero,tableParams_one, ShiftFrame.toStageTableData] using D.frame_table_test a b

/-- The upper-stage reservoir contains the exact mixed table. This is the
transferred finite formula, not a postulate about the final model. -/
theorem upper_table_code : ∃ s, D.m 6 (D.c 0) s ∧
    ∀ a : D.Upper, D.m 8 a.val s ↔ a ∈ D.frame.mixedTable := by
  letI : Nonempty D.Lower := D.nonempty (-1)
  let b : D.Lower := Classical.choice inferInstance
  let w : Nat → D.B := fun _ => D.c 0
  have H := (D.transfer_schema tableLaw 104 tableLaw_low).mp G.ground_tableLaw D.tableParams w
  have ho : D.m 4 (D.tableParams 0) (D.tableParams 1) := by
    simpa only [tableParams_zero,tableParams_one] using D.ordered (-1) 0 (by decide)
  have hb : D.m 5 (D.tableParams 0) b.val := by simpa only [tableParams_zero] using b.property
  obtain ⟨s,hs,hd⟩ := (tableLaw_correct D.m D.tableParams w).mp H ho b.val hb
  refine ⟨s,by simpa only [tableParams_one] using hs,?_⟩
  intro a
  have ha : D.m 5 (D.tableParams 1) a.val := by simpa only [tableParams_one] using a.property
  refine (hd a.val ha).trans ?_
  exact D.frameReading.table_correct (put (put (put w 5 b.val) 0 s) 4 a.val) a b
    (by simp [put,frameReading]) (by simp [put,frameReading])

/-- Shift the *code*, not an externally formed subset. Its shifted image
belongs to the lower reservoir by preservation of relation 6. -/
theorem frame_hasCompositionTable : HasCompositionTable D.frame.membership := by
  obtain ⟨s,hs,ht⟩ := D.upper_table_code
  have hs' : D.m 6 (D.c (-1)) (D.j s) := by
    have h := (D.preserves 6 (D.c 0) s (by omega)).mp hs
    simpa only [D.shift 0,show (0 : Int) - 1 = -1 by decide] using h
  obtain ⟨Γ,hΓ⟩ := D.reservoir_represented (D.j s) hs'
  refine ⟨Γ,?_⟩
  intro z
  change D.m 8 (D.j z.val) (D.assigned Γ) ↔ _
  rw [hΓ]
  exact (D.preserves 8 z.val s (by omega)).symm.trans ((ht z).trans (D.frame.mixedTable_correct z))

end CountableStageDiagram

/-- Unconditional endpoint at the two-level checkpoint, with the global
exact table in the SAME model. Internal PA/Z2 and higher levels are not
part of this theorem. -/
theorem exists_countable_frame_with_composition_table :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧ FixedContainerComp F.membership ∧
        HasCompositionTable F.membership := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,
    D.stage_countable (-1),D.frame,D.frame_extensional.1,D.frame_atLevel2,D.frame_ind1,
    D.frame_first_finite_sets,D.frame_first_powers,D.frame_fixedComp,D.frame_hasCompositionTable⟩

/-- Retain the checked external category construction at the stronger
checkpoint, on the very same model carrying the exact table. -/
theorem exists_countable_set_category_with_table :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧ FixedContainerComp F.membership ∧
        HasCompositionTable F.membership ∧
        ∃ C : CategoryTheory.Category (LevelTwoSet F.membership),
          ∀ a b, C.Hom a b = a.Hom b := by
  obtain ⟨A,B,nA,nB,cA,cB,F,e,l,i,f,p,s,t⟩ := exists_countable_frame_with_composition_table
  exact ⟨A,B,nA,nB,cA,cB,F,e,l,i,f,p,s,t,
    levelTwoSetCategory e l.ext f s,fun _ _ => rfl⟩

end MLEST.Reference
