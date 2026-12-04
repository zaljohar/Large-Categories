import MLEST.AuxiliaryUniformity

/-! First-language induction is transferred as an actual schema. The
native formula below has lexical binders with disjoint slots from the
bound names of the arbitrary induction formula. No internal arithmetic
standardness or induction in the full membership language is assumed. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic
namespace NativeInduction
variable {P X : Type}

def renameTerm (e : Nat → Nat) : MLEST.Term P → MLEST.Term P
  | .var i => .var (e i)
  | .par p => .par p

def renameFormula (e : Nat → Nat) : MLEST.Formula P → MLEST.Formula P
  | .eq a b => .eq (renameTerm e a) (renameTerm e b)
  | .mem n a b => .mem n (renameTerm e a) (renameTerm e b)
  | .neg p => .neg (renameFormula e p)
  | .conj p q => .conj (renameFormula e p) (renameFormula e q)
  | .disj p q => .disj (renameFormula e p) (renameFormula e q)
  | .impl p q => .impl (renameFormula e p) (renameFormula e q)
  | .iff p q => .iff (renameFormula e p) (renameFormula e q)
  | .all i p => .all (i+32) (renameFormula (put e i (i+32)) p)
  | .ex i p => .ex (i+32) (renameFormula (put e i (i+32)) p)

def unaryAt (p : MLEST.Formula P) (a : Nat) : MLEST.Formula P :=
  renameFormula (fun _ => a % 32) p

def NameOK (b : Nat) (e : Nat → Nat) : Prop := ∀ i, e i = b ∨ e i = i+32

theorem name_put {b : Nat} {e : Nat → Nat} (he : NameOK b e) (i : Nat) :
    NameOK b (put e i (i+32)) := by
  intro k
  by_cases hk : k = i
  · subst k; simp [put]
  · simpa [put,hk] using he k

theorem val_put {b : Nat} (hb : b < 32) {e : Nat → Nat} (he : NameOK b e)
    {v w : Nat → X} (hw : ∀ i, w (e i) = v i) (i : Nat) (x : X) :
    ∀ k, put w (i+32) x (put e i (i+32) k) = put v i x k := by
  intro k
  by_cases hk : k = i
  · subst k; simp [put]
  · have hn : e k ≠ i+32 := by rcases he k with h | h <;> omega
    simp [put,hk,hn,hw]

theorem rename_low (e : Nat → Nat) (p : MLEST.Formula P) (n : Nat) :
    (renameFormula e p).belowLevel n ↔ p.belowLevel n := by
  induction p generalizing e <;> simp [renameFormula,MLEST.Formula.belowLevel, *]

theorem rename_correct (m : Membership X) (t : P → X) (b : Nat) (hb : b < 32)
    (p : MLEST.Formula P) (e : Nat → Nat) (he : NameOK b e)
    (v w : Nat → X) (hw : ∀ i, w (e i) = v i) :
    (mapFormula t (renameFormula e p)).eval m w ↔ (mapFormula t p).eval m v := by
  have ht (a : MLEST.Term P) (e : Nat → Nat) (v w : Nat → X)
      (hw : ∀ i, w (e i) = v i) :
      (mapTerm t (renameTerm e a)).eval w = (mapTerm t a).eval v := by
    cases a with
    | var i => exact hw i
    | par p => rfl
  induction p generalizing e v w with
  | eq a c => simp only [renameFormula,mapFormula,MLEST.Formula.eval,ht _ e v w hw]
  | mem n a c => simp only [renameFormula,mapFormula,MLEST.Formula.eval,ht _ e v w hw]
  | neg p ih => exact not_congr (ih e he v w hw)
  | conj p q ihp ihq => exact and_congr (ihp e he v w hw) (ihq e he v w hw)
  | disj p q ihp ihq => exact or_congr (ihp e he v w hw) (ihq e he v w hw)
  | impl p q ihp ihq => exact imp_congr (ihp e he v w hw) (ihq e he v w hw)
  | iff p q ihp ihq => exact iff_congr (ihp e he v w hw) (ihq e he v w hw)
  | all i p ih =>
    apply forall_congr'
    intro x
    exact ih _ (name_put he i) _ _ (val_put hb he hw i x)
  | ex i p ih =>
    apply exists_congr
    intro x
    exact ih _ (name_put he i) _ _ (val_put hb he hw i x)

theorem unaryAt_correct (m : Membership X) (t : P → X) (p : MLEST.Formula P)
    (a : Nat) (w : Nat → X) :
    (mapFormula t (unaryAt p a)).eval m w ↔ (mapFormula t p).sat m (w (a % 32)) :=
  rename_correct m t (a % 32) (Nat.mod_lt _ (by decide)) p _
    (fun _ => Or.inl rfl) _ w (fun _ => rfl)

-- The following native queries are used only with the displayed free slots;
-- their bound slots agree with those in Reference.natF and Reference.indF.
def memQ (a b : Nat) : MLEST.Formula P := .mem 1 (.var a) (.var b)
def eqQ (a b : Nat) : MLEST.Formula P := .eq (.var a) (.var b)
def zeroQ (a : Nat) : MLEST.Formula P := .all 22 (.neg (memQ 22 a))
def succQ (a b : Nat) : MLEST.Formula P := .all 22 (.iff (memQ 22 b) (.disj (memQ 22 a) (eqQ 22 a)))
def subQ (a b : Nat) : MLEST.Formula P := .all 21 (.impl (memQ 21 a) (memQ 21 b))
def transQ (a : Nat) : MLEST.Formula P := .all 23 (.all 24 (.impl (memQ 23 24) (.impl (memQ 24 a) (memQ 23 a))))
def ordQ (a : Nat) : MLEST.Formula P :=
  .conj (transQ a)
    (.conj (.all 10 (.impl (memQ 10 a) (transQ 10)))
      (.conj (.all 10 (.impl (memQ 10 a) (.neg (memQ 10 10))))
        (.conj (.all 10 (.all 11 (.impl (memQ 10 a) (.impl (memQ 11 a)
          (.disj (eqQ 10 11) (.disj (memQ 10 11) (memQ 11 10)))))))
          (.all 12 (.impl (subQ 12 a) (.impl (.ex 13 (memQ 13 12))
            (.ex 13 (.conj (memQ 13 12) (.all 14 (.impl (memQ 14 12) (.neg (memQ 14 13))))))))))))
def natQ (a : Nat) : MLEST.Formula P :=
  .conj (ordQ a) (.conj (.disj (zeroQ a) (.ex 15 (succQ 15 a)))
    (.all 16 (.impl (memQ 16 a) (.disj (zeroQ 16) (.ex 15 (succQ 15 16))))))

def indSchema (p : MLEST.Formula P) : MLEST.Formula P :=
  .all 1 (.impl (zeroQ 1) (.impl (unaryAt p 1)
    (.impl (.all 2 (.all 3 (.impl (natQ 2) (.impl (succQ 2 3)
      (.impl (unaryAt p 2) (unaryAt p 3))))))
      (.all 4 (.impl (natQ 4) (unaryAt p 4))))))

theorem indSchema_low (p : MLEST.Formula P) (hp : p.belowLevel 2) :
    (indSchema p).belowLevel 2 := by
  simp [indSchema,natQ,ordQ,subQ,transQ,zeroQ,succQ,memQ,eqQ,unaryAt,
    rename_low,MLEST.Formula.belowLevel,hp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Exact frozen induction schema, including the original NatObj predicate. -/
theorem indSchema_correct (m : Membership X) (t : P → X) (p : MLEST.Formula P)
    (w : Nat → X) : (mapFormula t (indSchema p)).eval m w ↔
      ∀ z, Zero m z → (mapFormula t p).sat m z →
        (∀ a b, NatObj m a → Succ m a b → (mapFormula t p).sat m a → (mapFormula t p).sat m b) →
        ∀ a, NatObj m a → (mapFormula t p).sat m a := by
  simp [indSchema,natQ,ordQ,subQ,transQ,zeroQ,succQ,memQ,eqQ,
    unaryAt_correct, mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,
    Zero,Succ,NatObj,Ord,Trans,Sub]

end NativeInduction

namespace StageQuery
open NativeInduction
variable {P : Type}

def inductionLaw (p : MLEST.Formula P) (l : List P) : MLEST.Formula (PairParams P) :=
  .impl (.mem 1 (stageParam false) (stageParam false))
    (.impl (labelGuards l) (allAt false (indSchema p)))

theorem inductionLaw_low (p : MLEST.Formula P) (l : List P) :
    (inductionLaw p l).belowLevel 104 := by
  simp [inductionLaw,allAt,MLEST.Formula.belowLevel,labelGuards_low,atStage_low]

end StageQuery

namespace GroundArrayData
open StageQuery NativeInduction
variable (G : GroundArrayData) {P : Type}
local notation "r" => G.auxiliaryMembership

theorem ground_inductionLaw (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (l : List P) (hl : ∀ a : P, a ∈ l) : SchemaValid r (inductionLaw p l) := by
  classical
  intro ρ w
  simp only [inductionLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval]
  intro hi hg x hx
  obtain ⟨i,hi'⟩ := G.index_view hi
  have hlabels := (labelGuards_correct r ρ w l).mp hg
  have ht : ∀ a : P, ∃ y, G.atNode i y = ρ (.inr a) := by
    intro a
    apply (G.atNode_guard i _).mp
    rw [← hi']; exact hlabels a (hl a)
  choose t ht using ht
  rw [hi'] at hx
  obtain ⟨a,rfl⟩ := G.atNode_view hx
  apply (atStage_correct false (indSchema p) (indSchema_low p hp) _ r (G.atNode i)
    (G.atNode_injective i) t ρ (fun a => (ht a).symm)
    (fun y => by rw [hi']; exact G.atNode_guard i y) (G.atNode_mem i)
    (put w 0 (G.atNode i a)) a (by simp [put])).mpr
  apply (indSchema_correct _ _ _ _).mpr
  exact (groundStage G.seed i).induction _ ((map_below _ _ _).mpr hp)

end GroundArrayData

namespace CountableStageDiagram
open StageQuery NativeInduction
variable {G : GroundArrayData} (D : CountableStageDiagram G)

theorem stage_induction_finite (i : Int) {P : Type} [Fintype P] (p : MLEST.Formula P)
    (hp : p.belowLevel 2) (t : P → D.Stage i) :
    ∀ z, Zero (D.first i) z → (mapFormula t p).sat (D.first i) z →
      (∀ a b, NatObj (D.first i) a → Succ (D.first i) a b →
        (mapFormula t p).sat (D.first i) a → (mapFormula t p).sat (D.first i) b) →
      ∀ a, NatObj (D.first i) a → (mapFormula t p).sat (D.first i) a := by
  classical
  let l : List P := Finset.univ.toList
  let w : Nat → D.B := fun _ => D.c i
  let ρ : PairParams P → D.B := fun q => match q with
    | .inl _ => D.c i
    | .inr a => (t a).val
  have H := (D.transfer_schema (inductionLaw p l) 104 (inductionLaw_low p l)).mp
    (G.ground_inductionLaw p hp l (fun a => by simp [l])) ρ w
  simp only [inductionLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval] at H
  have hg := (labelGuards_correct D.m ρ w l).mpr (fun a _ => (t a).property)
  letI : Nonempty (D.Stage i) := D.nonempty i
  let a : D.Stage i := Classical.choice inferInstance
  have ht := H (D.sort i) hg a.val a.property
  have hnat := (atStage_correct false (indSchema p) (indSchema_low p hp) (D.first i) D.m
    Subtype.val Subtype.val_injective t ρ (fun _ => rfl)
    (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨x,h⟩ => h ▸ x.property⟩)
    (fun _ _ => by simp [first]) (put w 0 a.val) a (by simp [put])).mp ht
  exact (indSchema_correct _ _ _ _).mp hnat

theorem stage_induction (i : Int) : IndL1 (D.first i) := by
  intro p hp
  letI : Nonempty (D.Stage i) := D.nonempty i
  obtain ⟨P,hP,q,t,ht,_⟩ := StageQuery.finite_recode p (firstFormula_fixed hp)
  letI : Fintype P := hP
  have hq : q.belowLevel 2 := (map_below t q 2).mp (by rw [ht]; exact hp)
  simpa only [ht] using D.stage_induction_finite i q hq t

theorem frame_ind1 : IndL1 D.frame.membership := by
  apply induction_congr _ (D.stage_induction 0)
  funext x a
  exact propext (D.frame.mem1 x a)

end CountableStageDiagram

/-- Same frame has both extensionalities, the entire adjacent level-2
package of axioms, L1 induction, first finite sets and powersets, and the
fixed-container scheme. PA operation graphs, Z2 and composition still
need their own transfers. -/
theorem exists_countable_frame_with_induction :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧ FixedContainerComp F.membership := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,D.stage_countable (-1),
    D.frame,D.frame_extensional.1,D.frame_atLevel2,D.frame_ind1,D.frame_first_finite_sets,
    D.frame_first_powers,D.frame_fixedComp⟩

end MLEST.Reference
