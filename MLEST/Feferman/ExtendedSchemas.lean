import MLEST.Feferman.OrderedAdvance
import MLEST.FinalExpandedModel

/-! Reify the new schemes in the membership-only language. These are
finite first-order formulas, not quantification over external predicates.
The pair template uses scratch slots 10, 11 and 12; the graph template
uses slot 6. All call sites use disjoint argument slots. -/
noncomputable section
namespace MLEST.Feferman
open MLEST.Reference MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A B P : Type}

theorem fixedAt_map (f : P → A) (r : Nat) (p : Formula P) :
    FixedAt r (mapFormula f p) ↔ FixedAt r p := by
  induction p with
  | eq a b => rfl
  | mem i a b => cases b <;> rfl
  | neg p ih | all _ p ih | ex _ p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact and_congr ihp ihq

theorem fixedAt_below_succ {r : Nat} (p : Formula P) (hp : FixedAt r p) : p.belowLevel (r+1) := by
  induction p with
  | eq a b => trivial
  | mem i a b => exact ⟨hp.1,by have := hp.2; omega⟩
  | neg p ih | all _ p ih | ex _ p ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact ⟨ihp hp.1,ihq hp.2⟩

def fixedInstanceAt (r : Nat) (p : Formula P) : Formula P :=
  .ex 1 (.all 0 (.iff (.mem r (.var 0) (.var 1)) (NativeInduction.unaryAt p 0)))

theorem fixedInstanceAt_low {r : Nat} (hr : 2 ≤ r) (p : Formula P) (hp : FixedAt r p) :
    (fixedInstanceAt r p).belowLevel (r+1) := by
  have h := fixedAt_below_succ p hp
  simp only [fixedInstanceAt,Formula.belowLevel,NativeInduction.unaryAt,NativeInduction.rename_low]
  exact ⟨⟨by omega,by omega⟩,h⟩

theorem fixedInstanceAt_eval (m : Membership A) (r : Nat) (p : Formula P)
    (t : P → A) (w : Nat → A) :
    (mapFormula t (fixedInstanceAt r p)).eval m w ↔ ∃ a, Rep m r a ((mapFormula t p).sat m) := by
  simp only [fixedInstanceAt,mapFormula,Formula.eval,Rep]
  apply exists_congr; intro a
  apply forall_congr'; intro z
  simp [NativeInduction.unaryAt_correct,mapTerm,Term.eval,put]

def fixedClosedLaw (r : Nat) (p : Formula Nat) : Formula Empty :=
  closeAll (abstractFormula id (fixedInstanceAt r p))

theorem fixedClosedLaw_low {r : Nat} (hr : 2 ≤ r) (p : Formula Nat) (hp : FixedAt r p) :
    (fixedClosedLaw r p).belowLevel (r+1) :=
  (closeAll_low _ _).mpr ((abstractFormula_low _ _ _).mpr (fixedInstanceAt_low hr p hp))

theorem fixedClosedLaw_valid (m : Membership A) [Nonempty A] (r : Nat) (p : Formula Nat) :
    AuxValid m (fixedClosedLaw r p) ↔ ∀ t : Nat → A, ∃ a, Rep m r a ((mapFormula t p).sat m) := by
  rw [fixedClosedLaw,auxValid_closeAll,← schemaValid_abstract _ _ id Function.injective_id]
  constructor
  · intro H t
    exact (fixedInstanceAt_eval m r p t (fun _ => Classical.choice inferInstance)).mp (H t _)
  · intro H t w
    exact (fixedInstanceAt_eval m r p t w).mpr (H t)

def memSlot (r a b : Nat) : Formula P := .mem r (.var a) (.var b)
def eqSlot (a b : Nat) : Formula P := .eq (.var a) (.var b)
def singletonSlot (a s : Nat) : Formula P := .all 12 (.iff (memSlot 1 12 s) (eqSlot 12 a))
def doubletonSlot (a b s : Nat) : Formula P := .all 12 (.iff (memSlot 1 12 s) (.disj (eqSlot 12 a) (eqSlot 12 b)))
def pairSlot (a b z : Nat) : Formula P := .ex 10 (.ex 11 (.conj (singletonSlot a 10)
  (.conj (doubletonSlot a b 11) (doubletonSlot 10 11 z))))
def graphSlot (r R a b : Nat) : Formula P := .ex 6 (.conj (pairSlot a b 6) (memSlot r 6 R))

def choiceLaw (r : Nat) : Formula P := .all 0 (.ex 1 (.conj
  (.all 2 (.impl (memSlot r 2 1) (.conj (memSlot r 2 0) (.ex 3 (.ex 4 (pairSlot 3 4 2))))))
  (.all 3 (.impl (.ex 4 (graphSlot r 0 3 4)) (.ex 4 (.conj (graphSlot r 1 3 4)
    (.all 5 (.impl (graphSlot r 1 3 5) (eqSlot 5 4)))))))))

theorem choiceLaw_low {r : Nat} (hr : 2 ≤ r) : (choiceLaw (P := P) r).belowLevel (r+1) := by
  simp [choiceLaw,graphSlot,pairSlot,singletonSlot,doubletonSlot,memSlot,eqSlot,Formula.belowLevel,show 1 < r+1 by omega,show 1 ≤ r by omega]

theorem choiceLaw_eval (m : Membership A) (r : Nat) (t : P → A) (w : Nat → A) :
    (mapFormula t (choiceLaw r)).eval m w ↔ ChoiceAt m r := by
  simp [choiceLaw,graphSlot,pairSlot,singletonSlot,doubletonSlot,memSlot,eqSlot,
    mapFormula,mapTerm,Formula.eval,Term.eval,put,ChoiceAt,Pair1,Singleton1,Doubleton1,Rep,Bin,ExistsUnique]

theorem copy_fixedComp [Nonempty A] [Nonempty B] {m : Membership A} {m' : Membership B}
    {r n : Nat} (hr : 2 ≤ r) (hrn : r < n) (C : Copy m m' n) (H : FixedCompAt m r) :
    FixedCompAt m' r := by
  intro p hp
  obtain ⟨q,t,he,hb⟩ := recode p
  have hq : FixedAt r q := (fixedAt_map t r q).mp (he.symm ▸ hp)
  have hv : SchemaValid m (fixedInstanceAt r q) := by
    intro s w
    exact (fixedInstanceAt_eval m r q s w).mpr (H _ ((fixedAt_map s r q).mpr hq))
  have h := copy_schema C _ (below_mono (by omega : r+1 ≤ n) _ (fixedInstanceAt_low hr q hq)) hv
  have ht := (fixedInstanceAt_eval m' r q t (fun _ => Classical.choice inferInstance)).mp (h t _)
  rwa [he] at ht

theorem copy_choice [Nonempty A] [Nonempty B] {m : Membership A} {m' : Membership B}
    {r n : Nat} (hr : 2 ≤ r) (hrn : r < n) (C : Copy m m' n) (H : ChoiceAt m r) : ChoiceAt m' r := by
  have hv : SchemaValid m (choiceLaw (P := Nat) r) := fun t w => (choiceLaw_eval m r t w).mpr H
  have h := copy_schema C _ (below_mono (by omega : r+1 ≤ n) _ (choiceLaw_low hr)) hv
  exact (choiceLaw_eval m' r (fun _ => Classical.choice inferInstance : Nat → B)
    (fun _ => Classical.choice inferInstance)).mp (h _ _)

end MLEST.Feferman
