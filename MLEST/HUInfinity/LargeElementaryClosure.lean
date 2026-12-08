import MLEST.HUInfinity.LargeClosure
import Mathlib.ModelTheory.Skolem

/-!
Elementary substructures closed under prescribed, possibly infinitary,
operations.  The proof combines those operations with the actual Mathlib
Skolem functions, applies the constructed algebra hull, and takes the
elementary reduct.  This is an existence theorem, not an extra closure or
elementarity assumption on a proposed ground stage.
-/
noncomputable section
namespace MLEST.HUInfinity
open FirstOrder FirstOrder.Language Cardinal

variable {A Sig : Type}

/-- Construct an elementary substructure of cardinal exactly κ that
contains the seed and is closed under all chosen operations of arity at
most δ.  The ambient cardinal bound permits enlarging the seed to size κ.
The arithmetic hypothesis `κ ^ δ ≤ κ` controls the algebra hull. -/
theorem exists_elementary_algebra_hull (K : FirstOrder.Language.{0,0})
    [Nonempty A] [K.Structure A]
    (arity : Sig → Type) (op : (i : Sig) → (arity i → A) → A)
    (κ δ : Cardinal.{0}) (hκ : aleph0 ≤ κ) (hδ : aleph0 ≤ δ)
    (hpow : κ ^ δ ≤ κ) (hSig : #Sig ≤ κ)
    (hArity : ∀ i, #(arity i) ≤ δ) (hLang : K.card ≤ κ)
    (hA : κ ≤ #A) (seed : Set A) (hseed : #seed ≤ κ) :
    ∃ H : K.ElementarySubstructure A, seed ⊆ H ∧ #H = κ ∧
      ∀ i (f : arity i → A), (∀ j, f j ∈ H) → op i f ∈ H := by
  classical
  let AllSig := Sig ⊕ (Σ n, (K.sum K.skolem₁).Functions n)
  let allArity : AllSig → Type
    | .inl i => arity i
    | .inr s => Fin s.1
  let allOp : (i : AllSig) → (allArity i → A) → A
    | .inl i => op i
    | .inr s => fun f => Structure.funMap s.2 f
  have hAll : #AllSig ≤ κ := by
    simp only [AllSig,mk_sum,lift_id]
    exact add_le_of_le hκ hSig
      (card_functions_sum_skolem₁_le.trans (max_le hκ hLang))
  have hAr : ∀ i, #(allArity i) ≤ δ := by
    intro i
    cases i with
    | inl i => exact hArity i
    | inr s => exact Cardinal.mk_le_aleph0.trans hδ
  obtain ⟨s,hs⟩ := Cardinal.le_mk_iff_exists_set.mp hA
  have hUnion : #(seed ∪ s : Set A) ≤ κ :=
    (mk_union_le _ _).trans (add_le_of_le hκ hseed hs.le)
  obtain ⟨S,hS,hcard,hclose⟩ :=
    exists_algebra_hull allArity allOp κ δ hκ hpow hAll hAr (seed ∪ s) hUnion
  let U : (K.sum K.skolem₁).Substructure A :=
    { carrier := S
      fun_mem := fun {n} f x hx => hclose (.inr ⟨n,f⟩) x hx }
  let H : K.ElementarySubstructure A := U.elementarySkolem₁Reduct
  refine ⟨H,?_,?_,?_⟩
  · intro x hx
    exact hS (Or.inl hx)
  · apply le_antisymm hcard
    rw [← hs]
    exact mk_le_mk_of_subset (fun x hx => hS (Or.inr hx))
  · intro i f hf
    exact hclose (.inl i) f hf

end MLEST.HUInfinity
