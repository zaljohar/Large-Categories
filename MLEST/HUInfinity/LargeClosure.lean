import Mathlib.Data.W.Cardinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

/-!
# Cardinal bounds for infinitary closure

An algebra with at most κ operations of arity at most δ has a closed hull
of cardinality at most κ whenever κ is infinite and κ^δ ≤ κ.  A W-type
gives the hull directly, including infinitary operations. This supplies
the small-subset and member-closure steps of the large ground construction.
-/
noncomputable section
namespace MLEST.HUInfinity
open Cardinal Set

/-- Actual closure construction, with an explicit cardinal bound. -/
theorem exists_algebra_hull {A Sig : Type} (arity : Sig → Type)
    (op : (i : Sig) → (arity i → A) → A)
    (κ δ : Cardinal) (hκ : aleph0 ≤ κ) (hpow : κ ^ δ ≤ κ)
    (hSig : #Sig ≤ κ) (hArity : ∀ i, #(arity i) ≤ δ)
    (seed : Set A) (hseed : #seed ≤ κ) :
    ∃ S : Set A, seed ⊆ S ∧ #S ≤ κ ∧
      ∀ i (f : arity i → A), (∀ j, f j ∈ S) → op i f ∈ S := by
  classical
  let T := ↥seed ⊕ Sig
  let B : T → Type := fun t => Sum.casesOn t (fun _ => Empty) arity
  let act : (Σ t : T, B t → A) → A := fun z =>
    match z with
    | ⟨.inl a,_⟩ => a.val
    | ⟨.inr i,f⟩ => op i f
  let ev : WType B → A := WType.elim A act
  let S : Set A := Set.range ev
  have hT : #T ≤ κ := by
    simpa only [T,mk_sum,lift_id] using add_le_of_le hκ hseed hSig
  have hB (t : T) : #(B t) ≤ δ := by
    cases t with
    | inl a => simpa [B] using (zero_le δ)
    | inr i => exact hArity i
  have hW : #(WType B) ≤ κ := by
    apply WType.cardinalMk_le_of_le
    calc
      (Cardinal.sum fun t : T => κ ^ #(B t)) ≤ Cardinal.sum (fun _ : T => κ) :=
        Cardinal.sum_le_sum _ _ (fun t =>
          (Cardinal.power_le_power_left (ne_of_gt (aleph0_pos.trans_le hκ)) (hB t)).trans hpow)
      _ = #T * κ := Cardinal.sum_const' T κ
      _ ≤ κ := Cardinal.mul_le_of_le hκ hT le_rfl
  refine ⟨S,?_,Cardinal.mk_range_le.trans hW,?_⟩
  · intro a ha
    exact ⟨WType.mk (.inl ⟨a,ha⟩) Empty.elim,rfl⟩
  · intro i f hf
    choose g hg using hf
    refine ⟨WType.mk (.inr i) g,?_⟩
    change op i (fun j => ev (g j)) = op i f
    congr 1
    exact funext hg

/-- The arithmetic used for the actual stage sizes. It requires no
regularity or strong-limit hypothesis on δ. -/
theorem two_power_closed (δ : Cardinal) (hδ : aleph0 ≤ δ) :
    ((2 : Cardinal) ^ δ) ^ δ = (2 : Cardinal) ^ δ := by
  rw [← Cardinal.power_mul,Cardinal.mul_eq_self hδ]

end MLEST.HUInfinity
