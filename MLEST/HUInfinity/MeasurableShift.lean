import MLEST.HUInfinity.ShiftCore
import MLEST.OrderedCylinder

/-! The route-specific constancy argument. Countable completeness is a
consequence of the usual measurable-cardinal assumption, not a new axiom
of MLEST. The construction of the LARGE ground arrays and the generalized
finite-support ultrapower is still separate. -/
namespace MLEST.HUInfinity.Measurable
open Filter
open scoped Filter
variable {I X : Type}

def CountablyComplete (U : Ultrafilter I) : Prop :=
  ∀ p : Nat → I → Prop, (∀ n, ∀ᶠ i in (↑U : Filter I), p n i) →
    ∀ᶠ i in (↑U : Filter I), ∀ n, p n i

theorem nat_eventually_constant (U : Ultrafilter I) (H : CountablyComplete U)
    (f : I → Nat) : ∃ n, ∀ᶠ i in (↑U : Filter I), f i = n := by
  classical
  by_contra h
  have hh : ∀ n, ∀ᶠ i in (↑U : Filter I), f i ≠ n := by
    intro n
    apply Ultrafilter.eventually_not.mpr
    exact fun hn => h ⟨n,hn⟩
  obtain ⟨i,hi⟩ := (H (fun n i => f i ≠ n) hh).exists
  exact hi (f i) rfl

theorem countable_value_constant (U : Ultrafilter I) (H : CountablyComplete U)
    (f : I → X) (code : X → Nat) (inj : Function.Injective code) :
    ∃ x, ∀ᶠ i in (↑U : Filter I), f i = x := by
  obtain ⟨n,hn⟩ := nat_eventually_constant U H (code ∘ f)
  obtain ⟨j,hj⟩ := hn.exists
  exact ⟨f j,hn.mono (fun i hi => inj (hi.trans hj.symm))⟩

/-- Fubini iteration on any finite list of integer coordinates. -/
def iter (U : Ultrafilter I) : List Int → ((Int → I) → Prop) → (Int → I) → Prop
  | [], P, v => P v
  | i::l, P, v => ∀ᶠ t in (↑U : Filter I), iter U l P (Function.update v i t)

theorem iter_mono (U : Ultrafilter I) (l : List Int) {P Q : (Int → I) → Prop}
    (h : ∀ v, P v → Q v) (v : Int → I) : iter U l P v → iter U l Q v := by
  induction l generalizing v with
  | nil => exact h v
  | cons i l ih => exact fun H => H.mono (fun t ht => ih _ ht)

/-- Countable-valued functions are constant modulo the FINITE cylinder
product. No countable completeness of an arbitrary extending ultrafilter
on all assignments is asserted or needed. -/
theorem iter_countable_constant (U : Ultrafilter I) (H : CountablyComplete U)
    (code : X → Nat) (inj : Function.Injective code) (f : (Int → I) → X)
    (l : List Int) (v : Int → I) : ∃ x, iter U l (fun w => f w = x) v := by
  classical
  induction l generalizing v with
  | nil => exact ⟨f v,rfl⟩
  | cons i l ih =>
    let g : I → X := fun t => Classical.choose (ih (Function.update v i t))
    have hg (t : I) : iter U l (fun w => f w = g t) (Function.update v i t) :=
      Classical.choose_spec (ih (Function.update v i t))
    obtain ⟨x,hx⟩ := countable_value_constant U H g code inj
    refine ⟨x,?_⟩
    exact hx.mono (fun t ht => ht ▸ hg t)

end MLEST.HUInfinity.Measurable
