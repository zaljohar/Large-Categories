import MLEST.HUInfinity.ShiftCore

/-! The term-hull shift readout, after compactness has supplied the
ordered indiscernibles. Terms are indexed by their arities; the coverage
condition is the actual Skolem-hull condition. The constancy scheme is
only for terms taking a value in the designated natural-number set.
The Erdős–Rado finite-fragment and compactness existence steps are not
claimed as proved by these readout lemmas. -/
namespace MLEST.HUInfinity.Indiscernibles
variable {A : Type}

def Increasing {n : Nat} (a : Fin n → Int) : Prop :=
  ∀ i j, i < j → a i < a j

def previous {n : Nat} (a : Fin n → Int) : Fin n → Int := fun i => a i - 1

theorem previous_increasing {n : Nat} {a : Fin n → Int} (H : Increasing a) :
    Increasing (previous a) := by
  intro i j hij
  exact sub_lt_sub_right (H i j hij) 1

structure HullReadout (A : Type) where
  TermCode : Nat → Type
  value : ∀ {n}, TermCode n → (Fin n → Int) → A
  shift : A ≃ A
  members : A → Prop
  cover : ∀ x : A, ∃ (n : Nat) (t : TermCode n) (a : Fin n → Int), Increasing a ∧ value t a = x
  shift_value : ∀ {n} (t : TermCode n) (a : Fin n → Int), Increasing a →
    shift (value t a) = value t (previous a)
  numeral_constancy : ∀ {n} (t : TermCode n) (a b : Fin n → Int),
    Increasing a → Increasing b → members (value t a) → value t a = value t b

theorem fixes_number_members (D : HullReadout A) {x : A} (H : D.members x) :
    D.shift x = x := by
  obtain ⟨n,t,a,ha,rfl⟩ := D.cover x
  rw [D.shift_value t a ha]
  exact (D.numeral_constancy t a (previous a) ha (previous_increasing ha) H).symm

/-- Equality of terms under shifting suffices to descend the shift to
term values. This isolates the well-definedness part of EM extraction. -/
theorem term_shift_well_defined {T : Type} (read shifted : T → A)
    (H : ∀ t u, read t = read u → shifted t = shifted u) :
    ∃ f : Set.range read → A, ∀ t, f ⟨read t,⟨t,rfl⟩⟩ = shifted t := by
  classical
  refine ⟨fun a => shifted (Classical.choose a.property),?_⟩
  intro t
  apply H
  exact Classical.choose_spec (show ∃ u, read u = read t from ⟨t,rfl⟩)

end MLEST.HUInfinity.Indiscernibles
