import MLEST.Specification

/-! Core of the unrestricted UC argument in a first-order auxiliary
structure. No external well-foundedness or external finiteness of the
nonstandard model is assumed. `finite` is the INTERNAL predicate.
These fields are the true first-order assertions to be transferred from
the concrete auxiliary structure by compactness and indiscernibles. -/
namespace MLEST
universe u v w
variable {X : Type u} {S : Type v} {I : Type w}

structure FixedEnumeration (X : Type u) (S : Type v) (I : Type w) where
  labelShift : X ≃ X
  setShift : S ≃ S
  indexShift : I ≃ I
  mem : X → S → Prop
  finite : S → Prop
  enum : S → I → X → Prop
  ext : ∀ s t, (∀ x, mem x s ↔ mem x t) → s = t
  memShift : ∀ x s, mem x s ↔ mem (labelShift x) (setShift s)
  enumShift : ∀ s i x, enum s i x ↔ enum (setShift s) (indexShift i) (labelShift x)
  enumTotal : ∀ s, ¬ finite s → ∀ i, ∃ x, enum s i x
  enumMem : ∀ s i x, enum s i x → mem x s
  enumInj : ∀ s i k x, enum s i x → enum s k x → i = k
  moved : ∃ i, indexShift i ≠ i

/-- A code whose members are all fixed is itself fixed, by extensionality.
It is internally finite because otherwise a moved index would enumerate
the same fixed label as its shifted index, violating injectivity. -/
theorem FixedEnumeration.fixed_set_finite (F : FixedEnumeration X S I) (s : S)
    (hs : ∀ x, F.mem x s → F.labelShift x = x) :
    F.setShift s = s ∧ F.finite s := by
  classical
  have hfix : F.setShift s = s := by
    apply F.ext
    intro x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := F.labelShift.surjective x
      have hy := (F.memShift y s).mpr hx
      rw [hs y hy]
      exact hy
    · intro hx
      have he := (F.memShift x s).mp hx
      rw [hs x hx] at he
      exact he
  refine ⟨hfix,?_⟩
  by_contra hn
  obtain ⟨i,hi⟩ := F.moved
  obtain ⟨x,hx⟩ := F.enumTotal s hn i
  have hxf := hs x (F.enumMem s i x hx)
  have he := (F.enumShift s i x).mp hx
  rw [hfix,hxf] at he
  exact hi (F.enumInj s (F.indexShift i) i x he hx)

end MLEST
