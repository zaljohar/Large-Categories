import MLEST.HUInfinity.NNO
import MLEST.ShiftCertification

/-! Shared small-extension replacement for the original finite marker.
The marker is auxiliary: no external cardinality claim about the shifted
model is made. The hypotheses below explicitly encode the four transferred
laws needed by the original UC argument. -/
namespace MLEST.HUInfinity
open MLEST.CompositionArithmetic MLEST.Reference
variable {A B : Type}

/-- A lower reservoir subset represented by a label whose extension is
stable as an actual subset of the upper domain. -/
def StableSubset (F : ShiftFrame A B) (s : Set B) : Prop :=
  ∃ q : B, (∀ y, F.firstB 1 y q ↔ y ∈ s) ∧
    ∀ x, F.firstA 1 x (F.inc q) ↔ ∃ y ∈ s, F.inc y = x

/-- For a nonsmall code the two shifted indices give distinct members.
This is a local formulation of the enumeration laws: the identity is
forced by equivariance of the enumeration for a fixed reservoir code. -/
def MovingEnumeration (F : ShiftFrame A B) (s : Set B) : Prop :=
  ∃ (I : Type) (e : I → B) (i k : I),
    Function.Injective e ∧ i ≠ k ∧ e i ∈ s ∧
      F.j (F.inc (e i)) = e k

theorem stable_fixed_rep (F : ShiftFrame A B) (ext : Ext F.firstA 1)
    {s : Set B} (H : StableSubset F s)
    (fix : ∀ y ∈ s, F.j (F.inc y) = y) :
    ∃ q : B, {y | F.firstB 1 y q} = s ∧ F.j (F.inc q) = q := by
  obtain ⟨q,hq,stable⟩ := H
  refine ⟨q,Set.ext hq,?_⟩
  apply F.extB ext
  intro y
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := F.j.surjective y
    obtain ⟨z,hz,he⟩ := (stable x).mp ((F.transport x (F.inc q)).mpr hy)
    have eq : F.j x = z := by rw [← he,fix z hz]
    exact (hq _).mpr (eq.symm ▸ hz)
  · intro hy
    have hs := (hq y).mp hy
    have H := (F.transport (F.inc y) (F.inc q)).mp ((stable _).mpr ⟨y,hs,rfl⟩)
    rw [fix y hs] at H
    exact H

theorem moved_enum_not_fixed (F : ShiftFrame A B) {s : Set B}
    (H : MovingEnumeration F s) (fix : ∀ y ∈ s, F.j (F.inc y) = y) : False := by
  obtain ⟨I,e,i,k,inj,ne,hm,h⟩ := H
  exact ne (inj ((fix _ hm).symm.trans h))

/-- The new UC proof, independent of how the shift was produced. The
case split is only required on reservoir subsets fixed pointwise. -/
theorem fixedSubsetRep_of_small_or_enum (F : ShiftFrame A B) (ext : Ext F.firstA 1)
    (H : ∀ s : Set B, s ∈ Set.range F.b →
      (∀ y ∈ s, F.j (F.inc y) = y) → StableSubset F s ∨ MovingEnumeration F s) :
    F.FixedSubsetRep := by
  intro s hs hf
  rcases H s hs hf with sm | en
  · exact stable_fixed_rep F ext sm hf
  · exact False.elim (moved_enum_not_fixed F en hf)

theorem uc_of_small_or_enum (F : ShiftFrame A B) (ext : Ext F.firstA 1)
    (H : ∀ s : Set B, s ∈ Set.range F.b →
      (∀ y ∈ s, F.j (F.inc y) = y) → StableSubset F s ∨ MovingEnumeration F s) :
    UCAt F.membership 2 :=
  F.uc2_of_fixedSubsetRep (fixedSubsetRep_of_small_or_enum F ext H)

/-- The witness that the new construction must retain from the ground
rank structure. No need to fix all infinite extensions or all grades. -/
theorem shift_nno (F : ShiftFrame A B) (H : TwoLevelTheory F.membership)
    {n z s : A} (T : Trans F.membership n)
    (hn : n = F.inc (F.j n))
    (hm : ∀ x, F.membership 1 x n → x = F.inc (F.j x))
    (R : FirstNNOAt F.membership n z s) : HasHUNNO F.membership := by
  have hu := hu_of_transitive H.at2.comp H.at2.uc T ((F.uniform_iff_fixed n).mpr hn)
    (fun x hx => (F.uniform_iff_fixed x).mpr (hm x hx))
  exact ⟨n,z,s,nno_of_first H.at2.comp H.at2.uc H.ext1 hu R⟩

end MLEST.HUInfinity
