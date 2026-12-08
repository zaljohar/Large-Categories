import MLEST.HUInfinity.ERCountable
import MLEST.AuxiliaryUC

/-! Transfer the four original UC laws with relation 9 interpreted as
"ground extension of size < delta", rather than external finiteness.
The argument does not assume that small extensions in the shifted
structure are externally finite. The remaining input is proof of the
listed laws for the actual large ground array, not for the final model. -/
noncomputable section
namespace MLEST.HUInfinity.ER
open MLEST.Reference

variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}

structure CollectionLaws (m : Membership A) : Prop where
  nested : AuxValid m AuxLaw.nested
  extStage : AuxValid m AuxLaw.extStage
  codeExt : AuxValid m AuxLaw.codeExt
  smallRep : AuxValid m AuxLaw.finiteRep
  smallStable : AuxValid m AuxLaw.finiteStable
  enumTotal : AuxValid m AuxLaw.enumTotal
  enumInj : AuxValid m AuxLaw.enumInjective

namespace CountableDiagram

variable (D : CountableDiagram m names) (Laws : CollectionLaws m)

/-- Equivariance of the actual tuple-coded enumeration predicate. -/
theorem enum_shift {s i x : D.B} (h : AuxEnum D.r s i x) :
    AuxEnum D.r (D.j s) (D.j i) (D.j x) := by
  obtain ⟨t,ht,hs,hi,hx⟩ := h
  exact ⟨D.j t,(D.preserves 13 _ _ (by omega)).mp ht,
    (D.preserves 100 _ _ (by omega)).mp hs,(D.preserves 101 _ _ (by omega)).mp hi,
    (D.preserves 102 _ _ (by omega)).mp hx⟩

include Laws

/-- A pointwise fixed reservoir code is fixed as a code and marked small.
No cardinality statement about its shifted extension is used. -/
theorem fixed_code_small (s : D.B) (hs : D.r 3 s s)
    (hmem : ∀ x, D.r 8 x s → D.j x = x) : D.j s = s ∧ D.r 9 s s := by
  letI : Nonempty D.B := D.inhabited
  have hext := (AuxLaw.codeExt_correct D.r).mp
    ((D.transfer _ _ AuxLaw.codeExt_low).mp Laws.codeExt)
  have hfix : D.j s = s := by
    apply hext _ _ ((D.preserves 3 _ _ (by omega)).mp hs) hs
    intro x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := D.j.surjective x
      have hy := (D.preserves 8 y s (by omega)).mpr hx
      rwa [hmem y hy]
    · intro hx
      have hh := (D.preserves 8 x s (by omega)).mp hx
      rwa [hmem x hx] at hh
  refine ⟨hfix,?_⟩
  by_contra hnot
  have ht := (AuxLaw.enumTotal_correct D.r).mp
    ((D.transfer _ _ AuxLaw.enumTotal_low).mp Laws.enumTotal)
  have hi := (AuxLaw.enumInjective_correct D.r).mp
    ((D.transfer _ _ AuxLaw.enumInjective_low).mp Laws.enumInj)
  obtain ⟨x,hx,he⟩ := ht s (D.c 0) hs hnot (D.sort 0)
  have he' := D.enum_shift he
  rw [hfix,hmem x hx,D.shift 0] at he'
  have heq := D.distinct (hi _ _ _ _ he he')
  omega

/-- A pointwise fixed lower-reservoir code has a first representative
which is fixed and has exactly the same incidence in both stages.
This is the small-set version of the original fixed-subset proof,
expressed directly in the existing auxiliary language. -/
theorem fixed_code_representative (s : D.B) (hs : D.r 3 s s)
    (hres : D.r 6 (D.c (-1)) s)
    (hmem : ∀ x, D.r 8 x s → D.j x = x) :
    ∃ q : D.B, D.r 5 (D.c (-1)) q ∧
      ExactFirst D.r (D.c (-1)) s q ∧ ExactFirst D.r (D.c 0) s q ∧ D.j q = q := by
  letI : Nonempty D.B := D.inhabited
  have hnest := (AuxLaw.nested_correct D.r).mp
    ((D.transfer _ _ AuxLaw.nested_low).mp Laws.nested)
  have hext := (AuxLaw.extStage_correct D.r).mp
    ((D.transfer _ _ AuxLaw.extStage_low).mp Laws.extStage)
  have hrep := (AuxLaw.finiteRep_correct D.r).mp
    ((D.transfer _ _ AuxLaw.finiteRep_low).mp Laws.smallRep)
  have hstable := (AuxLaw.finiteStable_correct D.r).mp
    ((D.transfer _ _ AuxLaw.finiteStable_low).mp Laws.smallStable)
  obtain ⟨hsfix,hsmall⟩ := D.fixed_code_small Laws s hs hmem
  obtain ⟨q,hq,hqe⟩ := hrep _ s hres hsmall
  have hlt : D.r 4 (D.c (-1)) (D.c 0) := D.ordered (-1) 0 (by decide)
  have hqu := hstable _ _ q s hlt hq hs hsmall hqe
  have hqUpper := hnest _ _ q hlt hq
  have hshift0 : D.j (D.c 0) = D.c (-1) := by
    simpa using D.shift 0
  have hqJ : D.r 5 (D.c (-1)) (D.j q) := by
    have h := (D.preserves 5 (D.c 0) q (by omega)).mp hqUpper
    rwa [hshift0] at h
  refine ⟨q,hq,hqe,hqu,?_⟩
  apply hext _ _ _ hqJ hq
  intro x hx
  have hy : D.r 5 (D.c 0) (D.j.symm x) := by
    apply (D.preserves 5 (D.c 0) (D.j.symm x) (by omega)).mpr
    rw [hshift0,D.j.apply_symm_apply]
    exact hx
  have h₁ : D.r 8 (D.j.symm x) s ↔ D.r 7 (D.j.symm x) q :=
    (hqu _).trans ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩
  have h₂ := D.preserves 8 (D.j.symm x) s (by omega)
  have h₃ := D.preserves 7 (D.j.symm x) q (by omega)
  rw [D.j.apply_symm_apply,hsfix] at h₂
  rw [D.j.apply_symm_apply] at h₃
  have h₄ : D.r 8 x s ↔ D.r 7 x (D.j q) := h₂.symm.trans (h₁.trans h₃)
  have h₅ : D.r 8 x s ↔ D.r 7 x q :=
    (hqe _).trans ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
  exact h₄.symm.trans h₅

end CountableDiagram
end MLEST.HUInfinity.ER
