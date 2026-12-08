import MLEST.Feferman.SecondChoice
import MLEST.FinalExpandedSoundnessCore

noncomputable section
namespace MLEST.Feferman
open MLEST.Reference MLEST.Reference.FinalExpanded
open FirstOrder FirstOrder.Language

def strengthenedSchemaTheory : L.Theory :=
  {s | ∃ (r : Nat) (hr : 2 ≤ r), ∃ p : Formula Nat, FixedAt r p ∧
    s = closeF (unary (fixedClosedLaw r p) 0)} ∪
  {s | ∃ r, 2 ≤ r ∧ s = closeF (unary (choiceLaw (P := Empty) r) 0)}

def unlimitedReferenceTheory : L.Theory :=
  expandedReferenceTheory ∪ strengthenedSchemaTheory

theorem auxValid_iff_sentence {A : Type} [Nonempty A] [L.Structure A]
    (p : Formula Empty) :
    AuxValid (membershipOf A) p ↔ A ⊨ closeF (unary p 0) := by
  rw [closeF_realize]
  constructor
  · intro H w
    apply (unary_realize p 0 w).mpr
    have hw : w ∘ prm = (Empty.elim : Empty → A) := funext fun a => a.elim
    rw [hw]
    exact H (w (v 0))
  · intro H x
    let w : Empty ⊕ Nat → A := Sum.elim Empty.elim (fun _ => x)
    have h := (unary_realize p 0 w).mp (H w)
    have hw : w ∘ prm = (Empty.elim : Empty → A) := funext fun a => a.elim
    rw [hw] at h
    exact h

theorem strength_schema_fidelity {A : Type} [Nonempty A] [L.Structure A] :
    (∀ s ∈ strengthenedSchemaTheory, A ⊨ s) ↔
      FCC (membershipOf A) ∧ RC (membershipOf A) := by
  let m := membershipOf A
  constructor
  · intro H
    constructor
    · intro r hr p hp
      obtain ⟨q, t, he, _⟩ := recode p
      have hq : FixedAt r q := (fixedAt_map t r q).mp (he.symm ▸ hp)
      have hv := (auxValid_iff_sentence (A := A) (fixedClosedLaw r q)).mpr
        (H _ (Or.inl ⟨r, hr, q, hq, rfl⟩))
      have hh := (fixedClosedLaw_valid m r q).mp hv t
      rwa [he] at hh
    · intro r hr
      have hv := (auxValid_iff_sentence (A := A) (choiceLaw (P := Empty) r)).mpr
        (H _ (Or.inr ⟨r, hr, rfl⟩))
      let x : A := Classical.choice inferInstance
      exact (choiceLaw_eval m r Empty.elim (fun _ => x)).mp (hv x)
  · rintro ⟨HF, HC⟩ s (⟨r, hr, p, hp, rfl⟩ | ⟨r, hr, rfl⟩)
    · apply (auxValid_iff_sentence _).mp
      exact (fixedClosedLaw_valid m r p).mpr fun t =>
        HF r hr _ ((fixedAt_map t r p).mpr hp)
    · apply (auxValid_iff_sentence _).mp
      intro x
      exact (choiceLaw_eval m r Empty.elim (fun _ => x)).mpr (HC r hr)

theorem unlimited_reference_model {A : Type} [Nonempty A] [L.Structure A]
    (H : UnlimitedTheory (membershipOf A)) : ∀ s ∈ unlimitedReferenceTheory, A ⊨ s := by
  intro s hs
  rcases hs with hs | hs
  · exact expanded_reference_model H.1 s hs
  · exact strength_schema_fidelity.mpr H.2 s hs

def UnlimitedReferenceConsistent : Prop :=
  ¬ Logic.Derives unlimitedReferenceTheory Empty [] (⊥ : L.Formula Empty)

theorem unlimited_reference_consistent : UnlimitedReferenceConsistent := by
  intro h
  obtain ⟨A, hA, m, H⟩ := unlimited_model_exists
  letI : Nonempty A := hA
  letI : L.Structure A := structureOf m
  have hm : UnlimitedTheory (membershipOf A) := by
    rw [membership_structure]
    exact H
  have hf := Logic.derives_sound (unlimited_reference_model hm) h (Empty.elim : Empty → A)
    (fun q hq => by simp at hq)
  exact Formula.realize_bot.mp hf

end MLEST.Feferman
