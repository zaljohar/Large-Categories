import MLEST.FinalExpandedModelCore

/-! First-order syntactic endpoint. The ordinary membership-language
presentation uses the finite-conjunction existential scheme for the
five named arithmetic witnesses. It never universally quantifies those
witnesses, and it never treats independent witnesses for individual
schemas as an internal Z2 model. The stronger same-witness semantic
endpoint is proved separately in FinalExpandedModel. -/
noncomputable section
namespace MLEST.Reference.FinalExpanded
open MLEST.CompositionArithmetic
open FinalArithmetic
open FirstOrder FirstOrder.Language
open scoped Classical

-- This finite-conjunction presentation is useful for a first-order
-- calculus with the original membership-only signature.
def conjunction : List (MLEST.Formula Names) → MLEST.Formula Names
  | [] => .eq (.var 0) (.var 0)
  | p::ps => .conj p (conjunction ps)

theorem conjunction_valid {A : Type} (m : Membership A) (t : Names → A)
    (ps : List (MLEST.Formula Names)) (h : ∀ p ∈ ps, ∀ x, (mapFormula t p).sat m x)
    (x : A) : (mapFormula t (conjunction ps)).sat m x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact ⟨h p (by simp) x,ih (fun q hq => h q (by simp [hq]))⟩

-- Base axioms, the explicit finite-set existence requirement, and all
-- finite conjunctions of the reified expanded laws with common names.
def expandedReferenceTheory : L.Theory := referenceTheory ∪
  {s | ∃ l : List Nat, s = closeF (finiteF 1 l)} ∪
  {s | ∃ ps : List (MLEST.Formula Names), (∀ p ∈ ps, p ∈ allLaws) ∧
    s = (unary (conjunction ps) 0).exClosure}

theorem expanded_reference_model {A : Type} [Nonempty A] [L.Structure A]
    (H : ExpandedTheory (membershipOf A)) : ∀ s ∈ expandedReferenceTheory, A ⊨ s := by
  obtain ⟨T,finite,powers,fixed,table,pa,z2⟩ := H
  let base : TwoLevelTheory (membershipOf A) :=
    ⟨T.ext1,T.levels 2 le_rfl,T.induction,finite,powers,fixed,table,pa,z2⟩
  obtain ⟨t,ht⟩ := allLaws_valid base
  intro s hs
  rcases hs with (hbase|⟨l,rfl⟩)|⟨ps,hps,rfl⟩
  · exact reference_model T s hbase
  · apply (closeF_realize _).mpr
    intro w
    exact (finiteF_realize 1 l w).mpr (finite (l.map (w ∘ prm)))
  · apply (realize_exclosure _).mpr
    let x : A := Classical.choice inferInstance
    let w : Names ⊕ Nat → A := Sum.elim t (fun _ => x)
    refine ⟨w,(unary_realize _ _ _).mpr ?_⟩
    change (mapFormula t (conjunction ps)).sat (membershipOf A) x
    exact conjunction_valid _ _ _ (fun p hp => ht p (hps p hp)) x

namespace Logic
-- The same proof calculus as the base reference theory, now parametric
-- in the actual first-order axiom set.
inductive Derives (R : L.Theory) : (α : Type) → List (L.Formula α) → L.Formula α → Prop where
  | hyp {α Γ p} : p ∈ Γ → Derives R α Γ p
  | ax {α Γ} (s : L.Sentence) : s ∈ R → Derives R α Γ (s.relabel Empty.elim)
  | impI {α Γ p q} : Derives R α (p :: Γ) q → Derives R α Γ (p.imp q)
  | impE {α Γ p q} : Derives R α Γ (p.imp q) → Derives R α Γ p → Derives R α Γ q
  | botE {α Γ p} : Derives R α Γ ⊥ → Derives R α Γ p
  | classicalRule {α Γ p} : Derives R α (p.not :: Γ) ⊥ → Derives R α Γ p
  | allI {α Γ} {p : L.Formula (α ⊕ Unit)} :
      Derives R (α ⊕ Unit) (Γ.map (fun q => q.relabel Sum.inl)) p →
      Derives R α Γ (Formula.iAlls Unit p)
  | allE {α Γ} {p : L.Formula (α ⊕ Unit)} (x : α) :
      Derives R α Γ (Formula.iAlls Unit p) →
      Derives R α Γ (p.relabel (Sum.elim id (fun _ => x)))
  -- Ordinary first-order domains are nonempty. An unused free variable
  -- can be discharged even when the outer variable type is Empty.
  | freshE {α Γ p} :
      Derives R (α ⊕ Unit) (Γ.map (fun q => q.relabel Sum.inl)) (p.relabel Sum.inl) →
      Derives R α Γ p
  | eqRefl {α Γ} (x : α) : Derives R α Γ (atomEq x x)
  | eqSubst {α Γ} (x y : α) (p : L.Formula (α ⊕ Unit)) :
      Derives R α Γ (atomEq x y) →
      Derives R α Γ (p.relabel (Sum.elim id (fun _ => x))) →
      Derives R α Γ (p.relabel (Sum.elim id (fun _ => y)))

theorem derives_sound {R : L.Theory} {A : Type} [Nonempty A] [L.Structure A]
    (hT : ∀ s ∈ R, A ⊨ s) {α : Type} {Γ : List (L.Formula α)} {p : L.Formula α}
    (h : Derives R α Γ p) : ∀ w : α → A, (∀ q ∈ Γ, q.Realize w) → p.Realize w := by
  classical
  induction h with
  | hyp hp => exact fun w hw => hw _ hp
  | ax s hs =>
    intro w _
    rw [Formula.realize_relabel]
    have he : w ∘ (Empty.elim : Empty → _) = Empty.elim := by funext x; exact x.elim
    rw [he]
    have hd : (Empty.elim : Empty → A) = default := by
      funext a
      exact a.elim
    rw [hd]
    exact hT s hs
  | impI h ih =>
    intro w hw
    apply Formula.realize_imp.mpr
    intro hp
    apply ih w
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hw q hq
  | impE h₁ h₂ ih₁ ih₂ =>
    intro w hw
    exact (Formula.realize_imp.mp (ih₁ w hw)) (ih₂ w hw)
  | botE h ih =>
    intro w hw
    exact False.elim (Formula.realize_bot.mp (ih w hw))
  | classicalRule h ih =>
    intro w hw
    by_contra hn
    apply Formula.realize_bot.mp (ih w ?_)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Formula.realize_not.mpr hn
    · exact hw q hq
  | allI h ih =>
    intro w hw
    apply Formula.realize_iAlls.mpr
    intro z
    apply ih (Sum.elim w z)
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    simpa [Formula.realize_relabel,Function.comp_def] using hw r hr
  | allE x h ih =>
    intro w hw
    rw [Formula.realize_relabel]
    have hval : w ∘ Sum.elim id (fun _ : Unit => x) = Sum.elim w (fun _ => w x) := by
      funext z
      cases z <;> rfl
    rw [hval]
    exact (Formula.realize_iAlls.mp (ih w hw)) (fun _ => w x)
  | freshE h ih =>
    intro w hw
    let z : Unit → A := fun _ => Classical.choice inferInstance
    have hh := ih (Sum.elim w z)
    simp only [Formula.realize_relabel, Sum.elim_comp_inl] at hh
    apply hh
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simpa only [Formula.realize_relabel, Sum.elim_comp_inl] using hw r hr
  | eqRefl x => intro w hw; simp
  | eqSubst x y p h₁ h₂ ih₁ ih₂ =>
    intro w hw
    have hxy := (eq_realize x y w).mp (ih₁ w hw)
    have hval : w ∘ Sum.elim id (fun _ : Unit => x) = w ∘ Sum.elim id (fun _ : Unit => y) := by
      funext z
      cases z <;> simp [Function.comp_def,hxy]
    rw [Formula.realize_relabel,← hval,← Formula.realize_relabel]
    exact ih₂ w hw

end Logic

def ExpandedReferenceConsistent : Prop :=
  ¬ Logic.Derives expandedReferenceTheory Empty [] (⊥ : L.Formula Empty)

/-- Syntactic non-derivability of false, not just a restated model theorem. -/
theorem expanded_reference_consistent : ExpandedReferenceConsistent := by
  intro h
  obtain ⟨A,hA,m,H⟩ := expanded_model_exists
  letI : Nonempty A := hA
  letI : L.Structure A := structureOf m
  have hm : ExpandedTheory (membershipOf A) := by
    rw [membership_structure]
    exact H
  have hf := Logic.derives_sound (expanded_reference_model hm) h (Empty.elim : Empty → A)
    (fun q hq => by simp at hq)
  exact Formula.realize_bot.mp hf

end MLEST.Reference.FinalExpanded
