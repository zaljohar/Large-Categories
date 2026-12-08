import MLEST.UniformTopos.FInfinity

/-! The ordinary ETCS conclusion for a category with exact represented
arrows and exact indexed names for every represented subset. -/
namespace MLEST.UniformTopos.FFiniteLimits

open MLEST.CompositionArithmetic MLEST.Feferman MLEST.HUInfinity
open MLEST.UniformTopos.FExponentials

variable {A : Type} {m : Membership A} {admitted : A → Prop}

/-- Each admitted set has an admitted set of unique names for all its
represented subsets and one exact incidence relation. -/
def NamedPowers (m : Membership A) (admitted : A → Prop) : Prop :=
  ∀ p, admitted p → ∃ e r, admitted e ∧ NamesAllSubsets m p e r

private theorem represented_assoc (U : GraphLaws m) {W X Y Z : Object m admitted}
    (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    compose U (compose U f g) h = compose U f (compose U g h) := by
  apply hom_ext U
  intro x
  simp

/-- The actual pullback of any two exact represented arrows. -/
theorem has_pullbacks (U : GraphLaws m) (closed : LimitClosure m admitted)
    {X Y B : Object m admitted} (f : Hom X B) (g : Hom Y B) :
    ∃ (P : Object m admitted) (p : Hom P X) (q : Hom P Y), PullbackSquare U p q f g := by
  obtain ⟨S,π₁,π₂,prod⟩ := has_products U closed X Y
  obtain ⟨P,i,eqz⟩ := has_equalizers U closed (compose U π₁ f) (compose U π₂ g)
  refine ⟨P,compose U i π₁,compose U i π₂,?_,?_⟩
  · rw [represented_assoc U,represented_assoc U]
    exact eqz.1
  · intro Z a b commutes
    obtain ⟨k,⟨kl,kr⟩,kunique⟩ := prod Z a b
    have equalizes : compose U k (compose U π₁ f) = compose U k (compose U π₂ g) := by
      rw [← represented_assoc U,← represented_assoc U,kl,kr]
      exact commutes
    obtain ⟨l,hl,lunique⟩ := eqz.2 Z k equalizes
    refine ⟨l,⟨?_,?_⟩,?_⟩
    · rw [← represented_assoc U,hl,kl]
    · rw [← represented_assoc U,hl,kr]
    · rintro l' ⟨h₁,h₂⟩
      apply lunique
      apply kunique
      exact ⟨(represented_assoc U l' i π₁).trans h₁,(represented_assoc U l' i π₂).trans h₂⟩

/-- Ordinary ETCS of the fixed full graph category. The exponential
law is stated on exact pair products and the recursion law on actual
arrow composition. -/
structure OrdinaryETCS (U : GraphLaws m) (admitted : A → Prop) : Prop where
  limits : FiniteLimits U admitted
  exponentials : ∀ X Y : Object m admitted,
    ∃ (E P : Object m admitted) (ev : Hom P Y), ExponentialOn m X.label Y.label E.label P.label ev.val
  classifier : ∃ (T B : Object m admitted) (truth : Hom T B), Classifier U truth ∧ WellPointed U T
  choice : ∀ {X Y : Object m admitted} (f : Hom X Y), Epic U f →
    ∃ s : Hom Y X, compose U s f = identity U Y
  infinity : ∃ (T N : Object m admitted) (zero : Hom T N) (succ : Hom N N),
    NaturalNumbers U zero succ

/-- Exact names give exponentials and the recursion relations required
for ETCS once the point class admits the inherited HU number object. -/
theorem ordinary_etcs_from_names (T : TwoLevelTheory m) (choice : ChoiceAt m 2)
    (closed : LimitClosure m admitted) (points : TruthObjects m admitted)
    (powers : NamedPowers m admitted) (numbers : ∃ n z s, admitted n ∧ NNOAt m n z s) :
    OrdinaryETCS (GraphLaws.ofTwoLevel T) admitted := by
  let U := GraphLaws.ofTwoLevel T
  refine ⟨finite_limits U closed,?_,exists_subobject_classifier U points,
    split_epimorphism U choice points,categorical_nno T closed powers numbers⟩
  intro X Y
  obtain ⟨e,p,v,he,hp,exp⟩ := admitted_exponential U closed.subsets closed.products powers
    X.isAdmitted Y.isAdmitted
  exact ⟨⟨e,he⟩,⟨p,hp⟩,⟨v,exp.evaluation⟩,exp⟩

/-- Specialization to a class given exactly by its admitted points. -/
theorem ordinary_etcs_on_points (T : TwoLevelTheory m) (choice : ChoiceAt m 2)
    {P : A → Prop} (distinct : ∃ x y, P x ∧ P y ∧ x ≠ y)
    (pairClosed : ∀ x y p, P x → P y → Pair1 m x y p → P p)
    (powers : NamedPowers m (fun a => ∀ x, m 2 x a → P x))
    (numbers : ∃ n z s, (∀ x, m 2 x n → P x) ∧ NNOAt m n z s) :
    OrdinaryETCS (GraphLaws.ofTwoLevel T) (fun a => ∀ x, m 2 x a → P x) := by
  have nonempty : ∃ x, P x := by
    obtain ⟨x,_,hx,_,_⟩ := distinct
    exact ⟨x,hx⟩
  exact ordinary_etcs_from_names T choice (limits_of_points m nonempty pairClosed)
    (truth_objects_of_points (GraphLaws.ofTwoLevel T) distinct) powers numbers

end MLEST.UniformTopos.FFiniteLimits

#print axioms MLEST.UniformTopos.FFiniteLimits.ordinary_etcs_from_names
#print axioms MLEST.UniformTopos.FFiniteLimits.ordinary_etcs_on_points
#print axioms MLEST.UniformTopos.FFiniteLimits.has_pullbacks
