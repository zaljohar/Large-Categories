import MLEST.HUInfinity.Assembly
import MLEST.HUInfinity.Operations
import MLEST.HUInfinity.MeasurableShift
import MLEST.HUInfinity.IndiscernibleShift

/-! Frozen target retained on a single carrier. The two route-specific
    *existence* constructions have NOT been discharged in Lean. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.Reference.FinalExpanded
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.Feferman.Operational MLEST.MRPPT

theorem feferman_on_unlimited {A : Type} [Nonempty A] {m : Membership A}
    (U : UnlimitedTheory m) : FefermanSemanticCandidate m := by
  obtain ⟨hc,hf,_⟩ := inherited_of_unlimited U
  let G := of_unlimited U
  have base : FefermanCandidate m := {
    unlimited := U
    selfCat := hc
    functorCatsTwo := hf
    raisedCats := all_grade_categories U
    raisedFunctors := all_grade_functor_categories U
    relationalCats := all_grade_relational_categories U
    fullSubcats := all_grade_full_subcategories U
    relationalModels := all_grade_relational_models U
    mixedCats := all_grade_mixed_categories U
    mixedModels := all_grade_mixed_models U
    finiteSignatures := all_grade_finite_mixed_signatures U
    setOperations := has_raised_set_operations U
    yoneda := all_grade_represented_yoneda U
    freyd := all_grade_represented_freyd U
    freydGeneratingLimits := all_grade_freyd_limit_reduction U
    leftKan := all_grade_tail_directed_kan U
    rightKan := all_grade_tail_right_kan U
    diagonal := diagonal_boundary U }
  exact ⟨⟨⟨base,fun n => has_size_based_left_kan (grade_view_model G n)⟩,
    fun n => has_small_diagram_comma_bridge (grade_view_model G n)⟩,
    fun n => has_genuine_small_freyd_bridge (grade_view_model G n),
    fun n => has_ordinary_algebraic_semantics (grade_view_model G n),
    fun n => has_closed_algebraic_models (grade_view_model G n)⟩

/-- Graph-coded operations of the HU full subcategory, at grade two.
    The final categorical ETCS identification uses the universal properties
    of the represented graphs (see the mathematical proof). -/
structure HUSetStructure {A : Type} (m : Membership A) : Prop where
  nno : HasHUNNO m
  points : ∃ o one two : A, HU m o ∧ HU m one ∧ HU m two ∧ o ≠ one ∧
    Rep m 2 o (fun _ => False) ∧ Rep m 2 one (fun x => x=o) ∧
    Rep m 2 two (fun x => x=o ∨ x=one)
  products : ∀ a b, HU m a → HU m b → ∃ p, HU m p ∧ ProductOn m p a b
  powers : ∀ a, HU m a → ∃ p, HU m p ∧ PowerOn m p a
  functions : ∀ a b, HU m a → HU m b → ∃ e, HU m e ∧ FunctionsOn m e a b
  evaluation : ∀ a b e p, HU m a → HU m b → FunctionsOn m e a b → ProductOn m p e a →
    ∃ v, HU m v ∧ EvalOn m v p e a b
  curry : ∀ X a b e p f, HU m X → HU m a → HU m b → FunctionsOn m e a b →
    ProductOn m p X a → MapOn m f p b →
    ∃! g, MapOn m g X e ∧ ∀ x h, Graph2 m g x h → Slice m f a b x h
  equalizers : ∀ a b f g, HU m a → MapOn m f a b → MapOn m g a b →
    ∃ e, HU m e ∧ Rep m 2 e (fun x => m 2 x a ∧ ∃ y, Graph2 m f x y ∧ Graph2 m g x y)
  sections : ∀ a b f, HU m a → HU m b → MapOn m f a b →
    (∀ y, m 2 y b → ∃ x, Graph2 m f x y) →
    ∃ s, HU m s ∧ MapOn m s b a ∧ ∀ y x, Graph2 m s y x → Graph2 m f x y

theorem hu_structure_of_unlimited {A : Type} {m : Membership A}
    (U : UnlimitedTheory m) (N : HasHUNNO m) : HUSetStructure m := by
  exact ⟨N,hu_points U,fun a b => hu_product U,fun a => hu_power U,
    fun a b => hu_functions U,fun a b e p => hu_evaluation U,
    fun X a b e p f => hu_curry U,fun a b f g => hu_equalizer U,
    fun a b f => hu_section U⟩

/-- The intended new common-model endpoint: the entire prior categorical
    candidate, MRPPT, and the exact ordinary HU operations and NNO. -/
structure HUFefermanCandidate {A : Type} (m : Membership A) : Prop where
  feferman : FefermanSemanticCandidate m
  mrppt : HasCompleteMRPPT m
  hu : HUSetStructure m

def HUFefermanModelExists : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (m : Membership A), HUFefermanCandidate m

/-- Exact residual shared existence target. This is NOT an axiom. -/
def HUTwoLevelExists : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (_ : Countable A) (m : Membership A),
    TwoLevelTheory m ∧ ChoiceAt m 2 ∧ HasHUNNO m

theorem hu_feferman_of_two_level (H : HUTwoLevelExists) : HUFefermanModelExists := by
  obtain ⟨A,hA,hC,m,T,C,N⟩ := H
  letI : Nonempty A := hA
  letI : Countable A := hC
  obtain ⟨B,hB,m',U,N'⟩ := unlimited_hu_of_twoLevelChoice T C N
  letI : Nonempty B := hB
  exact ⟨B,hB,m',⟨feferman_on_unlimited U,(inherited_of_unlimited U).2.2,
    hu_structure_of_unlimited U N'⟩⟩

end MLEST.HUInfinity
