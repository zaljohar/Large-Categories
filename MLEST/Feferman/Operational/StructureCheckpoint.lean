import MLEST.Feferman.Operational.FunctionalSymbols

/-! Same-carrier checkpoint extending the Freyd endpoint with the exact
relational categories, full subcategories and finite-formula filters.
This statement does NOT assert the missing arbitrary algebraic signature
interpretation or the general small-diagram completeness interface. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def HasRelationalModels (m : Membership A) : Prop :=
  ∀ sig : A, SignatureAtTwo m sig → ∀ p : Formula A, p.belowLevel 3 →
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => RelObject m sig x ∧ p.sat m x) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ RelMor m sig x y f ∧ p.sat m x ∧ p.sat m y)

theorem has_relational_models (U : GraphModel m) : HasRelationalModels m := by
  intro sig H p hp
  exact relational_models_of_formula U sig H p hp

theorem all_grade_relational_models (U : UnlimitedTheory m) :
    ∀ n : Nat, HasRelationalModels (gradeView m n) :=
  fun n => has_relational_models (grade_view_model (of_unlimited U) n)

theorem strengthened_model_with_relational_structures :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B),
      UnlimitedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m ∧ HasAllGradeKan m ∧ HasAllGradeCategories m ∧
      (∀ n : Nat, HasAdjointGraphs (gradeView m n)) ∧
      (∀ n : Nat, HasTailDirectedKan (gradeView m n)) ∧
      (∀ n : Nat, HasTailRightKan (gradeView m n)) ∧
      (∀ n : Nat, HasAllRaisedFunctorCategories (gradeView m n)) ∧
      (∀ n : Nat, HasRepresentedFreyd (gradeView m n)) ∧
      (∀ n : Nat, HasRelationalCategories (gradeView m n)) ∧
      (∀ n : Nat, HasFullSubcategories (gradeView m n)) ∧
      (∀ n : Nat, HasRelationalModels (gradeView m n)) := by
  obtain ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha,ht,hr,hfc,hfr⟩ := strengthened_model_with_represented_freyd
  exact ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha,ht,hr,hfc,hfr,all_grade_relational_categories U,
    all_grade_full_subcategories U,all_grade_relational_models U⟩

end MLEST.Feferman.Operational
