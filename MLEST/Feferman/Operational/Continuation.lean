import MLEST.Feferman.Operational.FreydCodes

namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def HasAllGradeCategories (m : Membership A) : Prop :=
  ∀ n : Nat, ∃ a d, CatRecord (gradeView (gradeView m n) 1) a d ∧
    CatLaws (gradeView (gradeView m n) 1) d ∧
    Rep (gradeView m n) 3 d.objects (Category2 (gradeView m n)) ∧
    Rep (gradeView m n) 3 d.arrows (Functor2 (gradeView m n))

def HasAdjointGraphs (m : Membership A) : Prop :=
  ∀ (D B : CatFields A) (G : FunFields A), CatLaws m B →
    (∀ b, Ob m B b → ∃ a e, UniversalAt m D B G b a e) →
    ∃ q o f e, ValidAdjSelection m D B G q ∧ ExactBin m 4 o (AdjObj m q) ∧
      ExactBin m 4 f (AdjArrow m D B G q) ∧ ExactBin m 4 e (AdjUnit m q) ∧
      (∀ b, Ob m B b → ∃! a, AdjObj m q b a) ∧
      (∀ b, Ob m B b → ∃! v, AdjUnit m q b v) ∧
      (∀ b b' v, Hom m B b b' v → ∃! w, AdjArrow m D B G q v w)

theorem has_adjoint_graphs (U : GraphModel m) : HasAdjointGraphs m := by
  intro D B G LB h
  exact represented_adjoint_graphs U LB h

/-- This is the continuation checkpoint. It is not the full Feferman
endpoint. In particular HasAdjointGraphs does not state the solution-family
criterion, and the general functor-category construction is still open. -/
theorem strengthened_model_with_graded_categories_and_kan :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B),
      UnlimitedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m ∧ HasAllGradeKan m ∧ HasAllGradeCategories m ∧
      (∀ n : Nat, HasAdjointGraphs (gradeView m n)) := by
  obtain ⟨B,hB,m,U,hc,hf,hp,hk⟩ := strengthened_model_with_all_grade_kan
  exact ⟨B,hB,m,U,hc,hf,hp,hk,all_grade_categories U,
    fun n => has_adjoint_graphs (grade_view_model (of_unlimited U) n)⟩

end MLEST.Feferman.Operational
