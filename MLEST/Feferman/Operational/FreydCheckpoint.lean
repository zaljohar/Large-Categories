import MLEST.Feferman.Operational.NaturalityCheckpoint
import MLEST.Feferman.Operational.FreydSmallness

/-! Same-carrier checkpoint, adding Freyd's represented adjunction under
explicit preserved small-limit hypotheses. This is not yet the final
Feferman theorem; general structure categories remain separate. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def HasRepresentedFreyd (m : Membership A) : Prop :=
  ∀ (D B : CatFields A) (G : FunFields A) (t : Nat) (S : A),
    CatLaws m D → CatLaws m B → FunOn m D B G → SmallFreydHypotheses m D B G t S →
    ∃ q o f e h, ValidAdjSelection m D B G q ∧ ExactBin m 4 o (AdjObj m q) ∧
      ExactBin m 4 f (AdjArrow m D B G q) ∧ ExactBin m 4 e (AdjUnit m q) ∧
      FunGrade m B D 4 o f ∧ AdjUnitLaw m D B G o f e ∧ ExactQuad m 4 h (AdjHomRel m D B G q) ∧
      (∀ b a e' a' ga' f', AdjSelected m q b a e' → Graph2 m G.objMap a' ga' → Hom m D a a' f' →
        ∃! u, Hom m B b ga' u ∧ Quad m 4 h b a' f' u) ∧
      (∀ b a e' a' ga' u, AdjSelected m q b a e' → Graph2 m G.objMap a' ga' → Hom m B b ga' u →
        ∃! f', Hom m D a a' f' ∧ Quad m 4 h b a' f' u) ∧
      (∀ b a a' c e' f' g k u gg v, AdjSelected m q b a e' → Quad m 4 h b a' f' u →
        Hom m D a' c g → Graph2 m G.arrMap g gg → Co m D g f' k → Co m B gg u v →
        Quad m 4 h b c k v) ∧
      (∀ b b' a a' c j j' v w f' k u u', Hom m B b b' v →
        AdjSelected m q b a j → AdjSelected m q b' a' j' → Bin m 4 f v w →
        Quad m 4 h b' c f' u → Co m D f' w k → Co m B u v u' → Quad m 4 h b c k u')

theorem has_represented_freyd (U : GraphModel m) : HasRepresentedFreyd m := by
  intro D B G t S LD LB HG H
  obtain ⟨q,o,f,e,h,Q,O,F,E,FL,UL,HR⟩ := represented_freyd U LD LB HG (freyd_limits_of_small U H)
  refine ⟨q,o,f,e,h,Q,O,F,E,FL,UL,HR,?_,?_,?_,?_⟩
  · intro b a e' a' ga' f' he' ha' hf'
    simpa only [quad_read U.finite HR] using adj_hom_forward LD LB HG Q he' ha' hf'
  · intro b a e' a' ga' u he' ha' hu
    simpa only [quad_read U.finite HR] using adj_hom_backward Q he' ha' hu
  · intro b a a' c e' f' g k u gg v he hf hg hgg hk hv
    exact (quad_read U.finite HR b c k v).mpr (adj_hom_post LD LB HG Q he
      ((quad_read U.finite HR b a' f' u).mp hf) hg hgg hk hv)
  · intro b b' a a' c j j' v w f' k u u' hv hj hj' hw hf hk hu
    exact (quad_read U.finite HR b c k u').mpr (adj_hom_pre LD LB HG Q hv hj hj'
      ((bin_read U.finite F v w).mp hw) ((quad_read U.finite HR b' c f' u).mp hf) hk hu)

theorem all_grade_represented_freyd (U : UnlimitedTheory m) :
    ∀ n : Nat, HasRepresentedFreyd (gradeView m n) :=
  fun n => has_represented_freyd (grade_view_model (of_unlimited U) n)

theorem strengthened_model_with_represented_freyd :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B),
      UnlimitedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m ∧ HasAllGradeKan m ∧ HasAllGradeCategories m ∧
      (∀ n : Nat, HasAdjointGraphs (gradeView m n)) ∧
      (∀ n : Nat, HasTailDirectedKan (gradeView m n)) ∧
      (∀ n : Nat, HasTailRightKan (gradeView m n)) ∧
      (∀ n : Nat, HasAllRaisedFunctorCategories (gradeView m n)) ∧
      (∀ n : Nat, HasRepresentedFreyd (gradeView m n)) := by
  obtain ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha,ht,hr,hfc⟩ := strengthened_model_with_two_sided_tail_kan_and_functors
  exact ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha,ht,hr,hfc,all_grade_represented_freyd U⟩

end MLEST.Feferman.Operational
