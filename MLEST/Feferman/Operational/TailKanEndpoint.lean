import MLEST.Feferman.Operational.DirectedKan
import MLEST.Feferman.Operational.Continuation

/-! Common-carrier checkpoint for the explicit graded directed system.
No claims about ordinary ungraded Kan extensions or internal all-grade codes.
The colimit-existence hypothesis is imposed only on a common finite tail. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def HasTailDirectedKan (m : Membership A) : Prop :=
  ∀ (S B C : CatFields A) (K F : FunFields A),
    CatLaws m B → CatLaws m C → FunOn m S B K → FunOn m S C F →
    ∀ base, 2 ≤ base →
    (∀ r, base ≤ r → ∀ b, Ob m B b → ∃ c g, ColimitAt m S B C K F r b c g) →
    ∃ q : Nat → A,
      (∀ r, base ≤ r → ValidSelection m S B C K F r (q r)) ∧
      (∀ r, base ≤ r → ∃ o f e,
        ExactBin m (r+2) o (LanObj m r (q r)) ∧
        ExactBin m (r+2) f (LanArrow m B C r (q r)) ∧
        ExactBin m (r+2) e (LanUnit m B K r (q r)) ∧
        FunGrade m B C (r+2) o f ∧ AlongNat m S B C K F (r+2) o f e) ∧
      (∀ r s, base ≤ r → r ≤ s → ∀ o f,
        ExactBin m (r+2) o (LanObj m r (q r)) →
        ExactBin m (r+2) f (LanArrow m B C r (q r)) →
        ∃ beta, ExactBin m (s+2) beta (Comparison m C s r (q s) (q r)) ∧
          StageNat m B C s (r+2) (s+2) (q s) o f beta) ∧
      ∀ t o h, 2 ≤ t → FunGrade m B C t o h →
        ∃ D : MLESTFeferman.GradedSystem
            (fun i => StageValue m B C (base+i) t (q (base+i)) o h)
            {P : BinaryRel A // RepresentedAlong m S B C K F t o h P},
          (∀ i j hij x, (D.raise i j hij x).1 =
            RaiseRel m C (base+j) (base+i) (q (base+j)) (q (base+i)) x.1) ∧
          (∀ i x, (D.read i x).1 = ReadRel m B C K (base+i) (q (base+i)) x.1) ∧
          Function.Bijective D.desc

theorem has_tail_directed_kan [Nonempty A] (U : GraphModel m) : HasTailDirectedKan m := by
  intro S B C K F LB LC HK HF base hb hcol
  obtain ⟨q,Q⟩ := select_kan_tail U hb hcol
  refine ⟨q,Q,?_,?_,?_⟩
  · intro r hr
    exact represented_lan_stage U (by omega : 2 ≤ r) LB LC HK HF (Q r hr)
  · intro r s hr hrs o f O E
    exact represented_transition U (by omega : 2 ≤ r) hrs LB LC (Q s (by omega)) (Q r hr) O E
  · intro t o h ht H
    exact ⟨directed_kan_system U hb ht LB LC HK HF H Q,
      fun _ _ _ _ => rfl,fun _ _ => rfl,represented_tail_kan U hb ht LB LC HK HF H Q⟩

theorem all_grade_tail_directed_kan [Nonempty A] (U : UnlimitedTheory m) :
    ∀ d : Nat, HasTailDirectedKan (gradeView m d) := by
  intro d
  exact has_tail_directed_kan (grade_view_model (of_unlimited U) d)

/-- Strengthened checkpoint, not the final Feferman endpoint. General
structure categories, full Freyd hypotheses, naturality across H and F,
right-Kan endpoint integration and independent verification remain open. -/
theorem strengthened_model_with_tail_directed_kan :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B),
      UnlimitedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m ∧ HasAllGradeKan m ∧ HasAllGradeCategories m ∧
      (∀ n : Nat, HasAdjointGraphs (gradeView m n)) ∧
      (∀ n : Nat, HasTailDirectedKan (gradeView m n)) := by
  obtain ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha⟩ := strengthened_model_with_graded_categories_and_kan
  letI : Nonempty B := hB
  exact ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha,all_grade_tail_directed_kan U⟩

end MLEST.Feferman.Operational
