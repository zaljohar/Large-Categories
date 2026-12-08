import MLEST.Feferman.Operational.TailKanEndpoint
import MLEST.Feferman.Operational.TailRightKan
import MLEST.Feferman.Operational.KanNaturalityLimit
import MLEST.Feferman.Operational.NaturalityLaws
import MLEST.Feferman.Operational.RaisedFunctorCategory

/-! Common-model checkpoint for the merged branches. The right Kan
hypotheses are the represented opposite-category limit hypotheses on a
finite tail. No ordinary ungraded uniformization is part of this theorem. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def HasTailRightKan (m : Membership A) : Prop :=
  ∀ (S B C : CatFields A) (K F : FunFields A),
    CatLaws m S → CatLaws m B → CatLaws m C → FunOn m S B K → FunOn m S C F →
    ∃ cs cb cc, OppGraph m S cs ∧ OppGraph m B cb ∧ OppGraph m C cc ∧
      CatLaws m (OppFields S cs) ∧ CatLaws m (OppFields B cb) ∧ CatLaws m (OppFields C cc) ∧
      ∀ base, 2 ≤ base →
      (∀ r, base ≤ r → ∀ b, Ob m B b → ∃ c g, RightColimitAt m S B C K F cs cb cc r b c g) →
      ∃ q : Nat → A,
        (∀ r, base ≤ r → ValidSelection m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F r (q r)) ∧
        (∀ r, base ≤ r → ∃ o f e,
          ExactBin m (r+2) o (LanObj m r (q r)) ∧
          ExactBin m (r+2) f (LanArrow m (OppFields B cb) (OppFields C cc) r (q r)) ∧
          ExactBin m (r+2) e (LanUnit m (OppFields B cb) K r (q r)) ∧
          FunGrade m B C (r+2) o f ∧ CounitNat m S B C K F (r+2) o f e) ∧
        (∀ r s, base ≤ r → r ≤ s → ∀ o f,
          ExactBin m (r+2) o (LanObj m r (q r)) →
          ExactBin m (r+2) f (LanArrow m (OppFields B cb) (OppFields C cc) r (q r)) →
          ∃ beta, ExactBin m (s+2) beta (Comparison m (OppFields C cc) s r (q s) (q r)) ∧
            RightStageNat m B C s (r+2) (s+2) (q s) o f beta cb cc) ∧
        ∀ t o h, 2 ≤ t → FunGrade m B C t o h →
          ∃ D : MLESTFeferman.GradedSystem
              (fun i => StageValue m (OppFields B cb) (OppFields C cc) (base+i) t (q (base+i)) o h)
              {P : BinaryRel A // RepresentedCounit m S B C K F t o h P},
            (∀ i j hij x, (D.raise i j hij x).1 = RightRaiseRel m C cc (base+j) (base+i) (q (base+j)) (q (base+i)) x.1) ∧
            (∀ i x, (D.read i x).1 = RightReadRel m B C K cb (base+i) (q (base+i)) x.1) ∧
            Function.Bijective D.desc

theorem has_tail_right_kan [Nonempty A] (U : GraphModel m) : HasTailRightKan m := by
  intro S B C K F LS LB LC HK HF
  obtain ⟨cs,hs⟩ := opposite_graph U S
  obtain ⟨cb,hb⟩ := opposite_graph U B
  obtain ⟨cc,hc⟩ := opposite_graph U C
  have LB' := opposite_laws U.finite LB hb
  have LC' := opposite_laws U.finite LC hc
  refine ⟨cs,cb,cc,hs,hb,hc,opposite_laws U.finite LS hs,LB',LC',?_⟩
  intro base hbase hcol
  obtain ⟨q,Q⟩ := select_kan_tail (S := OppFields S cs) (B := OppFields B cb) (C := OppFields C cc) (K := K) (F := F) U hbase hcol
  refine ⟨q,Q,?_,?_,?_⟩
  · intro r hr
    exact represented_right_tail_stage U hs hb hc (by omega) LB LC HK HF (Q r hr)
  · intro r s hr hrs o f O E
    obtain ⟨beta,G,N⟩ := represented_transition U (by omega : 2 ≤ r) hrs LB' LC'
      (Q s (by omega)) (Q r hr) O E
    exact ⟨beta,G,(right_stage_nat_iff U.finite hc).mp N⟩
  · intro t o h ht H
    exact represented_tail_right_kan U hs hb hc hbase ht LB LC HK HF H Q

theorem all_grade_tail_right_kan [Nonempty A] (U : UnlimitedTheory m) :
    ∀ n : Nat, HasTailRightKan (gradeView m n) :=
  fun n => has_tail_right_kan (grade_view_model (of_unlimited U) n)

/-- Combined checkpoint: both left/right directed Kan constructions and
arbitrary fixed-grade functor categories on the same strengthened model.
The generic theorems kan_post_direct and kan_pre_direct apply to every
operational view of this model. The solution-family part of Freyd and
general structure categories are NOT conclusions of this checkpoint. -/
theorem strengthened_model_with_two_sided_tail_kan_and_functors :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B),
      UnlimitedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m ∧ HasAllGradeKan m ∧ HasAllGradeCategories m ∧
      (∀ n : Nat, HasAdjointGraphs (gradeView m n)) ∧
      (∀ n : Nat, HasTailDirectedKan (gradeView m n)) ∧
      (∀ n : Nat, HasTailRightKan (gradeView m n)) ∧
      (∀ n : Nat, HasAllRaisedFunctorCategories (gradeView m n)) := by
  obtain ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha,ht⟩ := strengthened_model_with_tail_directed_kan
  letI : Nonempty B := hB
  exact ⟨B,hB,m,U,hc,hf,hp,hk,hg,ha,ht,all_grade_tail_right_kan U,all_grade_functor_categories U⟩

end MLEST.Feferman.Operational
