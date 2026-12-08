import MLEST.Feferman.Operational.Opposite
import MLEST.Feferman.Progress

/-! All-grade Kan statement on one common carrier. The graph view is a
reindexing of the SAME memberships, not a model of shifted uniformity.
The hypothesis here is grade-relative colimit existence at every grade
of the specified view. No ordinary ungraded uniformization is asserted. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

-- The all-grade family of selection codes is external. Its individual
-- values are genuine represented selectors produced by RC.
theorem select_all_grades [Nonempty A] (U : GraphModel m)
    {S B C : CatFields A} {K F : FunFields A}
    (hex : ∀ r, 2 ≤ r → ∀ b, Ob m B b → ∃ c g, Operational.ColimitAt m S B C K F r b c g) :
    ∃ q : Nat → A, ∀ r, 2 ≤ r → Operational.ValidSelection m S B C K F r (q r) := by
  classical
  have H (r : Nat) (hr : 2 ≤ r) := Operational.exists_valid_selection U.core U.finite hr
    (U.rc (r+1) (by omega)) (hex r hr)
  let q : Nat → A := fun r => if hr : 2 ≤ r then Classical.choose (H r hr) else Classical.choice inferInstance
  refine ⟨q,?_⟩
  intro r hr
  simpa only [q,dif_pos hr] using Classical.choose_spec (H r hr)

-- A self-contained statement with no assumed family of selection codes
-- and no assumed representation bridge for the direct limit.
def HasGlobalKan (m : Membership A) : Prop :=
  ∀ (S B C : CatFields A) (K F : FunFields A), CatLaws m B → CatLaws m C →
    Operational.FunOn m S B K → Operational.FunOn m S C F →
    (∀ r, 2 ≤ r → ∀ b, Ob m B b → ∃ c g, Operational.ColimitAt m S B C K F r b c g) →
    ∃ q : Nat → A, (∀ r, 2 ≤ r → Operational.ValidSelection m S B C K F r (q r)) ∧
      (∀ r, 2 ≤ r → ∃ o f e,
        ExactBin m (r+2) o (Operational.LanObj m r (q r)) ∧
        ExactBin m (r+2) f (Operational.LanArrow m B C r (q r)) ∧
        ExactBin m (r+2) e (Operational.LanUnit m B K r (q r))) ∧
      (∀ r s, 2 ≤ r → r ≤ s → ∃ e,
        ExactBin m (s+2) e (Operational.Comparison m C s r (q s) (q r))) ∧
      ∀ t o h, 2 ≤ t → Operational.FunGrade m B C t o h →
        ∃ E : Setoid (Operational.KanStageCode m B C q t o h),
          (∀ p p', E.r p p' ↔ Operational.StageEventual p p') ∧
          ∃ f : Quotient E → {P : A → A → Prop // Operational.RepresentedAlong m S B C K F t o h P},
            Function.Bijective f ∧ ∀ p, (f (Quotient.mk E p)).1 = p.read (K := K)

theorem has_global_kan [Nonempty A] (U : GraphModel m) : HasGlobalKan m := by
  intro S B C K F LB LC HK HF hcol
  obtain ⟨q,Q⟩ := select_all_grades U hcol
  refine ⟨q,Q,?_,?_,?_⟩
  · intro r hr
    obtain ⟨⟨o,ho⟩,⟨f,hf⟩,⟨e,he⟩⟩ := Operational.lan_graphs U.core hr B C K (q r)
    exact ⟨o,f,e,ho,hf,he⟩
  · intro r s hr hrs
    exact Operational.comparison_graph U.core hr hrs C (q s) (q r)
  · intro t o h ht H
    exact Operational.represented_global_kan U ht LB LC HK HF H Q

-- Right Kan is stated via actual opposite-category records, not via an
-- external unrepresented opposite. Reversing all arrows turns colimit
-- legs into limit legs and a unit into a counit.
def HasOppositeKan (m : Membership A) : Prop :=
  ∀ (S B C : CatFields A) (K F : FunFields A), CatLaws m S → CatLaws m B → CatLaws m C →
    Operational.FunOn m S B K → Operational.FunOn m S C F →
    ∃ cs cb cc, Operational.OppGraph m S cs ∧ Operational.OppGraph m B cb ∧ Operational.OppGraph m C cc ∧
      CatLaws m (Operational.OppFields S cs) ∧ CatLaws m (Operational.OppFields B cb) ∧
      CatLaws m (Operational.OppFields C cc) ∧
      Operational.FunOn m (Operational.OppFields S cs) (Operational.OppFields B cb) K ∧
      Operational.FunOn m (Operational.OppFields S cs) (Operational.OppFields C cc) F

theorem has_opposite_kan (U : GraphModel m) : HasOppositeKan m := by
  intro S B C K F LS LB LC HK HF
  obtain ⟨cs,cb,cc,hs,hb,hc,Ls,Lb,Lc,Hk,Hf,_⟩ := Operational.right_stage_on_opposites U LS LB LC HK HF
  exact ⟨cs,cb,cc,hs,hb,hc,Ls,Lb,Lc,Hk,Hf⟩

def HasAllGradeKan (m : Membership A) : Prop :=
  ∀ d : Nat, HasGlobalKan (gradeView m d) ∧ HasOppositeKan (gradeView m d)

theorem all_grade_kan [Nonempty A] (U : UnlimitedTheory m) : HasAllGradeKan m := by
  intro d
  have V := grade_view_model (of_unlimited U) d
  exact ⟨has_global_kan V,has_opposite_kan V⟩

/-- Common-carrier checkpoint, including the global graded Kan statement
for arbitrary fixed input grades. This is not yet the complete Feferman
programme: the general structure-category and represented Freyd proofs
and independent verification remain to be supplied. -/
theorem strengthened_model_with_all_grade_kan :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B),
      UnlimitedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m ∧ HasAllGradeKan m := by
  obtain ⟨B,hB,m,U⟩ := MLEST.Feferman.unlimited_model_exists
  letI : Nonempty B := hB
  obtain ⟨hc,hf,hp⟩ := MLEST.Feferman.inherited_of_unlimited U
  exact ⟨B,hB,m,U,hc,hf,hp,all_grade_kan U⟩

end MLEST.Feferman.Operational
