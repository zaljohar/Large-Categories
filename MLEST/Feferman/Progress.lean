import MLEST.Feferman.SecondChoice
import MLEST.Feferman.RepresentedKan

/-! Same-model checkpoint. This theorem does not purport to close the
remaining general finite-grade category, Freyd, or duality interfaces.
The individual endpoints are audited separately in AuditFeferman.lean. -/
namespace MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type}

-- A first-order-code interface for the represented factorization and its
-- uniqueness at a stage. The colimit hypotheses are mathematical input
-- conditions, not assumed universal properties of the graded Kan functor.
def HasRepresentedKanAtTwo (m : Membership A) : Prop :=
  ∀ (S B C : CatFields A) (K F : FunFields A) (r t : Nat) (o h alpha : A),
    2 ≤ r → 2 ≤ t → t ≤ r → CatLaws m B → CatLaws m C →
    FunOn m S B K → FunOn m S C F → FunGrade m B C t o h →
    AlongNat m S B C K F t o h alpha →
    (∀ b, Ob m B b → ∃ c g, ColimitAt m S B C K F r b c g) →
    ∃ q O L eta beta, ValidSelection m S B C K F r q ∧
      ExactBin m (r+2) O (LanObj m r q) ∧
      ExactBin m (r+2) L (LanArrow m B C r q) ∧
      ExactBin m (r+2) eta (LanUnit m B K r q) ∧
      ExactBin m (r+2) beta (MediatorAt m C r t q o h alpha) ∧
      StageNat m B C r t (r+2) q o h beta ∧ UnitFactors m B C K r t (r+2) q alpha beta ∧
      ∀ k gamma, StageNat m B C r t k q o h gamma → UnitFactors m B C K r t k q alpha gamma →
        ∀ b v, Bin m (r+2) beta b v ↔ Bin m k gamma b v

theorem represented_kan_at_two_of_unlimited {m : Membership A} (U : UnlimitedTheory m) :
    HasRepresentedKanAtTwo m := by
  intro S B C K F r t o h alpha hr ht htr LB LC HK HF H N hcol
  obtain ⟨q,O,L,eta,Q,hO,hL,heta,_,_,_⟩ := kan_stage_of_unlimited U hr LB HK hcol
  obtain ⟨beta,hbeta,M,E⟩ := represented_factorization U hr ht htr LB LC HK HF H N Q
  exact ⟨q,O,L,eta,beta,Q,hO,hL,heta,hbeta,M,E,fun k gamma M' E' =>
    represented_factor_unique U hr ht htr LB LC HK HF H N Q M E M' E'⟩

/-- Unconditional proposed common-carrier endpoint for the progress
checkpoint, NOT the complete Feferman programme. No verification of the
new proof has been performed. -/
theorem strengthened_model_with_represented_kan_at_two :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B),
      UnlimitedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧
      HasCompleteMRPPT m ∧ HasRepresentedKanAtTwo m := by
  obtain ⟨B,hB,m,U⟩ := unlimited_model_exists
  obtain ⟨hc,hf,hp⟩ := inherited_of_unlimited U
  exact ⟨B,hB,m,U,hc,hf,hp,represented_kan_at_two_of_unlimited U⟩

end MLEST.Feferman
