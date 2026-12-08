import MLEST.Feferman.Operational.InducedCocone

namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}

theorem kan_stage_of_unlimited (H : GraphModel m) {r : Nat} (hr : 2 ≤ r)
    {S B C : CatFields A} {K F : FunFields A} (LB : CatLaws m B)
    (HK : FunOn m S B K)
    (h : ∀ b, Ob m B b → ∃ c g, ColimitAt m S B C K F r b c g) :
    ∃ q o f e, ValidSelection m S B C K F r q ∧
      ExactBin m (r+2) o (LanObj m r q) ∧
      ExactBin m (r+2) f (LanArrow m B C r q) ∧
      ExactBin m (r+2) e (LanUnit m B K r q) ∧
      (∀ b, Ob m B b → ∃! c, LanObj m r q b c) ∧
      (∀ b b' v, Hom m B b b' v → ∃! w, LanArrow m B C r q v w) ∧
      (∀ a, Ob m S a → ∃! v, LanUnit m B K r q a v) := by
  have T := H.core
  have finite := H.finite
  obtain ⟨q,Q⟩ := exists_valid_selection T finite hr (H.rc (r+1) (by omega)) h
  obtain ⟨⟨o,ho⟩,⟨f,hf⟩,⟨e,he⟩⟩ := lan_graphs T hr B C K q
  exact ⟨q,o,f,e,Q,ho,hf,he,fun b hb => lan_obj_total Q hb,
    fun b b' v hv => lan_arrow_total finite hr (H.fcc r hr) LB Q hv,
    fun a ha => lan_unit_total LB HK Q ha⟩

end MLEST.Feferman.Operational
