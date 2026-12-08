import MLEST.UniformTopos.FNumberedGround
import MLEST.UniformTopos.FNumberedTransport

/-! The concrete ground history satisfies the exact first-language
conditions used by the marked-stage transfer. -/
namespace MLEST.HUInfinity.LargeSeed

open Cardinal Ordinal
open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.UniformTopos.FNumberedHistory

variable {I : Type} [LinearOrder I] [IsWellOrder I (LT.lt : I → I → Prop)]
variable {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) (hi : #I ≤ δ)
variable (hbeta : omega0 + omega0 ≤ numberedGroundHeight δ)
variable (hcof : aleph0 < (numberedGroundHeight δ).cof)

local notation "β" => numberedGroundHeight δ
local notation "gmem" => membership β
local notation "num" => numeral β hbeta

include hcof in
theorem movingHistoryLabel_historyAt {i j : I} (lt : i < j) :
    HistoryAt gmem (numbers β hbeta) (num 0)
      (movingRankLabel hδ hi i) (movingRankLabel hδ hi j)
      (movingHistoryLabel hδ hi hbeta i) := by
  let read := movingHistoryLabel_read hδ hi hbeta i hcof
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨n,pair⟩ := (movingHistoryLabel_exact hδ hi hbeta i e).mp he
    exact ⟨num n,movingNumberedRankLabel hδ hi i n,pair⟩
  · intro x y edge
    obtain ⟨n,hx,_⟩ := (read x y).mp edge
    exact (numbers_members β hbeta x).mpr ⟨n,hx⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (numbers_members β hbeta x).mp hx
    exact ⟨movingNumberedRankLabel hδ hi i n,(read _ _).mpr ⟨n,rfl,rfl⟩⟩
  · intro x y z left right
    obtain ⟨n,hxn,rfl⟩ := (read x y).mp left
    obtain ⟨k,hxk,rfl⟩ := (read x z).mp right
    exact congrArg (movingNumberedRankLabel hδ hi i)
      (numeral_injective β hbeta (hxn.trans hxk.symm))
  · exact (read _ _).mpr ⟨0,rfl,movingNumberedRankLabel_zero hδ hi i⟩
  · intro x y r s left right succ
    obtain ⟨n,rfl,rfl⟩ := (read x r).mp left
    obtain ⟨k,rfl,rfl⟩ := (read y s).mp right
    have eq : num k = num (n + 1) := ext_one β _ _ (fun x =>
      (succ x).trans (((standardNumerals β hbeta).succ n x).symm))
    have nk := numeral_injective β hbeta eq
    rw [nk]
    exact movingNumberedRankLabel_step hδ hi i n
  · intro x y r s left right member
    obtain ⟨n,rfl,rfl⟩ := (read x r).mp left
    obtain ⟨k,rfl,rfl⟩ := (read y s).mp right
    obtain ⟨l,hl,e⟩ := ((standardNumerals β hbeta).members k (num n)).mp member
    have hln := numeral_injective β hbeta e
    exact movingNumberedRankLabel_ordered hδ hi i (hln ▸ hl.le)
  · intro x y edge
    obtain ⟨n,_,rfl⟩ := (read x y).mp edge
    have inside := movingNumberedRankLabel_mem_later hδ hi lt n
    exact ⟨inside,fun x hx => movingRankLabel_transitive hδ hi j x _ hx inside,
      movingNumberedRankLabel_self_free hδ hi i n⟩

end MLEST.HUInfinity.LargeSeed

#print axioms MLEST.HUInfinity.LargeSeed.movingHistoryLabel_historyAt
