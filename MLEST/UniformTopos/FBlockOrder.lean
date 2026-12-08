import MLEST.UniformTopos.FBlockFilter
import Mathlib.SetTheory.Ordinal.Basic

/-! The countable ordered sum keeps the cardinal of the uncountable
Erdős–Rado index while providing arbitrarily high finite block markers. -/
namespace MLEST.HUInfinity.ER

open Cardinal
open scoped Cardinal

abbrev BlockIndex (δ : Cardinal.{0}) := Nat ×ₗ δ.ord.ToType

theorem blockIndex_card {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ) :
    #(BlockIndex δ) = δ := by
  change #(Nat × δ.ord.ToType) = δ
  rw [mk_prod,mk_nat,mk_ord_toType,lift_id,lift_id,aleph0_mul_eq hδ]

theorem blockIndex_nonempty {δ : Cardinal.{0}} (hδ : 0 < δ) :
    Nonempty (BlockIndex δ) := by
  let : Nonempty δ.ord.ToType := Cardinal.nonempty_ord_toType (ne_of_gt hδ)
  infer_instance

theorem blockIndex_wellFounded (δ : Cardinal.{0}) :
    WellFounded ((· < ·) : BlockIndex δ → BlockIndex δ → Prop) :=
  wellFounded_lt

end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.blockIndex_card
#print axioms MLEST.HUInfinity.ER.blockIndex_wellFounded
