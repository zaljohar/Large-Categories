import MLEST.HUInfinity.ERFilter
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# The single explicit partition-theorem boundary

The classical finite-arity Erdős–Rado theorem at countably many colors
provides the relation on the initial ordinal of `(beth omega)^+` used
below. This file defines that precise statement; it does not assert an
unproved theorem or install it as an axiom. The construction endpoint
retains `ERPartitionTheorem` as an explicit argument until the cardinal
partition theorem itself has a kernel-checked implementation.
-/
noncomputable section
namespace MLEST.HUInfinity.ER

/-- One ordinary ZFC cardinal sufficient for every finite arity and
finite homogeneous target in the countable-color partition argument. -/
def partitionCardinal : Cardinal.{0} :=
  Order.succ (Cardinal.beth Ordinal.omega0)

/-- The canonical, well-ordered index type for the large ground array. -/
abbrev PartitionIndex : Type := partitionCardinal.ord.ToType

theorem partitionCardinal_gt_aleph0 : Cardinal.aleph0 < partitionCardinal :=
  (Cardinal.aleph0_le_beth Ordinal.omega0).trans_lt (Order.lt_succ _)

theorem partitionCardinal_infinite : Cardinal.aleph0 ≤ partitionCardinal :=
  partitionCardinal_gt_aleph0.le

/-- The remaining standard combinatorial theorem, stated independently
of any MLEST model, reservoir, shift, or endpoint. -/
def ERPartitionTheorem : Prop := SingleER PartitionIndex

end MLEST.HUInfinity.ER
