import MLEST.UniformTopos.FPureRank

/-! Concrete ordered limit ranks separating the marker and protection
thresholds in the existing large rank ground. -/
noncomputable section
namespace MLEST.HUInfinity.LargeSeed

open Cardinal Ordinal

variable {I : Type} [LinearOrder I] [IsWellOrder I (LT.lt : I → I → Prop)]

/-- Each index gets a limit rank above the initial ordinal of the
small-code threshold. -/
def movingHeight (δ : Cardinal.{0}) (i : I) : Ordinal.{0} :=
  δ.ord + omega0 * (typein (LT.lt : I → I → Prop) i + 1)

theorem movingHeight_strict (δ : Cardinal.{0}) : StrictMono (movingHeight δ : I → Ordinal) := by
  intro i j hij
  unfold movingHeight
  have ht := (typein_lt_typein (LT.lt : I → I → Prop)).mpr hij
  have hs := Order.succ_lt_succ ht
  rw [Order.succ_eq_add_one, Order.succ_eq_add_one] at hs
  exact (add_lt_add_iff_left _).mpr (mul_lt_mul_of_pos_left hs omega0_pos)

theorem movingHeight_limit (δ : Cardinal.{0}) (i : I) : Order.IsSuccLimit (movingHeight δ i) := by
  rw [movingHeight, mul_add, mul_one, ← add_assoc]
  exact isSuccLimit_add _ isSuccLimit_omega0

theorem movingHeight_below {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) (hi : #I ≤ δ) (i : I) :
    movingHeight δ i < (Order.succ δ).ord := by
  have hindex : (typein (LT.lt : I → I → Prop) i).card ≤ δ := by
    apply (card_le_card (typein_lt_type (LT.lt : I → I → Prop) i).le).trans
    rwa [card_type]
  apply lt_ord.mpr
  apply lt_of_le_of_lt _ (Order.lt_succ δ)
  rw [movingHeight, card_add, card_ord, card_mul, card_omega0, card_add_one]
  exact add_le_of_le hδ le_rfl
    (mul_le_of_le hδ hδ (add_le_of_le hδ hindex (one_le_aleph0.trans hδ)))

theorem movingHeight_power_below {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) (hi : #I ≤ δ) (i : I) :
    movingHeight δ i + 1 < (Order.succ δ).ord :=
  (isSuccLimit_ord (hδ.trans (Order.le_succ δ))).add_one_lt (movingHeight_below hδ hi i)

/-- The original small-code threshold is attained before choosing the
larger protection threshold. -/
theorem movingHeight_fiber_lower (δ : Cardinal.{0}) (i : I) :
    δ ≤ preBeth (movingHeight δ i) := by
  have h : δ.ord ≤ movingHeight δ i := le_self_add
  have hc := card_le_card h
  rw [card_ord] at hc
  exact hc.trans (by simpa only [ZFSet.card_vonNeumann] using
    (movingHeight δ i).card_le_card_vonNeumann)

/-- Choose the larger closure threshold above the entire shared seed rank,
so the ranks and their first powers are protected without being small. -/
def rankProtection (δ : Cardinal.{0}) : Cardinal.{0} :=
  Order.succ (max δ (preBeth (Order.succ δ).ord))

theorem marked_below_protection (δ : Cardinal.{0}) : δ < rankProtection δ :=
  (le_max_left _ _).trans_lt (Order.lt_succ _)

theorem seed_below_protection (δ : Cardinal.{0}) :
    preBeth (Order.succ δ).ord < rankProtection δ :=
  (le_max_right _ _).trans_lt (Order.lt_succ _)

theorem movingHeight_fiber_protected {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ)
    (hi : #I ≤ δ) (i : I) : preBeth (movingHeight δ i) < rankProtection δ :=
  (preBeth_mono (movingHeight_below hδ hi i).le).trans_lt (seed_below_protection δ)

theorem movingHeight_power_fiber_protected {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ)
    (hi : #I ≤ δ) (i : I) : preBeth (movingHeight δ i + 1) < rankProtection δ :=
  (preBeth_mono (movingHeight_power_below hδ hi i).le).trans_lt (seed_below_protection δ)

/-- The height bounding the shared seed is comfortably below the rank
height used by the standard large-array construction. -/
theorem movingHeight_seed_below_ground (δ : Cardinal.{0}) :
    (Order.succ δ).ord < height ((2 : Cardinal) ^ rankProtection δ) := by
  apply ord_lt_ord.mpr
  exact ((Order.succ_le_iff).mpr (marked_below_protection δ)).trans_lt
    ((Cardinal.cantor _).trans_le (Order.le_succ _))

/-- The initial cardinal of the existing ground height is infinite. -/
theorem movingGround_infinite {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) :
    aleph0 ≤ Order.succ ((2 : Cardinal) ^ rankProtection δ) :=
  hδ.trans ((marked_below_protection δ).le.trans
    ((Cardinal.cantor _).le.trans (Order.le_succ _)))

/-- The concrete first-membership rank along the moving coordinate. -/
def movingRankLabel {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) (hi : #I ≤ δ) (i : I) :
    Carrier (height ((2 : Cardinal) ^ rankProtection δ)) :=
  pureRank (movingGround_infinite hδ) (movingHeight δ i)
    ((movingHeight_below hδ hi i).trans (movingHeight_seed_below_ground δ))

/-- The full first power of the moving rank. -/
def movingPowerLabel {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) (hi : #I ≤ δ) (i : I) :
    Carrier (height ((2 : Cardinal) ^ rankProtection δ)) :=
  pureRank (movingGround_infinite hδ) (movingHeight δ i + 1)
    ((movingHeight_power_below hδ hi i).trans (movingHeight_seed_below_ground δ))

/-- One first rank containing all of these labels in the shared ground. -/
def movingSeedLabel {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) :
    Carrier (height ((2 : Cardinal) ^ rankProtection δ)) :=
  pureRank (movingGround_infinite hδ) (Order.succ δ).ord (movingHeight_seed_below_ground δ)

section Readout

variable {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) (hi : #I ≤ δ)

local notation "gmem" => membership (height ((2 : Cardinal) ^ rankProtection δ))

theorem movingRankLabel_chain {i k : I} (lt : i < k) :
    gmem 1 (movingRankLabel hδ hi i) (movingRankLabel hδ hi k) :=
  (pureRank_mem_pureRank _ _ _ _ _).mpr (movingHeight_strict δ lt)

theorem movingPowerLabel_mem_later {i k : I} (lt : i < k) :
    gmem 1 (movingPowerLabel hδ hi i) (movingRankLabel hδ hi k) :=
  (pureRank_mem_pureRank _ _ _ _ _).mpr
    ((movingHeight_limit δ k).add_one_lt (movingHeight_strict δ lt))

theorem movingPowerLabel_exact (i : I) :
    Rep gmem 1 (movingPowerLabel hδ hi i) (fun x => Sub gmem 1 x (movingRankLabel hδ hi i)) :=
  pureRank_power _ _ _ _

theorem movingRankLabel_in_seed (i : I) :
    gmem 1 (movingRankLabel hδ hi i) (movingSeedLabel hδ) :=
  (pureRank_mem_pureRank _ _ _ _ _).mpr (movingHeight_below hδ hi i)

theorem movingPowerLabel_in_seed (i : I) :
    gmem 1 (movingPowerLabel hδ hi i) (movingSeedLabel hδ) :=
  (pureRank_mem_pureRank _ _ _ _ _).mpr (movingHeight_power_below hδ hi i)

theorem movingRankLabel_transitive (i : I) : Trans gmem (movingRankLabel hδ hi i) :=
  pureRank_transitive _ _ _

theorem movingRankLabel_pair_closed (i : I) (x y p : Carrier (height ((2 : Cardinal) ^ rankProtection δ)))
    (hx : gmem 1 x (movingRankLabel hδ hi i)) (hy : gmem 1 y (movingRankLabel hδ hi i))
    (hp : CompositionArithmetic.Pair1 gmem x y p) : gmem 1 p (movingRankLabel hδ hi i) :=
  pureRank_pair_closed _ _ (movingHeight_limit δ i) x y p hx hy hp

theorem movingRankLabel_card_bounds (i : I) :
    δ ≤ #{x // gmem 1 x (movingRankLabel hδ hi i)} ∧
      #{x // gmem 1 x (movingRankLabel hδ hi i)} < rankProtection δ := by
  have card : #{x // gmem 1 x (movingRankLabel hδ hi i)} = preBeth (movingHeight δ i) :=
    pureRank_fiber_card (movingGround_infinite hδ) (movingHeight δ i)
      ((movingHeight_below hδ hi i).trans (movingHeight_seed_below_ground δ))
  rw [card]
  exact ⟨movingHeight_fiber_lower δ i, movingHeight_fiber_protected hδ hi i⟩

theorem movingPowerLabel_card_bounds (i : I) :
    δ ≤ #{x // gmem 1 x (movingPowerLabel hδ hi i)} ∧
      #{x // gmem 1 x (movingPowerLabel hδ hi i)} < rankProtection δ := by
  have card : #{x // gmem 1 x (movingPowerLabel hδ hi i)} = preBeth (movingHeight δ i + 1) :=
    pureRank_fiber_card (movingGround_infinite hδ) (movingHeight δ i + 1)
      ((movingHeight_power_below hδ hi i).trans (movingHeight_seed_below_ground δ))
  rw [card]
  exact ⟨(movingHeight_fiber_lower δ i).trans (preBeth_mono le_self_add),
    movingHeight_power_fiber_protected hδ hi i⟩

theorem movingSeedLabel_card_bound :
    #{x // gmem 1 x (movingSeedLabel hδ)} < rankProtection δ := by
  have card : #{x // gmem 1 x (movingSeedLabel hδ)} = preBeth (Order.succ δ).ord :=
    pureRank_fiber_card (movingGround_infinite hδ) (Order.succ δ).ord (movingHeight_seed_below_ground δ)
  rw [card]
  exact seed_below_protection δ

end Readout
end MLEST.HUInfinity.LargeSeed

#print axioms MLEST.HUInfinity.LargeSeed.movingHeight_strict
#print axioms MLEST.HUInfinity.LargeSeed.movingHeight_below
#print axioms MLEST.HUInfinity.LargeSeed.movingHeight_fiber_lower
#print axioms MLEST.HUInfinity.LargeSeed.movingHeight_power_fiber_protected
#print axioms MLEST.HUInfinity.LargeSeed.movingHeight_seed_below_ground
#print axioms MLEST.HUInfinity.LargeSeed.movingPowerLabel_exact
#print axioms MLEST.HUInfinity.LargeSeed.movingRankLabel_pair_closed
#print axioms MLEST.HUInfinity.LargeSeed.movingRankLabel_card_bounds
#print axioms MLEST.HUInfinity.LargeSeed.movingPowerLabel_card_bounds
#print axioms MLEST.HUInfinity.LargeSeed.movingSeedLabel_card_bound
