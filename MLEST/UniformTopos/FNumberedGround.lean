import MLEST.UniformTopos.FConcreteRanks

/-! An exact first-membership power history in the ordinary ranked ground.
Each value of the history at one index belongs to every later marked
rank, and the shared seed contains the first-coded graph itself. -/

noncomputable section
namespace MLEST.HUInfinity.LargeSeed

open Cardinal Ordinal
open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

private theorem pureCode_numeral (n : Nat) :
    pureCode (n : Ordinal.{0}).toZFSet = (n : Ordinal.{0}).toZFSet := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [pureCode_eq]
    have ranges :
        ZFSet.range (fun x : (n : Ordinal.{0}).toZFSet => pureCode x.val) =
          (n : Ordinal.{0}).toZFSet := by
      apply ZFSet.ext
      intro x
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨a,ha,hEq⟩ := Ordinal.mem_toZFSet_iff.mp y.property
        obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
        have hkn : k < n := by exact_mod_cast ha
        rw [← hy, ← hEq, ih k hkn]
        exact Ordinal.mem_toZFSet_iff.mpr ⟨k,ha,rfl⟩
      · intro hx
        obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
        have hkn : k < n := by exact_mod_cast ha
        exact ⟨⟨_,Ordinal.mem_toZFSet_iff.mpr ⟨k,ha,rfl⟩⟩,ih k hkn⟩
    rw [ranges,bump_off_chain _ (numeral_off_chain n)]

private theorem numeral_mem_pureRank {κ : Cardinal.{0}} (hκ : aleph0 ≤ κ)
    (hbeta : omega0 + omega0 ≤ κ.ord) {α : Ordinal.{0}} (hα : α < κ.ord)
    (large : omega0 ≤ α) (n : Nat) :
    membership κ.ord 1 (numeral κ.ord hbeta n) (pureRank hκ α hα) := by
  apply (mem_pureLabel hκ _ (ZFSet.vonNeumann α) _).mpr
  refine ⟨⟨(n : Ordinal.{0}).toZFSet,ZFSet.mem_vonNeumann.mpr ?_⟩,?_⟩
  · rw [Ordinal.rank_toZFSet]
    exact (Ordinal.natCast_lt_omega0 n).trans_le large
  · rw [pureCode_numeral, value_numeral]

private theorem pureRank_sub_of_le {κ : Cardinal.{0}} (hκ : aleph0 ≤ κ)
    {α β : Ordinal.{0}} (hα : α < κ.ord) (hβ : β < κ.ord) (le : α ≤ β) :
    Sub (membership κ.ord) 1 (pureRank hκ α hα) (pureRank hκ β hβ) := by
  intro x hx
  obtain ⟨y,hy⟩ := (mem_pureLabel hκ x (ZFSet.vonNeumann α) _).mp hx
  apply (mem_pureLabel hκ x (ZFSet.vonNeumann β) _).mpr
  exact ⟨⟨y.val,ZFSet.mem_vonNeumann.mpr ((ZFSet.mem_vonNeumann.mp y.property).trans_le le)⟩,hy⟩

variable {I : Type} [LinearOrder I] [IsWellOrder I (LT.lt : I → I → Prop)]
variable {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ) (hi : #I ≤ δ)

private theorem movingHeight_add_omega_le {i j : I} (lt : i < j) :
    movingHeight δ i + omega0 ≤ movingHeight δ j := by
  have hold := (typein_lt_typein (LT.lt : I → I → Prop)).mpr lt
  have step : typein (LT.lt : I → I → Prop) i + 1 ≤
      typein (LT.lt : I → I → Prop) j := Order.add_one_le_of_lt hold
  unfold movingHeight
  calc
    δ.ord + omega0 * (typein (LT.lt : I → I → Prop) i + 1) + omega0 =
        δ.ord + omega0 * (typein (LT.lt : I → I → Prop) i + 1 + 1) := by
      simp only [mul_add, mul_one, add_assoc]
    _ ≤ δ.ord + omega0 * (typein (LT.lt : I → I → Prop) j + 1) := by gcongr

include hδ hi in
private theorem movingHeight_add_omega_below (i : I) :
    movingHeight δ i + omega0 < (Order.succ δ).ord := by
  apply lt_ord.mpr
  apply lt_of_le_of_lt _ (Order.lt_succ δ)
  rw [card_add,card_omega0]
  exact add_le_of_le hδ (Order.lt_succ_iff.mp (lt_ord.mp (movingHeight_below hδ hi i))) hδ

include hδ hi in
theorem movingHeight_add_nat_below (i : I) (n : Nat) :
    movingHeight δ i + n < (Order.succ δ).ord := by
  refine ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n)).trans ?_
  exact movingHeight_add_omega_below hδ hi i

abbrev numberedGroundHeight (δ : Cardinal.{0}) := height ((2 : Cardinal) ^ rankProtection δ)

local notation "gmem" => membership (numberedGroundHeight δ)

def movingNumberedRankLabel (i : I) (n : Nat) : Carrier (numberedGroundHeight δ) :=
  pureRank (movingGround_infinite hδ) (movingHeight δ i + n)
    ((movingHeight_add_nat_below hδ hi i n).trans (movingHeight_seed_below_ground δ))

theorem movingNumberedRankLabel_zero (i : I) :
    movingNumberedRankLabel hδ hi i 0 = movingRankLabel hδ hi i := by
  apply value_injective (numberedGroundHeight δ)
  simp [movingNumberedRankLabel,movingRankLabel,pureRank]

theorem movingNumberedRankLabel_step (i : I) (n : Nat) :
    Rep gmem 1 (movingNumberedRankLabel hδ hi i (n + 1))
      (fun x => Sub gmem 1 x (movingNumberedRankLabel hδ hi i n)) := by
  simp only [movingNumberedRankLabel,Nat.cast_add,Nat.cast_one,← add_assoc]
  exact pureRank_power _ _ _ _

theorem movingNumberedRankLabel_ordered (i : I) {n k : Nat} (h : n ≤ k) :
    Sub gmem 1 (movingNumberedRankLabel hδ hi i n) (movingNumberedRankLabel hδ hi i k) := by
  apply pureRank_sub_of_le
  gcongr

theorem movingNumberedRankLabel_self_free (i : I) (n : Nat) :
    ¬ gmem 1 (movingNumberedRankLabel hδ hi i n) (movingNumberedRankLabel hδ hi i n) :=
  fun mem => (lt_irrefl _) ((pureRank_mem_pureRank _ _ _ _ _).mp mem)

theorem movingNumberedRankLabel_mem_later {i j : I} (h : i < j) (n : Nat) :
    gmem 1 (movingNumberedRankLabel hδ hi i n) (movingRankLabel hδ hi j) := by
  apply (pureRank_mem_pureRank _ _ _ _ _).mpr
  exact ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n)).trans_le
    (movingHeight_add_omega_le h)

theorem movingNumberedRankLabel_in_seed (i : I) (n : Nat) :
    gmem 1 (movingNumberedRankLabel hδ hi i n) (movingSeedLabel hδ) :=
  (pureRank_mem_pureRank _ _ _ _ _).mpr (movingHeight_add_nat_below hδ hi i n)

variable (hbeta : omega0 + omega0 ≤ numberedGroundHeight δ)

/-- All members of the named first number set lie in any moving rank. -/
theorem number_mem_movingRank (i : I) :
    Sub gmem 1 (numbers (numberedGroundHeight δ) hbeta) (movingRankLabel hδ hi i) := by
  intro x hx
  obtain ⟨n,rfl⟩ := (numbers_members _ hbeta x).mp hx
  have hlarge : omega0 ≤ movingHeight δ i := by
    unfold movingHeight
    calc
      omega0 = omega0 * 1 := (mul_one _).symm
      _ ≤ omega0 * (typein (LT.lt : I → I → Prop) i + 1) := by
        gcongr
        exact le_add_self
      _ ≤ _ := le_add_self
  exact numeral_mem_pureRank _ hbeta _ hlarge n

private def groundPairSet (i : I) (p : Carrier (numberedGroundHeight δ)) : Prop :=
  ∃ n, Pair1 gmem (numeral (numberedGroundHeight δ) hbeta n) (movingNumberedRankLabel hδ hi i n) p

private theorem exact_ground_graph_exists (i : I) :
    ∃ g, gmem 1 g (movingSeedLabel hδ) ∧ Rep gmem 1 g (groundPairSet hδ hi hbeta i) := by
  let α := movingHeight δ i + omega0
  let bound := (Order.succ δ).ord
  have hα : α < bound := movingHeight_add_omega_below hδ hi i
  have hα' : α + 1 < bound := (isSuccLimit_ord (hδ.trans (Order.le_succ δ))).add_one_lt hα
  have inGround : bound < numberedGroundHeight δ := movingHeight_seed_below_ground δ
  let R := pureRank (movingGround_infinite hδ) α (hα.trans inGround)
  have limit : Order.IsSuccLimit α := isSuccLimit_add _ isSuccLimit_omega0
  have support (p : Carrier (numberedGroundHeight δ)) (member : groundPairSet hδ hi hbeta i p) :
      gmem 1 p R := by
    obtain ⟨n,pair⟩ := member
    refine pureRank_pair_closed _ _ limit _ _ _ ?_ ?_ pair
    · exact numeral_mem_pureRank _ hbeta _ le_add_self n
    · apply (pureRank_mem_pureRank _ _ _ _ _).mpr
      exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 n)
  obtain ⟨g,gExact⟩ := pureLabel_separate (movingGround_infinite hδ) (ZFSet.vonNeumann α)
    (by rw [ZFSet.rank_vonNeumann]; exact hα.trans inGround) (groundPairSet hδ hi hbeta i)
  have gSub : Sub gmem 1 g R := fun p hp => ((gExact p).mp hp).1
  have gPower : gmem 1 g (pureRank (movingGround_infinite hδ) (α + 1) (hα'.trans inGround)) :=
    (pureRank_power _ α (hα.trans inGround) (hα'.trans inGround) g).mpr gSub
  have powerSub := pureRank_sub_of_le (movingGround_infinite hδ) (hα'.trans inGround)
    inGround hα'.le
  exact ⟨g,powerSub g gPower,fun p => (gExact p).trans ⟨And.right,fun member => ⟨support p member,member⟩⟩⟩

def movingHistoryLabel (i : I) : Carrier (numberedGroundHeight δ) :=
  (exact_ground_graph_exists hδ hi hbeta i).choose

theorem movingHistoryLabel_in_seed (i : I) :
    gmem 1 (movingHistoryLabel hδ hi hbeta i) (movingSeedLabel hδ) :=
  (exact_ground_graph_exists hδ hi hbeta i).choose_spec.1

theorem movingHistoryLabel_exact (i : I) :
    Rep gmem 1 (movingHistoryLabel hδ hi hbeta i)
      (fun p => ∃ n, Pair1 gmem (numeral (numberedGroundHeight δ) hbeta n)
        (movingNumberedRankLabel hδ hi i n) p) :=
  (exact_ground_graph_exists hδ hi hbeta i).choose_spec.2

theorem movingHistoryLabel_read (i : I)
    (hcof : aleph0 < (numberedGroundHeight δ).cof) (x y : Carrier (numberedGroundHeight δ)) :
    FirstGraph2 gmem (movingHistoryLabel hδ hi hbeta i) x y ↔
      ∃ n, numeral (numberedGroundHeight δ) hbeta n = x ∧ movingNumberedRankLabel hδ hi i n = y := by
  constructor
  · rintro ⟨p,pair,hp⟩
    obtain ⟨n,chosen⟩ := (movingHistoryLabel_exact hδ hi hbeta i p).mp hp
    exact ⟨n,pair_coordinates chosen pair⟩
  · rintro ⟨n,rfl,rfl⟩
    obtain ⟨p,pair⟩ := exists_pair (first_finite_sets _ hbeta hcof)
      (numeral (numberedGroundHeight δ) hbeta n) (movingNumberedRankLabel hδ hi i n)
    exact ⟨p,pair,(movingHistoryLabel_exact hδ hi hbeta i p).mpr ⟨n,pair⟩⟩

end MLEST.HUInfinity.LargeSeed

#print axioms MLEST.HUInfinity.LargeSeed.movingNumberedRankLabel_step
#print axioms MLEST.HUInfinity.LargeSeed.movingNumberedRankLabel_mem_later
#print axioms MLEST.HUInfinity.LargeSeed.movingHistoryLabel_in_seed
#print axioms MLEST.HUInfinity.LargeSeed.movingHistoryLabel_read
#print axioms MLEST.HUInfinity.LargeSeed.number_mem_movingRank
