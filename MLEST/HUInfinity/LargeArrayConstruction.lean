import MLEST.HUInfinity.LargeArrayData
import MLEST.HUInfinity.LargeSeedRecursion

/-!
# Construction of the entire large ground array

First construct the elementary stage chain in the concrete rank model.
Then recursively choose every incoming matching, reserve its exact
mixed composition table, and choose the next elementary reservoir.
The final existence theorem has only ordinary cardinal parameters; it
does not assume any chain, reservoir, matching, or model-existence axiom.
-/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic Cardinal Set
open LargeGroundRows

section Rows
variable {A I : Type} [Nonempty A] [LinearOrder I] [WellFoundedLT I]
  {m : Membership A} {κ δ : Cardinal.{0}}
variable (hκ : aleph0 ≤ κ) (hI : #I ≤ κ) (hext : Ext m 1)
  (stage : I → ClosedStage m κ δ)
  (link : ∀ i k, i < k → LargeLink (stage i) (stage k))
  (extra : (i : I) → Set (Set (stage i).hull)) (he : ∀ i, #(extra i) ≤ κ)

def Row (k : I) (prior : (i : Set.Iio k) → Reservoir (stageMembership (stage i.val)) κ) :=
  CompletedRow (stageMembership (stage k))
    (fun i : Set.Iio k => (stage i.val).hull)
    (fun i : Set.Iio k => stageMembership (stage i.val))
    (fun i : Set.Iio k => (link i.val k i.property).toCardinalLink) prior (extra k)

include hκ hI hext he in
theorem exists_row (k : I)
    (prior : (i : Set.Iio k) → Reservoir (stageMembership (stage i.val)) κ) :
    Nonempty (Row stage link extra k prior) :=
  LargeGroundRows.exists_completed_row _ _ _ _ prior hκ ((Cardinal.mk_subtype_le _).trans hI)
    (stage k).card (fun i => (stage i.val).card)
    (fun i => (stage i.val).ext_one hext) (extra k) (he k)

def reservoirAt : (k : I) → Reservoir (stageMembership (stage k)) κ :=
  wellFounded_lt.fix (fun k previous =>
    (Classical.choice (exists_row hκ hI hext stage link extra he k
      (fun i => previous i.val i.property))).reservoir)

def rowAt (k : I) : Row stage link extra k
    (fun i => reservoirAt hκ hI hext stage link extra he i.val) :=
  Classical.choice (exists_row hκ hI hext stage link extra he k
    (fun i => reservoirAt hκ hI hext stage link extra he i.val))

theorem reservoirAt_rowAt (k : I) :
    reservoirAt hκ hI hext stage link extra he k =
      (rowAt hκ hI hext stage link extra he k).reservoir := by
  unfold reservoirAt rowAt
  rw [WellFounded.fix_eq]
  rfl

include hκ hI hext he in
/-- All prior-pair tables are actually retained by the recursive choice
of reservoirs. The extra reservations are retained simultaneously. -/
theorem rows_exist :
    ∃ (R : (i : I) → Reservoir (stageMembership (stage i)) κ)
      (b : ∀ i k (h : i < k), Assignment (link i k h).toCardinalLink (R i)),
      (∀ i k (h : i < k),
        (StageTableData.mk (stageMembership (stage k)) (stageMembership (stage i))
          (b i k h).b).mixedTable ∈ (R k).R) ∧
      ∀ i, extra i ⊆ (R i).R := by
  refine ⟨reservoirAt hκ hI hext stage link extra he,
    (fun i k h => (rowAt hκ hI hext stage link extra he k).incoming ⟨i,h⟩),?_,?_⟩
  · intro i k h
    rw [reservoirAt_rowAt]
    exact (rowAt hκ hI hext stage link extra he k).tablesIn ⟨i,h⟩
  · intro i
    rw [reservoirAt_rowAt]
    exact (rowAt hκ hI hext stage link extra he i).extraIn
end Rows

/-- Assemble the actual large array from the proved elementary chain and
the proved reservoir recursion, preserving every common named seed. -/
theorem exists_large_array {A I : Type} [Nonempty A] [LinearOrder I] [WellFoundedLT I]
    (m : Membership A) (κ δ : Cardinal.{0})
    (hκ : aleph0 ≤ κ) (hδ : aleph0 ≤ δ) (hδκ : δ ≤ κ)
    (hpow : κ ^ δ ≤ κ) (hI : #I = δ) (hext : Ext m 1)
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s))
    (seed : Set A) (hseed : #seed ≤ κ) :
    ∃ G : LargeArrayData I m κ δ, ∀ i, seed ⊆ (G.stage i).hull := by
  obtain ⟨stage,hkeep,link⟩ := exists_large_stage_chain (I := I)
    (hI.le.trans hδκ) hκ hδ hδκ hpow rep seed hseed
  let extra : (i : I) → Set (Set (stage i).hull) := fun _ => ∅
  have he : ∀ i, #(extra i) ≤ κ := by intro i; simp [extra]
  obtain ⟨R,b,hb,_⟩ := rows_exist hκ (hI.le.trans hδκ) hext stage link extra he
  exact ⟨⟨hI,hext,stage,link,R,b,hb⟩,hkeep⟩

/-- Explicit ZFC-sized parameters. No inaccessible or measurable cardinal
is used: the ambient height is the initial ordinal of `(2^δ)^+`. -/
theorem exists_rank_array (δ : Cardinal.{0}) (hδ : aleph0 ≤ δ)
    (seed : Set (LargeSeed.Carrier (LargeSeed.height ((2 : Cardinal) ^ δ))))
    (hseed : #seed ≤ (2 : Cardinal) ^ δ) :
    let κ : Cardinal.{0} := (2 : Cardinal) ^ δ
    let beta := LargeSeed.height κ
    letI : Nonempty (LargeSeed.Carrier beta) :=
      ⟨LargeSeed.universal beta (LargeSeed.height_large κ (hδ.trans (Cardinal.cantor δ).le))⟩
    ∃ G : LargeArrayData δ.ord.ToType (LargeSeed.membership beta) κ δ,
      ∀ i, seed ⊆ (G.stage i).hull := by
  dsimp only
  let κ : Cardinal.{0} := (2 : Cardinal) ^ δ
  have hκ : aleph0 ≤ κ := hδ.trans (Cardinal.cantor δ).le
  letI : Nonempty (LargeSeed.Carrier (LargeSeed.height κ)) :=
    ⟨LargeSeed.universal _ (LargeSeed.height_large κ hκ)⟩
  exact exists_large_array (LargeSeed.membership (LargeSeed.height κ)) κ δ
    hκ hδ (Cardinal.cantor δ).le (two_power_closed δ hδ).le
    (Cardinal.mk_ord_toType δ) (LargeSeed.ext_one _) (LargeSeed.represent_le κ hκ) seed hseed

end MLEST.HUInfinity
