import MLEST.HUInfinity.LargeArrayConstruction

/-! A stage can be closed at a larger threshold while using a smaller
threshold for the marked-small readout of the same ordered array. -/
namespace MLEST.HUInfinity

open Cardinal

variable {A : Type} {m : Membership A} {κ δ τ : Cardinal.{0}}

/-- Lower the smallness threshold while retaining the elementary hull.
An extension of intermediate size is complete in the larger stage, so
its trace still reaches the smaller threshold. -/
def ClosedStage.lowerThreshold (S : ClosedStage m κ τ) (h : δ ≤ τ) :
    ClosedStage m κ δ where
  hull := S.hull
  card := S.card
  smallRep := fun s sub small => S.smallRep s sub (small.trans_le h)
  smallMembers := fun a ha small => S.smallMembers a ha (small.trans_le h)
  largeMembers := by
    intro a ha large
    by_cases largeτ : τ ≤ #{x : A // m 1 x a}
    · exact h.trans (S.largeMembers a ha largeτ)
    · have smallτ := lt_of_not_ge largeτ
      let f : {x : A // m 1 x a} → {x : S.hull // m 1 x.val a} :=
        fun x => ⟨⟨x.val,S.smallMembers a ha smallτ x.val x.property⟩,x.property⟩
      have inj : Function.Injective f := fun _ _ e =>
        Subtype.ext (congrArg (fun x : {x : S.hull // m 1 x.val a} => x.val.val) e)
      exact large.trans (Cardinal.mk_le_of_injective inj)

@[simp] theorem ClosedStage.lowerThreshold_hull (S : ClosedStage m κ τ) (h : δ ≤ τ) :
    (S.lowerThreshold h).hull = S.hull := rfl

@[simp] theorem ClosedStage.lowerThreshold_membership (S : ClosedStage m κ τ) (h : δ ≤ τ) :
    stageMembership (S.lowerThreshold h) = stageMembership S := rfl

/-- The same elementary links and both freshness bounds survive the
change of marked-small threshold. -/
theorem LargeLink.lowerThreshold {S T : ClosedStage m κ τ} (e : LargeLink S T) (h : δ ≤ τ) :
    LargeLink (S.lowerThreshold h) (T.lowerThreshold h) :=
  ⟨e.subset,e.freshLabels,e.fresh⟩

/-- Build the reservoirs at the lower threshold on exactly the hulls
closed at the upper threshold. Every stage still contains the given
seed, with the same first-language interpretation. -/
theorem exists_large_array_two_thresholds {I : Type} [Nonempty A]
    [LinearOrder I] [WellFoundedLT I]
    (hκ : aleph0 ≤ κ) (hδ : aleph0 ≤ δ) (hδτ : δ ≤ τ) (hτκ : τ ≤ κ)
    (hpow : κ ^ τ ≤ κ) (hI : #I = δ) (hext : Ext m 1)
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s))
    (seed : Set A) (hseed : #seed ≤ κ) :
    ∃ (G : LargeArrayData I m κ δ) (strong : I → ClosedStage m κ τ),
      (∀ i, G.stage i = (strong i).lowerThreshold hδτ) ∧
      ∀ i, seed ⊆ (G.stage i).hull := by
  have hiκ : #I ≤ κ := hI.le.trans (hδτ.trans hτκ)
  obtain ⟨strong,keep,links⟩ := exists_large_stage_chain (I := I) hiκ
    hκ (hδ.trans hδτ) hτκ hpow rep seed hseed
  let stage : I → ClosedStage m κ δ := fun i => (strong i).lowerThreshold hδτ
  let link : ∀ i k, i < k → LargeLink (stage i) (stage k) :=
    fun i k h => (links i k h).lowerThreshold hδτ
  let extra : (i : I) → Set (Set (stage i).hull) := fun _ => ∅
  have smallExtra : ∀ i, #(extra i) ≤ κ := by intro i; simp [extra]
  obtain ⟨R,b,table,_⟩ := rows_exist hκ hiκ hext stage link extra smallExtra
  exact ⟨⟨hI,hext,stage,link,R,b,table⟩,strong,fun _ => rfl,keep⟩

end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.ClosedStage.lowerThreshold
#print axioms MLEST.HUInfinity.LargeLink.lowerThreshold
#print axioms MLEST.HUInfinity.exists_large_array_two_thresholds
