import MLEST.UniformTopos.FAllSetsSize
import MLEST.UniformTopos.FConcreteRanks
import MLEST.UniformTopos.FMarkedDiagram
import MLEST.UniformTopos.FPowerReadout
import MLEST.UniformTopos.TwoThresholdStage

/-! The actual two-level ER model with a protected large sethood window.
This endpoint leaves the F-domain history and topos assembly to a
separate theorem. -/
namespace MLEST.HUInfinity

open MLEST.Reference MLEST.CompositionArithmetic MLEST.Feferman Cardinal
open MLEST.UniformTopos MLEST.UniformTopos.FWindow

def HasProtectedLargeWindow : Prop :=
  ∃ (A B : Type) (_ : Nonempty A) (_ : Countable A)
    (F : ShiftFrame A B) (W : RankWindow F),
      TwoLevelTheory F.membership ∧ ChoiceAt F.membership 2 ∧ HasHUNNO F.membership ∧
      W.IsSet W.allSets ∧ Rep F.membership 2 W.allSets W.IsSet ∧
      ∀ a, HU F.membership a → ¬ RepresentedInjection F.membership W.allSets a

set_option maxHeartbeats 4000000 in
theorem protected_large_window_of_singleER (δ : Cardinal.{0}) (hδ : aleph0 < δ)
    (partition : ER.SingleER δ.ord.ToType) : HasProtectedLargeWindow := by
  classical
  let I := δ.ord.ToType
  let τ := LargeSeed.rankProtection δ
  let κ : Cardinal.{0} := (2 : Cardinal) ^ τ
  have dToT : δ ≤ τ := (LargeSeed.marked_below_protection δ).le
  have tToK : τ ≤ κ := (Cardinal.cantor τ).le
  have hκ : aleph0 ≤ κ := hδ.le.trans (dToT.trans tToK)
  let beta := LargeSeed.height κ
  have hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta := LargeSeed.height_large κ hκ
  have hcof : aleph0 < beta.cof := by
    rw [LargeSeed.height_cofinality κ hκ]
    exact hκ.trans_lt (Order.lt_succ κ)
  let : Nonempty (LargeSeed.Carrier beta) := ⟨LargeSeed.universal beta hbeta⟩
  let m := LargeSeed.membership beta
  have indexCard : #I = δ := Cardinal.mk_ord_toType δ
  let rank := LargeSeed.movingRankLabel hδ.le indexCard.le
  let power := LargeSeed.movingPowerLabel hδ.le indexCard.le
  let source := LargeSeed.movingSeedLabel hδ.le
  obtain ⟨s,hs⟩ := LargeSeed.exists_first_nno beta hbeta hcof
  let n := LargeSeed.numbers beta hbeta
  let z := LargeSeed.numeral beta hbeta 0
  let base : Set (LargeSeed.Carrier beta) := {a | m 1 a source}
  let arithmetic : Set (LargeSeed.Carrier beta) := Set.range (![n,z,s] : Fin 3 → _)
  let seed := base ∪ arithmetic
  have baseSmall : #base ≤ κ :=
    (LargeSeed.movingSeedLabel_card_bound hδ.le).le.trans tToK
  have arithmeticSmall : #arithmetic ≤ κ :=
    Cardinal.mk_range_le.trans (Cardinal.mk_le_aleph0.trans hκ)
  have seedSmall : #seed ≤ κ := (Cardinal.mk_union_le _ _).trans
    (Cardinal.add_le_of_le hκ baseSmall arithmeticSmall)
  obtain ⟨G,high,stages,keep⟩ := exists_large_array_two_thresholds (I := I)
    (m := m) hκ hδ.le dToT tToK (two_power_closed τ (hδ.le.trans dToT)).le
    indexCard (LargeSeed.ext_one beta) (LargeSeed.represent_le κ hκ) seed seedSmall
  have hullEq (i : I) : (high i).hull = (G.stage i).hull := by
    rw [stages]
    rfl
  have keepRank (i : I) : rank i ∈ (G.stage i).hull :=
    keep i (Or.inl (LargeSeed.movingRankLabel_in_seed hδ.le indexCard.le i))
  have keepPower (i : I) : power i ∈ (G.stage i).hull :=
    keep i (Or.inl (LargeSeed.movingPowerLabel_in_seed hδ.le indexCard.le i))
  have hn (i : I) : n ∈ (G.stage i).hull := keep i (Or.inr ⟨0,rfl⟩)
  have hz (i : I) : z ∈ (G.stage i).hull := keep i (Or.inr ⟨1,rfl⟩)
  have hsucc (i : I) : s ∈ (G.stage i).hull := keep i (Or.inr ⟨2,rfl⟩)
  let Laws := G.theoryLaws hδ.le
    ⟨LargeSeed.universal beta hbeta,LargeSeed.mem_universal beta hbeta⟩
    (LargeSeed.first_powersets beta hbeta (LargeSeed.height_limit κ hκ))
    (LargeSeed.first_induction beta hbeta)
  let N := LargeSeed.standardNumerals beta hbeta
  let i₀ : I := Classical.choice
    (Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans hδ)))
  let names := withNNONames (G.fixedArithmeticNames N hδ i₀)
    (G.labelNode n) (G.labelNode z) (G.labelNode s)
  have hnames : ∀ i, ER.ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (G.stageNumerals N hδ i) (G.arithmetic_seeds N hδ i) := by
    intro i
    rw [withNNONames_stageVal]
    exact G.fixedArithmeticNames_tuple N hδ i₀ i
  have Arith := G.arithmeticLaws_of_tuple (G.stageNumerals N hδ)
    (G.arithmetic_seeds N hδ) (G.stage_finite_sets hδ.le) names hnames
    (LargeSeed.first_PA beta hbeta hcof)
  have HN := G.ground_named_nno n z s hn hz hsucc hs
    (LargeSeed.numbers_transitive beta hbeta) names
    (by simp [names,withNNONames]) (by simp [names,withNNONames])
    (by simp [names,withNNONames])
  have hcount : ({x : G.Node | G.auxiliaryMembership 7 x (names 10)} : Set G.Node).Countable := by
    simpa only [names,withNNONames,ite_true] using
      G.label_fiber_countable n (LargeSeed.numbers_fiber_countable beta hbeta)
  obtain ⟨D⟩ := G.exists_marked_diagram rank power partition names
  let D2 := D.evenStages
  let D0 := D2.eraseMarks
  have erase := G.erase_marked_ground rank power
  have Laws0 : ER.TheoryLaws (ER.eraseRankMarks (G.withRankMarks rank power)) := erase.symm ▸ Laws
  have Arith0 : ER.ArithmeticLaws (ER.eraseRankMarks (G.withRankMarks rank power)) names :=
    erase.symm ▸ Arith
  have HN0 : ∀ x, (mapFormula names ER.NNOSyntax.law).sat
      (ER.eraseRankMarks (G.withRankMarks rank power)) x := erase.symm ▸ HN
  have count0 : ({x : G.Node | ER.eraseRankMarks (G.withRankMarks rank power) 7 x (names 10)} :
      Set G.Node).Countable := erase.symm ▸ hcount
  have smallTarget : AuxValid (ER.eraseRankMarks (G.withRankMarks rank power)) ER.SizeSyntax.smallTarget :=
    erase.symm ▸ G.ground_size_smallTarget
  obtain ⟨W,tag⟩ := D2.marked_window_exists Laws0.readout
    (G.ground_rank_marker rank power)
    (G.ground_rank_stage rank power keepRank)
    (G.ground_power_marks rank power keepRank keepPower
      (LargeSeed.movingPowerLabel_exact hδ.le indexCard.le)
      (fun _ _ h => LargeSeed.movingPowerLabel_mem_later hδ.le indexCard.le h)
      (LargeSeed.movingRankLabel_transitive hδ.le indexCard.le))
    (G.ground_protected_reservoir rank power high hullEq
      (fun i => (LargeSeed.movingRankLabel_card_bounds hδ.le indexCard.le i).2))
    (G.ground_protected_power_stable rank power high hullEq
      (fun i => (LargeSeed.movingPowerLabel_card_bounds hδ.le indexCard.le i).2))
  have largeLaw := G.ground_marked_power_large rank power
    (fun i => (LargeSeed.movingPowerLabel_card_bounds hδ.le indexCard.le i).1)
  exact ⟨D0.Upper,D0.Lower,D0.stage_nonempty Laws0.readout 0,D0.stage_countable 0,
    D0.frame Laws0.readout,W,
    D0.frame_twoLevelTheory Laws0 Arith0,D0.frame_choice2 Laws0,
    D0.frame_hasHUNNO HN0 Laws0 count0,W.all_sets_readout.1,W.all_sets_readout.2,
    fun _ hu => D2.all_sets_no_injection_to_hu_in_reduct Laws0.readout W tag largeLaw smallTarget hu⟩

theorem protected_large_window_from_ER (partition : ER.ERPartitionTheorem) :
    HasProtectedLargeWindow :=
  protected_large_window_of_singleER ER.partitionCardinal ER.partitionCardinal_gt_aleph0 partition

end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.protected_large_window_from_ER
