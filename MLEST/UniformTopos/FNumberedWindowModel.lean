import MLEST.UniformTopos.FWindowModel
import MLEST.UniformTopos.FBlockOrder
import MLEST.UniformTopos.FNumericReadout
import MLEST.UniformTopos.FNumberedGroundBridge
import MLEST.UniformTopos.FWindowGeometry
import MLEST.UniformTopos.FWindowCategory
import MLEST.UniformTopos.FNumberAdmission
import MLEST.UniformTopos.FCantor
import MLEST.UniformTopos.FSizeComparison
import MLEST.UniformTopos.FStratifiedReadout

/-! The large interpreted all-sets object and the genuine F-naming cut
on one concrete Erdős–Rado shifted frame. -/
namespace MLEST.HUInfinity

open MLEST.Reference MLEST.CompositionArithmetic MLEST.Feferman Cardinal
open MLEST.UniformTopos MLEST.UniformTopos.FWindow MLEST.UniformTopos.FRankNames
open MLEST.UniformTopos.FNumberedHistory
open MLEST.UniformTopos.FFiniteLimits MLEST.UniformTopos.FExponentials
open MLEST.UniformTopos.FStratifiedReadout
open ER

def HasNumberedLargeWindow : Prop :=
  ∃ (A B : Type) (_ : Nonempty A) (_ : Countable A) (F : ShiftFrame A B)
    (W : RankWindow F) (cut : NumberedFWindow F W) (theory : TwoLevelTheory F.membership),
      ChoiceAt F.membership 2 ∧ HasHUNNO F.membership ∧
      OrdinaryETCS (GraphLaws.ofTwoLevel theory) cut.Admitted ∧
      HasStratifiedRank W cut.marker ∧
      cut.Admitted W.allSets ∧ Rep F.membership 2 W.allSets W.IsSet ∧
      Rep F.membership 2 W.allSets (fun a => Sub F.membership 2 a W.universal) ∧
      ¬ cut.Admitted W.universal ∧
      (∀ a, cut.Admitted a → ∃ e, cut.Admitted e ∧
        ¬ RepresentedInjection F.membership e a) ∧
      ∀ a, HU F.membership a →
        RepresentedInjection F.membership a W.allSets ∧
          ¬ RepresentedInjection F.membership W.allSets a

private theorem natObj_low_transfer {A : Type} {r m : Membership A} (h : m 1 = r 1)
    {x : A} (hx : NatObj r x) : NatObj m x := by
  simpa only [NatObj,Ord,Sub,Trans,Zero,Succ,h] using hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem numbered_large_window_of_singleER (δ : Cardinal.{0}) (hδ : aleph0 < δ)
    (partition : ER.SingleER δ.ord.ToType) : HasNumberedLargeWindow := by
  classical
  let I := BlockIndex δ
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
  have indexCard : #I = δ := blockIndex_card hδ.le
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
    (blockIndex_nonempty (Cardinal.aleph0_pos.trans hδ))
  let baseNames := withNNONames (G.fixedArithmeticNames N hδ i₀)
    (G.labelNode n) (G.labelNode z) (G.labelNode s)
  let names := withNumeralNames baseNames (G.labelNode ∘ N.label)
  have nameN : names 10 = G.labelNode n := by simp [names,withNumeralNames,baseNames,withNNONames]
  have nameZ : names 11 = G.labelNode z := by simp [names,withNumeralNames,baseNames,withNNONames]
  have nameS : names 12 = G.labelNode s := by simp [names,withNumeralNames,baseNames,withNNONames]
  have nameNum (k : Nat) : names (numeralSlot k) = G.labelNode (N.label k) := by
    simp [names]
  have nameInjective : Function.Injective (names ∘ numeralSlot) := by
    intro i j h
    change names (numeralSlot i) = names (numeralSlot j) at h
    rw [nameNum,nameNum] at h
    exact N.inj (LargeArrayData.Atom.label.inj (Sum.inl.inj h))
  have hnames : ∀ i, ER.ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (G.stageNumerals N hδ i) (G.arithmetic_seeds N hδ i) := by
    intro i
    rw [withNumeralNames_stageVal,withNNONames_stageVal]
    exact G.fixedArithmeticNames_tuple N hδ i₀ i
  have Arith := G.arithmeticLaws_of_tuple (G.stageNumerals N hδ)
    (G.arithmetic_seeds N hδ) (G.stage_finite_sets hδ.le) names hnames
    (LargeSeed.first_PA beta hbeta hcof)
  have HN := G.ground_named_nno n z s hn hz hsucc hs
    (LargeSeed.numbers_transitive beta hbeta) names
    nameN nameZ nameS
  have hcount : ({x : G.Node | G.auxiliaryMembership 7 x (names 10)} : Set G.Node).Countable := by
    rw [nameN]
    exact
      G.label_fiber_countable n (LargeSeed.numbers_fiber_countable beta hbeta)
  let r := G.withRankMarks rank power
  have numeric := G.ground_numbered_laws rank power N hδ.le n
    (LargeSeed.numbers_members beta hbeta) hn names nameN nameNum
  obtain ⟨D,a,_fixed,aNonstandard,aStage,aNumber⟩ :=
    exists_countable_ER_diagram_with_numeric_block_marker partition r G.indexNode G.indexNode_inj
      (fun _ => trivial) (fun _ _ h => h) names numeralSlot 10 nameInjective
      (fun i j => numeric.stage j (G.indexNode i) (G.indexNode i) trivial)
      (fun i => numeric.number i (G.indexNode i₀))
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
  have rankLaw := G.ground_rank_marker rank power
  have stageLaw := G.ground_rank_stage rank power keepRank
  have chainLaw := G.ground_rank_chain rank power
    (fun _ _ h => LargeSeed.movingRankLabel_chain hδ.le indexCard.le h)
  have powerLaw := G.ground_power_marks rank power keepRank keepPower
    (LargeSeed.movingPowerLabel_exact hδ.le indexCard.le)
    (fun _ _ h => LargeSeed.movingPowerLabel_mem_later hδ.le indexCard.le h)
    (LargeSeed.movingRankLabel_transitive hδ.le indexCard.le)
  have boundedLaw := G.ground_protected_reservoir rank power high hullEq
    (fun i => (LargeSeed.movingRankLabel_card_bounds hδ.le indexCard.le i).2)
  have stableLaw := G.ground_protected_power_stable rank power high hullEq
    (fun i => (LargeSeed.movingPowerLabel_card_bounds hδ.le indexCard.le i).2)
  obtain ⟨W,tag,pinned⟩ :=
    D2.marked_window_exists_pinned Laws0.readout rankLaw stageLaw powerLaw boundedLaw stableLaw
  let F := D0.frame Laws0.readout
  have T := D0.frame_twoLevelTheory Laws0 Arith0
  have choice := D0.frame_choice2 Laws0
  have nno := D0.frame_hasHUNNO HN0 Laws0 count0
  have geometry := G.ground_geometry rank power (fun i => ⟨
    LargeSeed.movingRankLabel_transitive hδ.le indexCard.le i,
    (by
      simpa only [LargeSeed.movingNumberedRankLabel_zero hδ.le indexCard.le i] using
        LargeSeed.movingNumberedRankLabel_self_free hδ.le indexCard.le i 0),
    LargeSeed.movingRankLabel_pair_closed hδ.le indexCard.le i⟩)
  obtain ⟨c,mid,upperGeom,lowerGeom,midGeom,lowerInMid,lowSupport,setsInMid,midVal,markerVal⟩ :=
    D.rank_window_geometry Laws0.readout rankLaw stageLaw chainLaw powerLaw geometry
      (G.ground_lower_support rank power (LargeSeed.movingPowerLabel_exact hδ.le indexCard.le))
      W tag pinned
  have GHistory := G.ground_numbered_history rank power n z names nameN nameZ keepRank hn hz
    (fun i j ordered => ⟨LargeSeed.movingHistoryLabel hδ.le indexCard.le hbeta i,
      LargeSeed.movingHistoryLabel_historyAt hδ.le indexCard.le hbeta hcof ordered⟩)
  let k : D.Upper := ⟨a,aStage⟩
  let num := D.namedNumeral numeric 0
  have aNat := D.namedNumber_natural numeric 0 (D0.namedN HN0 0) rfl k aNumber
  have aNon : ¬ ∃ i, num i = k := fun ⟨i,h⟩ =>
    aNonstandard i (congrArg Subtype.val h).symm
  have zeroName : (num 0).val = D.named 11 :=
    (D.namedTransfer (.eq (.par (numeralSlot 0)) (.par 11)) 8 (by trivial)).mp
      (fun _ => (nameNum 0).trans nameZ.symm) (D.c 0)
  have midMark : D.r 14 (D.c (-1)) mid.val := (D.rankMarker_read rankLaw (-1) _).mpr midVal
  have uMark : D.r 14 (D.c 0) W.upper.val := (D.rankMarker_read rankLaw 0 _).mpr
    (congrArg Subtype.val pinned)
  have first (x y : D.Upper) : F.membership 1 x y ↔ D.first 0 1 x y := F.mem1 x y
  have firstEq : F.membership 1 = D.first 0 1 := by
    funext x y
    exact propext (first x y)
  have numZero : Zero F.membership (num 0) := fun y hy =>
    D.namedNumeral_zero numeric 0 y ((first _ _).mp hy)
  have numSucc (i : Nat) : Succ F.membership (num i) (num (i+1)) := fun y =>
    (first _ _).trans ((D.namedNumeral_succ numeric 0 i y).trans
      (or_congr_left (first _ _).symm))
  have aNatF : NatObj F.membership k := natObj_low_transfer firstEq aNat
  obtain ⟨history,run,historyBase,inside,proper⟩ := D.numbered_window_history Laws0.readout W T
    GHistory mid.val midMark uMark num numZero zeroName numSucc
    (D.namedNumeral_in_numbers numeric) k aNumber aNatF aNon
  have hBase : history.label 0 = mid := Subtype.ext historyBase
  have namedSets (a : D.Upper) (ha : W.IsSet a) : StageDomain history.stage a := by
    refine ⟨0,?_⟩
    change F.membership 1 a (history.label 0)
    rw [hBase]
    exact setsInMid a ha
  have markerNamed : StageDomain history.stage c := by
    refine ⟨0,?_⟩
    change F.membership 1 c (history.label 0)
    rw [hBase]
    exact lowerInMid
  have pairClosed : PairClosed F.membership W.Carrier := by
    intro x y p hx hy hp
    exact (F.mem1 _ _).mp (upperGeom.pairs _ _ _ ((F.mem1 _ _).mpr hx) ((F.mem1 _ _).mpr hy) hp)
  let cutoff := W.window_cutoff T run pairClosed inside
  let cut : NumberedFWindow F W := ⟨history,run,cutoff,namedSets,proper,
    history.pair_closed (hBase.symm ▸ midGeom.transitive),c,markerNamed,
    lowerGeom.transitive,lowerGeom.selfFree,lowSupport⟩
  have numberRank := G.ground_number_rank rank power names nameN
    (LargeSeed.number_mem_movingRank hδ.le indexCard.le hbeta)
  have baseMark : D.r 14 (D.c (-1)) (history.label 0).val := by rw [historyBase]; exact midMark
  obtain ⟨numObject,_,actualNNO⟩ := D.named_hu_nno_admitted Laws0 HN0 count0 numberRank W history
    baseMark (inside 0)
  have etcs := cut.ordinary_etcs T choice ⟨_,_,_,
    (cut.admitted_iff _).mpr numObject,actualNNO⟩
  have lowerBound := fun i => (LargeSeed.movingRankLabel_card_bounds hδ.le indexCard.le i).2
  have powerBound := fun i => (LargeSeed.movingPowerLabel_card_bounds hδ.le indexCard.le i).2
  have global := G.ground_globalRank rank power high hullEq keepRank keepPower lowerBound powerBound
    (LargeSeed.movingPowerLabel_exact hδ.le indexCard.le)
  have separate := LabelReadout.concrete_ground_first_separation hδ.le indexCard.le G
  have closed := LabelReadout.concrete_ground_pair_closed hδ.le indexCard.le G
  have algebra := G.ground_globalLabelAlgebra rank power
    (LargeSeed.first_finite_sets beta hbeta hcof)
  have trans := LabelReadout.ground_marked_transitive G rank power
    (LargeSeed.movingRankLabel_transitive hδ.le indexCard.le)
  have stratified : HasStratifiedRank W cut.marker := by
    change HasStratifiedRank W c
    rw [markerVal]
    exact LabelReadout.window_stratified_rank_from_ground D Laws0.readout W global chainLaw
      separate closed algebra trans uMark tag
  have largeLaw := G.ground_marked_power_large rank power
    (fun i => (LargeSeed.movingPowerLabel_card_bounds hδ.le indexCard.le i).1)
  have sizeInj : AuxValid (ER.eraseRankMarks r) ComparisonSyntax.smallIntoLarge :=
    erase.symm ▸ G.ground_small_into_large hδ.le
  exact ⟨D0.Upper,D0.Lower,D0.stage_nonempty Laws0.readout 0,D0.stage_countable 0,F,W,cut,
    T,choice,nno,etcs,stratified,cut.all_sets_admitted,W.all_sets_readout.2,
    NumberedFWindow.all_sets_is_power (W := W),cut.universe_omitted,
    (fun _ ha => cutoff_no_dominating (RankGraphLaws.ofTwoLevel T) cutoff ha),
    fun _ hu => ⟨D2.hu_injects_into_all_sets Laws0.readout W tag largeLaw sizeInj hu,
      D2.all_sets_no_injection_to_hu_in_reduct Laws0.readout W tag largeLaw smallTarget hu⟩⟩

theorem numbered_large_window_from_ER (partition : ER.ERPartitionTheorem) :
    HasNumberedLargeWindow :=
  numbered_large_window_of_singleER ER.partitionCardinal ER.partitionCardinal_gt_aleph0 partition

end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.numbered_large_window_from_ER
