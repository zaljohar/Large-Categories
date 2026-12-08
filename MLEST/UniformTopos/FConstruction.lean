import MLEST.UniformTopos.FWindow
import MLEST.UniformTopos.FRankNames
import MLEST.UniformTopos.FExponentials
import MLEST.UniformTopos.FSize

/-! The categorical part of the shifted-rank construction. This
checkpoint keeps the rank window and power history explicit. -/
namespace MLEST.UniformTopos.FWindow.RankWindow

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.UniformTopos.FRankNames
open MLEST.HUInfinity (ProductOn)

variable {A B : Type} {F : ShiftFrame A B} (W : RankWindow F)

/-- The preserved first extension supplies the hypotheses of the
numbered-history cutoff. -/
theorem window_cutoff (T : TwoLevelTheory F.membership)
    {history : FirstPowerHistory F.membership}
    (run : FirstIndexedHistory F.membership history)
    (closed : PairClosed F.membership W.Carrier)
    (inside : ∀ n x, history.stage n x → W.Carrier x) :
    CutoffData F.membership W.Carrier history.stage := by
  apply cutoff_of_numbered_history (RankInductionLaws.ofTwoLevel T) T.finite1 run closed inside
  intro a ha
  obtain ⟨b,B⟩ := W.first_representative ((W.sethood_iff_support a).mpr ha.1)
  exact ⟨b,fun x => (F.mem1 x b).trans (B x)⟩

theorem all_sets_in_cut {stage : Nat → A → Prop}
    (allNamed : ∀ x, W.IsSet x → StageDomain stage x) :
    FRankNames.Object F.membership W.Carrier (StageDomain stage) W.allSets ∧
      Rep F.membership 2 W.allSets W.IsSet := by
  have ⟨set,read⟩ := W.all_sets_readout
  exact ⟨⟨(W.sethood_iff_support _).mp set,fun x h => allNamed x ((read x).mp h)⟩,read⟩

/-- The local graph and subset names are actual interpreted sets on
this window, using the atomic interpreted pair representation. -/
theorem interpreted_lf_pr (T : TwoLevelTheory F.membership)
    {stage : Nat → A → Prop} (cut : CutoffData F.membership W.Carrier stage)
    {a tag marker : A} (ht : W.Carrier tag) (hm : W.Carrier marker)
    (ha : FRankNames.Object F.membership W.Carrier (StageDomain stage) a) :
    (∃ g, W.IsSet g ∧ TaggedRelCode F.membership marker g
      (fun x y => F.membership 2 x a ∧ TaggedF F.membership (StageDomain stage) tag x y)) ∧
    ∃ e r, W.IsSet e ∧ W.IsSet r ∧
      TaggedPowerIncidence F.membership W.Carrier (StageDomain stage) marker a e r := by
  let G := RankGraphLaws.ofTwoLevel T
  obtain ⟨g,hg,code⟩ := supported_lf_tagged G cut.pairClosed ht hm ha
  obtain ⟨e,r,P⟩ := cutoff_pr G cut ha
  obtain ⟨r',R⟩ := power_incidence_tagged G cut.pairClosed hm ha P
  exact ⟨⟨g,(W.sethood_iff_support g).mpr hg,code⟩,
    ⟨e,r',(W.sethood_iff_support e).mpr P.object.1,
      (W.sethood_iff_support r').mpr R.supported,R⟩⟩

/-- The honest grade-two exponential uses all represented graphs
between admitted sets, with no uniformity restriction. -/
theorem window_exponential (T : TwoLevelTheory F.membership)
    {stage : Nat → A → Prop} (cut : CutoffData F.membership W.Carrier stage)
    (closed : PairClosed F.membership (StageDomain stage)) {a b : A}
    (ha : FRankNames.Object F.membership W.Carrier (StageDomain stage) a)
    (hb : FRankNames.Object F.membership W.Carrier (StageDomain stage) b) :
    ∃ e p ev, FRankNames.Object F.membership W.Carrier (StageDomain stage) e ∧
      FRankNames.Object F.membership W.Carrier (StageDomain stage) p ∧
      FExponentials.ExponentialOn F.membership a b e p ev := by
  apply FExponentials.admitted_exponential (FExponentials.GraphLaws.ofTwoLevel T)
    (admitted := FRankNames.Object F.membership W.Carrier (StageDomain stage))
    (fun _ _ h sub => object_of_subset h sub) ?_ ?_ ha hb
  · intro p a b ha hb product
    have member (q : A) (hq : F.membership 2 q p) :=
      (product q).mp hq
    refine ⟨?_,?_⟩
    · intro q hq
      obtain ⟨x,y,pair,hx,hy⟩ := member q hq
      exact cut.pairClosed x y q (ha.1 x hx) (hb.1 y hy) pair
    · intro q hq
      obtain ⟨x,y,pair,hx,hy⟩ := member q hq
      exact closed x y q (ha.2 x hx) (hb.2 y hy) pair
  · intro p hp
    obtain ⟨e,r,P⟩ := cutoff_pr (RankGraphLaws.ofTwoLevel T) cut hp
    exact ⟨e,r,P.object,P.names⟩

end MLEST.UniformTopos.FWindow.RankWindow

#print axioms MLEST.UniformTopos.FWindow.RankWindow.window_cutoff
#print axioms MLEST.UniformTopos.FWindow.RankWindow.all_sets_in_cut
#print axioms MLEST.UniformTopos.FWindow.RankWindow.interpreted_lf_pr
#print axioms MLEST.UniformTopos.FWindow.RankWindow.window_exponential
