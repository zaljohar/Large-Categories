import MLEST.UniformTopos.FNumberedWindowModel

/-! Independent statement of the agreed two-level construction.
The ground construction discharges the specification. -/
namespace MLEST.HUInfinity

open MLEST.CompositionArithmetic MLEST.Feferman
open MLEST.UniformTopos
open MLEST.UniformTopos.FWindow
open MLEST.UniformTopos.FFiniteLimits
open MLEST.UniformTopos.FExponentials
open MLEST.UniformTopos.FStratifiedReadout

theorem f_topos_two_level_from_ER (partition : ER.ERPartitionTheorem) :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Countable A) (F : ShiftFrame A B)
      (W : RankWindow F) (N : NumberedFWindow F W) (T : TwoLevelTheory F.membership),
      ChoiceAt F.membership 2 ∧ HasHUNNO F.membership ∧
      OrdinaryETCS (GraphLaws.ofTwoLevel T) N.Admitted ∧ HasStratifiedRank W N.marker ∧
      N.Admitted W.allSets ∧
      Rep F.membership 2 W.allSets W.IsSet ∧
      Rep F.membership 2 W.allSets (fun a => Sub F.membership 2 a W.universal) ∧
      ¬ N.Admitted W.universal ∧
      (∀ X, N.Admitted X → ∃ Y, N.Admitted Y ∧ ¬ RepresentedInjection F.membership Y X) ∧
      ∀ S, HU F.membership S → RepresentedInjection F.membership S W.allSets ∧
        ¬ RepresentedInjection F.membership W.allSets S :=
  numbered_large_window_of_singleER ER.partitionCardinal ER.partitionCardinal_gt_aleph0 partition

end MLEST.HUInfinity
