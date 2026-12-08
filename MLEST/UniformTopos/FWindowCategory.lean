import MLEST.UniformTopos.FConstruction
import MLEST.UniformTopos.FETCS

/-! The F-naming axioms and full graph category on a numbered window. -/
namespace MLEST.HUInfinity

open MLEST.CompositionArithmetic MLEST.UniformTopos MLEST.UniformTopos.FRankNames MLEST.UniformTopos.FWindow

/-- The exact first-power cut and a single marker used for both F-values
and primitive pairs. Set labels all have names, while the partial
naming cut omits at least one point of the interpreted carrier. -/
structure NumberedFWindow {A B : Type} (F : ShiftFrame A B) (W : RankWindow F) where
  history : FirstPowerHistory F.membership
  indexed : FirstIndexedHistory F.membership history
  cutoff : CutoffData F.membership W.Carrier history.stage
  namedSets : ∀ a, W.IsSet a → StageDomain history.stage a
  proper : ∃ p, W.Carrier p ∧ ¬ StageDomain history.stage p
  pairClosed : PairClosed F.membership (StageDomain history.stage)
  marker : A
  markerNamed : StageDomain history.stage marker
  markerTransitive : Trans F.membership marker
  markerSelfFree : ¬ F.membership 1 marker marker
  lowerSupport : ∀ a, W.IsSet a → Sub F.membership 1 a marker

namespace NumberedFWindow

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.Feferman
open MLEST.UniformTopos.FRankNames MLEST.UniformTopos.FWindow
open MLEST.UniformTopos.FFiniteLimits MLEST.UniformTopos.FExponentials

variable {A B : Type} {F : ShiftFrame A B} {W : RankWindow F} (C : NumberedFWindow F W)

def Named (x : A) : Prop := StageDomain C.history.stage x

def Admitted (a : A) : Prop := FRankNames.Object F.membership W.Carrier C.Named a

def Names (x y : A) : Prop := TaggedF F.membership C.Named C.marker x y

def InterpretedPair (x y p : A) : Prop := TaggedPair F.membership C.marker x y p

theorem admitted_iff (a : A) :
    C.Admitted a ↔ W.IsSet a ∧ ∀ x, F.membership 2 x a → C.Named x :=
  and_congr (W.sethood_iff_support a).symm Iff.rfl

theorem all_sets_admitted : C.Admitted W.allSets :=
  (W.all_sets_in_cut C.namedSets).1

/-- The all-sets object is precisely the interpreted power of its
own universal set, with every represented subset as a point. -/
theorem all_sets_is_power : Rep F.membership 2 W.allSets (fun a => Sub F.membership 2 a W.universal) := by
  intro a
  refine (W.all_sets_readout.2 a).trans ((W.sethood_iff_support a).trans ?_)
  have read := RankWindow.first_extension_readout (F := F) W.upper
  exact ⟨fun h x hx => (read x).mpr (h x hx),fun h x hx => (read x).mp (h x hx)⟩

theorem universe_omitted : ¬ C.Admitted W.universal := by
  obtain ⟨p,hp,hnot⟩ := C.proper
  intro h
  exact W.universal_not_object hp hnot ((C.admitted_iff W.universal).mp h)

theorem interpreted_extensionality (T : TwoLevelTheory F.membership) {a b : A}
    (ha : W.IsSet a) (hb : W.IsSet b)
    (same : ∀ x, W.Carrier x → (W.InterpretedMem x a ↔ W.InterpretedMem x b)) : a = b := by
  apply T.at2.ext
  intro x
  constructor
  · intro h
    exact ((same x ((W.sethood_iff_support a).mp ha x h)).mp ⟨ha,h⟩).2
  · intro h
    exact ((same x ((W.sethood_iff_support b).mp hb x h)).mpr ⟨hb,h⟩).2

theorem singleton_universe_admitted (T : TwoLevelTheory F.membership) :
    ∃ s, C.Admitted s ∧ (∀ x, W.InterpretedMem x s ↔ x = W.universal) := by
  have universalSet := W.universal_readout.1
  obtain ⟨s,hs,read⟩ := W.interpreted_singleton T.at2.comp (W.sets_inside universalSet)
  refine ⟨s,(C.admitted_iff s).mpr ⟨hs,?_⟩,read⟩
  intro x hx
  exact ((read x).mp ⟨hs,hx⟩).symm ▸ C.namedSets _ universalSet

theorem names1 (T : TwoLevelTheory F.membership) {x y u v : A}
    (h : C.Names x u) (g : C.Names y v) : x = y ↔ u = v :=
  tagged_f_equality T.ext1 h g

theorem names2 {x y : A} (h : C.Names x y) :
    ¬ W.IsSet y ∧ ∀ z, ¬ W.InterpretedMem z y :=
  tagged_f_atom C.markerTransitive C.lowerSupport C.markerSelfFree h

theorem names3 (T : TwoLevelTheory F.membership) {a : A} (ha : W.IsSet a) :
    ∃ y, C.Names a y :=
  tagged_f_names_set T.finite1 C.namedSets ha

theorem names4 (T : TwoLevelTheory F.membership) {x y u v p : A}
    (h : C.Names x u) (g : C.Names y v) (hp : C.InterpretedPair u v p) :
    ∃ z, C.Names p z :=
  tagged_f_names_pair T.finite1 C.pairClosed C.markerNamed C.markerNamed h g hp

theorem pair_atom {x y p : A} (h : C.InterpretedPair x y p) :
    ¬ W.IsSet p ∧ ∀ z, ¬ W.InterpretedMem z p :=
  tagged_pair_atom C.markerTransitive C.lowerSupport C.markerSelfFree h

theorem marker_inside : W.Carrier C.marker := by
  obtain ⟨i,hi⟩ := C.markerNamed
  exact C.cutoff.inside i _ hi

theorem local_f_pr (T : TwoLevelTheory F.membership) {a : A} (ha : C.Admitted a) :
    (∃ g, W.IsSet g ∧ TaggedRelCode F.membership C.marker g
      (fun x y => F.membership 2 x a ∧ C.Names x y)) ∧
    ∃ e r, W.IsSet e ∧ W.IsSet r ∧
      TaggedPowerIncidence F.membership W.Carrier C.Named C.marker a e r :=
  W.interpreted_lf_pr T C.cutoff C.marker_inside C.marker_inside ha

theorem exact_graph_admitted {a b g : A} (ha : C.Admitted a) (hb : C.Admitted b)
    (G : MapOn F.membership g a b) : C.Admitted g := by
  constructor
  · exact (W.sethood_iff_support g).mp (W.represented_map_is_interpreted_set C.cutoff.pairClosed
      ((C.admitted_iff a).mp ha).1 ((C.admitted_iff b).mp hb).1 G)
  · intro p hp
    obtain ⟨x,y,pair,hx,hy⟩ := G.1 p hp
    exact C.pairClosed x y p (ha.2 x hx) (hb.2 y hy) pair

theorem all_graph_names (T : TwoLevelTheory F.membership) :
    NamedPowers F.membership C.Admitted := by
  intro a ha
  obtain ⟨e,r,P⟩ := cutoff_pr (RankGraphLaws.ofTwoLevel T) C.cutoff ha
  exact ⟨e,r,P.object,P.names⟩

theorem two_distinct_named (T : TwoLevelTheory F.membership) :
    ∃ x y, C.Named x ∧ C.Named y ∧ x ≠ y := by
  obtain ⟨p,hp⟩ := exists_pair T.finite1 C.marker C.marker
  have hnp := C.pairClosed _ _ _ C.markerNamed C.markerNamed hp
  have hneq : p ≠ C.marker := by
    apply marked_first_pair_not_set (isSet := fun x => x = C.marker) C.markerTransitive
      (by rintro a rfl x hx; exact hx) C.markerSelfFree hp
  exact ⟨C.marker,p,C.markerNamed,hnp,hneq.symm⟩

theorem ordinary_etcs (T : TwoLevelTheory F.membership) (choice : ChoiceAt F.membership 2)
    (numbers : ∃ n z s, C.Admitted n ∧ NNOAt F.membership n z s) :
    OrdinaryETCS (GraphLaws.ofTwoLevel T) C.Admitted := by
  let P := fun x => W.Carrier x ∧ C.Named x
  have heq : (fun a => ∀ x, F.membership 2 x a → P x) = C.Admitted := by
    funext a
    apply propext
    exact ⟨fun h => ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩,
      fun h p hp => ⟨h.1 p hp,h.2 p hp⟩⟩
  obtain ⟨x,y,hx,hy,hne⟩ := C.two_distinct_named T
  have bound {a} (ha : C.Named a) : W.Carrier a := by
    obtain ⟨i,hi⟩ := ha
    exact C.cutoff.inside i _ hi
  have distinct : ∃ a b, P a ∧ P b ∧ a ≠ b := ⟨x,y,⟨bound hx,hx⟩,⟨bound hy,hy⟩,hne⟩
  have pairClosed : PairClosed F.membership P := fun a b p ha hb pair =>
    ⟨C.cutoff.pairClosed a b p ha.1 hb.1 pair,C.pairClosed a b p ha.2 hb.2 pair⟩
  rw [← heq]
  apply ordinary_etcs_on_points T choice distinct pairClosed
  · rw [heq]
    exact C.all_graph_names T
  · obtain ⟨n,z,s,hn,hN⟩ := numbers
    exact ⟨n,z,s,fun p hp => ⟨hn.1 p hp,hn.2 p hp⟩,hN⟩

end NumberedFWindow
end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.NumberedFWindow.all_sets_admitted
#print axioms MLEST.HUInfinity.NumberedFWindow.all_sets_is_power
#print axioms MLEST.HUInfinity.NumberedFWindow.universe_omitted
#print axioms MLEST.HUInfinity.NumberedFWindow.interpreted_extensionality
#print axioms MLEST.HUInfinity.NumberedFWindow.singleton_universe_admitted
#print axioms MLEST.HUInfinity.NumberedFWindow.exact_graph_admitted
#print axioms MLEST.HUInfinity.NumberedFWindow.local_f_pr
#print axioms MLEST.HUInfinity.NumberedFWindow.ordinary_etcs
