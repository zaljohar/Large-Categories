import MLEST.UniformTopos.FPowerReadoutPinned
import MLEST.UniformTopos.FRankNames

/-! Moving-rank geometry used by the F-naming and pair markers. -/
noncomputable section
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.Reference.StageQuery MLEST.Reference.NativeInduction
open MLEST.CompositionArithmetic MLEST.Feferman
open MLEST.UniformTopos.FRankNames MLEST.UniformTopos.FWindow
open AuxLaw (atom)

variable {X : Type}

structure SliceGeometry (m : Membership X) (c : X) : Prop where
  transitive : Trans m c
  selfFree : ¬ m 1 c c
  pairs : PairClosed m (fun x => m 1 x c)

def geometrySource : MLEST.Formula Unit :=
  .ex 40 <| .conj (.eq (.var 40) (.par ())) <|
    .conj (transQ 40) <| .conj (.neg (memQ 40 40)) <|
    .all 0 <| .all 1 <| .all 2 <|
      .impl (memQ 0 40) <| .impl (memQ 1 40) <|
        .impl (pairSlot 0 1 2) (memQ 2 40)

theorem geometrySource_low : geometrySource.belowLevel 2 := by
  simp [geometrySource,transQ,memQ,pairSlot,singletonSlot,doubletonSlot,memSlot,
    eqSlot,MLEST.Formula.belowLevel]

theorem geometrySource_read (m : Membership X) (c x : X) :
    (mapFormula (fun _ => c) geometrySource).sat m x ↔ SliceGeometry m c := by
  simp only [geometrySource,transQ,memQ,pairSlot,singletonSlot,doubletonSlot,memSlot,
    eqSlot,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put]
  constructor
  · rintro ⟨q,rfl,trans,self,pairs⟩
    exact ⟨trans,self,pairs⟩
  · intro h
    exact ⟨c,rfl,h.transitive,h.selfFree,h.pairs⟩

def geometryLaw : MLEST.Formula (PairParams Unit) :=
  .impl (.mem 14 (stageParam true) (objectParam ()))
    (.impl (.mem 5 (stageParam false) (objectParam ())) (allAt false geometrySource))

theorem geometryLaw_low : geometryLaw.belowLevel 104 := by
  simp [geometryLaw,allAt,MLEST.Formula.belowLevel,atStage_low]

def lowerSupportLaw : MLEST.Formula Empty :=
  .all 0 <| .all 1 <| .all 2 <| .all 3 <| .all 4 <|
    .impl (atom 14 0 1) <| .impl (atom 15 0 2) <|
      .impl (atom 7 3 2) <| .impl (atom 7 4 3) (atom 7 4 1)

theorem lowerSupportLaw_low : lowerSupportLaw.belowLevel 16 := by
  simp [lowerSupportLaw,atom,MLEST.Formula.belowLevel]

theorem lowerSupportLaw_read [Nonempty X] (r : Membership X) :
    AuxValid r lowerSupportLaw ↔
      ∀ i c p a x, r 14 i c → r 15 i p → r 7 a p → r 7 x a → r 7 x c := by
  constructor
  · intro h
    simpa [lowerSupportLaw,atom,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [lowerSupportLaw,atom,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

section Ground

open Cardinal

variable {I : Type} [Nonempty X] [LinearOrder I]
variable {m : Membership X} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) (rank power : I → X)

theorem _root_.MLEST.HUInfinity.LargeArrayData.ground_geometry
    (geometry : ∀ i, SliceGeometry m (rank i)) :
    SchemaValid (G.withRankMarks rank power) geometryLaw := by
  let r := G.withRankMarks rank power
  intro ρ w
  change r 14 (ρ (.inl true)) (ρ (.inr ())) →
    r 5 (ρ (.inl false)) (ρ (.inr ())) →
    ∀ x, r 5 (ρ (.inl false)) x →
      (mapFormula ρ (atStage false geometrySource)).eval r (put w 0 x)
  rintro ⟨i,_,hc⟩ guard x hx
  obtain ⟨k,y,hk,hy⟩ := G.stage_view (show G.auxiliaryMembership 5 (ρ (.inl false)) x from hx)
  subst x
  rw [hk,hc] at guard
  let c : G.Stage k := ⟨rank i,guard⟩
  apply (atStage_correct false geometrySource geometrySource_low (G.first k) r (G.atNode k)
    (G.atNode_injective k) (fun _ => c) ρ (fun _ => hc)
    (fun z => by rw [hk]; exact G.atNode_guard k z) (G.atNode_mem k) _ y (by simp [put,LargeArrayData.atNode])).mpr
  let p := mapFormula (fun _ => c) geometrySource
  apply ((G.stage k).stage_sat p y).mp
  rw [map_comp]
  exact (geometrySource_read m (rank i) y.val).mpr (geometry i)

theorem _root_.MLEST.HUInfinity.LargeArrayData.ground_lower_support
    (exactPower : ∀ i, Rep m 1 (power i) (fun a => Sub m 1 a (rank i))) :
    AuxValid (G.withRankMarks rank power) lowerSupportLaw := by
  apply (lowerSupportLaw_read _).mpr
  rintro _ _ _ a x ⟨i,rfl,rfl⟩ ⟨j,h,rfl⟩ ha hx
  have hij := G.indexNode_inj h
  subst j
  cases a with
  | inr _ => simp [LargeArrayData.withRankMarks,LargeArrayData.auxiliaryMembership,
      LargeArrayData.labelNode] at ha
  | inl a =>
    cases a with
    | index _ | code _ => exact False.elim ha
    | label a =>
      cases x with
      | inr _ => simp [LargeArrayData.withRankMarks,LargeArrayData.auxiliaryMembership] at hx
      | inl x =>
        cases x with
        | index _ | code _ => exact False.elim hx
        | label x => exact (exactPower i a).mp ha x hx

end Ground

namespace CountableDiagram

variable [Nonempty X] {m : Membership X} {names : Nat → X}
variable (D : CountableDiagram m names)

theorem slice_geometry (H : SchemaValid m geometryLaw)
    (i origin : Int) (c : D.Stage i) (tag : D.r 14 (D.c origin) c.val) : SliceGeometry (D.first i) c := by
  let ρ : PairParams Unit → D.B := Sum.elim (fun b => D.c (if b then origin else i)) (fun _ => c.val)
  have read := (D.transfer_schema geometryLaw 104 geometryLaw_low).mp H ρ (fun _ => c.val)
  have source : (mapFormula ρ (atStage false geometrySource)).eval D.r
      (put (fun _ => c.val) 0 c.val) := read tag c.property c.val c.property
  have h := (atStage_correct false geometrySource geometrySource_low (D.first i) D.r
    Subtype.val Subtype.val_injective (fun _ => c) ρ (fun _ => rfl)
    (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩)
    (fun _ _ => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩) _ c (by simp [put])).mp source
  exact (geometrySource_read (D.first i) c c).mp h

theorem rank_window_geometry (L : ReadoutLaws (eraseRankMarks m))
    (rank : AuxValid m rankMarkerLaw) (typed : AuxValid m rankStageLaw)
    (chain : AuxValid m rankChainLaw) (powerLaw : AuxValid m powerMarkerLaws)
    (geometry : SchemaValid m geometryLaw) (rawSupport : AuxValid m lowerSupportLaw)
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (tag : D.r 15 (D.c (-2)) W.lowerPower.val)
    (pinned : W.upper = D.rankMarkerAt rank typed 0) :
    ∃ c middle : D.Upper,
      SliceGeometry (D.evenStages.eraseMarks.frame L).membership W.upper ∧
      SliceGeometry (D.evenStages.eraseMarks.frame L).membership c ∧
      SliceGeometry (D.evenStages.eraseMarks.frame L).membership middle ∧
      (D.evenStages.eraseMarks.frame L).membership 1 c middle ∧
      (∀ a, W.IsSet a → Sub (D.evenStages.eraseMarks.frame L).membership 1 a c) ∧
      (∀ a, W.IsSet a → (D.evenStages.eraseMarks.frame L).membership 1 a middle) ∧
      middle.val = D.rankMarker rank (-1) ∧
      c = (D.evenStages.eraseMarks.frame L).inc ((D.evenStages.eraseMarks.frame L).j W.upper) := by
  let F := D.evenStages.eraseMarks.frame L
  let c : D.Upper := F.inc (F.j W.upper)
  let mid : D.Upper := D.eraseMarks.inc L (-1) 0 (by decide) (D.rankMarkerAt rank typed (-1))
  have cVal : c.val = D.rankMarker rank (-2) := by
    change D.j (D.j W.upper.val) = _
    rw [pinned]
    change D.j (D.j (D.rankMarker rank 0)) = _
    rw [D.rankMarker_shift,D.rankMarker_shift]
    rfl
  have cMark : D.r 14 (D.c (-2)) c.val := (D.rankMarker_read rank (-2) _).mpr cVal
  have uMark : D.r 14 (D.c 0) W.upper.val := (D.rankMarker_read rank 0 _).mpr
    (congrArg Subtype.val pinned)
  have toFrame (d : D.Upper) (origin : Int) (tag : D.r 14 (D.c origin) d.val) :
      SliceGeometry F.membership d := by
    have h := D.slice_geometry geometry 0 origin d tag
    have he (x y : D.Upper) : F.membership 1 x y ↔ D.first 0 1 x y := F.mem1 x y
    refine ⟨fun x y hx hy => (he _ _).mpr (h.transitive x y ((he _ _).mp hx) ((he _ _).mp hy)),
      fun hmem => h.selfFree ((he _ _).mp hmem),?_⟩
    intro x y p hx hy pair
    have pair' : Pair1 (D.first 0) x y p := by
      obtain ⟨s,t,hs,ht,H⟩ := pair
      exact ⟨s,t,fun z => (he _ _).symm.trans (hs z),
        fun z => (he _ _).symm.trans (ht z),fun z => (he _ _).symm.trans (H z)⟩
    exact (he _ _).mpr (h.pairs x y p ((he _ _).mp hx) ((he _ _).mp hy) pair')
  let : Nonempty D.B := D.inhabited
  have midMark : D.r 14 (D.c (-1)) mid.val := (D.rankMarker_read rank (-1) _).mpr rfl
  refine ⟨c,mid,toFrame W.upper 0 uMark,toFrame c (-2) cMark,toFrame mid (-1) midMark,
    ?_,?_,?_,rfl,rfl⟩
  · apply (F.mem1 _ _).mpr
    exact ⟨rfl,cVal.symm ▸ D.rankMarker_ordered rank chain (i := -2) (k := -1) (by decide)⟩
  · intro a ha x hx
    have transferred := (lowerSupportLaw_read D.r).mp
      ((D.transfer _ _ lowerSupportLaw_low).mp rawSupport)
    exact (F.mem1 _ _).mpr ⟨rfl,transferred _ _ _ _ _ cMark tag ha.2 ((F.mem1 _ _).mp hx).2⟩
  · intro a ha
    have read := (powerMarkerLaws_correct D.r).mp
      ((D.transfer _ _ powerMarkerLaws_low).mp powerLaw)
    obtain ⟨b,eq,_⟩ := (W.stablePower a).mp ha
    have hs : D.r 5 (D.c (-1)) a.val := by
      rw [eq]
      exact D.eraseMarks.nested L (-2) (-1) (by decide) b.property
    exact (F.mem1 _ _).mpr ⟨rfl,read.insideLater _ _ _ _ _ (D.ordered (-2) (-1) (by decide))
      tag ((D.rankMarker_read rank (-1) _).mpr rfl) hs ha.2⟩

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.LargeArrayData.ground_geometry
#print axioms MLEST.HUInfinity.ER.CountableDiagram.rank_window_geometry
