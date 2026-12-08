import MLEST.UniformTopos.FRankGround

/-! The moving rank and power markers preserve the exact power test and
its inclusion into later ranks. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic
open AuxLaw (atom)

variable {A : Type}

def powerMarkerLaws : Formula Empty :=
  .conj
    (.all 0 (.impl (atom 1 0 0) (.ex 1 (.conj (atom 15 0 1) (atom 5 0 1)))))
    (.conj
      (.all 0 <| .all 1 <| .all 2 <| .all 3 <|
        .impl (atom 14 0 1) <| .impl (atom 15 0 2) <| .impl (atom 5 0 3) <|
          .iff (atom 7 3 2) (.all 4 (.impl (atom 5 0 4) (.impl (atom 7 4 3) (atom 7 4 1)))))
      (.all 0 <| .all 1 <| .all 2 <| .all 3 <| .all 4 <|
        .impl (atom 4 0 1) <| .impl (atom 15 0 2) <| .impl (atom 14 1 3) <|
          .impl (atom 5 1 4) <| .impl (atom 7 4 2) (atom 7 4 3)))

structure PowerMarkerFacts (r : Membership A) : Prop where
  existsPower : ∀ i, r 1 i i → ∃ p, r 15 i p ∧ r 5 i p
  exactPower : ∀ i c p x, r 14 i c → r 15 i p → r 5 i x →
    (r 7 x p ↔ ∀ y, r 5 i y → r 7 y x → r 7 y c)
  insideLater : ∀ i k p u x, r 4 i k → r 15 i p → r 14 k u →
    r 5 k x → r 7 x p → r 7 x u

theorem powerMarkerLaws_low : powerMarkerLaws.belowLevel 16 := by
  simp [powerMarkerLaws,atom,Formula.belowLevel]

theorem powerMarkerLaws_correct [Nonempty A] (m : Membership A) :
    AuxValid m powerMarkerLaws ↔ PowerMarkerFacts m := by
  constructor
  · intro h
    have read := h (Classical.choice inferInstance)
    simp [powerMarkerLaws,atom,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] at read
    exact ⟨read.1,read.2.1,read.2.2⟩
  · intro h _
    simpa [powerMarkerLaws,atom,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] using
      (And.intro h.existsPower (And.intro h.exactPower h.insideLater))

theorem _root_.MLEST.HUInfinity.LargeArrayData.ground_power_marks
    [Nonempty A] {I : Type} [LinearOrder I] {m : Membership A} {κ δ : Cardinal.{0}}
    (G : LargeArrayData I m κ δ) (rank power : I → A)
    (keepRank : ∀ i, rank i ∈ (G.stage i).hull)
    (keepPower : ∀ i, power i ∈ (G.stage i).hull)
    (isPower : ∀ i, Rep m 1 (power i) (fun a => Sub m 1 a (rank i)))
    (orderedPower : ∀ i k, i < k → m 1 (power i) (rank k))
    (trans : ∀ i, Trans m (rank i)) :
    AuxValid (G.withRankMarks rank power) powerMarkerLaws := by
  apply (powerMarkerLaws_correct _).mpr
  constructor
  · intro x h
    obtain ⟨i,rfl⟩ := G.index_view
      (show G.auxiliaryMembership 1 x x from h)
    exact ⟨G.labelNode (power i),⟨i,rfl,rfl⟩,keepPower i⟩
  · rintro _ _ _ x ⟨i,rfl,rfl⟩ ⟨j,eq,rfl⟩ h
    have ji := G.indexNode_inj eq
    subst j
    obtain ⟨a,rfl⟩ := G.atNode_view (show G.auxiliaryMembership 5 (G.indexNode i) x from h)
    let c : G.Stage i := ⟨rank i,keepRank i⟩
    have subTest : (∀ y : G.Node, G.withRankMarks rank power 5 (G.indexNode i) y →
        G.withRankMarks rank power 7 y (G.atNode i a) →
        G.withRankMarks rank power 7 y (G.labelNode (rank i))) ↔
        Sub (stageMembership (G.stage i)) 1 a c := by
      constructor
      · intro H y hy
        exact H (G.atNode i y) y.property hy
      · intro H y hy hya
        obtain ⟨z,rfl⟩ := G.atNode_view (show G.auxiliaryMembership 5 (G.indexNode i) y from hy)
        exact H z hya
    exact (isPower i a.val).trans
      (((G.stage i).reflects_first_subset a c).symm.trans subTest.symm)
  · rintro _ _ _ _ x lt ⟨i,rfl,rfl⟩ ⟨k,rfl,rfl⟩ hx hmem
    obtain ⟨y,rfl⟩ := G.atNode_view (show G.auxiliaryMembership 5 (G.indexNode k) x from hx)
    exact trans k y.val (power i) hmem (orderedPower i k lt)

namespace CountableDiagram

open MLEST.UniformTopos.FWindow

variable [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names)

/-- On the even-stage reduct, the transferred markers supply the exact
power and support fields of the protected window. -/
theorem marked_window_exists (L : ReadoutLaws (eraseRankMarks m))
    (rank : AuxValid m rankMarkerLaw) (typed : AuxValid m rankStageLaw)
    (power : AuxValid m powerMarkerLaws) (bounded : AuxValid m protectedReservoirLaw)
    (stable : AuxValid m protectedPowerStabilityLaw) :
    ∃ W : RankWindow (D.eraseMarks.frame L),
      D.r 15 (D.c (-1)) W.lowerPower.val := by
  let : Nonempty D.B := D.inhabited
  let D0 := D.eraseMarks
  let u : D0.Upper := D.rankMarkerAt rank typed 0
  have read := (powerMarkerLaws_correct D.r).mp
    ((D.transfer _ _ powerMarkerLaws_low).mp power)
  obtain ⟨p,hp,ptime⟩ := read.existsPower (D.c (-1)) (D.sort (-1))
  let pl : D0.Lower := ⟨p,ptime⟩
  have uMark : D.r 14 (D.c 0) u.val := (D.rankMarker_read rank 0 u.val).mpr rfl
  have shifted := (D.preserves 14 (D.c 0) u.val (by decide)).mp uMark
  rw [D.shift 0] at shifted
  have cMark : D.r 14 (D.c (-1)) ((D0.frame L).j u).val := shifted
  have exactPower : Rep (D0.frame L).firstB 1 pl
      (fun x => Sub (D0.frame L).firstB 1 x ((D0.frame L).j u)) := by
    intro x
    have raw := read.exactPower (D.c (-1)) ((D0.frame L).j u).val p x.val
      cMark hp x.property
    constructor
    · intro hx y hy
      exact ⟨rfl,raw.mp hx.2 y.val y.property hy.2⟩
    · intro hx
      refine ⟨rfl,raw.mpr ?_⟩
      intro y hy hm
      exact (hx ⟨y,hy⟩ ⟨rfl,hm⟩).2
  have inside : Sub (D0.frame L).firstA 1 ((D0.frame L).inc pl) u := by
    intro x hx
    exact ⟨rfl,read.insideLater _ _ _ _ _ (D.ordered (-1) 0 (by decide))
      hp uMark x.property hx.2⟩
  exact ⟨D.protectedRankWindow L bounded stable u pl cMark hp exactPower inside,hp⟩

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.LargeArrayData.ground_power_marks
#print axioms MLEST.HUInfinity.ER.CountableDiagram.marked_window_exists
