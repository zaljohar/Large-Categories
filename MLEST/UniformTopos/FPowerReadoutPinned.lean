import MLEST.UniformTopos.FPowerReadout
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic
open AuxLaw (atom)

variable {A : Type}

namespace CountableDiagram

open MLEST.UniformTopos.FWindow

variable [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names)

/-- On the even-stage reduct, the transferred markers supply the exact
power and support fields of the protected window. -/
theorem marked_window_exists_pinned (L : ReadoutLaws (eraseRankMarks m))
    (rank : AuxValid m rankMarkerLaw) (typed : AuxValid m rankStageLaw)
    (power : AuxValid m powerMarkerLaws) (bounded : AuxValid m protectedReservoirLaw)
    (stable : AuxValid m protectedPowerStabilityLaw) :
    ∃ W : RankWindow (D.eraseMarks.frame L),
      D.r 15 (D.c (-1)) W.lowerPower.val ∧ W.upper = D.rankMarkerAt rank typed 0 := by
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
  exact ⟨D.protectedRankWindow L bounded stable u pl cMark hp exactPower inside,hp,rfl⟩

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.CountableDiagram.marked_window_exists_pinned
