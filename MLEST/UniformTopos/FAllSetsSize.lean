import MLEST.UniformTopos.FRankGround
import MLEST.UniformTopos.FSize
import MLEST.UniformTopos.FMarkerReduct

/-! The large-size mark of the moving first power provides the
size obstruction for the very same all-sets label in the window. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.UniformTopos.FWindow
open AuxLaw (atom)

variable {A : Type}

/-- An exact reservoir representative of a marked power, wherever that
first-power label is read, is above the smallness threshold. -/
def markedPowerLargeLaw : Formula Empty :=
  .all 0 <| .all 1 <| .all 2 <| .all 3 <|
    .impl (atom 15 0 2) <| .impl (atom 5 1 2) <| .impl (atom 6 1 3) <|
      .impl (.all 4 (.iff (atom 8 4 3) (.conj (atom 5 1 4) (atom 7 4 2))))
        (.neg (atom 9 3 3))

theorem markedPowerLargeLaw_low : markedPowerLargeLaw.belowLevel 16 := by
  simp [markedPowerLargeLaw,atom,Formula.belowLevel]

theorem markedPowerLargeLaw_correct [Nonempty A] (m : Membership A) :
    AuxValid m markedPowerLargeLaw ↔
      ∀ i k p s, m 15 i p → m 5 k p → m 6 k s →
        ExactFirst m k s p → ¬ m 9 s s := by
  constructor
  · intro h
    simpa [markedPowerLargeLaw,atom,ExactFirst,mapFormula,mapTerm,Formula.sat,
      Formula.eval,Term.eval,put] using h (Classical.choice inferInstance)
  · intro h _
    simpa [markedPowerLargeLaw,atom,ExactFirst,mapFormula,mapTerm,Formula.sat,
      Formula.eval,Term.eval,put] using h

theorem _root_.MLEST.HUInfinity.LargeArrayData.ground_marked_power_large
    [Nonempty A] {I : Type} [LinearOrder I] {m : Membership A} {κ δ : Cardinal.{0}}
    (G : LargeArrayData I m κ δ) (rank power : I → A)
    (large : ∀ i, δ ≤ Cardinal.mk {x : A // m 1 x (power i)}) :
    AuxValid (G.withRankMarks rank power) markedPowerLargeLaw := by
  apply (markedPowerLargeLaw_correct _).mpr
  rintro _ k _ s ⟨i,rfl,rfl⟩ hp hs exactFirst small
  obtain ⟨j,t,rfl,rfl,_⟩ := G.reservoir_view
    (show G.auxiliaryMembership 6 k s from hs)
  let trace := {x : G.Stage j // m 1 x.val (power i)}
  let f : trace → ↥t.val := fun x =>
    ⟨x.val.val,(exactFirst (G.labelNode x.val.val)).mpr ⟨x.val.property,x.property⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥t.val => z.val) eq))
  change Cardinal.mk ↥t.val < δ at small
  exact small.not_ge (((G.stage j).largeMembers (power i) hp (large i)).trans
    (Cardinal.mk_le_of_injective inj))

namespace CountableDiagram

variable [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names) (L : ReadoutLaws m)

private theorem exact_assigned_first (q : D.Lower) :
    ExactFirst D.r (D.c (-1)) (D.assigned L ((D.frame L).inc q)) q.val := by
  intro y
  have reserved (x : D.Lower) :
      D.r 8 x.val (D.assigned L ((D.frame L).inc q)) ↔ D.r 7 x.val q.val := by
    have eq := Set.ext_iff.mp ((D.frame L).reserved q) x
    change D.r 8 x.val (D.assigned L ((D.frame L).inc q)) ↔
      (1 = 1 ∧ D.r 7 x.val q.val) at eq
    exact eq.trans (and_iff_right rfl)
  constructor
  · intro h
    have present := D.code_subset L _ _ _
      (D.assigned_spec L ((D.frame L).inc q)).1 h
    exact ⟨present,(reserved ⟨y,present⟩).mp h⟩
  · rintro ⟨present,h⟩
    exact (reserved ⟨y,present⟩).mpr h

/-- The all-interpreted-sets label in the unmarked window cannot inject
into any HU set if the moving lower power carries its exact size mark.
The marking and the original MLEST frame use the same shifted diagram. -/
theorem all_sets_no_injection_to_hu_in_reduct
    (L0 : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.eraseMarks.frame L0))
    (tag : D.r 15 (D.c (-1)) W.lowerPower.val)
    (large : AuxValid m markedPowerLargeLaw)
    (size : AuxValid (eraseRankMarks m) SizeSyntax.smallTarget)
    {b : D.eraseMarks.Upper} (hb : HU (D.eraseMarks.frame L0).membership b) :
    ¬ MLEST.UniformTopos.RepresentedInjection (D.eraseMarks.frame L0).membership W.allSets b := by
  let : Nonempty D.B := D.inhabited
  let D0 := D.eraseMarks
  let q := (D0.frame L0).j ((D0.frame L0).inc W.lowerPower)
  have shifted := (D.preserves 15 (D.c (-1)) W.lowerPower.val (by decide)).mp tag
  rw [D.shift (-1)] at shifted
  have marker : D.r 15 (D.c (-2)) q.val := shifted
  have read := (markedPowerLargeLaw_correct D.r).mp
    ((D.transfer _ _ markedPowerLargeLaw_low).mp large)
  have nonsmall := read (D.c (-2)) (D.c (-1)) q.val (D0.assigned L0 W.allSets)
    marker q.property (D0.assigned_spec L0 W.allSets).1 (D0.exact_assigned_first L0 q)
  intro injection
  exact nonsmall (D0.assigned_small_of_injection L0 size injection
    (D0.assigned_small_of_flat L0 (MLEST.UniformTopos.flat_of_hu hb)))

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.LargeArrayData.ground_marked_power_large
#print axioms MLEST.HUInfinity.ER.CountableDiagram.all_sets_no_injection_to_hu_in_reduct
