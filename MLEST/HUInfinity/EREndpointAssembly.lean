import MLEST.HUInfinity.LargeERDiagram
import MLEST.HUInfinity.ERArithmeticReadout
import MLEST.HUInfinity.LargeNamedNNO
import MLEST.HUInfinity.Endpoint

/-! Assembly on one actual ER frame. The ground existence theorem in
ERFinal discharges every ground-law input of this intermediate lemma. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic MLEST.Feferman

/-- Reserve the three first-language NNO labels alongside the five
arithmetic names. The auxiliary label and reservoir-code sorts remain
distinct. -/
def withNNONames {X : Type} (names : Nat → X) (n z s : X) : Nat → X :=
  fun i => if i = 10 then n else if i = 11 then z else if i = 12 then s else names i

theorem withNNONames_stageVal {X : Type} (names : Nat → X) (n z s i : X) :
    ER.ArithmeticSyntax.stageVal (withNNONames names n z s) i =
      ER.ArithmeticSyntax.stageVal names i := by
  funext a
  fin_cases a <;> simp [ER.ArithmeticSyntax.stageVal,withNNONames]

namespace ER.CountableDiagram
variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}

/-- The same countable frame has the entire old two-level checkpoint,
Choice, and the graph-coded hereditary-uniform natural number object. -/
theorem hu_two_level (D : CountableDiagram m names)
    (Laws : TheoryLaws m) (Arith : ArithmeticLaws m names)
    (HN : ∀ x, (mapFormula names NNOSyntax.law).sat m x)
    (hcount : ({x : A | m 7 x (names 10)} : Set A).Countable) : HUTwoLevelExists := by
  exact ⟨D.Upper,D.stage_nonempty Laws.readout 0,D.stage_countable 0,
    (D.frame Laws.readout).membership,D.frame_twoLevelTheory Laws Arith,
    D.frame_choice2 Laws,D.frame_hasHUNNO HN Laws hcount⟩

end ER.CountableDiagram
end MLEST.HUInfinity
