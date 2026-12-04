import MLEST.NamedStageShift

/-! Actual arithmetic seed names on one shifted diagram. The four
reservoir-code witnesses and the zero label are selected together at
every stage, then transferred as one tuple. This closes the seed-retention
issue but not yet the translation of arithmetic axiom instances into
stage-local auxiliary formulas. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

namespace GroundArrayData
variable (G : GroundArrayData) (N : StandardNumerals G.seed.m)
variable (hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R)

/-- Slots: stage, number-domain code, zero, successor, addition,
multiplication. The same slot convention is used at every stage. -/
def arithmeticNames : Fin 6 → Nat → G.Node := fun a k =>
  let M := stageNumerals G.seed N k
  (![G.indexNode k,
      G.codeNode (G.code k (ArithmeticSeed.numbers M) (hs k (by simp [M, ArithmeticSeed.seeds]))),
      G.atNode k (M.label 0),
      G.codeNode (G.code k (ArithmeticSeed.succGraph M) (hs k (by simp [M, ArithmeticSeed.seeds]))),
      G.codeNode (G.code k (ArithmeticSeed.addGraph M) (hs k (by simp [M, ArithmeticSeed.seeds]))),
      G.codeNode (G.code k (ArithmeticSeed.mulGraph M) (hs k (by simp [M, ArithmeticSeed.seeds]))) ] : Fin 6 → G.Node) a

@[simp] theorem arithmeticNames_stage (k : Nat) :
    G.arithmeticNames N hs 0 k = G.indexNode k := rfl

/-- The four code slots, excluding the stage and zero slots. -/
def ArithCodeSlot (a : Fin 6) : Prop := a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5

theorem arithmeticNames_code (a : Fin 6) (ha : ArithCodeSlot a) (k : Nat) :
    G.auxiliaryMembership 6 (G.indexNode k) (G.arithmeticNames N hs a k) := by
  rcases ha with h|h|h|h <;> subst a
  · exact G.codeNode_at k (ArithmeticSeed.numbers (stageNumerals G.seed N k)) _
  · exact G.codeNode_at k (ArithmeticSeed.succGraph (stageNumerals G.seed N k)) _
  · exact G.codeNode_at k (ArithmeticSeed.addGraph (stageNumerals G.seed N k)) _
  · exact G.codeNode_at k (ArithmeticSeed.mulGraph (stageNumerals G.seed N k)) _

theorem arithmeticNames_zero (k : Nat) :
    G.auxiliaryMembership 5 (G.indexNode k) (G.arithmeticNames N hs 2 k) := by
  change G.auxiliaryMembership 5 (G.indexNode k)
    (G.atNode k ((stageNumerals G.seed N k).label 0))
  exact G.atNode_stage k _

theorem arithmeticNames_zero_in (k : Nat) :
    G.auxiliaryMembership 8 (G.arithmeticNames N hs 2 k) (G.arithmeticNames N hs 1 k) := by
  let M := stageNumerals G.seed N k
  change G.auxiliaryMembership 8 (G.atNode k (M.label 0))
    (G.codeNode (G.code k (ArithmeticSeed.numbers M) _))
  exact (G.codeNode_test k _ _ _).mpr ⟨0,rfl⟩

end GroundArrayData

namespace NamedStageDiagram
variable {G : GroundArrayData} {N : StandardNumerals G.seed.m}
variable {hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R}
variable (E : NamedStageDiagram G (G.arithmeticNames N hs))

/-- A code name belongs to the indicated reservoir, by an actual
transferred atomic law, not merely by its intended interpretation. -/
theorem arith_code_at (i : Int) (a : Fin 6) (ha : GroundArrayData.ArithCodeSlot a) :
    E.diagram.m 6 (E.diagram.c i) (E.names i a) := by
  let p : MLEST.Formula (Fin 6) := .mem 6 (.par 0) (.par a)
  have h := E.transferAt p 9 (by simp [p,MLEST.Formula.belowLevel])
    (by intro k; simpa [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval]
      using G.arithmeticNames_code N hs a ha k) i
  simpa [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,E.stageName] using h

theorem arith_zero_at (i : Int) : E.diagram.m 5 (E.diagram.c i) (E.names i 2) := by
  let p : MLEST.Formula (Fin 6) := .mem 5 (.par 0) (.par 2)
  have h := E.transferAt p 9 (by simp [p,MLEST.Formula.belowLevel])
    (by intro k; simpa [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval]
      using G.arithmeticNames_zero N hs k) i
  simpa [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,E.stageName] using h

theorem arith_zero_in (i : Int) : E.diagram.m 8 (E.names i 2) (E.names i 1) := by
  let p : MLEST.Formula (Fin 6) := .mem 8 (.par 2) (.par 1)
  have h := E.transferAt p 9 (by simp [p,MLEST.Formula.belowLevel])
    (by intro k; simpa [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval]
      using G.arithmeticNames_zero_in N hs k) i
  simpa [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval] using h

/-- Interpret a named lower-stage code as a literal subset of the lower
carrier. Its representability follows from the existing assignment law. -/
def lowerNamedSet (a : Fin 6) : Set E.diagram.Lower :=
  {x | E.diagram.m 8 x.val (E.names (-1) a)}

theorem lower_named_represented (a : Fin 6) (ha : GroundArrayData.ArithCodeSlot a) :
    E.lowerNamedSet a ∈ Set.range E.diagram.frame.b := by
  obtain ⟨x,hx⟩ := E.diagram.reservoir_represented _ (E.arith_code_at (-1) a ha)
  refine ⟨x,?_⟩
  ext y
  change E.diagram.m 8 y.val (E.diagram.assigned x) ↔ E.diagram.m 8 y.val (E.names (-1) a)
  rw [hx]

def lowerZero : ↥(E.lowerNamedSet 1) :=
  ⟨⟨E.names (-1) 2,E.arith_zero_at (-1)⟩,E.arith_zero_in (-1)⟩

end NamedStageDiagram

end MLEST.Reference
