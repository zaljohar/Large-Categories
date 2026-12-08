import MLEST.HUInfinity.ERCountable

/-! The extra moving markers may be turned off after taking the
elementary diagram. This recovers every sentence in the old auxiliary
language, including its high tuple relations. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference

variable {A P : Type}

def eraseRankMarks (m : Membership A) : Membership A :=
  fun i x y => if i = 14 ∨ i = 15 then False else m i x y

def eraseFormulaMarks : Formula P → Formula P
  | .eq x y => .eq x y
  | .mem i x y => if i = 14 ∨ i = 15 then .neg (.eq (.var 0) (.var 0)) else .mem i x y
  | .neg p => .neg (eraseFormulaMarks p)
  | .conj p q => .conj (eraseFormulaMarks p) (eraseFormulaMarks q)
  | .disj p q => .disj (eraseFormulaMarks p) (eraseFormulaMarks q)
  | .impl p q => .impl (eraseFormulaMarks p) (eraseFormulaMarks q)
  | .iff p q => .iff (eraseFormulaMarks p) (eraseFormulaMarks q)
  | .all i p => .all i (eraseFormulaMarks p)
  | .ex i p => .ex i (eraseFormulaMarks p)

theorem eraseFormulaMarks_eval (p : Formula A) (m : Membership A) (v : Nat → A) :
    (eraseFormulaMarks p).eval m v ↔ p.eval (eraseRankMarks m) v := by
  induction p generalizing v with
  | mem i x y => by_cases h : i = 14 ∨ i = 15 <;> simp [eraseFormulaMarks,Formula.eval,eraseRankMarks,h]
  | all i p ih => simp [eraseFormulaMarks,Formula.eval,ih]
  | ex i p ih => simp [eraseFormulaMarks,Formula.eval,ih]
  | _ => simp_all [eraseFormulaMarks,Formula.eval]

theorem eraseFormulaMarks_low (p : Formula P) (n : Nat) (h : p.belowLevel n) :
    (eraseFormulaMarks p).belowLevel n := by
  induction p with
  | mem i x y =>
      by_cases hm : i = 14 ∨ i = 15
      · simp [eraseFormulaMarks,Formula.belowLevel,hm]
      · simpa [eraseFormulaMarks,hm] using h
  | _ => simp_all [eraseFormulaMarks,Formula.belowLevel]

theorem eraseFormulaMarks_map (f : P → A) (p : Formula P) :
    mapFormula f (eraseFormulaMarks p) = eraseFormulaMarks (mapFormula f p) := by
  induction p with
  | mem i x y => by_cases h : i = 14 ∨ i = 15 <;>
      simp [eraseFormulaMarks,mapFormula,mapTerm,h]
  | _ => simp_all [eraseFormulaMarks,mapFormula]

/-- The same diagram is elementary after erasing the two marker
indices. The reduction retains the same shift and underlying stages. -/
def CountableDiagram.eraseMarks [Nonempty A] {m : Membership A} {names : Nat → A}
    (D : CountableDiagram m names) : CountableDiagram (eraseRankMarks m) names where
  B := D.B
  inhabited := D.inhabited
  countable := D.countable
  r := eraseRankMarks D.r
  j := D.j
  c := D.c
  named := D.named
  distinct := D.distinct
  shift := D.shift
  named_fixed := D.named_fixed
  sort := D.sort
  ordered := D.ordered
  preserves i x y hi := by
    by_cases h : i = 14 ∨ i = 15
    · simp [eraseRankMarks,h]
    · simpa [eraseRankMarks,h] using D.preserves i x y hi
  namedTransfer p n h := by
    simpa only [eraseFormulaMarks_map,Formula.sat,eraseFormulaMarks_eval] using
      D.namedTransfer (eraseFormulaMarks p) n (eraseFormulaMarks_low p n h)
  fiberFixed i k small x hx := by
    by_cases h : i = 14 ∨ i = 15
    · simp [eraseRankMarks,h] at hx
    · apply D.fiberFixed i k
      · simpa [eraseRankMarks,h] using small
      · simpa [eraseRankMarks,h] using hx

end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.eraseFormulaMarks_eval
#print axioms MLEST.HUInfinity.ER.CountableDiagram.eraseMarks
