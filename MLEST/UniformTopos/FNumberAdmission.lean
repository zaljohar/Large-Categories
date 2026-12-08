import MLEST.UniformTopos.FNumericReadout
import MLEST.UniformTopos.FShiftSquare
import MLEST.UniformTopos.FWindow
import MLEST.HUInfinity.ERNamedNNO

/-! The inherited HU recursion object belongs to the F-cut when the
first-language number set lies below the moving rank. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.UniformTopos.FRankNames MLEST.UniformTopos.FWindow

variable {A : Type}

/-- Every point of the named number set lies in every marked rank. -/
def numberRankLaw : Formula Nat :=
  .all 0 <| .all 1 <| .all 2 <|
    .impl (.mem 14 (.var 0) (.var 1)) <|
    .impl (.mem 7 (.var 2) (.par 10)) (.mem 7 (.var 2) (.var 1))

theorem numberRankLaw_low : numberRankLaw.belowLevel 15 := by
  simp [numberRankLaw,Formula.belowLevel]

theorem numberRankLaw_read [Nonempty A] (r : Membership A) (names : Nat → A) :
    (∀ x, (mapFormula names numberRankLaw).sat r x) ↔
      ∀ i c x, r 14 i c → r 7 x (names 10) → r 7 x c := by
  constructor
  · intro h
    simpa [numberRankLaw,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] using
      h (Classical.choice inferInstance)
  · intro h x
    simpa [numberRankLaw,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] using h

section Ground

open Cardinal

variable {I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) (rank power : I → A)

/-- An actual inclusion into the chosen ground ranks verifies the named
auxiliary sentence on the marked ground array. -/
theorem _root_.MLEST.HUInfinity.LargeArrayData.ground_number_rank
    (names : Nat → G.Node) {n : A} (numberName : names 10 = G.labelNode n)
    (subset : ∀ i, Sub m 1 n (rank i)) :
    ∀ x, (mapFormula names numberRankLaw).sat (G.withRankMarks rank power) x := by
  apply (numberRankLaw_read _ names).mpr
  rintro _ _ x ⟨i,rfl,rfl⟩ hx
  rw [numberName] at hx
  cases x with
  | inr _ => simp [LargeArrayData.withRankMarks,LargeArrayData.auxiliaryMembership,
    LargeArrayData.labelNode] at hx
  | inl x =>
    cases x with
    | index _ | code _ => exact False.elim hx
    | label a => exact subset i a hx

end Ground

namespace CountableDiagram

variable [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names)

omit [Nonempty A] in
/-- The raw consequence survives the marked shift, independently of
which standard rank history is used to define the point class. -/
theorem number_member_in_marked_rank
    (H : ∀ x, (mapFormula names numberRankLaw).sat m x)
    {i c x : D.B} (marker : D.r 14 i c) (number : D.r 7 x (D.named 10)) :
    D.r 7 x c := by
  let : Nonempty D.B := D.inhabited
  exact (numberRankLaw_read D.r D.named).mp
    ((D.namedTransfer _ _ numberRankLaw_low).mp H) i c x marker number

/-- The entire inherited HU number object, not just its standard
numerals, is admitted by the F-cut. Its chosen zero is a cutoff point. -/
theorem named_hu_nno_admitted
    (L : TheoryLaws (eraseRankMarks m))
    (HN : ∀ a, (mapFormula names NNOSyntax.law).sat (eraseRankMarks m) a)
    (count : ({x : A | eraseRankMarks m 7 x (names 10)} : Set A).Countable)
    (H : ∀ x, (mapFormula names numberRankLaw).sat m x)
    (W : RankWindow (D.evenStages.eraseMarks.frame L.readout))
    (history : FirstPowerHistory (D.evenStages.eraseMarks.frame L.readout).membership)
    (base : D.r 14 (D.c (-1)) (history.label 0).val)
    (inside : ∀ x, history.stage 0 x → W.Carrier x) :
    let D₀ := D.evenStages.eraseMarks
    let n := D₀.namedN HN 0
    let z := D₀.namedZero HN 0
    let s := D₀.namedSuccessor HN 0
    W.Object (StageDomain history.stage) n ∧ StageDomain history.stage z ∧
      NNOAt (D₀.frame L.readout).membership n z s := by
  let D₀ := D.evenStages.eraseMarks
  let F := D₀.frame L.readout
  let n := D₀.namedN HN 0
  let z := D₀.namedZero HN 0
  have N := D₀.frame_named_nno HN L count
  have support (x : D.Upper) (hx : F.membership 2 x n) : history.stage 0 x := by
    have hx₁ := (F.mem1 x n).mp ((hu_uniform N.1 x).mpr hx)
    exact (F.mem1 x (history.label 0)).mpr
      ⟨rfl,D.number_member_in_marked_rank H base hx₁.2⟩
  exact ⟨⟨(W.sethood_iff_support n).mpr (fun x hx => inside x (support x hx)),
      fun x hx => ⟨0,support x hx⟩⟩,⟨0,support z N.2.1⟩,N⟩

/-- The distinct standard zero and successor of zero provide the two
admitted points needed for truth values and well-pointedness. -/
theorem numbered_cutoff_has_two_points
    (L : ReadoutLaws (eraseRankMarks m))
    (numeric : NumberedLaws m names)
    (H : ∀ x, (mapFormula names numberRankLaw).sat m x)
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (history : FirstPowerHistory (D.evenStages.eraseMarks.frame L).membership)
    (base : D.r 14 (D.c (-1)) (history.label 0).val)
    (inside : ∀ x, history.stage 0 x → W.Carrier x) :
    ∃ x y, (W.Carrier x ∧ StageDomain history.stage x) ∧
      (W.Carrier y ∧ StageDomain history.stage y) ∧ x ≠ y := by
  let F := D.evenStages.eraseMarks.frame L
  let a := D.namedNumeral numeric 0 0
  let b := D.namedNumeral numeric 0 1
  have point (k : Nat) : history.stage 0 (D.namedNumeral numeric 0 k) :=
    (F.mem1 (D.namedNumeral numeric 0 k) (history.label 0)).mpr
      ⟨rfl,D.number_member_in_marked_rank H base (D.namedNumeral_in_numbers numeric k)⟩
  refine ⟨a,b,⟨inside _ (point 0),0,point 0⟩,⟨inside _ (point 1),0,point 1⟩,?_⟩
  intro e
  have member : D.first 0 1 a b := (D.namedNumeral_succ numeric 0 0 a).mpr (Or.inr rfl)
  have bad : D.first 0 1 a a := by simpa only [← e] using member
  exact D.namedNumeral_zero numeric 0 a bad

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.LargeArrayData.ground_number_rank
#print axioms MLEST.HUInfinity.ER.CountableDiagram.named_hu_nno_admitted
#print axioms MLEST.HUInfinity.ER.CountableDiagram.numbered_cutoff_has_two_points
