import MLEST.HUInfinity.ERReadout
import MLEST.UniformTopos.FWindow
import MLEST.UniformTopos.FMarkerReduct

/-! Two exact first-order laws that turn protected auxiliary rank fibres
into the bounded interpretation window after ER transfer. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.UniformTopos.FWindow
open AuxLaw (atom)

variable {A : Type}

/-- Relation 14 tags a protected rank. Every reservoir fibre supported in
that rank has a first representative in the same stage. -/
def protectedReservoirLaw : Formula Empty :=
  .all 0 <| .all 1 <| .all 2 <|
    .impl (atom 14 0 1) <| .impl (atom 5 0 1) <| .impl (atom 6 0 2) <|
      .impl (.all 3 (.impl (atom 8 3 2) (atom 7 3 1))) <|
        .ex 4 (.conj (atom 5 0 4)
          (.all 3 (.impl (atom 5 0 3) (.iff (atom 7 3 4) (atom 8 3 2)))))

/-- Relation 15 tags the protected first power. Its first extension
has no new members when read in a higher stage. -/
def protectedPowerStabilityLaw : Formula Empty :=
  .all 0 <| .all 1 <| .all 2 <| .all 3 <|
    .impl (atom 4 0 1) <| .impl (atom 15 0 2) <| .impl (atom 5 0 2) <|
      .impl (atom 5 1 3) <| .impl (atom 7 3 2) (atom 5 0 3)

theorem protectedReservoirLaw_low : protectedReservoirLaw.belowLevel 16 := by
  simp [protectedReservoirLaw,atom,Formula.belowLevel]

theorem protectedPowerStabilityLaw_low : protectedPowerStabilityLaw.belowLevel 16 := by
  simp [protectedPowerStabilityLaw,atom,Formula.belowLevel]

theorem protectedReservoirLaw_correct [Nonempty A] (m : Membership A) :
    AuxValid m protectedReservoirLaw ↔
      ∀ i d s, m 14 i d → m 5 i d → m 6 i s →
        (∀ x, m 8 x s → m 7 x d) →
        ∃ q, m 5 i q ∧ ∀ x, m 5 i x → (m 7 x q ↔ m 8 x s) := by
  constructor
  · intro h
    simpa [protectedReservoirLaw, atom, mapFormula, mapTerm, Formula.sat,
      Formula.eval, Term.eval, put] using h (Classical.choice inferInstance)
  · intro h _
    simpa [protectedReservoirLaw, atom, mapFormula, mapTerm, Formula.sat,
      Formula.eval, Term.eval, put] using h

theorem protectedPowerStabilityLaw_correct [Nonempty A] (m : Membership A) :
    AuxValid m protectedPowerStabilityLaw ↔
      ∀ i k p x, m 4 i k → m 15 i p → m 5 i p →
        m 5 k x → m 7 x p → m 5 i x := by
  constructor
  · intro h
    simpa [protectedPowerStabilityLaw, atom, mapFormula, mapTerm, Formula.sat,
      Formula.eval, Term.eval, put] using h (Classical.choice inferInstance)
  · intro h _
    simpa [protectedPowerStabilityLaw, atom, mapFormula, mapTerm, Formula.sat,
      Formula.eval, Term.eval, put] using h

namespace CountableDiagram

variable [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names) (L : ReadoutLaws m)

theorem boundedRepresentative_of_trace {mark : D.B → D.B → Prop}
    (H : ∀ i d s, mark i d → D.r 5 i d → D.r 6 i s →
      (∀ x, D.r 8 x s → D.r 7 x d) →
      ∃ q, D.r 5 i q ∧ ∀ x, D.r 5 i x → (D.r 7 x q ↔ D.r 8 x s))
    (d : D.Lower) (tag : mark (D.c (-1)) d.val) (a : D.Upper)
    (support : (D.frame L).b a ⊆ {x | (D.frame L).firstB 1 x d}) :
    ∃ b, Rep (D.frame L).firstB 1 b (fun x => x ∈ (D.frame L).b a) := by
  have code := (D.assigned_spec L a).1
  have sub (x : D.B) (hx : D.r 8 x (D.assigned L a)) : D.r 7 x d.val := by
    let y : D.Lower := ⟨x,D.code_subset L _ _ _ code hx⟩
    exact (support (show y ∈ (D.frame L).b a from hx)).2
  obtain ⟨q,hq,read⟩ := H (D.c (-1)) d.val (D.assigned L a) tag d.property code sub
  refine ⟨⟨q,hq⟩,?_⟩
  intro x
  exact (and_iff_right (show 1 = 1 from rfl)).trans (read x.val x.property)

theorem stablePower_of_trace {mark : D.B → D.B → Prop}
    (H : ∀ i k p x, D.r 4 i k → mark i p → D.r 5 i p →
      D.r 5 k x → D.r 7 x p → D.r 5 i x)
    (p : D.Lower) (tag : mark (D.c (-1)) p.val) (a : D.Upper) :
    (D.frame L).firstA 1 a ((D.frame L).inc p) ↔
      ∃ b, a = (D.frame L).inc b ∧ (D.frame L).firstB 1 b p := by
  constructor
  · intro h
    let b : D.Lower := ⟨a.val,H (D.c (-1)) (D.c 0) p.val a.val
      (D.ordered (-1) 0 (by decide)) tag p.property a.property h.2⟩
    exact ⟨b,Subtype.ext rfl,⟨rfl,h.2⟩⟩
  · rintro ⟨b,rfl,h⟩
    exact h

/-- Build the protected window on the original, unmarked MLEST
readout, using the transferred rank facts in the marked expansion. -/
def protectedRankWindow
    (L0 : ReadoutLaws (eraseRankMarks m))
    (bounded : AuxValid m protectedReservoirLaw)
    (stable : AuxValid m protectedPowerStabilityLaw)
    (u : D.eraseMarks.Upper) (p : D.eraseMarks.Lower)
    (mark : D.r 14 (D.c (-1)) ((D.eraseMarks.frame L0).j u).val)
    (powerMark : D.r 15 (D.c (-1)) p.val)
    (power : Rep (D.eraseMarks.frame L0).firstB 1 p
      (fun x => Sub (D.eraseMarks.frame L0).firstB 1 x ((D.eraseMarks.frame L0).j u)))
    (within : Sub (D.eraseMarks.frame L0).firstA 1 ((D.eraseMarks.frame L0).inc p) u) :
    RankWindow (D.eraseMarks.frame L0) := by
  let : Nonempty D.B := D.inhabited
  have repLaw := (protectedReservoirLaw_correct D.r).mp
    ((D.transfer _ _ protectedReservoirLaw_low).mp bounded)
  have stableLaw := (protectedPowerStabilityLaw_correct D.r).mp
    ((D.transfer _ _ protectedPowerStabilityLaw_low).mp stable)
  exact ⟨u,p,power,D.eraseMarks.stablePower_of_trace L0 stableLaw p powerMark,
    within,fun a => D.eraseMarks.boundedRepresentative_of_trace L0 repLaw _ mark a⟩

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.protectedReservoirLaw_correct
#print axioms MLEST.HUInfinity.ER.protectedPowerStabilityLaw_correct
#print axioms MLEST.HUInfinity.ER.CountableDiagram.protectedRankWindow
