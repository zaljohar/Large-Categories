import MLEST.GroundStageArithmeticReading

/-! The seven finite arithmetic axioms are transferred by the SAME
compiler as the infinite comprehension and induction schemas. -/
namespace MLEST.Reference.StageArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational

def baseA : ArithFormula :=
  let x : ArithTerm := .var 0
  let y : ArithTerm := .var 1
  let z : ArithTerm := .zero
  .conj (.allNum 0 (.neg (.eq (.succ x) z)))
    (.conj (.allNum 0 (.allNum 1 (.neg (.conj (.eq (.succ x) (.succ y)) (.neg (.eq x y))))))
      (.conj (.allNum 0 (.neg (.conj (.neg (.eq x z)) (.allNum 1 (.neg (.eq (.succ y) x))))))
        (.conj (.allNum 0 (.eq (.add x z) x))
          (.conj (.allNum 0 (.allNum 1 (.eq (.add x (.succ y)) (.succ (.add x y)))))
            (.conj (.allNum 0 (.eq (.mul x z) z))
              (.allNum 0 (.allNum 1 (.eq (.mul x (.succ y)) (.add (.mul x y) x)))))))))

theorem baseA_correct {N S : Type} (M : ArithModel N S) (v : Nat → N) (w : Nat → S) :
    baseA.eval M v w ↔ ArithBase M := by
  classical
  change ((∀ n, M.succ n ≠ M.zero) ∧
    (∀ n k, ¬ (M.succ n = M.succ k ∧ n ≠ k)) ∧
    (∀ n, ¬ (n ≠ M.zero ∧ ∀ k, M.succ k ≠ n)) ∧
    (∀ n, M.add n M.zero = n) ∧
    (∀ n k, M.add n (M.succ k) = M.succ (M.add n k)) ∧
    (∀ n, M.mul n M.zero = M.zero) ∧
    (∀ n k, M.mul n (M.succ k) = M.add (M.mul n k) n)) ↔ ArithBase M
  constructor
  · rintro ⟨h0,hi,hp,h1,h2,h3,h4⟩
    refine ⟨h0,?_,?_,h1,h2,h3,h4⟩
    · intro a b he; by_contra hn; exact hi a b ⟨he,hn⟩
    · intro a
      by_cases he : a = M.zero
      · exact Or.inl he
      · right
        by_contra hn
        exact hp a ⟨he,fun k hk => hn ⟨k,hk⟩⟩
  · rintro ⟨h0,hi,hp,h1,h2,h3,h4⟩
    refine ⟨h0,?_,?_,h1,h2,h3,h4⟩
    · rintro a b ⟨he,hn⟩; exact hn (hi he)
    · rintro a ⟨he,hn⟩
      rcases hp a with h | ⟨k,hk⟩
      · exact he h
      · exact hn k hk

def baseQ : RelFormula := formulaQ id id baseA

theorem baseQ_correct {N S : Type} (M : ArithModel N S) (v : Nat → N) (w : Nat → S) :
    baseQ.eval M v w ↔ ArithBase M :=
  (formulaQ_correct M baseA id id v v w w (fun _ => rfl) (fun _ => rfl)).trans (baseA_correct M v w)

end MLEST.Reference.StageArithmetic

namespace MLEST.Reference.NamedStageDiagram
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational
open StageArithmetic
variable {G : GroundArrayData} {N : StandardNumerals G.seed.m}
variable {hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R}
variable (E : NamedStageDiagram G (G.arithmeticNames N hs))

theorem shifted_arithmetic_base
    (hZ : ∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R))
    {X S : Type} {M : ArithModel X S}
    (R : StageArithmetic.Reading M E.diagram.m (E.names (-1)))
    (top : S) (htop : R.sets top = E.names (-1) 1) : ArithBase M := by
  have h := E.transfer_arithmetic_sentence baseQ
    (fun k v u => (baseQ_correct _ v u).mpr (hZ k).2.1) (-1)
  exact (baseQ_correct M (fun _ => M.zero) (fun _ => top)).mp
    ((R.sentence_correct top htop _ (fun _ => E.diagram.c (-1))).mp h _ _)

/-- All arithmetic axioms now transfer once the *exact* reading has
been obtained. Set extensionality is an explicit semantic hypothesis
here; it will follow from the represented-set subtype in LowerArithmetic. -/
theorem shifted_arithmetic_z2_of_reading
    (hZ : ∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R))
    {X S : Type} {M : ArithModel X S}
    (R : StageArithmetic.Reading M E.diagram.m (E.names (-1)))
    (top : S) (htop : R.sets top = E.names (-1) 1)
    (ext : ∀ s t, (∀ n, M.mem n s ↔ M.mem n t) → s = t) : Z2 M :=
  ⟨⟨top⟩,E.shifted_arithmetic_base hZ R top htop,ext,E.shifted_arithmetic_schemas hZ R top htop⟩

end MLEST.Reference.NamedStageDiagram
