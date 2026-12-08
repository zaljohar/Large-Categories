import MLEST.HUInfinity.NNO
import MLEST.HUInfinity.LargeStageChain

/-! Finite first-language syntax for the actual named recursion theorem.
The named law includes transitivity of the natural-number object and
has no grade-two atom.  Elementarity transfers this precise sentence,
not an assumed recursion or arithmetic predicate. -/
namespace MLEST.HUInfinity.FirstNNOSyntax
open MLEST.Reference MLEST.CompositionArithmetic MLEST.Feferman

variable {A P : Type}
local notation "M" => memSlot
local notation "E" => eqSlot

def mapQ (g d c : Nat) : MLEST.Formula P := .conj
  (.all 40 (.impl (M 1 40 g) (.ex 41 (.ex 42 (.conj (pairSlot 41 42 40)
    (.conj (M 1 41 d) (M 1 42 c)))))))
  (.all 41 (.impl (M 1 41 d) (.ex 42 (.conj
    (.conj (M 1 42 c) (graphSlot 1 g 41 42))
    (.all 43 (.impl (.conj (M 1 43 c) (graphSlot 1 g 41 43)) (E 43 42)))))))

def recQ (g : Nat) : MLEST.Formula P := .conj (mapQ g 0 3)
  (.conj (graphSlot 1 g 1 5) (.all 20 (.all 21 (.all 22 (.all 23
    (.impl (graphSlot 1 2 20 21) (.impl (graphSlot 1 g 20 22)
      (.impl (graphSlot 1 4 22 23) (graphSlot 1 g 21 23)))))))))

def body : MLEST.Formula P := .conj (M 1 1 0) (.conj (mapQ 2 0 0)
  (.all 3 (.impl (.neg (.all 50 (M 1 50 3)))
    (.all 4 (.impl (mapQ 4 3 3) (.all 5 (.impl (M 1 5 3)
      (.ex 7 (.conj (recQ 7) (.all 8 (.impl (recQ 8) (E 8 7))))))))))))

def transQ : MLEST.Formula P := .all 50 (.all 51
  (.impl (M 1 50 51) (.impl (M 1 51 0) (M 1 50 0))))

/-- Parameters name N, zero, and the actual successor graph. Every
object-variable slot is locally bound, including the three public slots. -/
def named (n z s : P) : MLEST.Formula P :=
  .ex 0 (.conj (.eq (.var 0) (.par n))
    (.ex 1 (.conj (.eq (.var 1) (.par z))
      (.ex 2 (.conj (.eq (.var 2) (.par s)) (.conj body transQ))))))

theorem body_low : (body (P := P)).belowLevel 2 := by
  simp [body,mapQ,recQ,graphSlot,pairSlot,singletonSlot,doubletonSlot,
    memSlot,eqSlot,MLEST.Formula.belowLevel]

theorem named_low (n z s : P) : (named n z s).belowLevel 2 := by
  simp [named,transQ,memSlot,MLEST.Formula.belowLevel,body_low]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem body_correct (m : Membership A) (t : P → A) (w : Nat → A) :
    (mapFormula t body).eval m w ↔ FirstNNOAt m (w 0) (w 1) (w 2) := by
  simp (maxSteps := 1000000) [body,mapQ,recQ,graphSlot,pairSlot,singletonSlot,doubletonSlot,
    memSlot,eqSlot,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,
    FirstNNOAt,FirstRecAt,FirstMapOn,FirstGraph2,Pair1,Singleton1,Doubleton1,Rep,ExistsUnique]

theorem trans_correct (m : Membership A) (t : P → A) (w : Nat → A) :
    (mapFormula t transQ).eval m w ↔ Trans m (w 0) := by
  simp [transQ,memSlot,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Trans]

theorem named_correct (m : Membership A) (t : P → A) (w : Nat → A) (n z s : P) :
    (mapFormula t (named n z s)).eval m w ↔
      FirstNNOAt m (t n) (t z) (t s) ∧ Trans m (t n) := by
  simp only [named,mapFormula,MLEST.Formula.eval,MLEST.Term.eval]
  simp only [body_correct,trans_correct,put]
  simp [mapTerm]

/-- Literal named recursion is inherited by every elementary stage
containing the three names. -/
theorem closedStage_transfer [Nonempty A] {m : Membership A} {κ δ : Cardinal.{0}}
    (S : ClosedStage m κ δ) (n z s : S.hull)
    (hN : FirstNNOAt m n.val z.val s.val) (hT : Trans m n.val) :
    FirstNNOAt (stageMembership S) n z s ∧ Trans (stageMembership S) n := by
  let t : Fin 3 → S.hull := ![n,z,s]
  let p : MLEST.Formula (Fin 3) := named 0 1 2
  have hground : ∀ x : A, (mapFormula Subtype.val (mapFormula t p)).sat m x := by
    intro x
    rw [map_comp]
    exact (named_correct m (Subtype.val ∘ t) (fun _ => x) 0 1 2).mpr ⟨hN,hT⟩
  have hstage := (S.stage_all_sat (mapFormula t p)).mp hground n
  exact (named_correct (stageMembership S) t (fun _ => n) 0 1 2).mp hstage

end MLEST.HUInfinity.FirstNNOSyntax
