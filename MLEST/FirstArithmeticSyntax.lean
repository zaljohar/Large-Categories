import MLEST.FirstFiniteArithmetic
import MLEST.InternalCategoryCollections
import MLEST.AuxiliaryInduction

/-! Exact native first-language tests for cardinal addition/multiplication.
Free slots 0,1,2 are the arguments. 3..9 are bijection witnesses,
17,18 are target coordinates, 19 is a graph pair witness, and 20..22
are the reserved Kuratowski-pair witnesses.  The two graph definitions
are the original ones in CompositionArithmetic, not alternate operations. -/
namespace MLEST.Reference.FirstArithmeticSyntax
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type}

abbrev F (P : Type) := MLEST.Formula P
abbrev T (P : Type) := MLEST.Term P
variable {P : Type}

def memQ (a b : Nat) : F P := .mem 1 (.var a) (.var b)
def eqQ (a b : Nat) : F P := .eq (.var a) (.var b)

def targetQ (prod : Bool) (x : Nat) : F P :=
  if prod then
    .ex 17 (.ex 18 (.conj (memQ 17 0) (.conj (memQ 18 1)
      (cPair (.var 17) (.var 18) (.var x)))))
  else
    .disj (.ex 17 (.conj (memQ 17 0) (cPair (.var 3) (.var 17) (.var x))))
      (.ex 17 (.conj (memQ 17 1) (cPair (.var 4) (.var 17) (.var x))))

def graphQ (x y : Nat) : F P :=
  .ex 19 (.conj (cPair (.var x) (.var y) (.var 19)) (memQ 19 5))

/-- Exact, total, injective and surjective first graph. -/
def bijectionQ (prod : Bool) : F P :=
  .conj
    (.all 6 (.impl (memQ 6 5) (.ex 7 (.ex 8
      (.conj (cPair (.var 7) (.var 8) (.var 6))
        (.conj (memQ 7 2) (targetQ prod 8)))))))
    (.conj
      (.all 7 (.impl (memQ 7 2) (.ex 8
        (.conj (.conj (targetQ prod 8) (graphQ 7 8))
          (.all 9 (.impl (.conj (targetQ prod 9) (graphQ 7 9)) (eqQ 9 8)))))))
      (.all 8 (.impl (targetQ prod 8) (.ex 7
        (.conj (.conj (memQ 7 2) (graphQ 7 8))
          (.all 9 (.impl (.conj (memQ 9 2) (graphQ 9 8)) (eqQ 9 7))))))))

def sumQ : F P := .ex 3 (.ex 4 (.ex 5
  (.conj (NativeInduction.zeroQ 3) (.conj (NativeInduction.succQ 3 4) (bijectionQ false)))))

def productQ : F P := .ex 5 (bijectionQ true)

 theorem sumQ_low : (sumQ : F P).belowLevel 2 := by
  simp [sumQ,bijectionQ,targetQ,graphQ,memQ,eqQ,cPair,cSingle,cDouble,
    NativeInduction.zeroQ,NativeInduction.succQ,NativeInduction.memQ,NativeInduction.eqQ,
    MLEST.Formula.belowLevel]

 theorem productQ_low : (productQ : F P).belowLevel 2 := by
  simp [productQ,bijectionQ,targetQ,graphQ,memQ,eqQ,cPair,cSingle,cDouble,
    MLEST.Formula.belowLevel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- All three free variables are independent, unlike unary satisfaction. -/
theorem sumQ_correct (m : Membership A) (t : P → A) (v : Nat → A) :
    (mapFormula t sumQ).eval m v ↔ FirstSum m (v 0) (v 1) (v 2) := by
  simp [sumQ,bijectionQ,targetQ,graphQ,memQ,eqQ,cPair,cSingle,cDouble,
    NativeInduction.zeroQ,NativeInduction.succQ,NativeInduction.memQ,NativeInduction.eqQ,
    mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,
    FirstSum,FirstBijection,FirstGraph2,Pair1,Singleton1,Doubleton1,Rep,Zero,Succ,ExistsUnique]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem productQ_correct (m : Membership A) (t : P → A) (v : Nat → A) :
    (mapFormula t productQ).eval m v ↔ FirstProduct m (v 0) (v 1) (v 2) := by
  simp [productQ,bijectionQ,targetQ,graphQ,memQ,eqQ,cPair,cSingle,cDouble,
    mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,
    FirstProduct,FirstBijection,FirstGraph2,Pair1,Singleton1,Doubleton1,Rep,ExistsUnique]

end MLEST.Reference.FirstArithmeticSyntax
