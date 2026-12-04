import MLEST.NamedLowerArithmeticReading

/-! Exact arithmetic graph laws, as finite first-order sentences. No
arithmetic operations on the shifted number domain are assumed here. -/
noncomputable section
namespace MLEST.Reference.ArithmeticGraphLaws
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

/-- A reading of four fixed sets on the entire label sort. -/
structure Seeds (X : Type) where
  numbers : Set X
  zero : X
  succ : Set X
  add : Set X
  mul : Set X

abbrev Numbers {X : Type} (s : Seeds X) := ↥s.numbers

def R2 {X : Type} (m : Membership X) (g : Set X) (x y : X) : Prop :=
  ∃ p, Pair1 m x y p ∧ p ∈ g
def R3 {X : Type} (m : Membership X) (g : Set X) (x y z : X) : Prop :=
  ∃ p, Triple1 m x y z p ∧ p ∈ g

def Unary {X : Type} (m : Membership X) (n g : Set X) : Prop :=
  (∀ x : ↥n, ∃! y : ↥n, R2 m g x.val y.val) ∧
  (∀ p ∈ g, ∃ x y : ↥n, Pair1 m x.val y.val p)

def Binary {X : Type} (m : Membership X) (n g : Set X) : Prop :=
  (∀ x y : ↥n, ∃! z : ↥n, R3 m g x.val y.val z.val) ∧
  (∀ p ∈ g, ∃ x y z : ↥n, Triple1 m x.val y.val z.val p)

def Laws {X : Type} (m : Membership X) (s : Seeds X) : Prop :=
  (∀ x : Numbers s, NatObj m x.val) ∧ s.zero ∈ s.numbers ∧ Zero m s.zero ∧
  Unary m s.numbers s.succ ∧
  (∀ x y : Numbers s, R2 m s.succ x.val y.val → Succ m x.val y.val) ∧
  Binary m s.numbers s.add ∧ Binary m s.numbers s.mul

/-- Source language: relation 1 is first membership; relations 2..5
are unary seed tests (second argument ignored). Only parameter is zero. -/
def seedSet {X : Type} (s : Seeds X) (k : Nat) : Set X :=
  if k = 2 then s.numbers else if k = 3 then s.succ else if k = 4 then s.add else s.mul

def rawMembership {X : Type} (m : Membership X) (s : Seeds X) : Membership X :=
  fun k x y => if k = 1 then m 1 x y else x ∈ seedSet s k

abbrev F := MLEST.Formula Unit
abbrev T := MLEST.Term Unit

def test (k : Nat) (x : T) : F := .mem k x x
def number (x : T) : F := test 2 x

def sing (x p : T) : F := .all 4 (.iff (.mem 1 (.var 4) p) (.eq (.var 4) x))
def doub (x y p : T) : F := .all 4 (.iff (.mem 1 (.var 4) p)
  (.disj (.eq (.var 4) x) (.eq (.var 4) y)))
def pair (x y p : T) : F := .ex 2 (.ex 3 (.conj (sing x (.var 2))
  (.conj (doub x y (.var 3)) (doub (.var 2) (.var 3) p))))
def triple (x y z p : T) : F := .ex 1 (.conj (pair y z (.var 1)) (pair x (.var 1) p))
def edge (k : Nat) (x y : T) : F := .ex 0 (.conj (pair x y (.var 0)) (test k (.var 0)))
def tri (k : Nat) (x y z : T) : F := .ex 0 (.conj (triple x y z (.var 0)) (test k (.var 0)))
def allNum (i : Nat) (p : F) : F := .all i (.impl (number (.var i)) p)
def exNum (i : Nat) (p : F) : F := .ex i (.conj (number (.var i)) p)

-- All outer variables use 5..9. Tuple witnesses use 0..4; the native
-- naturalness and successor formulas use their own scoped slots >= 10.
def unaryQ : F := .conj
  (allNum 5 (exNum 6 (.conj (edge 3 (.var 5) (.var 6))
    (allNum 7 (.impl (edge 3 (.var 5) (.var 7)) (.eq (.var 7) (.var 6)))))))
  (.all 8 (.impl (test 3 (.var 8)) (exNum 5 (exNum 6 (pair (.var 5) (.var 6) (.var 8))))))

def binaryQ (k : Nat) : F := .conj
  (allNum 5 (allNum 6 (exNum 7 (.conj (tri k (.var 5) (.var 6) (.var 7))
    (allNum 8 (.impl (tri k (.var 5) (.var 6) (.var 8)) (.eq (.var 8) (.var 7))))))))
  (.all 9 (.impl (test k (.var 9))
    (exNum 5 (exNum 6 (exNum 7 (triple (.var 5) (.var 6) (.var 7) (.var 9)))))))

def law : F := .conj (allNum 5 (NativeInduction.natQ 5))
  (.conj (number (.par ()))
  (.conj (.all 22 (.neg (.mem 1 (.var 22) (.par ()))))
  (.conj unaryQ
  (.conj (allNum 5 (allNum 6 (.impl (edge 3 (.var 5) (.var 6)) (NativeInduction.succQ 5 6))))
  (.conj (binaryQ 4) (binaryQ 5))))))

/-- Explicitly restrict every quantifier to the stage label carrier,
and translate the unary tests into actual fixed reservoir-code tests. -/
def slot (k : Nat) : Fin 6 := if k = 2 then 1 else if k = 3 then 3 else if k = 4 then 4 else 5

def term : T → StageArithmetic.T
  | .var i => .var i
  | .par _ => .par 2

def compile : F → StageArithmetic.Q
  | .eq a b => .eq (term a) (term b)
  | .mem k a b => if k = 1 then .mem 7 (term a) (term b) else .mem 8 (term a) (.par (slot k))
  | .neg p => .neg (compile p)
  | .conj p q => .conj (compile p) (compile q)
  | .disj p q => .disj (compile p) (compile q)
  | .impl p q => .impl (compile p) (compile q)
  | .iff p q => .iff (compile p) (compile q)
  | .all i p => StageArithmetic.allLabel i (compile p)
  | .ex i p => StageArithmetic.exLabel i (compile p)

theorem compile_low (p : F) : (compile p).belowLevel 9 := by
  induction p <;> simp [compile,StageArithmetic.allLabel,StageArithmetic.exLabel,
    StageArithmetic.labelGuard,MLEST.Formula.belowLevel, *]
  all_goals split <;> simp [MLEST.Formula.belowLevel]

/-- Free variable names (lexical scope, not all occurring names). -/
def free : F → List Nat
  | .eq a b | .mem _ a b => termNames a ++ termNames b
  | .neg p => free p
  | .conj p q | .disj p q | .impl p q | .iff p q => free p ++ free q
  | .all i p | .ex i p => (free p).filter (fun j => j != i)

theorem law_closed : free law = [] := by decide

theorem term_correct {X Y : Type} {m : Membership X} {r : Membership Y}
    {ρ : Fin 6 → Y} (L : StageArithmetic.Labels m r ρ) (s : Seeds X)
    (hz : ρ 2 = L.label s.zero) (v : Nat → X) (w : Nat → Y) (a : T)
    (hw : ∀ i ∈ termNames a, w i = L.label (v i)) :
    StageArithmetic.value ρ w (term a) = L.label ((mapTerm (fun _ : Unit => s.zero) a).eval v) := by
  cases a with
  | var i => exact hw i (by simp [termNames])
  | par _ => exact hz

/-- Exact semantics under agreement only on FREE variables. This is
important: the stage index used for initial satisfaction is not a label. -/
theorem compile_correct {X Y : Type} {m : Membership X} {r : Membership Y}
    {ρ : Fin 6 → Y} (L : StageArithmetic.Labels m r ρ) (s : Seeds X)
    (hz : ρ 2 = L.label s.zero)
    (ht : ∀ k x, r 8 (L.label x) (ρ (slot k)) ↔ x ∈ seedSet s k)
    (p : F) (v : Nat → X) (w : Nat → Y) (hw : ∀ i ∈ free p, w i = L.label (v i)) :
    StageArithmetic.truth r ρ w (compile p) ↔
      (mapFormula (fun _ : Unit => s.zero) p).eval (rawMembership m s) v := by
  induction p generalizing v w with
  | eq a b =>
    have ha := term_correct L s hz v w a (fun i hi => hw i (List.mem_append.mpr (Or.inl hi)))
    have hb := term_correct L s hz v w b (fun i hi => hw i (List.mem_append.mpr (Or.inr hi)))
    change (StageArithmetic.value ρ w (term a) = StageArithmetic.value ρ w (term b)) ↔ _
    rw [ha,hb]
    exact ⟨fun h => L.injective h, congrArg L.label⟩
  | mem k a b =>
    have ha := term_correct L s hz v w a (fun i hi => hw i (List.mem_append.mpr (Or.inl hi)))
    have hb := term_correct L s hz v w b (fun i hi => hw i (List.mem_append.mpr (Or.inr hi)))
    by_cases h : k = 1
    · subst k
      change (r 7 (StageArithmetic.value ρ w (term a)) (StageArithmetic.value ρ w (term b))) ↔
        m 1 ((mapTerm (fun _ : Unit => s.zero) a).eval v) ((mapTerm (fun _ : Unit => s.zero) b).eval v)
      rw [ha,hb,L.first]
    · simp only [compile,if_neg h,StageArithmetic.truth,mapFormula,MLEST.Formula.eval,rawMembership]
      change r 8 (StageArithmetic.value ρ w (term a)) (ρ (slot k)) ↔ _
      rw [ha]; exact ht k _
  | neg p ih => exact not_congr (ih v w hw)
  | conj p q ihp ihq => exact and_congr (ihp v w (fun i hi => hw i (List.mem_append.mpr (Or.inl hi)))) (ihq v w (fun i hi => hw i (List.mem_append.mpr (Or.inr hi))))
  | disj p q ihp ihq => exact or_congr (ihp v w (fun i hi => hw i (List.mem_append.mpr (Or.inl hi)))) (ihq v w (fun i hi => hw i (List.mem_append.mpr (Or.inr hi))))
  | impl p q ihp ihq => exact imp_congr (ihp v w (fun i hi => hw i (List.mem_append.mpr (Or.inl hi)))) (ihq v w (fun i hi => hw i (List.mem_append.mpr (Or.inr hi))))
  | iff p q ihp ihq => exact iff_congr (ihp v w (fun i hi => hw i (List.mem_append.mpr (Or.inl hi)))) (ihq v w (fun i hi => hw i (List.mem_append.mpr (Or.inr hi))))
  | all i p ih =>
    rw [compile,L.allLabel_correct]
    apply forall_congr'; intro x
    apply ih (put v i x) (put w i (L.label x))
    intro j hj
    by_cases h : j = i
    · simp [put,h]
    · have hfree : j ∈ free (.all i p) := by simp [free,hj,h]
      simp [put,h,hw j hfree]
  | ex i p ih =>
    rw [compile,L.exLabel_correct]
    apply exists_congr; intro x
    apply ih (put v i x) (put w i (L.label x))
    intro j hj
    by_cases h : j = i
    · simp [put,h]
    · have hfree : j ∈ free (.ex i p) := by simp [free,hj,h]
      simp [put,h,hw j hfree]

-- Raw semantic interpretation of the single closed graph sentence.
-- The following uses only subtype quantification, exact tuple definitions,
-- and concrete binder indices, with no truth predicate in the object language.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem law_correct {X : Type} (m : Membership X) (s : Seeds X) (v : Nat → X) :
    (mapFormula (fun _ : Unit => s.zero) law).eval (rawMembership m s) v ↔ Laws m s := by
  simp (config := { maxSteps := 1000000 }) only [law,unaryQ,binaryQ,allNum,exNum,number,test,edge,tri,pair,triple,sing,doub,
    NativeInduction.natQ,NativeInduction.ordQ,NativeInduction.transQ,NativeInduction.subQ,
    NativeInduction.zeroQ,NativeInduction.succQ,NativeInduction.memQ,NativeInduction.eqQ,
    mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,rawMembership,seedSet,
    Laws,Unary,Binary,R2,R3,ExistsUnique,Pair1,Triple1,Singleton1,Doubleton1,Rep,
    NatObj,Ord,Trans,Sub,Zero,Succ,Subtype.forall,Subtype.exists,Subtype.ext_iff, Nat.reduceEqDiff, eq_self, ite_true, ite_false, Set.mem_setOf_eq, exists_prop, and_imp, and_assoc]

end MLEST.Reference.ArithmeticGraphLaws
