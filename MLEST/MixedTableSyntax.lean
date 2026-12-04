import MLEST.AuxiliaryInduction

/-! A finite two-sorted query language for the *existing* mixed table.
Only its translation is used in elementary transfer. The formula can test
variable graph fields via the auxiliary assignment relation, not through
an additional comprehension axiom in MLEST. -/
namespace MLEST.Reference.MixedTableSyntax
open MLEST.CompositionArithmetic

inductive Query where
  | eqU : Nat → Nat → Query
  | eqL : Nat → Nat → Query
  | memU : Nat → Nat → Query
  | memL : Nat → Nat → Query
  | test : Nat → Nat → Query -- lower element, upper code
  | conj : Query → Query → Query
  | impl : Query → Query → Query
  | iff : Query → Query → Query
  | disj : Query → Query → Query
  | allU : Nat → Query → Query
  | exU : Nat → Query → Query
  | allL : Nat → Query → Query
  | exL : Nat → Query → Query

def Query.eval {A B : Type} (F : StageTableData A B) (u : Nat → A) (l : Nat → B) : Query → Prop
  | .eqU x y => u x = u y
  | .eqL x y => l x = l y
  | .memU x y => F.firstA 1 (u x) (u y)
  | .memL x y => F.firstB 1 (l x) (l y)
  | .test x y => l x ∈ F.b (u y)
  | .conj p q => p.eval F u l ∧ q.eval F u l
  | .impl p q => p.eval F u l → q.eval F u l
  | .iff p q => p.eval F u l ↔ q.eval F u l
  | .disj p q => p.eval F u l ∨ q.eval F u l
  | .allU x p => ∀ a, p.eval F (put u x a) l
  | .exU x p => ∃ a, p.eval F (put u x a) l
  | .allL x p => ∀ a, p.eval F u (put l x a)
  | .exL x p => ∃ a, p.eval F u (put l x a)

abbrev P := Fin 2
abbrev QF := MLEST.Formula P
abbrev QT := MLEST.Term P

def lo : QT := .par 0
def hi : QT := .par 1
def uSlot (n : Nat) := 2*n+6
def lSlot (n : Nat) := 2*n+7
-- Slots 0..3 are reserved. Free arguments use slots 4 and 5.
def uGuard (n : Nat) : QF := .mem 5 hi (.var n)
def lGuard (n : Nat) : QF := .mem 5 lo (.var n)

def testFormula (x y : Nat) : QF :=
  .ex 2 (.conj
    (.ex 3 (.conj (.mem 10 (.var 3) (.var 3))
      (.conj (.mem 100 (.var 3) lo) (.conj (.mem 101 (.var 3) hi)
        (.conj (.mem 102 (.var 3) (.var y)) (.mem 103 (.var 3) (.var 2)))))))
    (.mem 8 (.var x) (.var 2)))

def Query.compile (u l : Nat → Nat) : Query → QF
  | .eqU x y => .eq (.var (u x)) (.var (u y))
  | .eqL x y => .eq (.var (l x)) (.var (l y))
  | .memU x y => .mem 7 (.var (u x)) (.var (u y))
  | .memL x y => .mem 7 (.var (l x)) (.var (l y))
  | .test x y => testFormula (l x) (u y)
  | .conj p q => .conj (p.compile u l) (q.compile u l)
  | .impl p q => .impl (p.compile u l) (q.compile u l)
  | .iff p q => .iff (p.compile u l) (q.compile u l)
  | .disj p q => .disj (p.compile u l) (q.compile u l)
  | .allU x p => .all (uSlot x) (.impl (uGuard (uSlot x)) (p.compile (put u x (uSlot x)) l))
  | .exU x p => .ex (uSlot x) (.conj (uGuard (uSlot x)) (p.compile (put u x (uSlot x)) l))
  | .allL x p => .all (lSlot x) (.impl (lGuard (lSlot x)) (p.compile u (put l x (lSlot x))))
  | .exL x p => .ex (lSlot x) (.conj (lGuard (lSlot x)) (p.compile u (put l x (lSlot x))))

theorem Query.compile_low (p : Query) (u l : Nat → Nat) : (p.compile u l).belowLevel 104 := by
  induction p generalizing u l <;> simp [Query.compile,testFormula,uGuard,lGuard,MLEST.Formula.belowLevel, *]

-- The compiler is sound with independent embeddings of the two carriers.
structure Reading {A B Y : Type} (F : StageTableData A B) (m : Membership Y) (ρ : P → Y) where
  upper : A → Y
  lower : B → Y
  upper_inj : Function.Injective upper
  lower_inj : Function.Injective lower
  upper_guard : ∀ y, m 5 (ρ 1) y ↔ ∃ a, upper a = y
  lower_guard : ∀ y, m 5 (ρ 0) y ↔ ∃ a, lower a = y
  firstU : ∀ a b, m 7 (upper a) (upper b) ↔ F.firstA 1 a b
  firstL : ∀ a b, m 7 (lower a) (lower b) ↔ F.firstB 1 a b
  assigned : ∀ a b, (∃ s, AuxAssign m (ρ 0) (ρ 1) (upper a) s ∧ m 8 (lower b) s) ↔ b ∈ F.b a

def GoodU (e : Nat → Nat) := ∀ n, e n = 4 ∨ e n = uSlot n
def GoodL (e : Nat → Nat) := ∀ n, e n = 5 ∨ e n = lSlot n

theorem goodU_put {e : Nat → Nat} (h : GoodU e) (n : Nat) : GoodU (put e n (uSlot n)) := by
  intro k; by_cases hk : k = n
  · subst k; simp [put]
  · simpa [put,hk] using h k

theorem goodL_put {e : Nat → Nat} (h : GoodL e) (n : Nat) : GoodL (put e n (lSlot n)) := by
  intro k; by_cases hk : k = n
  · subst k; simp [put]
  · simpa [put,hk] using h k

theorem putU_val {A Y : Type} (f : A → Y) (e : Nat → Nat) (he : GoodU e)
    (v : Nat → A) (w : Nat → Y) (hv : ∀ n, w (e n) = f (v n)) (n : Nat) (a : A) :
    ∀ k, put w (uSlot n) (f a) (put e n (uSlot n) k) = f (put v n a k) := by
  intro k; by_cases hk : k = n
  · subst k; simp [put]
  · have hn : e k ≠ uSlot n := by rcases he k with h|h <;> simp [h,uSlot] <;> omega
    simp [put,hk,hn,hv]

theorem putL_val {A Y : Type} (f : A → Y) (e : Nat → Nat) (he : GoodL e)
    (v : Nat → A) (w : Nat → Y) (hv : ∀ n, w (e n) = f (v n)) (n : Nat) (a : A) :
    ∀ k, put w (lSlot n) (f a) (put e n (lSlot n) k) = f (put v n a k) := by
  intro k; by_cases hk : k = n
  · subst k; simp [put]
  · have hn : e k ≠ lSlot n := by rcases he k with h|h <;> simp [h,lSlot] <;> omega
    simp [put,hk,hn,hv]

theorem putU_other {A Y : Type} (f : A → Y) (e : Nat → Nat) (he : GoodL e)
    (v : Nat → A) (w : Nat → Y) (hv : ∀ n, w (e n) = f (v n)) (n : Nat) (a : Y) :
    ∀ k, put w (uSlot n) a (e k) = f (v k) := by
  intro k
  have hn : e k ≠ uSlot n := by rcases he k with h|h <;> simp [h,uSlot,lSlot] <;> omega
  simp [put,hn,hv]

theorem putL_other {A Y : Type} (f : A → Y) (e : Nat → Nat) (he : GoodU e)
    (v : Nat → A) (w : Nat → Y) (hv : ∀ n, w (e n) = f (v n)) (n : Nat) (a : Y) :
    ∀ k, put w (lSlot n) a (e k) = f (v k) := by
  intro k
  have hn : e k ≠ lSlot n := by rcases he k with h|h <;> simp [h,uSlot,lSlot] <;> omega
  simp [put,hn,hv]

theorem testFormula_correct {Y : Type} (m : Membership Y) (ρ : P → Y) (w : Nat → Y)
    (x y : Nat) (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (mapFormula ρ (testFormula x y)).eval m w ↔
      ∃ s, AuxAssign m (ρ 0) (ρ 1) (w y) s ∧ m 8 (w x) s := by
  have hx2 : x ≠ 2 := by omega
  have hy2 : y ≠ 2 := by omega
  have hy3 : y ≠ 3 := by omega
  simp [testFormula,lo,hi,AuxAssign,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,hx2,hy2,hy3]

private theorem put_same {Y : Type} (q : Nat → Y) (i : Nat) (y : Y) :
    put q i y i = y := by simp [put]

set_option maxHeartbeats 2000000 in
theorem Reading.compile_correct {A B Y : Type} {F : StageTableData A B} {m : Membership Y} {ρ : P → Y}
    (R : Reading F m ρ) (p : Query) (eu el : Nat → Nat) (hu : GoodU eu) (hl : GoodL el)
    (v : Nat → A) (w : Nat → B) (q : Nat → Y)
    (hU : ∀ n, q (eu n) = R.upper (v n)) (hL : ∀ n, q (el n) = R.lower (w n)) :
    (mapFormula ρ (p.compile eu el)).eval m q ↔ p.eval F v w := by
  induction p generalizing eu el v w q with
  | eqU x y =>
    simpa [Query.compile,Query.eval,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,hU] using
      (show R.upper (v x) = R.upper (v y) ↔ v x = v y from ⟨fun h => R.upper_inj h,congrArg R.upper⟩)
  | eqL x y =>
    simpa [Query.compile,Query.eval,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,hL] using
      (show R.lower (w x) = R.lower (w y) ↔ w x = w y from ⟨fun h => R.lower_inj h,congrArg R.lower⟩)
  | memU x y => simpa [Query.compile,Query.eval,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,hU] using R.firstU (v x) (v y)
  | memL x y => simpa [Query.compile,Query.eval,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,hL] using R.firstL (w x) (w y)
  | test x y =>
    change (mapFormula ρ (testFormula (el x) (eu y))).eval m q ↔ w x ∈ F.b (v y)
    have hx : 4 ≤ el x := by rcases hl x with h|h <;> simp [h,lSlot] <;> omega
    have hy : 4 ≤ eu y := by rcases hu y with h|h <;> simp [h,uSlot] <;> omega
    rw [testFormula_correct m ρ q _ _ hx hy,hU,hL]
    exact R.assigned _ _
  | conj p r hp hr => exact and_congr (hp eu el hu hl v w q hU hL) (hr eu el hu hl v w q hU hL)
  | impl p r hp hr => exact imp_congr (hp eu el hu hl v w q hU hL) (hr eu el hu hl v w q hU hL)
  | iff p r hp hr => exact iff_congr (hp eu el hu hl v w q hU hL) (hr eu el hu hl v w q hU hL)
  | disj p r hp hr => exact or_congr (hp eu el hu hl v w q hU hL) (hr eu el hu hl v w q hU hL)
  | allU n p ih =>
    simp only [Query.compile, Query.eval, uGuard, lGuard, hi, lo, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put_same]
    change (∀ y, m 5 (ρ 1) y → (mapFormula ρ (p.compile (put eu n (uSlot n)) el)).eval m (put q (uSlot n) y)) ↔ _
    constructor
    · intro H a
      apply (ih _ _ (goodU_put hu n) hl _ _ _ (putU_val R.upper eu hu v q hU n a) (putU_other R.lower el hl w q hL n (R.upper a))).mp
      exact H _ ((R.upper_guard _).mpr ⟨a,rfl⟩)
    · intro H y hy
      obtain ⟨a,rfl⟩ := (R.upper_guard _).mp hy
      exact (ih _ _ (goodU_put hu n) hl _ _ _ (putU_val R.upper eu hu v q hU n a) (putU_other R.lower el hl w q hL n (R.upper a))).mpr (H a)
  | exU n p ih =>
    simp only [Query.compile, Query.eval, uGuard, lGuard, hi, lo, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put_same]
    change (∃ y, m 5 (ρ 1) y ∧ (mapFormula ρ (p.compile (put eu n (uSlot n)) el)).eval m (put q (uSlot n) y)) ↔ _
    constructor
    · rintro ⟨y,hy,H⟩
      obtain ⟨a,rfl⟩ := (R.upper_guard _).mp hy
      exact ⟨a,(ih _ _ (goodU_put hu n) hl _ _ _ (putU_val R.upper eu hu v q hU n a) (putU_other R.lower el hl w q hL n (R.upper a))).mp H⟩
    · rintro ⟨a,H⟩
      exact ⟨R.upper a,(R.upper_guard _).mpr ⟨a,rfl⟩,(ih _ _ (goodU_put hu n) hl _ _ _ (putU_val R.upper eu hu v q hU n a) (putU_other R.lower el hl w q hL n (R.upper a))).mpr H⟩
  | allL n p ih =>
    simp only [Query.compile, Query.eval, uGuard, lGuard, hi, lo, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put_same]
    change (∀ y, m 5 (ρ 0) y → (mapFormula ρ (p.compile eu (put el n (lSlot n)))).eval m (put q (lSlot n) y)) ↔ _
    constructor
    · intro H a
      apply (ih _ _ hu (goodL_put hl n) _ _ _ (putL_other R.upper eu hu v q hU n (R.lower a)) (putL_val R.lower el hl w q hL n a)).mp
      exact H _ ((R.lower_guard _).mpr ⟨a,rfl⟩)
    · intro H y hy
      obtain ⟨a,rfl⟩ := (R.lower_guard _).mp hy
      exact (ih _ _ hu (goodL_put hl n) _ _ _ (putL_other R.upper eu hu v q hU n (R.lower a)) (putL_val R.lower el hl w q hL n a)).mpr (H a)
  | exL n p ih =>
    simp only [Query.compile, Query.eval, uGuard, lGuard, hi, lo, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put_same]
    change (∃ y, m 5 (ρ 0) y ∧ (mapFormula ρ (p.compile eu (put el n (lSlot n)))).eval m (put q (lSlot n) y)) ↔ _
    constructor
    · rintro ⟨y,hy,H⟩
      obtain ⟨a,rfl⟩ := (R.lower_guard _).mp hy
      exact ⟨a,(ih _ _ hu (goodL_put hl n) _ _ _ (putL_other R.upper eu hu v q hU n (R.lower a)) (putL_val R.lower el hl w q hL n a)).mp H⟩
    · rintro ⟨a,H⟩
      exact ⟨R.lower a,(R.lower_guard _).mpr ⟨a,rfl⟩,(ih _ _ hu (goodL_put hl n) _ _ _ (putL_other R.upper eu hu v q hU n (R.lower a)) (putL_val R.lower el hl w q hL n a)).mpr H⟩

end MLEST.Reference.MixedTableSyntax
