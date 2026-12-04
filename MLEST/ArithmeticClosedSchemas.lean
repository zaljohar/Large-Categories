import MLEST.ArithmeticReservoirSyntax

/-! Close the whole arithmetic schema instance, including ALL of its
number and set parameters. This is the interface needed for synchronous
named-stage transfer. It is not enough to transfer instances evaluated
only at standard ground parameter values separately. -/
namespace MLEST.CompositionArithmetic.ArithmeticRelational
open MLEST.Reference.ArithmeticReservoir (compQ compQ_correct)

variable {N S : Type}

/-- An overestimate of free de Bruijn indices (for both sorts).
Under a binder we deliberately do not decrease the estimate. -/
def width : RelFormula → Nat
  | .eq i j | .succ i j | .mem i j => max i j + 1
  | .zero i => i+1
  | .add i j k | .mul i j k => max (max i j) k + 1
  | .neg p | .allNum p | .exNum p | .allSet p | .exSet p => width p
  | .conj p q => max (width p) (width q)

private theorem push_agree {X : Type} (b : Nat) (x : X) (v w : Nat → X)
    (h : ∀ i < b, v i = w i) : ∀ i < b, push x v i = push x w i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

/-- No external truth predicate is needed to close an instance: evaluation
is insensitive to all variables beyond this computable finite bound. -/
theorem eval_agree_width (M : ArithModel N S) (p : RelFormula)
    (v v' : Nat → N) (w w' : Nat → S)
    (hv : ∀ i < width p, v i = v' i) (hw : ∀ i < width p, w i = w' i) :
    p.eval M v w ↔ p.eval M v' w' := by
  induction p generalizing v v' w w' with
  | eq i j =>
    simp only [RelFormula.eval,hv i (by simp [width]),hv j (by simp [width])]
  | zero i => simp only [RelFormula.eval,hv i (by simp [width])]
  | succ i j =>
    simp only [RelFormula.eval,hv i (by simp [width]),hv j (by simp [width])]
  | add i j k =>
    have hi : i < width (.add i j k) := by simp [width]
    have hj : j < width (.add i j k) := by simp [width]
    have hk : k < width (.add i j k) := by simp [width]
    simp only [RelFormula.eval,hv i hi,hv j hj,hv k hk]
  | mul i j k =>
    have hi : i < width (.mul i j k) := by simp [width]
    have hj : j < width (.mul i j k) := by simp [width]
    have hk : k < width (.mul i j k) := by simp [width]
    simp only [RelFormula.eval,hv i hi,hv j hj,hv k hk]
  | mem i j => simp only [RelFormula.eval,hv i (by simp [width]),hw j (by simp [width])]
  | neg p ih => exact not_congr (ih v v' w w' hv hw)
  | conj p q ihp ihq =>
    exact and_congr
      (ihp v v' w w' (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _)))
        (fun i hi => hw i (lt_of_lt_of_le hi (le_max_left _ _))))
      (ihq v v' w w' (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))
        (fun i hi => hw i (lt_of_lt_of_le hi (le_max_right _ _))))
  | allNum p ih =>
    change (∀ a, p.eval M (push a v) w) ↔ ∀ a, p.eval M (push a v') w'
    exact forall_congr' (fun a => ih _ _ _ _ (push_agree _ a v v' hv) hw)
  | exNum p ih =>
    change (∃ a, p.eval M (push a v) w) ↔ ∃ a, p.eval M (push a v') w'
    exact exists_congr (fun a => ih _ _ _ _ (push_agree _ a v v' hv) hw)
  | allSet p ih =>
    change (∀ a, p.eval M v (push a w)) ↔ ∀ a, p.eval M v' (push a w')
    exact forall_congr' (fun a => ih _ _ _ _ hv (push_agree _ a w w' hw))
  | exSet p ih =>
    change (∃ a, p.eval M v (push a w)) ↔ ∃ a, p.eval M v' (push a w')
    exact exists_congr (fun a => ih _ _ _ _ hv (push_agree _ a w w' hw))

/-- Fill the first `k` positions with an arbitrary valuation and leave
the tail equal to the original valuation. -/
def «prefix» {X : Type} (k : Nat) (v tail : Nat → X) : Nat → X :=
  fun i => if i < k then v i else tail (i-k)

@[simp] theorem prefix_zero {X : Type} (v tail : Nat → X) : «prefix» 0 v tail = tail := by
  funext i; simp [«prefix»]

theorem prefix_succ {X : Type} (k : Nat) (v tail : Nat → X) :
    «prefix» (k+1) v tail = «prefix» k v (push (v k) tail) := by
  funext i
  by_cases hi : i < k
  · simp [«prefix»,hi,show i < k+1 by omega]
  · by_cases he : i = k
    · subst i; simp [«prefix»,push]
    · have hge : k+1 ≤ i := by omega
      have hn : i - k = (i-(k+1))+1 := by omega
      simp [«prefix»,hi,not_lt_of_ge hge,hn,push]

def allNums : Nat → RelFormula → RelFormula
  | 0,p => p
  | k+1,p => .allNum (allNums k p)
def allSets : Nat → RelFormula → RelFormula
  | 0,p => p
  | k+1,p => .allSet (allSets k p)

/-- Quantifying a finite «prefix» is exactly quantifying all possible
values for that «prefix». The order of the «prefix» is de Bruijn order. -/
theorem allNums_eval (M : ArithModel N S) (k : Nat) (p : RelFormula)
    (v : Nat → N) (w : Nat → S) :
    (allNums k p).eval M v w ↔ ∀ t : Nat → N, p.eval M («prefix» k t v) w := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro h t; simpa [allNums] using h
    · intro h; simpa [allNums] using h v
  | succ k ih =>
    change (∀ a, (allNums k p).eval M (push a v) w) ↔ _
    simp only [ih]
    constructor
    · intro H t
      rw [prefix_succ]; exact H (t k) t
    · intro H a t
      let u := put t k a
      have he : «prefix» (k+1) u v = «prefix» k t (push a v) := by
        rw [prefix_succ]
        have hu : u k = a := by simp [u,put]
        rw [hu]
        funext i
        by_cases hi : i < k
        · have hne : i ≠ k := by omega
          simp [«prefix»,hi,u,put,hne]
        · simp [«prefix»,hi]
      rw [← he]; exact H u

theorem allSets_eval (M : ArithModel N S) (k : Nat) (p : RelFormula)
    (v : Nat → N) (w : Nat → S) :
    (allSets k p).eval M v w ↔ ∀ t : Nat → S, p.eval M v («prefix» k t w) := by
  induction k generalizing w with
  | zero =>
    constructor
    · intro h t; simpa [allSets] using h
    · intro h; simpa [allSets] using h w
  | succ k ih =>
    change (∀ a, (allSets k p).eval M v (push a w)) ↔ _
    simp only [ih]
    constructor
    · intro H t
      rw [prefix_succ]; exact H (t k) t
    · intro H a t
      let u := put t k a
      have he : «prefix» (k+1) u w = «prefix» k t (push a w) := by
        rw [prefix_succ]
        have hu : u k = a := by simp [u,put]
        rw [hu]
        funext i
        by_cases hi : i < k
        · have hne : i ≠ k := by omega
          simp [«prefix»,hi,u,put,hne]
        · simp [«prefix»,hi]
      rw [← he]; exact H u

/-- A single finite sentence for the complete parameter-universal
instance. No assumption that parameter valuations are standard. -/
def closeRel (p : RelFormula) : RelFormula := allNums (width p) (allSets (width p) p)

theorem closeRel_correct (M : ArithModel N S) (p : RelFormula) (v : Nat → N) (w : Nat → S) :
    (closeRel p).eval M v w ↔ ∀ t u, p.eval M t u := by
  rw [closeRel,allNums_eval]
  simp only [allSets_eval]
  constructor
  · intro H t u
    exact (eval_agree_width M p _ t _ u
      (fun i hi => by simp [«prefix»,hi]) (fun i hi => by simp [«prefix»,hi])).mp (H t u)
  · intro H t u
    exact H _ _

/-- Induction for the same arbitrary formula and parameter valuations as
in the original `Z2Ind` definition, including impredicative instances. -/
def implies (p q : RelFormula) : RelFormula := .neg (.conj p (.neg q))

theorem implies_eval (M : ArithModel N S) (p q : RelFormula) (v : Nat → N) (w : Nat → S) :
    (implies p q).eval M v w ↔ (p.eval M v w → q.eval M v w) := by
  classical
  simp only [implies,RelFormula.eval]
  tauto

def inst (p : ArithFormula) (d a : Nat) : RelFormula :=
  formulaQ (put (fun i => i+d) 0 a) id p

def indQ (p : ArithFormula) : RelFormula :=
  implies (.exNum (.conj (.zero 0) (inst p 1 0)))
    (implies (.allNum (.allNum (implies (.succ 1 0) (implies (inst p 2 1) (inst p 2 0)))))
      (.allNum (inst p 1 0)))

theorem indQ_correct (M : ArithModel N S) (p : ArithFormula) (v : Nat → N) (w : Nat → S) :
    (indQ p).eval M v w ↔
      (p.eval M (put v 0 M.zero) w →
       (∀ n, p.eval M (put v 0 n) w → p.eval M (put v 0 (M.succ n)) w) →
       ∀ n, p.eval M (put v 0 n) w) := by
  classical
  have h1 (x : N) : (inst p 1 0).eval M (push x v) w ↔ p.eval M (put v 0 x) w := by
    apply formulaQ_correct
    · intro i; by_cases hi : i = 0 <;> simp [inst,put,hi,push]
    · intro i; rfl
  have h2 (x y : N) : (inst p 2 1).eval M (push y (push x v)) w ↔ p.eval M (put v 0 x) w := by
    apply formulaQ_correct
    · intro i; by_cases hi : i = 0 <;> simp [inst,put,hi,push,show ∀ j : Nat, j+2 = (j+1)+1 by omega]
    · intro i; rfl
  have h3 (x y : N) : (inst p 2 0).eval M (push y (push x v)) w ↔ p.eval M (put v 0 y) w := by
    apply formulaQ_correct
    · intro i; by_cases hi : i = 0 <;> simp [inst,put,hi,push,show ∀ j : Nat, j+2 = (j+1)+1 by omega]
    · intro i; rfl
  have hb : (∃ x, M.zero = x ∧ (inst p 1 0).eval M (push x v) w) ↔ p.eval M (put v 0 M.zero) w := by
    constructor
    · rintro ⟨x,rfl,h⟩; exact (h1 _).mp h
    · intro h; exact ⟨M.zero,rfl,(h1 _).mpr h⟩
  have hs : (∀ x y, M.succ x = y → (inst p 2 1).eval M (push y (push x v)) w →
        (inst p 2 0).eval M (push y (push x v)) w) ↔
      ∀ x, p.eval M (put v 0 x) w → p.eval M (put v 0 (M.succ x)) w := by
    constructor
    · intro h x hx; exact (h3 _ _).mp (h x _ rfl ((h2 _ _).mpr hx))
    · intro h x y he hx; subst y; exact (h3 _ _).mpr (h x ((h2 _ _).mp hx))
  simp only [indQ,implies_eval,RelFormula.eval,push_zero,push_succ]
  rw [hb,hs]
  simp only [h1]

/-- Both complete schemas are reduced to sentence truth. This is a
semantic equivalence, not an assumption of arithmetic closure. -/
theorem closed_comprehension_iff (M : ArithModel N S) (v : Nat → N) (w : Nat → S) :
    (∀ p : ArithFormula, (closeRel (compQ p)).eval M v w) ↔ Z2Comp M := by
  constructor
  · intro H p t u
    exact (compQ_correct M p t u).mp ((closeRel_correct M _ v w).mp (H p) t u)
  · intro H p
    exact (closeRel_correct M _ v w).mpr (fun t u => (compQ_correct M p t u).mpr (H p t u))

theorem closed_induction_iff (M : ArithModel N S) (v : Nat → N) (w : Nat → S) :
    (∀ p : ArithFormula, (closeRel (indQ p)).eval M v w) ↔ Z2Ind M := by
  constructor
  · intro H p t u
    exact (indQ_correct M p t u).mp ((closeRel_correct M _ v w).mp (H p) t u)
  · intro H p
    exact (closeRel_correct M _ v w).mpr (fun t u => (indQ_correct M p t u).mpr (H p t u))

end MLEST.CompositionArithmetic.ArithmeticRelational
