import MLEST.CompositionArithmetic

/-! Eliminate arithmetic function terms using finite relational queries.
Number and set binders push independent de Bruijn environments. This
module is independent of reservoirs, so the same translation can be
used for ground truth and for the shifted arithmetic schemas. -/
namespace MLEST.CompositionArithmetic.ArithmeticRelational
universe u v
variable {N : Type u} {S : Type v}

def push {X : Type u} (x : X) (w : Nat → X) : Nat → X
  | 0 => x
  | n+1 => w n

@[simp] theorem push_zero {X : Type u} (x : X) (w : Nat → X) : push x w 0 = x := rfl
@[simp] theorem push_succ {X : Type u} (x : X) (w : Nat → X) (n : Nat) : push x w (n+1) = w n := rfl

inductive RelFormula where
  | eq : Nat → Nat → RelFormula
  | zero : Nat → RelFormula
  | succ : Nat → Nat → RelFormula
  | add : Nat → Nat → Nat → RelFormula
  | mul : Nat → Nat → Nat → RelFormula
  | mem : Nat → Nat → RelFormula
  | neg : RelFormula → RelFormula
  | conj : RelFormula → RelFormula → RelFormula
  | allNum : RelFormula → RelFormula
  | exNum : RelFormula → RelFormula
  | allSet : RelFormula → RelFormula
  | exSet : RelFormula → RelFormula

def RelFormula.eval (M : ArithModel N S) (n : Nat → N) (s : Nat → S) : RelFormula → Prop
  | .eq i j => n i = n j
  | .zero i => M.zero = n i
  | .succ i j => M.succ (n i) = n j
  | .add i j k => M.add (n i) (n j) = n k
  | .mul i j k => M.mul (n i) (n j) = n k
  | .mem i j => M.mem (n i) (s j)
  | .neg p => ¬ p.eval M n s
  | .conj p q => p.eval M n s ∧ q.eval M n s
  | .allNum p => ∀ x, p.eval M (push x n) s
  | .exNum p => ∃ x, p.eval M (push x n) s
  | .allSet p => ∀ x, p.eval M n (push x s)
  | .exSet p => ∃ x, p.eval M n (push x s)

def termQ (e : Nat → Nat) (z : Nat) : ArithTerm → RelFormula
  | .var i => .eq (e i) z
  | .zero => .zero z
  | .succ t => .exNum (.conj (termQ (fun i => e i+1) 0 t) (.succ 0 (z+1)))
  | .add t s => .exNum (.exNum (.conj (termQ (fun i => e i+2) 1 t)
      (.conj (termQ (fun i => e i+2) 0 s) (.add 1 0 (z+2)))))
  | .mul t s => .exNum (.exNum (.conj (termQ (fun i => e i+2) 1 t)
      (.conj (termQ (fun i => e i+2) 0 s) (.mul 1 0 (z+2)))))

theorem termQ_correct (M : ArithModel N S) (t : ArithTerm) (e : Nat → Nat) (z : Nat)
    (n : Nat → N) (s : Nat → S) (v : Nat → N) (hv : ∀ i, n (e i) = v i) :
    (termQ e z t).eval M n s ↔ t.eval M v = n z := by
  induction t generalizing e z n with
  | var i => simp [termQ,RelFormula.eval,ArithTerm.eval,hv]
  | zero => rfl
  | succ t ih =>
    change (∃ a, (termQ (fun i => e i+1) 0 t).eval M (push a n) s ∧
      M.succ a = n z) ↔ M.succ (t.eval M v) = n z
    constructor
    · rintro ⟨a,ha,he⟩
      have h := (ih (fun i => e i+1) 0 (push a n) (by simpa using hv)).mp ha
      change t.eval M v = a at h
      rwa [← h] at he
    · intro h
      exact ⟨t.eval M v,(ih (fun i => e i+1) 0 (push (t.eval M v) n)
        (by simpa using hv)).mpr rfl,h⟩
  | add t r iht ihr =>
    change (∃ a b, (termQ (fun i => e i+2) 1 t).eval M (push b (push a n)) s ∧
      (termQ (fun i => e i+2) 0 r).eval M (push b (push a n)) s ∧ M.add a b = n z) ↔
      M.add (t.eval M v) (r.eval M v) = n z
    constructor
    · rintro ⟨a,b,ha,hb,h⟩
      have h₁ := (iht (fun i => e i+2) 1 (push b (push a n)) (by simpa using hv)).mp ha
      have h₂ := (ihr (fun i => e i+2) 0 (push b (push a n)) (by simpa using hv)).mp hb
      change t.eval M v = a at h₁
      change r.eval M v = b at h₂
      rwa [← h₁,← h₂] at h
    · intro h
      refine ⟨t.eval M v,r.eval M v,?_,?_,h⟩
      · exact (iht (fun i => e i+2) 1 _ (by simpa using hv)).mpr rfl
      · exact (ihr (fun i => e i+2) 0 _ (by simpa using hv)).mpr rfl
  | mul t r iht ihr =>
    change (∃ a b, (termQ (fun i => e i+2) 1 t).eval M (push b (push a n)) s ∧
      (termQ (fun i => e i+2) 0 r).eval M (push b (push a n)) s ∧ M.mul a b = n z) ↔
      M.mul (t.eval M v) (r.eval M v) = n z
    constructor
    · rintro ⟨a,b,ha,hb,h⟩
      have h₁ := (iht (fun i => e i+2) 1 (push b (push a n)) (by simpa using hv)).mp ha
      have h₂ := (ihr (fun i => e i+2) 0 (push b (push a n)) (by simpa using hv)).mp hb
      change t.eval M v = a at h₁
      change r.eval M v = b at h₂
      rwa [← h₁,← h₂] at h
    · intro h
      refine ⟨t.eval M v,r.eval M v,?_,?_,h⟩
      · exact (iht (fun i => e i+2) 1 _ (by simpa using hv)).mpr rfl
      · exact (ihr (fun i => e i+2) 0 _ (by simpa using hv)).mpr rfl

def formulaQ (e f : Nat → Nat) : ArithFormula → RelFormula
  | .eq t s => .exNum (.exNum (.conj (termQ (fun i => e i+2) 1 t)
      (.conj (termQ (fun i => e i+2) 0 s) (.eq 1 0))))
  | .mem t i => .exNum (.conj (termQ (fun j => e j+1) 0 t) (.mem 0 (f i)))
  | .neg p => .neg (formulaQ e f p)
  | .conj p q => .conj (formulaQ e f p) (formulaQ e f q)
  | .allNum i p => .allNum (formulaQ (put (fun j => e j+1) i 0) f p)
  | .allSet i p => .allSet (formulaQ e (put (fun j => f j+1) i 0) p)

theorem push_valuation {X : Type u} (e : Nat → Nat) (n v : Nat → X)
    (hv : ∀ i, n (e i) = v i) (i : Nat) (x : X) :
    ∀ j, push x n (put (fun k => e k+1) i 0 j) = put v i x j := by
  intro j
  by_cases h : j = i
  · simp [put,h]
  · simp [put,h,hv]

/-- Function-term elimination preserves every formula, including repeated
binders, arbitrary parameters, and alternating second-order quantifiers. -/
theorem formulaQ_correct (M : ArithModel N S) (p : ArithFormula) (e f : Nat → Nat)
    (n v : Nat → N) (s w : Nat → S)
    (hv : ∀ i, n (e i) = v i) (hw : ∀ i, s (f i) = w i) :
    (formulaQ e f p).eval M n s ↔ p.eval M v w := by
  induction p generalizing e f n v s w with
  | eq t r =>
    change (∃ a b, (termQ (fun i => e i+2) 1 t).eval M (push b (push a n)) s ∧
      (termQ (fun i => e i+2) 0 r).eval M (push b (push a n)) s ∧ a = b) ↔ _
    constructor
    · rintro ⟨a,b,ha,hb,h⟩
      have ha' := (termQ_correct M t (fun i => e i+2) 1 _ s v (by simpa using hv)).mp ha
      have hb' := (termQ_correct M r (fun i => e i+2) 0 _ s v (by simpa using hv)).mp hb
      exact ha'.trans (h.trans hb'.symm)
    · intro h
      refine ⟨t.eval M v,r.eval M v,?_,?_,h⟩
      · exact (termQ_correct M t (fun i => e i+2) 1 _ s v (by simpa using hv)).mpr rfl
      · exact (termQ_correct M r (fun i => e i+2) 0 _ s v (by simpa using hv)).mpr rfl
  | mem t i =>
    change (∃ a, (termQ (fun j => e j+1) 0 t).eval M (push a n) s ∧ M.mem a (s (f i))) ↔ _
    constructor
    · rintro ⟨a,ha,h⟩
      have h' := (termQ_correct M t (fun j => e j+1) 0 _ s v (by simpa using hv)).mp ha
      change t.eval M v = a at h'
      change M.mem (t.eval M v) (w i)
      rw [h',← hw i]; exact h
    · intro h
      refine ⟨t.eval M v,(termQ_correct M t (fun j => e j+1) 0 _ s v (by simpa using hv)).mpr rfl,?_⟩
      rw [hw i]; exact h
  | neg p ih => exact not_congr (ih e f n v s w hv hw)
  | conj p q ihp ihq => exact and_congr (ihp e f n v s w hv hw) (ihq e f n v s w hv hw)
  | allNum i p ih =>
    apply forall_congr'
    intro x
    exact ih _ f _ _ s w (push_valuation e n v hv i x) hw
  | allSet i p ih =>
    apply forall_congr'
    intro x
    exact ih e _ n v _ _ hv (push_valuation f s w hw i x)

theorem formulaQ_identity (M : ArithModel N S) (p : ArithFormula) (v : Nat → N) (w : Nat → S) :
    (formulaQ id id p).eval M v w ↔ p.eval M v w :=
  formulaQ_correct M p id id v v w w (fun _ => rfl) (fun _ => rfl)

end MLEST.CompositionArithmetic.ArithmeticRelational
