import MLEST.StageArithmeticAtoms

/-! The arithmetic compiler into the positive auxiliary language.
The finite formula produced here can be passed directly to the actual
NamedStageDiagram.transferAt theorem. -/
namespace MLEST.Reference.StageArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational

def compile : RelFormula → Nat → (Nat → T) → (Nat → T) → Q
  | .eq i j, _, n, _ => .eq (n i) (n j)
  | .zero i, _, n, _ => .eq zeroCode (n i)
  | .succ i j, _, n, _ => graph2Q succCode (n i) (n j)
  | .add i j k, _, n, _ => graph3Q addCode (n i) (n j) (n k)
  | .mul i j k, _, n, _ => graph3Q mulCode (n i) (n j) (n k)
  | .mem i j, _, n, s => .mem 8 (n i) (s j)
  | .neg p, d, n, s => .neg (compile p d n s)
  | .conj p q, d, n, s => .conj (compile p d n s) (compile q d n s)
  | .allNum p, d, n, s => .all d (.impl (numberGuard (.var d)) (compile p (d+1) (push (.var d) n) s))
  | .exNum p, d, n, s => .ex d (.conj (numberGuard (.var d)) (compile p (d+1) (push (.var d) n) s))
  | .allSet p, d, n, s => .all d (.impl (setGuard (.var d)) (compile p (d+1) n (push (.var d) s)))
  | .exSet p, d, n, s => .ex d (.conj (setGuard (.var d)) (compile p (d+1) n (push (.var d) s)))

theorem compile_low (p : RelFormula) (d : Nat) (n s : Nat → T) :
    (compile p d n s).belowLevel 9 := by
  induction p generalizing d n s <;> simp [compile,graph2Q,graph3Q,tripleQ,pairQ,
    singletonQ,doubletonQ,allLabel,exLabel,numberGuard,setGuard,labelGuard,codeGuard,
    MLEST.Formula.belowLevel, *]

def Bounded (d : Nat) : T → Prop
  | .par _ => True
  | .var i => 5 ≤ i ∧ i < d

theorem bounded_safe {d : Nat} {t : T} (h : Bounded d t) : Safe [0,1,2,3,4] t := by
  cases t with
  | par _ => trivial
  | var i =>
    change 5 ≤ i ∧ i < d at h
    simp [Safe] <;> omega

theorem bounded_raise {d : Nat} {t : T} (h : Bounded d t) : Bounded (d+1) t := by
  cases t with
  | par _ => trivial
  | var i => exact ⟨h.1, Nat.lt.step h.2⟩

theorem bounded_push {d : Nat} (hd : 5 ≤ d) {e : Nat → T} (h : ∀ i, Bounded d (e i)) :
    ∀ i, Bounded (d+1) (push (.var d) e i) := by
  intro i; cases i with
  | zero => exact ⟨hd,by omega⟩
  | succ i => exact bounded_raise (h i)

theorem bounded_keep {Y : Type} (ρ : P → Y) (w : Nat → Y) {d : Nat} (a : Y)
    {t : T} (h : Bounded d t) : value ρ (put w d a) t = value ρ w t := by
  apply value_put
  cases t with
  | par _ => trivial
  | var i =>
    change 5 ≤ i ∧ i < d at h
    simp [Safe] <;> omega

theorem push_keep {Y X : Type} (ρ : P → Y) (w : Nat → Y) {d : Nat} (a : X) (f : X → Y)
    (e : Nat → T) (v : Nat → X) (h : ∀ i, Bounded d (e i)) (hv : ∀ i, value ρ w (e i) = f (v i)) :
    ∀ i, value ρ (put w d (f a)) (push (.var d) e i) = f (push a v i) := by
  intro i; cases i with
  | zero => simp [value,mapTerm,MLEST.Term.eval,put]
  | succ i => exact (bounded_keep ρ w (f a) (h i)).trans (hv i)

/-- Semantic interface for one arithmetic interpretation. The range of
`sets` must be EXACTLY the set guard, including all represented subsets.
No arithmetic induction or comprehension is assumed in this interface. -/
structure Reading {N S Y : Type} (M : ArithModel N S) (r : Membership Y) (ρ : P → Y) where
  num : N → Y
  sets : S → Y
  num_inj : Function.Injective num
  zero : ρ 2 = num M.zero
  number : ∀ a, (r 5 (ρ 0) a ∧ r 8 a (ρ 1)) ↔ ∃ n, num n = a
  subset : ∀ w t, Safe [4] t → (truth r ρ w (setGuard t) ↔ ∃ s, sets s = value ρ w t)
  succ : ∀ w t u a b, Safe [0,1,2,3,4] t → Safe [0,1,2,3,4] u →
    value ρ w t = num a → value ρ w u = num b →
    (truth r ρ w (graph2Q succCode t u) ↔ M.succ a = b)
  add : ∀ w t u v a b c, Safe [0,1,2,3,4] t → Safe [0,1,2,3,4] u → Safe [0,1,2,3,4] v →
    value ρ w t = num a → value ρ w u = num b → value ρ w v = num c →
    (truth r ρ w (graph3Q addCode t u v) ↔ M.add a b = c)
  mul : ∀ w t u v a b c, Safe [0,1,2,3,4] t → Safe [0,1,2,3,4] u → Safe [0,1,2,3,4] v →
    value ρ w t = num a → value ρ w u = num b → value ρ w v = num c →
    (truth r ρ w (graph3Q mulCode t u v) ↔ M.mul a b = c)
  mem : ∀ a b, r 8 (num a) (sets b) ↔ M.mem a b

namespace Reading
variable {N S Y : Type} {M : ArithModel N S} {r : Membership Y} {ρ : P → Y} (R : Reading M r ρ)

theorem number_correct (w : Nat → Y) (t : T) :
    truth r ρ w (numberGuard t) ↔ ∃ a, R.num a = value ρ w t := R.number _

theorem number_bound (w : Nat → Y) (d : Nat) (y : Y) :
    truth r ρ (put w d y) (numberGuard (.var d)) ↔ ∃ a, R.num a = y := by
  simpa [value,mapTerm,MLEST.Term.eval,put] using R.number_correct (put w d y) (.var d)

theorem set_bound (w : Nat → Y) (d : Nat) (hd : 5 ≤ d) (y : Y) :
    truth r ρ (put w d y) (setGuard (.var d)) ↔ ∃ a, R.sets a = y := by
  have h : Safe [4] (.var d) := by simp [Safe] <;> omega
  simpa [value,mapTerm,MLEST.Term.eval,put] using R.subset (put w d y) (.var d) h

set_option maxHeartbeats 2000000 in
theorem correct (p : RelFormula) (d : Nat) (hd : 5 ≤ d) (n s : Nat → T)
    (hn : ∀ i, Bounded d (n i)) (hs : ∀ i, Bounded d (s i)) (w : Nat → Y)
    (v : Nat → N) (u : Nat → S) (hv : ∀ i, value ρ w (n i) = R.num (v i))
    (hu : ∀ i, value ρ w (s i) = R.sets (u i)) :
    truth r ρ w (compile p d n s) ↔ p.eval M v u := by
  induction p generalizing d n s w v u with
  | eq i j =>
    change value ρ w (n i) = value ρ w (n j) ↔ v i = v j
    simp only [hv]; exact ⟨fun h => R.num_inj h,congrArg R.num⟩
  | zero i =>
    change ρ 2 = value ρ w (n i) ↔ M.zero = v i
    rw [R.zero,hv]; exact ⟨fun h => R.num_inj h,congrArg R.num⟩
  | succ i j => exact R.succ w _ _ _ _ (bounded_safe (hn i)) (bounded_safe (hn j)) (hv i) (hv j)
  | add i j k =>
    exact R.add w _ _ _ _ _ _ (bounded_safe (hn i)) (bounded_safe (hn j))
      (bounded_safe (hn k)) (hv i) (hv j) (hv k)
  | mul i j k =>
    exact R.mul w _ _ _ _ _ _ (bounded_safe (hn i)) (bounded_safe (hn j))
      (bounded_safe (hn k)) (hv i) (hv j) (hv k)
  | mem i j =>
    change r 8 (value ρ w (n i)) (value ρ w (s j)) ↔ M.mem (v i) (u j)
    simp only [hv,hu]; exact R.mem _ _
  | neg p ih => exact not_congr (ih d hd n s hn hs w v u hv hu)
  | conj p q ihp ihq => exact and_congr (ihp d hd n s hn hs w v u hv hu) (ihq d hd n s hn hs w v u hv hu)
  | allNum p ih =>
    change (∀ y, truth r ρ (put w d y) (numberGuard (.var d)) →
      truth r ρ (put w d y) (compile p (d+1) (push (.var d) n) s)) ↔ ∀ a, p.eval M (push a v) u
    have hb (a : N) := ih (d+1) (by omega) _ _ (bounded_push hd hn)
      (fun i => bounded_raise (hs i)) (put w d (R.num a)) (push a v) u
      (push_keep ρ w a R.num n v hn hv) (fun i => (bounded_keep ρ w _ (hs i)).trans (hu i))
    constructor
    · intro H a; exact (hb a).mp (H _ ((R.number_bound w d _).mpr ⟨a,rfl⟩))
    · intro H y hy; obtain ⟨a,rfl⟩ := (R.number_bound w d y).mp hy; exact (hb a).mpr (H a)
  | exNum p ih =>
    change (∃ y, truth r ρ (put w d y) (numberGuard (.var d)) ∧
      truth r ρ (put w d y) (compile p (d+1) (push (.var d) n) s)) ↔ ∃ a, p.eval M (push a v) u
    have hb (a : N) := ih (d+1) (by omega) _ _ (bounded_push hd hn)
      (fun i => bounded_raise (hs i)) (put w d (R.num a)) (push a v) u
      (push_keep ρ w a R.num n v hn hv) (fun i => (bounded_keep ρ w _ (hs i)).trans (hu i))
    constructor
    · rintro ⟨y,hy,h⟩; obtain ⟨a,rfl⟩ := (R.number_bound w d y).mp hy; exact ⟨a,(hb a).mp h⟩
    · rintro ⟨a,h⟩; exact ⟨_,(R.number_bound w d _).mpr ⟨a,rfl⟩,(hb a).mpr h⟩
  | allSet p ih =>
    change (∀ y, truth r ρ (put w d y) (setGuard (.var d)) →
      truth r ρ (put w d y) (compile p (d+1) n (push (.var d) s))) ↔ ∀ a, p.eval M v (push a u)
    have hb (a : S) := ih (d+1) (by omega) _ _ (fun i => bounded_raise (hn i))
      (bounded_push hd hs) (put w d (R.sets a)) v (push a u)
      (fun i => (bounded_keep ρ w _ (hn i)).trans (hv i)) (push_keep ρ w a R.sets s u hs hu)
    constructor
    · intro H a; exact (hb a).mp (H _ ((R.set_bound w d hd _).mpr ⟨a,rfl⟩))
    · intro H y hy; obtain ⟨a,rfl⟩ := (R.set_bound w d hd y).mp hy; exact (hb a).mpr (H a)
  | exSet p ih =>
    change (∃ y, truth r ρ (put w d y) (setGuard (.var d)) ∧
      truth r ρ (put w d y) (compile p (d+1) n (push (.var d) s))) ↔ ∃ a, p.eval M v (push a u)
    have hb (a : S) := ih (d+1) (by omega) _ _ (fun i => bounded_raise (hn i))
      (bounded_push hd hs) (put w d (R.sets a)) v (push a u)
      (fun i => (bounded_keep ρ w _ (hn i)).trans (hv i)) (push_keep ρ w a R.sets s u hs hu)
    constructor
    · rintro ⟨y,hy,h⟩; obtain ⟨a,rfl⟩ := (R.set_bound w d hd y).mp hy; exact ⟨a,(hb a).mp h⟩
    · rintro ⟨a,h⟩; exact ⟨_,(R.set_bound w d hd _).mpr ⟨a,rfl⟩,(hb a).mpr h⟩

end Reading

/-- Compile an entire parameter-universal sentence using the zero and
number-domain codes as dummy initial values for the two sorts. -/
def sentence (p : RelFormula) : Q := compile (closeRel p) 5 (fun _ => zeroCode) (fun _ => numCode)

theorem sentence_low (p : RelFormula) : (sentence p).belowLevel 9 := compile_low _ _ _ _

theorem Reading.sentence_correct {N S Y : Type} {M : ArithModel N S} {r : Membership Y} {ρ : P → Y}
    (R : Reading M r ρ) (top : S) (htop : R.sets top = ρ 1) (p : RelFormula) (w : Nat → Y) :
    truth r ρ w (sentence p) ↔ ∀ v u, p.eval M v u := by
  exact (R.correct (closeRel p) 5 le_rfl (fun _ => zeroCode) (fun _ => numCode) (fun _ => True.intro) (fun _ => True.intro) w
    (fun _ => M.zero) (fun _ => top) (fun _ => R.zero) (fun _ => htop.symm)).trans
    (closeRel_correct M p _ _)

end MLEST.Reference.StageArithmetic
