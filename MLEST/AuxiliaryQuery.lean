import MLEST.AuxiliarySchema

/-! A common query compiler for both the elementary reservoir hull and the
auxiliary stage diagram. Literal labels and fixed-container codes are
separate parameters. Bound source variables use slots >= 4; the query
argument and the collection witness use slots 0 and 1. -/
namespace MLEST.Reference.StageQuery
open MLEST.CompositionArithmetic
variable {P X Y : Type}

abbrev Params (P : Type) := Option (P ⊕ P)
def label (p : P) : Params P := some (.inl p)
def code (p : P) : Params P := some (.inr p)

inductive Mode where
  | stage | hull

def Mode.guard (c : Mode) (t : MLEST.Term (Params P)) : MLEST.Formula (Params P) :=
  match c with
  | .stage => .mem 5 (.par none) t
  | .hull => .mem 3 t t

def Mode.guardSem (c : Mode) (m : Membership Y) (i y : Y) : Prop :=
  match c with
  | .stage => m 5 i y
  | .hull => m 3 y y

def Mode.firstRel : Mode → Nat | .stage => 7 | .hull => 1
def Mode.testRel : Mode → Nat | .stage => 8 | .hull => 2

def liftTerm (e : Nat → Nat) : MLEST.Term P → MLEST.Term (Params P)
  | .var i => .var (e i)
  | .par p => .par (label p)

/-- Only fixed-container formulas are interpreted by this compiler. -/
def compile (c : Mode) (p : MLEST.Formula P) (e : Nat → Nat) : MLEST.Formula (Params P) :=
  match p with
  | .eq a b => .eq (liftTerm e a) (liftTerm e b)
  | .mem n a b => if n = 1 then .mem c.firstRel (liftTerm e a) (liftTerm e b)
      else match b with
      | .par p => .mem c.testRel (liftTerm e a) (.par (code p))
      | .var _ => .neg (.eq (liftTerm e a) (liftTerm e a))
  | .neg p => .neg (compile c p e)
  | .conj p q => .conj (compile c p e) (compile c q e)
  | .disj p q => .disj (compile c p e) (compile c q e)
  | .impl p q => .impl (compile c p e) (compile c q e)
  | .iff p q => .iff (compile c p e) (compile c q e)
  | .all i p => .all (i+4) (.impl (c.guard (.var (i+4))) (compile c p (put e i (i+4))))
  | .ex i p => .ex (i+4) (.conj (c.guard (.var (i+4))) (compile c p (put e i (i+4))))

def evalTerm (t : P → X) (v : Nat → X) : MLEST.Term P → X
  | .var i => v i
  | .par p => t p

def eval (m : Membership X) (t : P → X) (s : P → Set X) (v : Nat → X) : MLEST.Formula P → Prop
  | .eq a b => evalTerm t v a = evalTerm t v b
  | .mem n a b => if n = 1 then m 1 (evalTerm t v a) (evalTerm t v b)
      else match b with | .par p => evalTerm t v a ∈ s p | .var _ => False
  | .neg p => ¬ eval m t s v p
  | .conj p q => eval m t s v p ∧ eval m t s v q
  | .disj p q => eval m t s v p ∨ eval m t s v q
  | .impl p q => eval m t s v p → eval m t s v q
  | .iff p q => eval m t s v p ↔ eval m t s v q
  | .all i p => ∀ x, eval m t s (put v i x) p
  | .ex i p => ∃ x, eval m t s (put v i x) p

def query (m : Membership X) (t : P → X) (s : P → Set X) (p : MLEST.Formula P) : Set X :=
  {x | eval m t s (fun _ => x) p}

/-- The source name either denotes an initially free variable (slot 0),
or its unique lexical binding slot. Repeated source binders are allowed. -/
def NameOK (e : Nat → Nat) : Prop := ∀ i, e i = 0 ∨ e i = i+4

theorem names_put (e : Nat → Nat) (h : NameOK e) (i : Nat) : NameOK (put e i (i+4)) := by
  intro k
  by_cases he : k = i
  · subst k; simp [put]
  · simpa only [put,if_neg he] using h k

theorem val_put (f : X → Y) (e : Nat → Nat) (he : NameOK e)
    (v : Nat → X) (w : Nat → Y) (hw : ∀ i, w (e i) = f (v i)) (i : Nat) (a : X) :
    ∀ k, put w (i+4) (f a) (put e i (i+4) k) = f (put v i a k) := by
  intro k
  by_cases hk : k = i
  · subst k; simp [put]
  · have hn : e k ≠ i+4 := by rcases he k with h | h <;> omega
    simp [put,hk,hn,hw]

theorem guard_correct (c : Mode) (M : Membership Y) (ρ : Params P → Y)
    (w : Nat → Y) (t : MLEST.Term (Params P)) :
    (mapFormula ρ (c.guard t)).eval M w ↔
      c.guardSem M (ρ none) ((mapTerm ρ t).eval w) := by
  cases c <;> rfl

theorem term_correct (f : X → Y) (t : P → X) (ρ : Params P → Y)
    (hρ : ∀ p, ρ (label p) = f (t p)) (v : Nat → X) (w : Nat → Y)
    (e : Nat → Nat) (hw : ∀ i, w (e i) = f (v i)) (a : MLEST.Term P) :
    (mapTerm ρ (liftTerm e a)).eval w = f (evalTerm t v a) := by
  cases a with
  | var i => exact hw i
  | par p => exact hρ p

/-- Semantic correctness of one compiler in both environments. No
formula satisfaction predicate is added to the object language. -/
theorem compile_correct (c : Mode) (m : Membership X) (M : Membership Y)
    (f : X → Y) (hf : Function.Injective f) (t : P → X) (s : P → Set X)
    (ρ : Params P → Y) (hρ : ∀ p, ρ (label p) = f (t p))
    (hguard : ∀ y, c.guardSem M (ρ none) y ↔ ∃ x, f x = y)
    (hfirst : ∀ x y, M c.firstRel (f x) (f y) ↔ m 1 x y)
    (htest : ∀ x p, M c.testRel (f x) (ρ (code p)) ↔ x ∈ s p)
    (p : MLEST.Formula P) (hp : FixedContainerFormula p)
    (e : Nat → Nat) (he : NameOK e) (v : Nat → X) (w : Nat → Y)
    (hw : ∀ i, w (e i) = f (v i)) :
    (mapFormula ρ (compile c p e)).eval M w ↔ eval m t s v p := by
  induction p generalizing e v w with
  | eq a b =>
    simp only [compile,mapFormula,MLEST.Formula.eval,eval,term_correct f t ρ hρ v w e hw]
    exact ⟨fun h => hf h,congrArg f⟩
  | mem n a b =>
    rcases hp with h | ⟨h,hp⟩
    · subst n
      simp only [compile,ite_true,mapFormula,MLEST.Formula.eval,eval,
        term_correct f t ρ hρ v w e hw]
      exact hfirst _ _
    · subst n
      cases b with
      | var i => exact False.elim hp
      | par p =>
        simp only [compile,show (2:Nat) ≠ 1 by decide,ite_false,mapFormula,
          MLEST.Formula.eval,eval,term_correct f t ρ hρ v w e hw]
        change M c.testRel (f (evalTerm t v a)) (ρ (code p)) ↔ evalTerm t v a ∈ s p
        exact htest _ _
  | neg p ih => exact not_congr (ih hp e he v w hw)
  | conj p q ihp ihq => exact and_congr (ihp hp.1 e he v w hw) (ihq hp.2 e he v w hw)
  | disj p q ihp ihq => exact or_congr (ihp hp.1 e he v w hw) (ihq hp.2 e he v w hw)
  | impl p q ihp ihq => exact imp_congr (ihp hp.1 e he v w hw) (ihq hp.2 e he v w hw)
  | iff p q ihp ihq => exact iff_congr (ihp hp.1 e he v w hw) (ihq hp.2 e he v w hw)
  | all i p ih =>
    change (∀ y, (mapFormula ρ (c.guard (.var (i+4)))).eval M (put w (i+4) y) →
      (mapFormula ρ (compile c p (put e i (i+4)))).eval M (put w (i+4) y)) ↔ _
    constructor
    · intro H a
      apply (ih hp _ (names_put e he i) _ _ (val_put f e he v w hw i a)).mp
      apply H
      apply (guard_correct c M ρ _ _).mpr
      simpa [mapTerm,MLEST.Term.eval,put] using (hguard (f a)).mpr ⟨a,rfl⟩
    · intro H y hy
      have hg := (guard_correct c M ρ _ _).mp hy
      have hg' : c.guardSem M (ρ none) y := by simpa [mapTerm,MLEST.Term.eval,put] using hg
      obtain ⟨a,rfl⟩ := (hguard y).mp hg'
      exact (ih hp _ (names_put e he i) _ _ (val_put f e he v w hw i a)).mpr (H a)
  | ex i p ih =>
    change (∃ y, (mapFormula ρ (c.guard (.var (i+4)))).eval M (put w (i+4) y) ∧
      (mapFormula ρ (compile c p (put e i (i+4)))).eval M (put w (i+4) y)) ↔ _
    constructor
    · rintro ⟨y,hy,H⟩
      have hg := (guard_correct c M ρ _ _).mp hy
      have hg' : c.guardSem M (ρ none) y := by simpa [mapTerm,MLEST.Term.eval,put] using hg
      obtain ⟨a,rfl⟩ := (hguard y).mp hg'
      exact ⟨a,(ih hp _ (names_put e he i) _ _ (val_put f e he v w hw i a)).mp H⟩
    · rintro ⟨a,H⟩
      refine ⟨f a,?_,(ih hp _ (names_put e he i) _ _ (val_put f e he v w hw i a)).mpr H⟩
      apply (guard_correct c M ρ _ _).mpr
      simpa [mapTerm,MLEST.Term.eval,put] using (hguard (f a)).mpr ⟨a,rfl⟩

theorem compile_low (c : Mode) (p : MLEST.Formula P) (e : Nat → Nat) :
    (compile c p e).belowLevel 9 := by
  induction p generalizing e with
  | eq a b => trivial
  | mem n a b => cases c <;> by_cases h : n = 1 <;> cases b <;>
      simp [compile,h,Mode.firstRel,Mode.testRel,MLEST.Formula.belowLevel]
  | neg p ih => exact ih e
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq => exact ⟨ihp e,ihq e⟩
  | all i p ih | ex i p ih =>
    exact ⟨by cases c <;> simp [Mode.guard,MLEST.Formula.belowLevel],ih _⟩

/-- The compiler evaluated on a unary argument, with every free source
variable assigned to that argument as in the frozen `Formula.sat`. -/
theorem unary_correct (c : Mode) (m : Membership X) (M : Membership Y)
    (f : X → Y) (hf : Function.Injective f) (t : P → X) (s : P → Set X)
    (ρ : Params P → Y) (hρ : ∀ p, ρ (label p) = f (t p))
    (hguard : ∀ y, c.guardSem M (ρ none) y ↔ ∃ x, f x = y)
    (hfirst : ∀ x y, M c.firstRel (f x) (f y) ↔ m 1 x y)
    (htest : ∀ x p, M c.testRel (f x) (ρ (code p)) ↔ x ∈ s p)
    (p : MLEST.Formula P) (hp : FixedContainerFormula p) (w : Nat → Y) (x : X)
    (hw : w 0 = f x) :
    (mapFormula ρ (compile c p (fun _ => 0))).eval M w ↔ x ∈ query m t s p :=
  compile_correct c m M f hf t s ρ hρ hguard hfirst htest p hp _
    (fun _ => Or.inl rfl) (fun _ => x) w (fun _ => hw)

end MLEST.Reference.StageQuery
