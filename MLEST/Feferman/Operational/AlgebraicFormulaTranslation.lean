import MLEST.Feferman.Operational.CommaCocomplete

/-! External finite algebraic formulas with named coordinate lists. This
compiler emits the original MLEST.Formula syntax, not an oracle for
arbitrary semantic predicates. Fresh variable allocation is explicit.
The graph-normal language permits equality, relation application, binding
of an operation value (including constants), Boolean connectives and
quantifiers restricted to the structure carrier. Ordinary nested terms
are put in graph normal form below. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
namespace AlgebraicTranslation
variable {A : Type} {m : Membership A}

def Before (n : Nat) : Term A → Prop
  | .var i => i < n
  | .par _ => True

theorem before_mono {n k : Nat} {t : Term A} (h : Before n t) (hk : n ≤ k) : Before k t := by
  cases t <;> simp_all [Before] <;> omega

theorem eval_fresh {n j : Nat} {t : Term A} (h : Before n t) (hj : n ≤ j)
    (e : Nat → A) (a : A) : t.eval (put e j a) = t.eval e := by
  cases t with
  | par a => rfl
  | var i =>
    have hi : i < n := h
    have ne : i ≠ j := by omega
    simp [Term.eval,put,ne]

theorem eval_var (e : Nat → A) (i : Nat) : (Term.var i).eval e = e i := rfl

theorem eval_par (e : Nat → A) (a : A) : (Term.par a).eval e = a := rfl

def pairAt (n : Nat) (x y p : Term A) : Formula A :=
  .ex n (.ex (n+1) (.conj
    (.all (n+2) (.iff (.mem 1 (.var (n+2)) (.var n)) (.eq (.var (n+2)) x)))
    (.conj
      (.all (n+2) (.iff (.mem 1 (.var (n+2)) (.var (n+1)))
        (.disj (.eq (.var (n+2)) x) (.eq (.var (n+2)) y))))
      (.all (n+2) (.iff (.mem 1 (.var (n+2)) p)
        (.disj (.eq (.var (n+2)) (.var n)) (.eq (.var (n+2)) (.var (n+1)))))))))

theorem pairAt_below (n : Nat) (x y p : Term A) : (pairAt n x y p).belowLevel 3 := by
  simp [pairAt,Formula.belowLevel]

theorem pairAt_correct (n : Nat) (x y p : Term A) (hx : Before n x) (hy : Before n y)
    (hp : Before n p) (e : Nat → A) : (pairAt n x y p).eval m e ↔
      Pair1 m (x.eval e) (y.eval e) (p.eval e) := by
  have E (t : Term A) (ht : Before n t) (a b c : A) :
      t.eval (put (put (put e n a) (n+1) b) (n+2) c) = t.eval e := by
    rw [eval_fresh ht (by omega : n ≤ n+2),eval_fresh ht (by omega : n ≤ n+1),
      eval_fresh ht le_rfl]
  simp only [pairAt,Formula.eval,E x hx,E y hy,E p hp,eval_var,put,
    show n ≠ n+1 by omega,show n ≠ n+2 by omega,show n+1 ≠ n+2 by omega,ite_true,ite_false]
  unfold Pair1 Singleton1 Doubleton1 Rep
  constructor
  · rintro ⟨a,b,ha,hb,hp⟩
    exact ⟨a,b,ha,hb,hp⟩
  · rintro ⟨a,b,ha,hb,hp⟩
    exact ⟨a,b,ha,hb,hp⟩

def graphAt (n : Nat) (g x y : Term A) : Formula A :=
  .ex n (.conj (pairAt (n+1) x y (.var n)) (.mem 2 (.var n) g))

theorem graphAt_below (n : Nat) (g x y : Term A) : (graphAt n g x y).belowLevel 3 := by
  simp [graphAt,Formula.belowLevel,pairAt_below]

theorem graphAt_correct (n : Nat) (g x y : Term A) (hg : Before n g)
    (hx : Before n x) (hy : Before n y) (e : Nat → A) :
    (graphAt n g x y).eval m e ↔ Graph2 m (g.eval e) (x.eval e) (y.eval e) := by
  change (∃ p, (pairAt (n+1) x y (.var n)).eval m (put e n p) ∧
    m 2 ((Term.var n).eval (put e n p)) (g.eval (put e n p))) ↔ _
  unfold Graph2
  apply exists_congr
  intro p
  rw [pairAt_correct (n+1) x y (.var n) (before_mono hx (by omega))
    (before_mono hy (by omega)) (by simp [Before])]
  rw [eval_fresh hx le_rfl,eval_fresh hy le_rfl,eval_fresh hg le_rfl]
  simp [Term.eval,put]

-- A finite list of (coordinate, variable-index) pairs. Coordinates are
-- labels; the variables remain syntactic and are never literalized.
def ArgsRead (m : Membership A) (q : A) (e : Nat → A) : List (A × Nat) → Prop
  | [] => True
  | (c,i)::xs => Graph2 m q c (e i) ∧ ArgsRead m q e xs

def argsAt (n : Nat) (q : Term A) (env : Nat → Term A) : List (A × Nat) → Formula A
  | [] => .eq q q
  | (c,i)::xs => .conj (graphAt n q (.par c) (env i)) (argsAt n q env xs)

theorem argsAt_below (n : Nat) (q : Term A) (env : Nat → Term A) (xs : List (A × Nat)) :
    (argsAt n q env xs).belowLevel 3 := by
  induction xs with
  | nil => trivial
  | cons a xs ih => rcases a with ⟨c,i⟩; exact ⟨graphAt_below n q _ _,ih⟩

theorem argsAt_correct (n : Nat) (q : Term A) (env : Nat → Term A) (xs : List (A × Nat))
    (hq : Before n q) (H : ∀ i, Before n (env i)) (e : Nat → A) :
    (argsAt n q env xs).eval m e ↔ ArgsRead m (q.eval e) (fun i => (env i).eval e) xs := by
  induction xs with
  | nil => simp [argsAt,Formula.eval,ArgsRead]
  | cons a xs ih =>
    rcases a with ⟨c,i⟩
    exact and_congr (graphAt_correct n q (.par c) (env i) hq trivial (H i) e) ih

def GraphRel (m : Membership A) (R s : A) (e : Nat → A) (xs : List (A × Nat)) : Prop :=
  ∃ q, Graph2 m R s q ∧ ArgsRead m q e xs

def relAt (n : Nat) (R : Term A) (s : A) (env : Nat → Term A) (xs : List (A × Nat)) : Formula A :=
  .ex n (.conj (graphAt (n+1) R (.par s) (.var n)) (argsAt (n+1) (.var n) env xs))

theorem relAt_below (n : Nat) (R : Term A) (s : A) (env : Nat → Term A) (xs : List (A × Nat)) :
    (relAt n R s env xs).belowLevel 3 :=
  ⟨graphAt_below _ _ _ _,argsAt_below _ _ _ _⟩

theorem relAt_correct (n : Nat) (R : Term A) (s : A) (env : Nat → Term A) (xs : List (A × Nat))
    (hR : Before n R) (H : ∀ i, Before n (env i)) (e : Nat → A) :
    (relAt n R s env xs).eval m e ↔ GraphRel m (R.eval e) s (fun i => (env i).eval e) xs := by
  unfold relAt GraphRel
  simp only [Formula.eval]
  apply exists_congr
  intro q
  rw [graphAt_correct (n+1) R (.par s) (.var n) (before_mono hR (by omega)) trivial
    (by simp [Before]),argsAt_correct (n+1) (.var n) env xs (by simp [Before])
      (fun i => before_mono (H i) (by omega))]
  rw [eval_fresh hR le_rfl]
  have eq : (fun i => (env i).eval (put e n q)) = fun i => (env i).eval e :=
    funext fun i => eval_fresh (H i) le_rfl e q
  rw [eq]
  simp [eval_var,eval_par,put]

-- Operation binding is an ordinary syntactic binder, not a new
-- membership-language operation. The output coordinate is appended to
-- the input-coordinate list at the fresh bound variable.
inductive GFormula (A : Type) where
  | eq : Nat → Nat → GFormula A
  | rel : A → List (A × Nat) → GFormula A
  | bindOp : Nat → A → A → List (A × Nat) → GFormula A → GFormula A
  | neg : GFormula A → GFormula A
  | conj : GFormula A → GFormula A → GFormula A
  | disj : GFormula A → GFormula A → GFormula A
  | all : Nat → GFormula A → GFormula A
  | ex : Nat → GFormula A → GFormula A

-- Operation inputs are evaluated in the OLD valuation, even if the
-- output variable shadows a variable occurring among the inputs.
def OpRead (m : Membership A) (R s o : A) (e : Nat → A) (xs : List (A × Nat)) (y : A) : Prop :=
  ∃ q, Graph2 m R s q ∧ ArgsRead m q e xs ∧ Graph2 m q o y

def GFormula.realize (m : Membership A) (X R : A) (e : Nat → A) : GFormula A → Prop
  | .eq i j => e i = e j
  | .rel s xs => GraphRel m R s e xs
  | .bindOp i s o xs p => ∃ y, m 2 y X ∧ OpRead m R s o e xs y ∧ p.realize m X R (put e i y)
  | .neg p => ¬ p.realize m X R e
  | .conj p q => p.realize m X R e ∧ q.realize m X R e
  | .disj p q => p.realize m X R e ∨ q.realize m X R e
  | .all i p => ∀ y, m 2 y X → p.realize m X R (put e i y)
  | .ex i p => ∃ y, m 2 y X ∧ p.realize m X R (put e i y)

def opAt (n : Nat) (R : Term A) (s o : A) (env : Nat → Term A) (xs : List (A × Nat))
    (y : Term A) : Formula A :=
  .ex n (.conj (graphAt (n+1) R (.par s) (.var n))
    (.conj (argsAt (n+1) (.var n) env xs) (graphAt (n+1) (.var n) (.par o) y)))

theorem opAt_below (n : Nat) (R : Term A) (s o : A) (env : Nat → Term A) (xs : List (A × Nat))
    (y : Term A) : (opAt n R s o env xs y).belowLevel 3 :=
  ⟨graphAt_below _ _ _ _,argsAt_below _ _ _ _,graphAt_below _ _ _ _⟩

theorem opAt_correct (n : Nat) (R : Term A) (s o : A) (env : Nat → Term A) (xs : List (A × Nat))
    (y : Term A) (hR : Before n R) (H : ∀ i, Before n (env i)) (hy : Before n y) (e : Nat → A) :
    (opAt n R s o env xs y).eval m e ↔ OpRead m (R.eval e) s o (fun i => (env i).eval e) xs (y.eval e) := by
  unfold opAt OpRead
  simp only [Formula.eval]
  apply exists_congr
  intro q
  rw [graphAt_correct (n+1) R (.par s) (.var n) (before_mono hR (by omega)) trivial (by simp [Before]),
    argsAt_correct (n+1) (.var n) env xs (by simp [Before]) (fun i => before_mono (H i) (by omega)),
    graphAt_correct (n+1) (.var n) (.par o) y (by simp [Before]) trivial (before_mono hy (by omega))]
  rw [eval_fresh hR le_rfl,eval_fresh hy le_rfl]
  have eq : (fun i => (env i).eval (put e n q)) = fun i => (env i).eval e :=
    funext fun i => eval_fresh (H i) le_rfl e q
  rw [eq]
  simp [eval_var,eval_par,put]

def compile (X R : Term A) (env : Nat → Term A) (n : Nat) : GFormula A → Formula A
  | .eq i j => .eq (env i) (env j)
  | .rel s xs => relAt n R s env xs
  | .bindOp i s o xs p => .ex n (.conj (.mem 2 (.var n) X)
      (.conj (opAt (n+1) R s o env xs (.var n)) (compile X R (put env i (.var n)) (n+1) p)))
  | .neg p => .neg (compile X R env n p)
  | .conj p q => .conj (compile X R env n p) (compile X R env n q)
  | .disj p q => .disj (compile X R env n p) (compile X R env n q)
  | .all i p => .all n (.impl (.mem 2 (.var n) X) (compile X R (put env i (.var n)) (n+1) p))
  | .ex i p => .ex n (.conj (.mem 2 (.var n) X) (compile X R (put env i (.var n)) (n+1) p))

theorem compile_below (X R : Term A) (env : Nat → Term A) (n : Nat) (p : GFormula A) :
    (compile X R env n p).belowLevel 3 := by
  induction p generalizing env n with
  | eq i j => trivial
  | rel s xs => exact relAt_below _ _ _ _ _
  | bindOp i s o xs p ih => exact ⟨by simp [Formula.belowLevel],opAt_below _ _ _ _ _ _ _,ih _ _⟩
  | neg p ih => exact ih _ _
  | conj p q ihp ihq | disj p q ihp ihq => exact ⟨ihp _ _,ihq _ _⟩
  | all i p ih | ex i p ih => exact ⟨by simp [Formula.belowLevel],ih _ _⟩

theorem env_update_before {n : Nat} {env : Nat → Term A} (H : ∀ i, Before n (env i)) (i : Nat) :
    ∀ j, Before (n+1) (put env i (.var n) j) := by
  intro j
  by_cases h : j=i
  · subst j; simp [put,Before]
  · simpa [put,h] using before_mono (H j) (by omega : n ≤ n+1)

theorem env_update_eval {n : Nat} {env : Nat → Term A} (H : ∀ i, Before n (env i))
    (i : Nat) (e : Nat → A) (y : A) :
    (fun j => (put env i (.var n) j).eval (put e n y)) = put (fun j => (env j).eval e) i y := by
  funext j
  by_cases h : j=i
  · subst j; simp [put,Term.eval]
  · simp only [put,h,ite_false]
    exact eval_fresh (H j) le_rfl e y

set_option maxHeartbeats 32000000 in
theorem compile_correct (X R : Term A) (env : Nat → Term A) (n : Nat) (p : GFormula A)
    (hX : Before n X) (hR : Before n R) (H : ∀ i, Before n (env i)) (e : Nat → A) :
    (compile X R env n p).eval m e ↔ p.realize m (X.eval e) (R.eval e) (fun i => (env i).eval e) := by
  induction p generalizing env n e with
  | eq i j => rfl
  | rel s xs => exact relAt_correct n R s env xs hR H e
  | neg p ih => exact not_congr (ih env n hX hR H e)
  | conj p q ihp ihq => exact and_congr (ihp env n hX hR H e) (ihq env n hX hR H e)
  | disj p q ihp ihq => exact or_congr (ihp env n hX hR H e) (ihq env n hX hR H e)
  | bindOp i s o xs p ih =>
    simp only [compile,Formula.eval,GFormula.realize]
    apply exists_congr
    intro y
    rw [opAt_correct (n+1) R s o env xs (.var n) (before_mono hR (by omega))
      (fun j => before_mono (H j) (by omega)) (by simp [Before]),
      ih _ _ (before_mono hX (by omega)) (before_mono hR (by omega)) (env_update_before H i) _,
      env_update_eval H i e y]
    rw [show (fun j => (env j).eval (put e n y)) = (fun j => (env j).eval e) from
      funext fun j => eval_fresh (H j) le_rfl e y]
    rw [eval_fresh hX le_rfl,eval_fresh hR le_rfl]
    simp only [eval_var,put,ite_true,refl]
  | all i p ih =>
    simp only [compile,Formula.eval,GFormula.realize]
    apply forall_congr'
    intro y
    rw [ih _ _ (before_mono hX (by omega)) (before_mono hR (by omega)) (env_update_before H i) _,
      env_update_eval H i e y]
    rw [eval_fresh hX le_rfl,eval_fresh hR le_rfl]
    simp only [eval_var,put,ite_true,refl]
  | ex i p ih =>
    simp only [compile,Formula.eval,GFormula.realize]
    apply exists_congr
    intro y
    rw [ih _ _ (before_mono hX (by omega)) (before_mono hR (by omega)) (env_update_before H i) _,
      env_update_eval H i e y]
    rw [eval_fresh hX le_rfl,eval_fresh hR le_rfl]
    simp only [eval_var,put,ite_true,refl]

-- A unary membership formula reads a structure's two record fields.
-- All otherwise free variables are given the initial label; for closed
-- graph formulas their values are irrelevant (see the ordinary syntax
-- lowering proof in the companion mathematical note).
def objectFormula (p : GFormula A) : Formula A :=
  .ex 1 (.ex 2 (.conj (pairAt 3 (.var 1) (.var 2) (.var 0))
    (compile (.var 1) (.var 2) (fun _ => .var 0) 3 p)))

theorem objectFormula_below (p : GFormula A) : (objectFormula p).belowLevel 3 :=
  ⟨pairAt_below _ _ _ _,compile_below _ _ _ _ _⟩

theorem objectFormula_correct (p : GFormula A) (a : A) : (objectFormula p).sat m a ↔
    ∃ X R, Pair1 m X R a ∧ p.realize m X R (fun _ => a) := by
  simp only [objectFormula,Formula.sat,Formula.eval]
  apply exists_congr
  intro X
  apply exists_congr
  intro R
  rw [pairAt_correct 3 (.var 1) (.var 2) (.var 0) (by simp [Before]) (by simp [Before]) (by simp [Before]),
    compile_correct (.var 1) (.var 2) (fun _ => .var 0) 3 p (by simp [Before]) (by simp [Before]) (fun _ => by simp [Before])]
  simp [Term.eval,put]

-- Actual represented model category for each graph-normal external
-- formula. The result uses the checked mixed-model category theorem.
theorem graph_formula_models (U : GraphModel m) {sig ops : A} (S : MixedSignature m sig ops)
    (p : GFormula A) : ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => MixedObject m sig ops x ∧
        ∃ X R, Pair1 m X R x ∧ p.realize m X R (fun _ => x)) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f ∧
        (∃ X R, Pair1 m X R x ∧ p.realize m X R (fun _ => x)) ∧
        (∃ X R, Pair1 m X R y ∧ p.realize m X R (fun _ => y))) := by
  obtain ⟨a,d,ha,L,O,M⟩ := mixed_models_of_formula U S (objectFormula p) (objectFormula_below p)
  refine ⟨a,d,ha,L,?_,?_⟩
  · intro x; exact (O x).trans (and_congr Iff.rfl (objectFormula_correct p x))
  · intro x y f; exact (M x y f).trans (and_congr Iff.rfl
      (and_congr (objectFormula_correct p x) (objectFormula_correct p y)))

end AlgebraicTranslation
end MLEST.Feferman.Operational
