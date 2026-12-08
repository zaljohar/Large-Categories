import MLEST.Feferman.Operational.AlgebraicFormulaTranslation

/-! Ordinary nested algebraic terms and first-order formulas. The
translation uses mutually recursive argument/value formulae, so there
is no assumption of an external substitution or evaluation oracle. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
namespace AlgebraicTranslation
variable {A : Type} {m : Membership A}

mutual
  inductive AlgTerm (A : Type) where
    | var : Nat → AlgTerm A
    | app : A → A → A → A → AlgArgs A → AlgTerm A
  inductive AlgArgs (A : Type) where
    | nil : AlgArgs A
    | cons : A → AlgTerm A → AlgArgs A → AlgArgs A
end

-- app s I J o args: operation symbol s, input coordinates I, full
-- graph coordinates J, output coordinate o. Each is a fixed label.
mutual
  def termValue (m : Membership A) (R : A) (e : Nat → A) : AlgTerm A → A → Prop
    | .var i, y => e i = y
    | .app s _ _ o args, y => ∃ q, Graph2 m R s q ∧ argsValue m R e args q ∧ Graph2 m q o y
  def argsValue (m : Membership A) (R : A) (e : Nat → A) : AlgArgs A → A → Prop
    | .nil, _ => True
    | .cons c t ts, q => (∃ y, termValue m R e t y ∧ Graph2 m q c y) ∧ argsValue m R e ts q
end

mutual
  def termAt (R : Term A) (env : Nat → Term A) (n : Nat) : AlgTerm A → Term A → Formula A
    | .var i, y => .eq (env i) y
    | .app s _ _ o args, y => .ex n (.conj (graphAt (n+1) R (.par s) (.var n))
        (.conj (nestedArgsAt R env (n+1) args (.var n)) (graphAt (n+1) (.var n) (.par o) y)))
  def nestedArgsAt (R : Term A) (env : Nat → Term A) (n : Nat) : AlgArgs A → Term A → Formula A
    | .nil, q => .eq q q
    | .cons c t ts, q => .conj
        (.ex n (.conj (termAt R env (n+1) t (.var n)) (graphAt (n+1) q (.par c) (.var n))))
        (nestedArgsAt R env n ts q)
end

mutual
  theorem termAt_below (R : Term A) (env : Nat → Term A) (n : Nat) (t : AlgTerm A) (y : Term A) :
      (termAt R env n t y).belowLevel 3 := by
    cases t with
    | var i => trivial
    | app s I J o args =>
      exact ⟨graphAt_below _ _ _ _,nestedArgsAt_below R env (n+1) args _,graphAt_below _ _ _ _⟩
  theorem nestedArgsAt_below (R : Term A) (env : Nat → Term A) (n : Nat) (ts : AlgArgs A) (q : Term A) :
      (nestedArgsAt R env n ts q).belowLevel 3 := by
    cases ts with
    | nil => trivial
    | cons c t ts => exact ⟨⟨termAt_below R env (n+1) t _,graphAt_below _ _ _ _⟩,
        nestedArgsAt_below R env n ts q⟩
end

mutual
  theorem termAt_correct (R : Term A) (env : Nat → Term A) (n : Nat) (t : AlgTerm A) (y : Term A)
      (hR : Before n R) (H : ∀ i, Before n (env i)) (hy : Before n y) (e : Nat → A) :
      (termAt R env n t y).eval m e ↔ termValue m (R.eval e) (fun i => (env i).eval e) t (y.eval e) := by
    cases t with
    | var i => rfl
    | app s I J o args =>
      simp only [termAt,termValue,Formula.eval]
      apply exists_congr
      intro q
      rw [graphAt_correct (n+1) R (.par s) (.var n) (before_mono hR (by omega)) trivial (by simp [Before]),
        nestedArgsAt_correct R env (n+1) args (.var n) (before_mono hR (by omega))
          (fun i => before_mono (H i) (by omega)) (by simp [Before]),
        graphAt_correct (n+1) (.var n) (.par o) y (by simp [Before]) trivial (before_mono hy (by omega))]
      rw [show (fun i => (env i).eval (put e n q)) = (fun i => (env i).eval e) from
        funext fun i => eval_fresh (H i) le_rfl e q]
      rw [eval_fresh hR le_rfl,eval_fresh hy le_rfl]
      simp only [eval_var,eval_par,put,ite_true,refl]
  theorem nestedArgsAt_correct (R : Term A) (env : Nat → Term A) (n : Nat) (ts : AlgArgs A) (q : Term A)
      (hR : Before n R) (H : ∀ i, Before n (env i)) (hq : Before n q) (e : Nat → A) :
      (nestedArgsAt R env n ts q).eval m e ↔ argsValue m (R.eval e) (fun i => (env i).eval e) ts (q.eval e) := by
    cases ts with
    | nil => simp [nestedArgsAt,argsValue,Formula.eval]
    | cons c t ts =>
      simp only [nestedArgsAt,argsValue,Formula.eval]
      apply and_congr _ (nestedArgsAt_correct R env n ts q hR H hq e)
      apply exists_congr
      intro y
      rw [termAt_correct R env (n+1) t (.var n) (before_mono hR (by omega))
        (fun i => before_mono (H i) (by omega)) (by simp [Before]),
        graphAt_correct (n+1) q (.par c) (.var n) (before_mono hq (by omega)) trivial (by simp [Before])]
      rw [show (fun i => (env i).eval (put e n y)) = (fun i => (env i).eval e) from
        funext fun i => eval_fresh (H i) le_rfl e y]
      rw [eval_fresh hR le_rfl,eval_fresh hq le_rfl]
      simp only [eval_var,eval_par,put,ite_true,refl]
end

inductive AlgFormula (A : Type) where
  | eq : AlgTerm A → AlgTerm A → AlgFormula A
  | rel : A → A → AlgArgs A → AlgFormula A
  | neg : AlgFormula A → AlgFormula A
  | conj : AlgFormula A → AlgFormula A → AlgFormula A
  | disj : AlgFormula A → AlgFormula A → AlgFormula A
  | all : Nat → AlgFormula A → AlgFormula A
  | ex : Nat → AlgFormula A → AlgFormula A

-- rel s J args: relation symbol with full coordinate set J.
def AlgFormula.realize (m : Membership A) (X R : A) (e : Nat → A) : AlgFormula A → Prop
  | .eq t u => ∃ y, termValue m R e t y ∧ termValue m R e u y
  | .rel s _ args => ∃ q, Graph2 m R s q ∧ argsValue m R e args q
  | .neg p => ¬ p.realize m X R e
  | .conj p q => p.realize m X R e ∧ q.realize m X R e
  | .disj p q => p.realize m X R e ∨ q.realize m X R e
  | .all i p => ∀ y, m 2 y X → p.realize m X R (put e i y)
  | .ex i p => ∃ y, m 2 y X ∧ p.realize m X R (put e i y)

def ordinaryCompile (X R : Term A) (env : Nat → Term A) (n : Nat) : AlgFormula A → Formula A
  | .eq t u => .ex n (.conj (termAt R env (n+1) t (.var n)) (termAt R env (n+1) u (.var n)))
  | .rel s _ args => .ex n (.conj (graphAt (n+1) R (.par s) (.var n))
      (nestedArgsAt R env (n+1) args (.var n)))
  | .neg p => .neg (ordinaryCompile X R env n p)
  | .conj p q => .conj (ordinaryCompile X R env n p) (ordinaryCompile X R env n q)
  | .disj p q => .disj (ordinaryCompile X R env n p) (ordinaryCompile X R env n q)
  | .all i p => .all n (.impl (.mem 2 (.var n) X) (ordinaryCompile X R (put env i (.var n)) (n+1) p))
  | .ex i p => .ex n (.conj (.mem 2 (.var n) X) (ordinaryCompile X R (put env i (.var n)) (n+1) p))

theorem ordinaryCompile_below (X R : Term A) (env : Nat → Term A) (n : Nat) (p : AlgFormula A) :
    (ordinaryCompile X R env n p).belowLevel 3 := by
  induction p generalizing env n with
  | eq t u => exact ⟨termAt_below _ _ _ _ _,termAt_below _ _ _ _ _⟩
  | rel s J args => exact ⟨graphAt_below _ _ _ _,nestedArgsAt_below _ _ _ _ _⟩
  | neg p ih => exact ih _ _
  | conj p q ihp ihq | disj p q ihp ihq => exact ⟨ihp _ _,ihq _ _⟩
  | all i p ih | ex i p ih => exact ⟨by simp [Formula.belowLevel],ih _ _⟩

set_option maxHeartbeats 32000000 in
theorem ordinaryCompile_correct (X R : Term A) (env : Nat → Term A) (n : Nat) (p : AlgFormula A)
    (hX : Before n X) (hR : Before n R) (H : ∀ i, Before n (env i)) (e : Nat → A) :
    (ordinaryCompile X R env n p).eval m e ↔ p.realize m (X.eval e) (R.eval e) (fun i => (env i).eval e) := by
  induction p generalizing env n e with
  | eq t u =>
    simp only [ordinaryCompile,AlgFormula.realize,Formula.eval]
    apply exists_congr
    intro y
    rw [termAt_correct R env (n+1) t (.var n) (before_mono hR (by omega))
      (fun i => before_mono (H i) (by omega)) (by simp [Before]),
      termAt_correct R env (n+1) u (.var n) (before_mono hR (by omega))
        (fun i => before_mono (H i) (by omega)) (by simp [Before])]
    rw [show (fun i => (env i).eval (put e n y)) = (fun i => (env i).eval e) from
      funext fun i => eval_fresh (H i) le_rfl e y]
    rw [eval_fresh hR le_rfl]
    simp only [eval_var,eval_par,put,ite_true,refl]
  | rel s J args =>
    simp only [ordinaryCompile,AlgFormula.realize,Formula.eval]
    apply exists_congr
    intro q
    rw [graphAt_correct (n+1) R (.par s) (.var n) (before_mono hR (by omega)) trivial (by simp [Before]),
      nestedArgsAt_correct R env (n+1) args (.var n) (before_mono hR (by omega))
        (fun i => before_mono (H i) (by omega)) (by simp [Before])]
    rw [show (fun i => (env i).eval (put e n q)) = (fun i => (env i).eval e) from
      funext fun i => eval_fresh (H i) le_rfl e q]
    rw [eval_fresh hR le_rfl]
    simp only [eval_var,eval_par,put,ite_true,refl]
  | neg p ih => exact not_congr (ih env n hX hR H e)
  | conj p q ihp ihq => exact and_congr (ihp env n hX hR H e) (ihq env n hX hR H e)
  | disj p q ihp ihq => exact or_congr (ihp env n hX hR H e) (ihq env n hX hR H e)
  | all i p ih =>
    simp only [ordinaryCompile,AlgFormula.realize,Formula.eval]
    apply forall_congr'
    intro y
    rw [ih _ _ (before_mono hX (by omega)) (before_mono hR (by omega)) (env_update_before H i) _,
      env_update_eval H i e y]
    rw [eval_fresh hX le_rfl,eval_fresh hR le_rfl]
    simp only [eval_var,eval_par,put,ite_true,refl]
  | ex i p ih =>
    simp only [ordinaryCompile,AlgFormula.realize,Formula.eval]
    apply exists_congr
    intro y
    rw [ih _ _ (before_mono hX (by omega)) (before_mono hR (by omega)) (env_update_before H i) _,
      env_update_eval H i e y]
    rw [eval_fresh hX le_rfl,eval_fresh hR le_rfl]
    simp only [eval_var,eval_par,put,ite_true,refl]

def ordinaryObjectFormula (p : AlgFormula A) : Formula A :=
  .ex 1 (.ex 2 (.conj (pairAt 3 (.var 1) (.var 2) (.var 0))
    (ordinaryCompile (.var 1) (.var 2) (fun _ => .var 0) 3 p)))

theorem ordinaryObjectFormula_below (p : AlgFormula A) : (ordinaryObjectFormula p).belowLevel 3 :=
  ⟨pairAt_below _ _ _ _,ordinaryCompile_below _ _ _ _ _⟩

theorem ordinaryObjectFormula_correct (p : AlgFormula A) (a : A) : (ordinaryObjectFormula p).sat m a ↔
    ∃ X R, Pair1 m X R a ∧ p.realize m X R (fun _ => a) := by
  simp only [ordinaryObjectFormula,Formula.sat,Formula.eval]
  apply exists_congr
  intro X
  apply exists_congr
  intro R
  rw [pairAt_correct 3 (.var 1) (.var 2) (.var 0) (by simp [Before]) (by simp [Before]) (by simp [Before]),
    ordinaryCompile_correct (.var 1) (.var 2) (fun _ => .var 0) 3 p (by simp [Before]) (by simp [Before]) (fun _ => by simp [Before])]
  simp [Term.eval,put]

theorem ordinary_formula_models (U : GraphModel m) {sig ops : A} (S : MixedSignature m sig ops)
    (p : AlgFormula A) : ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => MixedObject m sig ops x ∧
        ∃ X R, Pair1 m X R x ∧ p.realize m X R (fun _ => x)) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f ∧
        (∃ X R, Pair1 m X R x ∧ p.realize m X R (fun _ => x)) ∧
        (∃ X R, Pair1 m X R y ∧ p.realize m X R (fun _ => y))) := by
  obtain ⟨a,d,ha,L,O,M⟩ := mixed_models_of_formula U S (ordinaryObjectFormula p) (ordinaryObjectFormula_below p)
  refine ⟨a,d,ha,L,?_,?_⟩
  · intro x; exact (O x).trans (and_congr Iff.rfl (ordinaryObjectFormula_correct p x))
  · intro x y f; exact (M x y f).trans (and_congr Iff.rfl
      (and_congr (ordinaryObjectFormula_correct p x) (ordinaryObjectFormula_correct p y)))

end AlgebraicTranslation
end MLEST.Feferman.Operational
