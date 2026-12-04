import MLEST.Specification

/-! From order indiscernibles to an automorphism of their generated hull.
The expressions below are coded term applications of finite arity.  The
order-pattern hypotheses are the equality and relation instances of
indiscernibility; they are not an asserted automorphism.  This file does
not yet construct the indiscernibles by compactness. -/
namespace MLEST.OrderHull
universe u v

/-- Order patterns include repetitions and need not be increasing tuples. -/
def SameOrder {I : Type u} (s t : I → Int) : Prop :=
  ∀ i j, (s i < s j ↔ t i < t j) ∧ (s i = s j ↔ t i = t j)

theorem translation_pattern {I : Type u} (s : I → Int) (k : Int) :
    SameOrder s (fun i => s i + k) := by
  intro i j
  change (s i < s j ↔ s i + k < s j + k) ∧ (s i = s j ↔ s i + k = s j + k)
  constructor <;> omega

structure Expr (Code : Nat → Type v) where
  n : Nat
  code : Code n
  args : Fin n → Int

def Expr.translate {Code : Nat → Type v} (e : Expr Code) (k : Int) : Expr Code :=
  ⟨e.n,e.code,fun i => e.args i + k⟩

theorem Expr.translate_zero {Code : Nat → Type v} (e : Expr Code) :
    e.translate 0 = e := by
  cases e with
  | mk n c t => simp [translate]

theorem Expr.translate_add {Code : Nat → Type v} (e : Expr Code) (k l : Int) :
    (e.translate k).translate l = e.translate (k+l) := by
  cases e with
  | mk n c t => simp [translate,add_assoc]

def JointPattern {Code : Nat → Type v} (e f : Expr Code) (k : Int) : Prop :=
  SameOrder (Sum.elim e.args f.args)
    (Sum.elim (e.translate k).args (f.translate k).args)

theorem joint_translation {Code : Nat → Type v} (e f : Expr Code) (k : Int) :
    JointPattern e f k := by
  have h : Sum.elim (e.translate k).args (f.translate k).args =
      fun i => (Sum.elim e.args f.args) i + k := by
    funext i
    cases i <;> rfl
  exact (congrArg (SameOrder (Sum.elim e.args f.args)) h).mpr (translation_pattern _ _)

structure Presentation (A : Type u) (Code : Nat → Type v) where
  point : Int → A
  pointInj : Function.Injective point
  termEval : ∀ n, Code n → (Fin n → A) → A
  gen : Code 1
  genEval : ∀ t : Fin 1 → A, termEval 1 gen t = t 0
  cover : ∀ a : A, ∃ e : Expr Code, termEval e.n e.code (point ∘ e.args) = a
  eqIndisc : ∀ (e f : Expr Code) (k : Int), JointPattern e f k →
    (termEval e.n e.code (point ∘ e.args) = termEval f.n f.code (point ∘ f.args) ↔
      termEval (e.translate k).n (e.translate k).code (point ∘ (e.translate k).args) =
      termEval (f.translate k).n (f.translate k).code (point ∘ (f.translate k).args))

variable {A : Type u} {Code : Nat → Type v}

def Presentation.eval (H : Presentation A Code) (e : Expr Code) : A :=
  H.termEval e.n e.code (H.point ∘ e.args)

noncomputable def Presentation.shift (H : Presentation A Code) (k : Int) (a : A) : A :=
  H.eval ((Classical.choose (H.cover a)).translate k)

/-- Independence of the chosen term representation, the essential
well-definedness step in the Ehrenfeucht–Mostowski shift. -/
theorem Presentation.shift_eval (H : Presentation A Code) (k : Int) (e : Expr Code) :
    H.shift k (H.eval e) = H.eval (e.translate k) := by
  let d := Classical.choose (H.cover (H.eval e))
  have hd : H.eval d = H.eval e := Classical.choose_spec (H.cover (H.eval e))
  change H.eval (d.translate k) = H.eval (e.translate k)
  exact (H.eqIndisc d e k (joint_translation d e k)).mp hd

theorem Presentation.shift_zero (H : Presentation A Code) (a : A) : H.shift 0 a = a := by
  obtain ⟨e,he⟩ := H.cover a
  change H.eval e = a at he
  rw [← he,H.shift_eval,Expr.translate_zero]

theorem Presentation.shift_add (H : Presentation A Code) (k l : Int) (a : A) :
    H.shift l (H.shift k a) = H.shift (k+l) a := by
  obtain ⟨e,he⟩ := H.cover a
  change H.eval e = a at he
  calc
    H.shift l (H.shift k a) = H.shift l (H.eval (e.translate k)) := by rw [← he,H.shift_eval]
    _ = H.eval ((e.translate k).translate l) := H.shift_eval l _
    _ = H.eval (e.translate (k+l)) := by rw [Expr.translate_add]
    _ = H.shift (k+l) a := by rw [← he,H.shift_eval]

noncomputable def Presentation.shiftEquiv (H : Presentation A Code) (k : Int) : A ≃ A where
  toFun := H.shift k
  invFun := H.shift (-k)
  left_inv := by intro a; rw [H.shift_add,add_neg_cancel,H.shift_zero]
  right_inv := by intro a; rw [H.shift_add,neg_add_cancel,H.shift_zero]

/-- Every designated generator really moves under the shift by -1. -/
theorem Presentation.shift_point (H : Presentation A Code) (k i : Int) :
    H.shift k (H.point i) = H.point (i+k) := by
  let e : Expr Code := ⟨1,H.gen,fun _ => i⟩
  have he : H.eval e = H.point i := by simp [eval,e,H.genEval,Function.comp_def]
  rw [← he,H.shift_eval]
  change H.termEval 1 H.gen (fun _ => H.point (i+k)) = _
  rw [H.genEval]

theorem Presentation.shift_moves (H : Presentation A Code) :
    H.shift (-1) (H.point 0) ≠ H.point 0 := by
  rw [H.shift_point]
  intro he
  have h := H.pointInj he
  omega

/-- A nullary term, in particular a named array constant, stays fixed. -/
theorem Presentation.shift_constant (H : Presentation A Code) (c : Code 0) (k : Int) :
    H.shift k (H.eval ⟨0,c,Fin.elim0⟩) = H.eval ⟨0,c,Fin.elim0⟩ := by
  rw [H.shift_eval]
  have he : (Expr.mk 0 c Fin.elim0).translate k = Expr.mk 0 c Fin.elim0 := by
    have ht : (fun i : Fin 0 => (Fin.elim0 i : Int) + k) = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    simp [Expr.translate,ht]
  rw [he]

/-- Every binary relation whose term instances are indiscernible is
preserved by the SAME bijection. Unary predicates are diagonal instances.
Higher-arity tests must be included in the auxiliary language encoding. -/
theorem Presentation.shift_preserves (H : Presentation A Code) (R : A → A → Prop)
    (hr : ∀ e f : Expr Code, ∀ k : Int, JointPattern e f k →
      (R (H.eval e) (H.eval f) ↔ R (H.eval (e.translate k)) (H.eval (f.translate k))))
    (k : Int) (a b : A) : R a b ↔ R (H.shift k a) (H.shift k b) := by
  obtain ⟨e,he⟩ := H.cover a
  obtain ⟨f,hf⟩ := H.cover b
  change H.eval e = a at he
  change H.eval f = b at hf
  rw [← he,← hf,H.shift_eval,H.shift_eval]
  exact hr e f k (joint_translation e f k)

/-- One index tuple for all the finite-arity relation's argument terms.
The dependent sum handles argument terms of unequal arities. -/
def RelationPattern (es : Fin n → Expr Code) (k : Int) : Prop :=
  SameOrder (fun i : Σ j : Fin n, Fin (es j).n => (es i.1).args i.2)
    (fun i => (es i.1).args i.2 + k)

theorem relation_translation (es : Fin n → Expr Code) (k : Int) :
    RelationPattern es k := translation_pattern _ _

/-- The shift preserves arbitrary finite-arity relation instances, not
only the binary fragment. Function graphs can be treated as relations. -/
theorem Presentation.shift_preserves_arity (H : Presentation A Code)
    (R : (Fin n → A) → Prop)
    (hr : ∀ (es : Fin n → Expr Code) (k : Int), RelationPattern es k →
      (R (fun i => H.eval (es i)) ↔ R (fun i => H.eval ((es i).translate k))))
    (k : Int) (a : Fin n → A) : R a ↔ R (fun i => H.shift k (a i)) := by
  classical
  let es : Fin n → Expr Code := fun i => Classical.choose (H.cover (a i))
  have he : ∀ i, H.eval (es i) = a i := fun i => Classical.choose_spec (H.cover (a i))
  have h₁ : (fun i => H.eval (es i)) = a := funext he
  have h₂ : (fun i => H.eval ((es i).translate k)) = (fun i => H.shift k (a i)) := by
    funext i
    rw [← he i,H.shift_eval]
  simpa only [h₁,h₂] using hr es k (relation_translation es k)

end MLEST.OrderHull
