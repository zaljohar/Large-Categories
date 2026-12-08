import MLEST.Feferman.Operational.ParallelLimitBridge

/-! Closed algebraic sentences do not depend on the ambient valuation
used by the unary formula compiler. Bound-variable renaming and
valuation restriction have an explicit semantics. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
namespace AlgebraicTranslation
variable {A : Type} {m : Membership A}

mutual
  def AlgTerm.free : AlgTerm A → List Nat
    | .var i => [i]
    | .app _ _ _ _ ts => ts.free
  def AlgArgs.free : AlgArgs A → List Nat
    | .nil => []
    | .cons _ t ts => t.free ++ ts.free
end

def AlgFormula.free : AlgFormula A → List Nat
  | .eq t u => t.free ++ u.free
  | .rel _ _ ts => ts.free
  | .neg p => p.free
  | .conj p q | .disj p q => p.free ++ q.free
  | .all i p | .ex i p => p.free.filter (fun j => j != i)

mutual
  theorem term_value_congr (R : A) (e e' : Nat → A) (t : AlgTerm A)
      (H : ∀ i, i ∈ t.free → e i=e' i) (y : A) : termValue m R e t y ↔ termValue m R e' t y := by
    cases t with
    | var i => simp only [termValue]; rw [H i (by simp [AlgTerm.free])]
    | app s I J o ts =>
      simp only [termValue]
      apply exists_congr
      intro q
      exact and_congr Iff.rfl (and_congr (args_value_congr R e e' ts H q) Iff.rfl)
  theorem args_value_congr (R : A) (e e' : Nat → A) (ts : AlgArgs A)
      (H : ∀ i, i ∈ ts.free → e i=e' i) (q : A) : argsValue m R e ts q ↔ argsValue m R e' ts q := by
    cases ts with
    | nil => rfl
    | cons c t ts =>
      simp only [argsValue]
      apply and_congr _ (args_value_congr R e e' ts (fun i hi => H i (List.mem_append.mpr (Or.inr hi))) q)
      apply exists_congr
      intro y
      exact and_congr (term_value_congr R e e' t (fun i hi => H i (List.mem_append.mpr (Or.inl hi))) y) Iff.rfl
end

theorem formula_free_update (L : List Nat) (e e' : Nat → A) (i : Nat) (y : A)
    (H : ∀ j, j ∈ L.filter (fun j => j != i) → e j=e' j) :
    ∀ j, j ∈ L → put e i y j=put e' i y j := by
  intro j hj
  by_cases he : j=i
  · simp [put,he]
  · have h := H j (List.mem_filter.mpr ⟨hj,by simp [he]⟩)
    simp [put,he,h]

theorem formula_value_congr (X R : A) (p : AlgFormula A) (e e' : Nat → A)
    (H : ∀ i, i ∈ p.free → e i=e' i) : p.realize m X R e ↔ p.realize m X R e' := by
  induction p generalizing e e' with
  | eq t u =>
    simp only [AlgFormula.realize]
    apply exists_congr
    intro y
    exact and_congr (term_value_congr R e e' t (fun i hi => H i (List.mem_append.mpr (Or.inl hi))) y)
      (term_value_congr R e e' u (fun i hi => H i (List.mem_append.mpr (Or.inr hi))) y)
  | rel s J ts =>
    simp only [AlgFormula.realize]
    apply exists_congr
    intro q
    exact and_congr Iff.rfl (args_value_congr R e e' ts H q)
  | neg p ih => exact not_congr (ih e e' H)
  | conj p q ihp ihq =>
    exact and_congr
      (ihp e e' (fun i hi => H i (List.mem_append.mpr (Or.inl hi))))
      (ihq e e' (fun i hi => H i (List.mem_append.mpr (Or.inr hi))))
  | disj p q ihp ihq =>
    exact or_congr
      (ihp e e' (fun i hi => H i (List.mem_append.mpr (Or.inl hi))))
      (ihq e e' (fun i hi => H i (List.mem_append.mpr (Or.inr hi))))
  | all i p ih =>
    simp only [AlgFormula.realize]
    apply forall_congr'
    intro y
    exact imp_congr_right (fun _ => ih _ _ (formula_free_update p.free e e' i y H))
  | ex i p ih =>
    simp only [AlgFormula.realize]
    apply exists_congr
    intro y
    exact and_congr Iff.rfl (ih _ _ (formula_free_update p.free e e' i y H))

def SentenceHolds (m : Membership A) (X R : A) (p : AlgFormula A) : Prop :=
  ∀ e : Nat → A, p.realize m X R e

theorem closed_sentence_iff (X R : A) (p : AlgFormula A) (H : p.free=[]) (e : Nat → A) :
    p.realize m X R e ↔ SentenceHolds m X R p := by
  constructor
  · intro h e'
    exact (formula_value_congr X R p e e' (fun i hi => by rw [H] at hi; simp at hi)).mp h
  · intro h; exact h e

theorem closed_algebraic_models (U : GraphModel m) {sig ops : A} (S : MixedSignature m sig ops)
    (p : AlgFormula A) (Closed : p.free=[]) (WellFormed : FormulaWellFormed m sig ops p) :
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => MixedObject m sig ops x ∧
        ∃ X R, Pair1 m X R x ∧ SentenceHolds m X R p) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f ∧
        (∃ X R, Pair1 m X R x ∧ SentenceHolds m X R p) ∧
        (∃ X R, Pair1 m X R y ∧ SentenceHolds m X R p)) := by
  obtain ⟨a,d,ha,L,O,M⟩ := ordinary_formula_models U S p
  have H (x : A) : (∃ X R, Pair1 m X R x ∧ p.realize m X R (fun _ => x)) ↔
      (∃ X R, Pair1 m X R x ∧ SentenceHolds m X R p) := by
    apply exists_congr
    intro X
    apply exists_congr
    intro R
    exact and_congr Iff.rfl (closed_sentence_iff X R p Closed _)
  exact ⟨a,d,ha,L,fun x => (O x).trans (and_congr Iff.rfl (H x)),
    fun x y f => (M x y f).trans (and_congr Iff.rfl (and_congr (H x) (H y)))⟩

end AlgebraicTranslation
end MLEST.Feferman.Operational
