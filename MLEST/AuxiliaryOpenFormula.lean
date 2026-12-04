import MLEST.AuxiliaryInclusion

/-! Schema infrastructure for the auxiliary diagram. AuxValid transfers
parameter-free sentences. This module supplies the missing universal
closure operation for arbitrary open formulas, including repeated lexical
binders. No change to the frozen syntax or its evaluation is made. -/
namespace MLEST.Reference
variable {P Q A : Type}

/-- All variable names (including bound names) occurring in a formula.
Using all names rather than free names is harmless for universal closure. -/
def termNames : MLEST.Term P → List Nat
  | .var i => [i]
  | .par _ => []

def formulaNames : MLEST.Formula P → List Nat
  | .eq t u | .mem _ t u => termNames t ++ termNames u
  | .neg p => formulaNames p
  | .conj p q | .disj p q | .impl p q | .iff p q => formulaNames p ++ formulaNames q
  | .all i p | .ex i p => i :: formulaNames p

theorem termNames_map (f : P → Q) (t : MLEST.Term P) :
    termNames (mapTerm f t) = termNames t := by
  cases t <;> rfl

theorem formulaNames_map (f : P → Q) (p : MLEST.Formula P) :
    formulaNames (mapFormula f p) = formulaNames p := by
  induction p <;> simp [formulaNames,mapFormula,termNames_map, *]

theorem term_eval_agree (t : MLEST.Term A) (v w : Nat → A)
    (h : ∀ i ∈ termNames t, v i = w i) : t.eval v = t.eval w := by
  cases t with
  | var i => exact h i (by simp [termNames])
  | par a => rfl

theorem formula_eval_agree (m : Membership A) (p : MLEST.Formula A) (v w : Nat → A)
    (h : ∀ i ∈ formulaNames p, v i = w i) : p.eval m v ↔ p.eval m w := by
  induction p generalizing v w with
  | eq t u =>
    have ht := term_eval_agree t v w (fun i hi => h i (List.mem_append.mpr (Or.inl hi)))
    have hu := term_eval_agree u v w (fun i hi => h i (List.mem_append.mpr (Or.inr hi)))
    simp only [MLEST.Formula.eval,ht,hu]
  | mem n t u =>
    have ht := term_eval_agree t v w (fun i hi => h i (List.mem_append.mpr (Or.inl hi)))
    have hu := term_eval_agree u v w (fun i hi => h i (List.mem_append.mpr (Or.inr hi)))
    simp only [MLEST.Formula.eval,ht,hu]
  | neg p ih => exact not_congr (ih v w h)
  | conj p q ihp ihq =>
    exact and_congr (ihp v w (fun i hi => h i (List.mem_append.mpr (Or.inl hi))))
      (ihq v w (fun i hi => h i (List.mem_append.mpr (Or.inr hi))))
  | disj p q ihp ihq =>
    exact or_congr (ihp v w (fun i hi => h i (List.mem_append.mpr (Or.inl hi))))
      (ihq v w (fun i hi => h i (List.mem_append.mpr (Or.inr hi))))
  | impl p q ihp ihq =>
    exact imp_congr (ihp v w (fun i hi => h i (List.mem_append.mpr (Or.inl hi))))
      (ihq v w (fun i hi => h i (List.mem_append.mpr (Or.inr hi))))
  | iff p q ihp ihq =>
    exact iff_congr (ihp v w (fun i hi => h i (List.mem_append.mpr (Or.inl hi))))
      (ihq v w (fun i hi => h i (List.mem_append.mpr (Or.inr hi))))
  | all j p ih =>
    change (∀ a, p.eval m (put v j a)) ↔ ∀ a, p.eval m (put w j a)
    apply forall_congr'
    intro a
    apply ih
    intro i hi
    by_cases he : i = j
    · simp [put,he]
    · simp [put,he,h i (List.mem_cons.mpr (Or.inr hi))]
  | ex j p ih =>
    change (∃ a, p.eval m (put v j a)) ↔ ∃ a, p.eval m (put w j a)
    apply exists_congr
    intro a
    apply ih
    intro i hi
    by_cases he : i = j
    · simp [put,he]
    · simp [put,he,h i (List.mem_cons.mpr (Or.inr hi))]

def closeList (l : List Nat) (p : MLEST.Formula P) : MLEST.Formula P :=
  match l with
  | [] => p
  | i :: l => .all i (closeList l p)

def closeAll (p : MLEST.Formula P) : MLEST.Formula P := closeList (formulaNames p) p

theorem closeList_low (l : List Nat) (p : MLEST.Formula P) (n : Nat) :
    (closeList l p).belowLevel n ↔ p.belowLevel n := by
  induction l <;> simp [closeList,MLEST.Formula.belowLevel, *]

theorem closeAll_low (p : MLEST.Formula P) (n : Nat) :
    (closeAll p).belowLevel n ↔ p.belowLevel n := closeList_low _ _ _

theorem closeList_map (f : P → Q) (l : List Nat) (p : MLEST.Formula P) :
    mapFormula f (closeList l p) = closeList l (mapFormula f p) := by
  induction l <;> simp [closeList,mapFormula, *]

theorem closeAll_map (f : P → Q) (p : MLEST.Formula P) :
    mapFormula f (closeAll p) = closeAll (mapFormula f p) := by
  simp [closeAll,closeList_map,formulaNames_map]

def overwriteList (l : List Nat) (v w : Nat → A) : Nat → A :=
  match l with
  | [] => v
  | i :: l => overwriteList l (put v i (w i)) w

theorem overwriteList_correct (l : List Nat) (v w : Nat → A) (i : Nat) :
    overwriteList l v w i = if i ∈ l then w i else v i := by
  induction l generalizing v with
  | nil => simp [overwriteList]
  | cons j l ih =>
    rw [overwriteList,ih]
    by_cases hl : i ∈ l
    · simp [hl]
    · by_cases hj : i = j <;> simp [hl,hj,put]

theorem closeList_elim (m : Membership A) (p : MLEST.Formula A) (l : List Nat)
    (v w : Nat → A) (h : (closeList l p).eval m v) :
    p.eval m (overwriteList l v w) := by
  induction l generalizing v with
  | nil => exact h
  | cons i l ih =>
    change ∀ a, (closeList l p).eval m (put v i a) at h
    exact ih (put v i (w i)) (h (w i))

theorem closeList_intro (m : Membership A) (p : MLEST.Formula A) (l : List Nat)
    (v : Nat → A) (h : ∀ w, p.eval m w) : (closeList l p).eval m v := by
  induction l generalizing v with
  | nil => exact h v
  | cons i l ih =>
    change ∀ a, (closeList l p).eval m (put v i a)
    intro a
    exact ih (put v i a)

/-- A closed formula is equivalent, under any initial valuation, to truth
under ALL valuations of the original formula. -/
theorem closeAll_eval (m : Membership A) (p : MLEST.Formula A) (v : Nat → A) :
    (closeAll p).eval m v ↔ ∀ w, p.eval m w := by
  constructor
  · intro h w
    have he := closeList_elim m p (formulaNames p) v w h
    apply (formula_eval_agree m p _ w ?_).mp he
    intro i hi
    simp [overwriteList_correct,hi]
  · intro h
    exact closeList_intro m p (formulaNames p) v h

def OpenValid (m : Membership A) (p : MLEST.Formula Empty) : Prop :=
  ∀ v : Nat → A, (mapFormula (Empty.elim : Empty → A) p).eval m v

theorem auxValid_closeAll (m : Membership A) [Nonempty A] (p : MLEST.Formula Empty) :
    AuxValid m (closeAll p) ↔ OpenValid m p := by
  constructor
  · intro h
    have hx := h (Classical.choice inferInstance)
    unfold MLEST.Formula.sat at hx
    rw [closeAll_map] at hx
    exact (closeAll_eval _ _ _).mp hx
  · intro h x
    unfold MLEST.Formula.sat
    rw [closeAll_map]
    exact (closeAll_eval _ _ _).mpr h

/-- Upgrade the extracted diagram's existing transfer principle to open
formula laws. This covers every finite formula separately, not an
external truth predicate or a single infinitary sentence. -/
theorem CountableStageDiagram.transfer_open {G : GroundArrayData} (D : CountableStageDiagram G)
    (p : MLEST.Formula Empty) (n : Nat) (hp : p.belowLevel n) :
    OpenValid G.auxiliaryMembership p ↔ OpenValid D.m p := by
  letI : Nonempty D.B := D.inhabited
  exact (auxValid_closeAll _ p).symm.trans
    ((D.transfer (closeAll p) n ((closeAll_low p n).mpr hp)).trans (auxValid_closeAll _ p))

end MLEST.Reference
