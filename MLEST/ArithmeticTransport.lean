import MLEST.ShiftCertification

/-! Transport of the complete reified Z₂ schemes along a two-sorted
isomorphism. No full external powerset assumption is made about the model.
This file proves a transfer result, not existence of the auxiliary model. -/
namespace MLEST.CompositionArithmetic
universe u
variable {N S N' S' : Type u}

structure ArithIso (M : ArithModel N S) (M' : ArithModel N' S') where
  num : N ≃ N'
  sets : S ≃ S'
  zero : num M.zero = M'.zero
  succ : ∀ n, num (M.succ n) = M'.succ (num n)
  add : ∀ n k, num (M.add n k) = M'.add (num n) (num k)
  mul : ∀ n k, num (M.mul n k) = M'.mul (num n) (num k)
  mem : ∀ n s, M.mem n s ↔ M'.mem (num n) (sets s)

variable {M : ArithModel N S} {M' : ArithModel N' S'}

theorem equiv_put {X Y : Type u} (e : X ≃ Y) (v : Nat → X) (i : Nat) (a : X) :
    e ∘ put v i a = put (e ∘ v) i (e a) := by
  funext k
  by_cases h : k = i <;> simp [put, h, Function.comp_def]

@[simp] theorem ArithIso.term_eval (e : ArithIso M M') (t : ArithTerm) (v : Nat → N) :
    e.num (t.eval M v) = t.eval M' (e.num ∘ v) := by
  induction t with
  | var i => rfl
  | zero => exact e.zero
  | succ t ih => simp only [ArithTerm.eval, e.succ, ih]
  | add t s iht ihs => simp only [ArithTerm.eval, e.add, iht, ihs]
  | mul t s iht ihs => simp only [ArithTerm.eval, e.mul, iht, ihs]

theorem ArithIso.formula_eval (e : ArithIso M M') (p : ArithFormula)
    (v : Nat → N) (w : Nat → S) :
    p.eval M v w ↔ p.eval M' (e.num ∘ v) (e.sets ∘ w) := by
  induction p generalizing v w with
  | eq t s =>
    simp only [ArithFormula.eval, ← e.term_eval]
    exact ⟨congrArg e.num, (fun h => e.num.injective h)⟩
  | mem t i =>
    simp only [ArithFormula.eval, ← e.term_eval]
    exact e.mem _ _
  | neg p ih => exact not_congr (ih v w)
  | conj p q ihp ihq => exact and_congr (ihp v w) (ihq v w)
  | allNum i p ih =>
    change (∀ n, p.eval M (put v i n) w) ↔
      ∀ n', p.eval M' (put (e.num ∘ v) i n') (e.sets ∘ w)
    constructor
    · intro h n'
      obtain ⟨n, rfl⟩ := e.num.surjective n'
      rw [← equiv_put]
      exact (ih (put v i n) w).mp (h n)
    · intro h n
      apply (ih (put v i n) w).mpr
      rw [equiv_put]
      exact h (e.num n)
  | allSet i p ih =>
    change (∀ s, p.eval M v (put w i s)) ↔
      ∀ s', p.eval M' (e.num ∘ v) (put (e.sets ∘ w) i s')
    constructor
    · intro h s'
      obtain ⟨s, rfl⟩ := e.sets.surjective s'
      rw [← equiv_put]
      exact (ih v (put w i s)).mp (h s)
    · intro h s
      apply (ih v (put w i s)).mpr
      rw [equiv_put]
      exact h (e.sets s)

theorem ArithIso.base_of_iso (e : ArithIso M M') (H : ArithBase M') : ArithBase M := by
  rcases H with ⟨h0, hinj, hpred, ha0, has, hm0, hms⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n h
    have he := congrArg e.num h
    rw [e.succ, e.zero] at he
    exact h0 (e.num n) he
  · intro n k h
    apply e.num.injective
    apply hinj
    simpa only [e.succ] using congrArg e.num h
  · intro n
    rcases hpred (e.num n) with h | ⟨k, hk⟩
    · exact Or.inl (e.num.injective (h.trans e.zero.symm))
    · obtain ⟨l, rfl⟩ := e.num.surjective k
      exact Or.inr ⟨l, e.num.injective ((e.succ l).trans hk)⟩
  · intro n
    apply e.num.injective
    rw [e.add, e.zero, ha0]
  · intro n k
    apply e.num.injective
    simp only [e.add, e.succ, has]
  · intro n
    apply e.num.injective
    rw [e.mul, e.zero, hm0]
  · intro n k
    apply e.num.injective
    simp only [e.mul, e.succ, e.add, hms]

theorem ArithIso.comp_of_iso (e : ArithIso M M') (H : Z2Comp M') : Z2Comp M := by
  intro p v w
  obtain ⟨s', hs'⟩ := H p (e.num ∘ v) (e.sets ∘ w)
  obtain ⟨s, rfl⟩ := e.sets.surjective s'
  refine ⟨s, fun n => (e.mem n s).trans ?_⟩
  rw [hs', ← equiv_put]
  exact (e.formula_eval p (put v 0 n) w).symm

theorem ArithIso.ind_of_iso (e : ArithIso M M') (H : Z2Ind M') : Z2Ind M := by
  intro p v w hz hs n
  have hbase : p.eval M' (put (e.num ∘ v) 0 M'.zero) (e.sets ∘ w) := by
    rw [← e.zero, ← equiv_put]
    exact (e.formula_eval p (put v 0 M.zero) w).mp hz
  have hstep : ∀ k, p.eval M' (put (e.num ∘ v) 0 k) (e.sets ∘ w) →
      p.eval M' (put (e.num ∘ v) 0 (M'.succ k)) (e.sets ∘ w) := by
    intro k hk
    obtain ⟨l, rfl⟩ := e.num.surjective k
    rw [← equiv_put] at hk
    rw [← e.succ, ← equiv_put]
    exact (e.formula_eval p (put v 0 (M.succ l)) w).mp
      (hs l ((e.formula_eval p (put v 0 l) w).mpr hk))
  apply (e.formula_eval p (put v 0 n) w).mpr
  rw [equiv_put]
  exact H p (e.num ∘ v) (e.sets ∘ w) hbase hstep (e.num n)

/-- Full comprehension and full induction, with both sorts of parameters,
are preserved by the designated arithmetic isomorphism. -/
theorem ArithIso.z2_of_iso (e : ArithIso M M') (H : Z2 M') : Z2 M := by
  rcases H with ⟨hne, hbase, hext, hcomp, hind⟩
  refine ⟨?_, e.base_of_iso hbase, ?_, e.comp_of_iso hcomp, e.ind_of_iso hind⟩
  · obtain ⟨s'⟩ := hne
    exact ⟨e.sets.symm s'⟩
  · intro s t h
    apply e.sets.injective
    apply hext
    intro n'
    obtain ⟨n, rfl⟩ := e.num.surjective n'
    exact (e.mem n s).symm.trans ((h n).trans (e.mem n t))

/-- Elementary reference model of Z₂ in the Lean metatheory. This is not
an internal MLEST arithmetic domain; that requires the graph construction. -/
def standardArithmetic : ArithModel Nat (Set Nat) where
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  mem n s := n ∈ s

theorem standardArithmetic_Z2 : Z2 standardArithmetic := by
  refine ⟨⟨∅⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; exact Nat.succ_ne_zero n
    · intro n k h; exact Nat.succ.inj h
    · intro n; cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k, rfl⟩
    · intro n; rfl
    · intro n k; rfl
    · intro n; rfl
    · intro n k; rfl
  · intro s t h
    exact Set.ext h
  · intro p v w
    exact ⟨{n | p.eval standardArithmetic (put v 0 n) w}, fun _ => Iff.rfl⟩
  · intro p v w hz hs n
    exact Nat.rec hz (fun k hk => hs k hk) n

/-- The graph-domain interpretation is certified once the auxiliary
arithmetic model and the concrete sort isomorphism have been supplied. -/
theorem hasZ2_of_arithmeticIso {A : Type u} {m : Membership A}
    (C : InternalArithmetic m) (M' : ArithModel N' S')
    (e : ArithIso C.asModel M') (H : Z2 M') : HasZ2 m :=
  ⟨C, e.z2_of_iso H⟩

end MLEST.CompositionArithmetic
