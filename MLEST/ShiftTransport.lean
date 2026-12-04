import MLEST.CompositionArithmetic

/-! Elementary semantic transport lemmas. The frame is an explicit
    hypothesis describing two stages. This does not construct such a frame
    from forcing or indiscernibles. New source, pending compilation. -/
namespace MLEST.CompositionArithmetic

universe u

structure ShiftFrame (A B : Type u) where
  firstA : Membership A
  firstB : Membership B
  j : A ≃ B
  inc : B → A
  b : A → Set B
  bInj : Function.Injective b
  transport : ∀ x a, firstA 1 x a ↔ firstB 1 (j x) (j a)
  reserved : ∀ a, b (inc a) = {x | firstB 1 x a}

variable {A B : Type u}

def ShiftFrame.membership (F : ShiftFrame A B) : Membership A :=
  fun n x a => if n = 2 then F.j x ∈ F.b a else F.firstA n x a

@[simp] theorem ShiftFrame.mem1 (F : ShiftFrame A B) (x a : A) :
    F.membership 1 x a ↔ F.firstA 1 x a := by
  simp [ShiftFrame.membership]

@[simp] theorem ShiftFrame.mem2 (F : ShiftFrame A B) (x a : A) :
    F.membership 2 x a ↔ F.j x ∈ F.b a := by
  simp [ShiftFrame.membership]

theorem ShiftFrame.ext2 (F : ShiftFrame A B) : Ext F.membership 2 := by
  intro a c h
  apply F.bInj
  ext y
  obtain ⟨x, rfl⟩ := F.j.surjective y
  simpa only [F.mem2] using h x

/-- Uniformity iff the shift sends the label to itself, viewed in the larger stage. -/
theorem ShiftFrame.uniform_iff_fixed (F : ShiftFrame A B) (a : A) :
    U F.membership 2 a ↔ a = F.inc (F.j a) := by
  constructor
  · intro h
    apply F.bInj
    rw [F.reserved]
    ext y
    obtain ⟨x, rfl⟩ := F.j.surjective y
    have hh : F.firstA 1 x a ↔ F.j x ∈ F.b a := by
      simpa [U, ShiftFrame.membership] using h x
    exact hh.symm.trans (F.transport x a)
  · intro h x
    have hb : F.b a = {y | F.firstB 1 y (F.j a)} :=
      (congrArg F.b h).trans (F.reserved (F.j a))
    have hh : F.firstA 1 x a ↔ F.j x ∈ F.b a := by
      rw [hb]
      exact F.transport x a
    simpa [ShiftFrame.membership] using hh

/-- A transported subset in the range of b supplies its exact second code. -/
theorem ShiftFrame.rep_from_pullback (F : ShiftFrame A B)
    (P : A → Prop) (s : Set B)
    (hs : ∀ x, F.j x ∈ s ↔ P x)
    (hr : ∃ a, F.b a = s) : ∃ a, Rep F.membership 2 a P := by
  obtain ⟨a, ha⟩ := hr
  refine ⟨a, ?_⟩
  intro x
  simpa only [F.mem2, ha] using hs x

/-- This is the final coding step, not the proof that the composition
    predicate can be computed in the auxiliary forcing segment. -/
theorem ShiftFrame.table_from_pullback (F : ShiftFrame A B)
    (s : Set B) (hs : ∀ z, F.j z ∈ s ↔
      ∃ f g h, Triple1 F.membership f g h z ∧ Comp2 F.membership f g h)
    (hr : ∃ a, F.b a = s) : HasCompositionTable F.membership := by
  exact F.rep_from_pullback _ s hs hr

/-- Full arithmetic induction includes induction with a set as parameter. -/
theorem set_induction_of_Z2 {N S : Type u} {M : ArithModel N S}
    (H : Z2 M) (s : S) (hz : M.mem M.zero s)
    (hs : ∀ n, M.mem n s → M.mem (M.succ n) s) : ∀ n, M.mem n s := by
  have H' := H.2.2.2.2 (ArithFormula.mem (ArithTerm.var 0) 0)
    (fun _ => M.zero) (fun _ => s)
  simpa [ArithFormula.eval, ArithTerm.eval, put] using H' hz hs

end MLEST.CompositionArithmetic
