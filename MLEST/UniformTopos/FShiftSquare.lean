import MLEST.HUInfinity.ERFullReadout

/-! Use every second stage of the same auxiliary diagram. The original
odd stages remain available for comparison with the two end ranks. -/
noncomputable section
namespace MLEST.HUInfinity.ER

open MLEST.Reference

/-- Every auxiliary index has exactly one label at relation 14. The
moving labels are carried by the relation, not by ground names. -/
def rankMarkerLaw : Formula Empty :=
  .all 0 (.impl (AuxLaw.atom 1 0 0)
    (.ex 1 (.conj (AuxLaw.atom 14 0 1)
      (.all 2 (.impl (AuxLaw.atom 14 0 2) (AuxLaw.equal 2 1))))))

theorem rankMarkerLaw_low : rankMarkerLaw.belowLevel 15 := by
  simp [rankMarkerLaw, AuxLaw.atom, AuxLaw.equal, Formula.belowLevel]

theorem rankMarkerLaw_correct {A : Type} [Nonempty A] (r : Membership A) :
    AuxValid r rankMarkerLaw ↔ ∀ i, r 1 i i → ∃! x, r 14 i x := by
  constructor
  · intro h
    simpa [rankMarkerLaw, AuxLaw.atom, AuxLaw.equal, ExistsUnique, mapFormula, mapTerm,
      Formula.sat, Formula.eval, Term.eval, put] using h (Classical.choice inferInstance)
  · intro h _
    simpa [rankMarkerLaw, AuxLaw.atom, AuxLaw.equal, ExistsUnique, mapFormula, mapTerm,
      Formula.sat, Formula.eval, Term.eval, put] using h

/-- Rank markers at ordered indices are ordered by first membership. -/
def rankChainLaw : Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.impl (AuxLaw.atom 4 0 1)
    (.impl (AuxLaw.atom 14 0 2) (.impl (AuxLaw.atom 14 1 3) (AuxLaw.atom 7 2 3)))))))

theorem rankChainLaw_low : rankChainLaw.belowLevel 15 := by
  simp [rankChainLaw, AuxLaw.atom, Formula.belowLevel]

theorem rankChainLaw_correct {A : Type} [Nonempty A] (r : Membership A) :
    AuxValid r rankChainLaw ↔
      ∀ i k x y, r 4 i k → r 14 i x → r 14 k y → r 7 x y := by
  constructor
  · intro h
    simpa [rankChainLaw, AuxLaw.atom, mapFormula, mapTerm,
      Formula.sat, Formula.eval, Term.eval, put] using h (Classical.choice inferInstance)
  · intro h _
    simpa [rankChainLaw, AuxLaw.atom, mapFormula, mapTerm,
      Formula.sat, Formula.eval, Term.eval, put] using h

/-- A rank marker at an index is a label of that stage. -/
def rankStageLaw : Formula Empty :=
  .all 0 (.all 1 (.impl (AuxLaw.atom 14 0 1) (AuxLaw.atom 5 0 1)))

theorem rankStageLaw_low : rankStageLaw.belowLevel 15 := by
  simp [rankStageLaw, AuxLaw.atom, Formula.belowLevel]

theorem rankStageLaw_correct {A : Type} [Nonempty A] (r : Membership A) :
    AuxValid r rankStageLaw ↔ ∀ i x, r 14 i x → r 5 i x := by
  constructor
  · intro h
    simpa [rankStageLaw, AuxLaw.atom, mapFormula, mapTerm,
      Formula.sat, Formula.eval, Term.eval, put] using h (Classical.choice inferInstance)
  · intro h _
    simpa [rankStageLaw, AuxLaw.atom, mapFormula, mapTerm,
      Formula.sat, Formula.eval, Term.eval, put] using h

end MLEST.HUInfinity.ER

namespace MLEST.HUInfinity.ER.CountableDiagram

open MLEST.Reference MLEST.CompositionArithmetic

variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}

/-- Keep the auxiliary carrier, relations, and ground names. Replace
the index i by 2i and the auxiliary shift by its square. -/
def evenStages (D : CountableDiagram m names) : CountableDiagram m names where
  B := D.B
  inhabited := D.inhabited
  countable := D.countable
  r := D.r
  j := D.j.trans D.j
  c := fun i => D.c (2 * i)
  named := D.named
  distinct := by
    intro i k h
    have eq := D.distinct h
    omega
  shift := by
    intro i
    change D.j (D.j (D.c (2 * i))) = D.c (2 * (i - 1))
    rw [D.shift, D.shift]
    congr 1
    omega
  named_fixed := by
    intro i
    change D.j (D.j (D.named i)) = D.named i
    rw [D.named_fixed, D.named_fixed]
  preserves := by
    intro n x y hn
    exact (D.preserves n x y hn).trans (D.preserves n (D.j x) (D.j y) hn)
  sort := fun i => D.sort (2 * i)
  ordered := fun i k h => D.ordered (2 * i) (2 * k) (by omega)
  namedTransfer := D.namedTransfer
  fiberFixed := by
    intro n i h x hx
    have fixed := D.fiberFixed n i h x hx
    exact (congrArg D.j fixed).trans fixed

omit [Nonempty A] in
@[simp] theorem evenStages_stage (D : CountableDiagram m names) (i : Int) :
    D.evenStages.Stage i = D.Stage (2 * i) := rfl

@[simp] theorem evenStages_stageShift_val (D : CountableDiagram m names) (i : Int)
    (x : D.evenStages.Stage i) :
    (D.evenStages.stageShift i x).val = D.j (D.j x.val) := rfl

omit [Nonempty A] in
theorem evenStages_upper (D : CountableDiagram m names) :
    D.evenStages.Upper = D.Upper := rfl

omit [Nonempty A] in
theorem evenStages_lower (D : CountableDiagram m names) :
    D.evenStages.Lower = D.Stage (-2) := rfl

/-- Identify the lower carrier with the old stage -2 while retaining
the given underlying label in both directions. -/
def evenStages_lowerEquiv (D : CountableDiagram m names) :
    D.evenStages.Lower ≃ D.Stage (-2) where
  toFun x := ⟨x.val, by simpa [evenStages] using x.property⟩
  invFun x := ⟨x.val, by simpa [evenStages] using x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The squared readout really passes through the original intermediate
stage. This compares the equivalences on underlying labels. -/
theorem evenStages_shift_through_middle (D : CountableDiagram m names) (x : D.Upper) :
    (D.evenStages.stageShift 0 x).val = (D.stageShift (-1) (D.stageShift 0 x)).val := rfl

/-- The lower carrier of the even-stage frame includes into the upper
carrier through the intervening stage with identical underlying labels. -/
theorem evenStages_inc_through_middle (D : CountableDiagram m names) (L : ReadoutLaws m)
    (x : D.Stage (-2)) :
    ((D.evenStages.frame L).inc (D.evenStages_lowerEquiv.symm x)).val =
      (D.inc L (-1) 0 (by decide) (D.inc L (-2) (-1) (by decide) x)).val := rfl

/-- Level two in the even-stage readout uses the actual assigned
reservoir of the stage numbered -2 in the original diagram. -/
theorem evenStages_mem2_iff (D : CountableDiagram m names) (L : ReadoutLaws m)
    (x a : D.Upper) :
    (D.evenStages.frame L).membership 2 x a ↔
      D.r 8 (D.j (D.j x.val)) (D.evenStages.assigned L a) :=
  (D.evenStages.frame L).mem2 x a

theorem evenStages_assignment (D : CountableDiagram m names) (L : ReadoutLaws m)
    (a : D.Upper) :
    D.r 6 (D.c (-2)) (D.evenStages.assigned L a) ∧
      D.r 3 (D.evenStages.assigned L a) (D.evenStages.assigned L a) ∧
      AuxAssign D.r (D.c (-2)) (D.c 0) a.val (D.evenStages.assigned L a) :=
  D.evenStages.assigned_spec L a

omit [Nonempty A] in
/-- A functional auxiliary relation on the original stage labels is
equivariant under the original shift and therefore under its square. -/
theorem auxiliaryMarker_shift (D : CountableDiagram m names) {k : Nat} (hk : 1 ≤ k)
    (marked : Int → D.B) (read : ∀ i, D.r k (D.c i) (marked i))
    (unique : ∀ i x, D.r k (D.c i) x → x = marked i) (i : Int) :
    D.j (marked i) = marked (i - 1) := by
  apply unique (i - 1)
  have image := (D.preserves k (D.c i) (marked i) hk).mp (read i)
  rwa [D.shift i] at image

omit [Nonempty A] in
theorem auxiliaryMarker_square (D : CountableDiagram m names) {k : Nat} (hk : 1 ≤ k)
    (marked : Int → D.B) (read : ∀ i, D.r k (D.c i) (marked i))
    (unique : ∀ i x, D.r k (D.c i) x → x = marked i) (i : Int) :
    D.evenStages.j (marked (2 * i)) = marked (2 * (i - 1)) := by
  apply D.evenStages.auxiliaryMarker_shift hk (fun j => marked (2 * j))
  · intro j
    exact read (2 * j)
  · intro j x h
    exact unique (2 * j) x h

/-- Read the unique moving marker at each original stage by transferring
the parameter-free auxiliary law. -/
theorem rankMarker_existsUnique (D : CountableDiagram m names)
    (H : AuxValid m rankMarkerLaw) (i : Int) : ∃! x, D.r 14 (D.c i) x := by
  let : Nonempty D.B := D.inhabited
  exact (rankMarkerLaw_correct D.r).mp
    ((D.transfer rankMarkerLaw 15 rankMarkerLaw_low).mp H) (D.c i) (D.sort i)

def rankMarker (D : CountableDiagram m names) (H : AuxValid m rankMarkerLaw) (i : Int) : D.B :=
  Classical.choose (D.rankMarker_existsUnique H i)

theorem rankMarker_read (D : CountableDiagram m names) (H : AuxValid m rankMarkerLaw)
    (i : Int) (x : D.B) : D.r 14 (D.c i) x ↔ x = D.rankMarker H i := by
  have read := Classical.choose_spec (D.rankMarker_existsUnique H i)
  exact ⟨read.2 x,fun h => h.symm ▸ read.1⟩

theorem rankMarker_shift (D : CountableDiagram m names) (H : AuxValid m rankMarkerLaw)
    (i : Int) : D.j (D.rankMarker H i) = D.rankMarker H (i - 1) := by
  exact D.auxiliaryMarker_shift (by decide) (D.rankMarker H)
    (fun j => (D.rankMarker_read H j _).mpr rfl)
    (fun j x => (D.rankMarker_read H j x).mp) i

theorem rankMarker_even_shift (D : CountableDiagram m names) (H : AuxValid m rankMarkerLaw)
    (i : Int) : D.evenStages.j (D.rankMarker H (2 * i)) = D.rankMarker H (2 * (i - 1)) := by
  exact D.auxiliaryMarker_square (by decide) (D.rankMarker H)
    (fun j => (D.rankMarker_read H j _).mpr rfl)
    (fun j x => (D.rankMarker_read H j x).mp) i

theorem rankMarker_stage (D : CountableDiagram m names) (H : AuxValid m rankMarkerLaw)
    (typed : AuxValid m rankStageLaw) (i : Int) : D.r 5 (D.c i) (D.rankMarker H i) := by
  let : Nonempty D.B := D.inhabited
  have read := (rankStageLaw_correct D.r).mp
    ((D.transfer rankStageLaw 15 rankStageLaw_low).mp typed)
  exact read _ _ ((D.rankMarker_read H i _).mpr rfl)

/-- The marker with its transferred stage guard. -/
def rankMarkerAt (D : CountableDiagram m names) (H : AuxValid m rankMarkerLaw)
    (typed : AuxValid m rankStageLaw) (i : Int) : D.Stage i :=
  ⟨D.rankMarker H i,D.rankMarker_stage H typed i⟩

theorem rankMarker_ordered (D : CountableDiagram m names) (H : AuxValid m rankMarkerLaw)
    (chain : AuxValid m rankChainLaw) {i k : Int} (hik : i < k) :
    D.r 7 (D.rankMarker H i) (D.rankMarker H k) := by
  let : Nonempty D.B := D.inhabited
  have read := (rankChainLaw_correct D.r).mp
    ((D.transfer rankChainLaw 15 rankChainLaw_low).mp chain)
  exact read _ _ _ _ (D.ordered i k hik)
    ((D.rankMarker_read H i _).mpr rfl) ((D.rankMarker_read H k _).mpr rfl)

/-- Compare the markers inside the larger stage's first relation, with
the intervening stages still present in the original diagram. -/
theorem rankMarker_first_between (D : CountableDiagram m names) (L : ReadoutLaws m)
    (H : AuxValid m rankMarkerLaw) (typed : AuxValid m rankStageLaw)
    (chain : AuxValid m rankChainLaw) {i k : Int} (hik : i < k) :
    D.first k 1 (D.inc L i k hik (D.rankMarkerAt H typed i)) (D.rankMarkerAt H typed k) :=
  ⟨rfl,D.rankMarker_ordered H chain hik⟩

end MLEST.HUInfinity.ER.CountableDiagram

#print axioms MLEST.HUInfinity.ER.CountableDiagram.evenStages
#print axioms MLEST.HUInfinity.ER.CountableDiagram.evenStages_shift_through_middle
#print axioms MLEST.HUInfinity.ER.CountableDiagram.evenStages_mem2_iff
#print axioms MLEST.HUInfinity.ER.CountableDiagram.evenStages_assignment
#print axioms MLEST.HUInfinity.ER.CountableDiagram.auxiliaryMarker_square
#print axioms MLEST.HUInfinity.ER.CountableDiagram.rankMarker_even_shift
#print axioms MLEST.HUInfinity.ER.CountableDiagram.rankMarker_first_between
