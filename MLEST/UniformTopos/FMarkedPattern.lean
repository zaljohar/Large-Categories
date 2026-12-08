import MLEST.UniformTopos.FBlockFilter
import MLEST.HUInfinity.ERCountable

/-! Use a chosen pattern filter for the actual shifted auxiliary hull,
then retain its fixed block marker in the countable elementary reduction. -/
noncomputable section
namespace MLEST.HUInfinity.ER

open FirstOrder FirstOrder.Language
open MLEST.Reference
open Filter
open scoped Filter

variable {I A : Type} [LinearOrder I] [Nonempty A]

/-- The usual shift construction with the supplied pattern instead of
selecting a fresh filter from the partition premise. -/
def shiftResultFromPattern [L.Structure A] [ChosenPattern I]
    (q : I → A) (hq : Function.Injective q) : ShiftResult I A q := by
  refine ⟨Hull (I := I) A,inferInstance,groundEmbedding,shiftEquiv (-1),point q,
    point_injective hq,translate_ground (-1),?_,?_,?_,?_,?_⟩
  · intro i
    simpa [shiftEquiv,sub_eq_add_neg] using translate_point q i (-1)
  · intro _ p v
    exact translate_formula p v (-1)
  · intro p hp k
    exact point_unary p q hp k
  · intro p hp i k hik
    exact point_ordered_pair p q hp hik
  · intro _ p a hs x hx
    exact fixed_fiber p a hs x hx (-1)

/-- Reduce the supplied shift to a countable elementary diagram and keep
the distinguished label. Its fixedness, inequalities to named labels,
and all auxiliary relations to named labels survive. -/
theorem countable_diagram_retaining_marker (m : Membership A) (q : I → A)
    (hs : ∀ i, m 1 (q i) (q i)) (ho : ∀ i k, i < k → m 4 (q i) (q k))
    (names : Nat → A) (R : @ShiftResult I A _ (structureOf m) q) :
    letI : L.Structure A := structureOf m
    ∀ (x : R.B) (slot : Nat → Nat), R.j x = x →
      (∀ n, x ≠ R.embedding (names (slot n))) →
      ∃ (D : CountableDiagram m names) (a : D.B),
        D.j a = a ∧ (∀ n, a ≠ D.named (slot n)) ∧
        (∀ k i, D.r k a (D.named i) ↔
          @membershipOf R.B R.str k x (R.embedding (names i))) ∧
        ∀ i, D.r 5 (D.c i) a ↔ @membershipOf R.B R.str 5 (R.c i) x := by
  classical
  let : L.Structure A := structureOf m
  intro x slot fixed separate
  let : L.Structure R.B := R.str
  let r := membershipOf R.B
  let : Infinite R.B := Infinite.of_injective R.c R.distinct
  let seed : Set R.B := Set.range R.c ∪ Set.range (R.embedding ∘ names) ∪ {x}
  have hseed : seed.Countable := ((Set.countable_range _).union (Set.countable_range _)).union
    (Set.countable_singleton _)
  have hne : seed.Nonempty := ⟨x,Or.inr rfl⟩
  obtain ⟨C⟩ := exists_countable_shift_reduction r R.j seed hseed hne
  let c : Int → ↥C.H := fun i => ⟨R.c i,C.contains (Or.inl (Or.inl ⟨i,rfl⟩))⟩
  let t : Nat → ↥C.H := fun i => ⟨R.embedding (names i),C.contains (Or.inl (Or.inr ⟨i,rfl⟩))⟩
  let a : ↥C.H := ⟨x,C.contains (Or.inr rfl)⟩
  have hrel (n : Nat) (u v : R.B) : r n u v ↔ r n (R.j u) (R.j v) := by
    simpa [r,mem_realize,Function.comp_apply] using
      R.preserves 2 (atomMem n (0 : Fin 2) 1) ![u,v]
  have hsort : ∀ i, r 1 (R.c i) (R.c i) := by
    intro i
    have hh := R.pointUnary (atomMem 1 (0 : Fin 1) 0) (by
      intro k
      simpa [mem_realize,membership_structure] using hs k) i
    simpa [r,mem_realize] using hh
  have horder : ∀ i k, i < k → r 4 (R.c i) (R.c k) := by
    intro i k hik
    have hh := R.pointOrdered (atomMem 4 (0 : Fin 2) 1) (by
      intro u v huv
      simpa [mem_realize,membership_structure] using ho u v huv) i k hik
    simpa [r,mem_realize] using hh
  let D : CountableDiagram m names := by
    refine ⟨↥C.H,C.nonempty,C.countable.to_subtype,C.reduct,C.shift,c,t,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i k h
      exact R.distinct (congrArg Subtype.val h)
    · intro i
      apply Subtype.ext
      exact (C.commute _).trans (R.step i)
    · intro i
      apply Subtype.ext
      exact (C.commute _).trans (R.groundFixed (names i))
    · intro n u v hn
      exact C.shift_preserves (fun n u v _ => hrel n u v) n hn u v
    · intro i
      exact hsort i
    · intro i k hik
      exact horder i k hik
    · intro p n hp
      have h₁ := elem_all_sat R.embedding (mapFormula names p)
      rw [map_comp,membership_structure] at h₁
      have h₂ := C.all_iff (mapFormula t p) n ((map_below _ _ _).mpr hp)
      rw [map_comp] at h₂
      have he : (Subtype.val ∘ t) = (R.embedding ∘ names) := rfl
      rw [he] at h₂
      exact h₁.symm.trans h₂
    · intro ℓ i hsmall y hy
      let p := atomMem ℓ (1 : Fin 2) 0
      let parameters : Fin 1 → A := fun _ => names i
      have ground (u : A) : p.Realize (Fin.snoc parameters u) ↔ m ℓ u (names i) := by
        have h0 : (Fin.snoc parameters u : Fin 2 → A) 0 = names i := by simp [parameters,Fin.snoc]
        have h1 : (Fin.snoc parameters u : Fin 2 → A) 1 = u := by simp [Fin.snoc]
        simp only [p,mem_realize,membership_structure,h0,h1]
      have eq : ({u : A | p.Realize (Fin.snoc parameters u)} : Set A) =
          {u : A | m ℓ u (names i)} := Set.ext ground
      have target : p.Realize (Fin.snoc (R.embedding ∘ parameters) y.val) := by
        have h0 : (Fin.snoc (R.embedding ∘ parameters) y.val : Fin 2 → R.B) 0 =
            R.embedding (names i) := by simp [parameters,Fin.snoc,Function.comp_apply]
        have h1 : (Fin.snoc (R.embedding ∘ parameters) y.val : Fin 2 → R.B) 1 = y.val := by
          simp [Fin.snoc]
        simp only [p,mem_realize,h0,h1]
        exact hy
      have small' : ({u : A | p.Realize (Fin.snoc parameters u)} : Set A).Countable := by
        rwa [eq]
      apply Subtype.ext
      exact (C.commute y).trans (R.fixedFiber 1 p parameters small' y.val target)
  refine ⟨D,a,Subtype.ext ((C.commute a).trans fixed),?_,?_⟩
  · intro n h
    exact separate n (congrArg Subtype.val h)
  · exact ⟨fun _ _ => Iff.rfl,fun _ => Iff.rfl⟩

/-- An ER filter with an unbounded block marker produces an actual
countable shifted diagram containing a fixed nonstandard numeral label. -/
theorem exists_countable_ER_diagram_with_block_marker (H : SingleER I)
    (m : Membership A) (q : Nat ×ₗ I → A) (hq : Function.Injective q)
    (hs : ∀ i, m 1 (q i) (q i)) (ho : ∀ i k, i < k → m 4 (q i) (q k))
    (names : Nat → A) (slot : Nat → Nat) (numerals : Function.Injective (names ∘ slot)) :
    ∃ (D : CountableDiagram m names) (a : D.B),
      D.j a = a ∧ ∀ n, a ≠ D.named (slot n) := by
  let : L.Structure A := structureOf m
  obtain ⟨P,unbounded⟩ := exists_patternFilter_on_blocks I H
  let : ChosenPattern (Nat ×ₗ I) := ⟨P⟩
  let R := shiftResultFromPattern q hq
  obtain ⟨x,fixed,separate⟩ := block_marker_fixed_nonstandard
    (fun z : Nat ×ₗ I => (ofLex z).1) (unbounded 0) (names ∘ slot) numerals
  obtain ⟨D,a,ha,unequal,_⟩ := countable_diagram_retaining_marker m q hs ho names R
    x slot fixed separate
  exact ⟨D,a,ha,unequal⟩

/-- Before reducing, read ground stage membership and membership in the
named number set at the same coordinate as the moving stage index. -/
theorem exists_countable_ER_diagram_with_numeric_block_marker (H : SingleER I)
    (m : Membership A) (q : Nat ×ₗ I → A) (hq : Function.Injective q)
    (hs : ∀ i, m 1 (q i) (q i)) (ho : ∀ i k, i < k → m 4 (q i) (q k))
    (names : Nat → A) (slot : Nat → Nat) (numberSet : Nat)
    (numerals : Function.Injective (names ∘ slot))
    (stage : ∀ i n, m 5 (q i) (names (slot n)))
    (number : ∀ n, m 7 (names (slot n)) (names numberSet)) :
    ∃ (D : CountableDiagram m names) (a : D.B),
      D.j a = a ∧ (∀ n, a ≠ D.named (slot n)) ∧
      D.r 5 (D.c 0) a ∧ D.r 7 a (D.named numberSet) := by
  let : L.Structure A := structureOf m
  obtain ⟨P,unbounded⟩ := exists_patternFilter_on_blocks I H
  let : ChosenPattern (Nat ×ₗ I) := ⟨P⟩
  let marker : Nat ×ₗ I → Nat := fun z => (ofLex z).1
  let numeral := names ∘ slot
  let f : Assign (Nat ×ₗ I) → A := fun v => numeral (marker (v 0))
  have hf : FiniteSupport f := coordinate_support (numeral ∘ marker) 0
  let R := shiftResultFromPattern q hq
  let x := hullCast f hf
  have fixed : R.j x = x := by
    change translate (-1) (hullCast f hf) = hullCast f hf
    rw [translate_cast]
    apply (hullCast_eq _ _ _ _).mpr
    apply (castFun_eq _ _).mpr
    have hm : ValueSupport {0} (fun v : Assign (Nat ×ₗ I) => marker (v 0)) := by
      intro v w h
      exact congrArg marker (h 0 (by simp))
    exact (color_move (ChosenPattern.data (I := Nat ×ₗ I)) hm (-1)).mono
      (fun _ h => congrArg numeral h.symm)
  have separate (n : Nat) : x ≠ R.embedding (names (slot n)) := by
    intro h
    change hullCast f hf = hullCast (fun _ => numeral n) (constant_support _) at h
    have he := (castFun_eq _ _).mp ((hullCast_eq _ _ _ _).mp h)
    have bad : ∀ᶠ v in (↑(chosenUF (I := Nat ×ₗ I)) : Filter (Assign (Nat ×ₗ I))), False := by
      filter_upwards [unbounded 0 (n+1),he] with v hv hn
      exact (Nat.not_succ_le_self n) ((numerals hn) ▸ hv)
    exact (Filter.NeBot.ne inferInstance) (eventually_false_iff_eq_bot.mp bad)
  have pair_read (i : Nat) (g h : Assign (Nat ×ₗ I) → A)
      (hg : FiniteSupport g) (hh : FiniteSupport h) (rel : ∀ v, m i (g v) (h v)) :
      @membershipOf R.B R.str i (hullCast g hg) (hullCast h hh) := by
    let p := atomMem i (0 : Fin 2) 1
    let values : Fin 2 → Assign (Nat ×ₗ I) → A := ![g,h]
    have supports (k : Fin 2) : FiniteSupport (values k) := by
      fin_cases k
      · exact hg
      · exact hh
    have valid := (hull_los p values supports).mpr (Eventually.of_forall (fun v => by
      simpa [p,values,mem_realize,membership_structure] using rel v))
    change membershipOf (Hull (I := Nat ×ₗ I) A) i (hullCast g hg) (hullCast h hh)
    simpa [p,values,mem_realize] using valid
  have inStage : @membershipOf R.B R.str 5 (R.c 0) x :=
    pair_read 5 (fun v => q (v 0)) f (coordinate_support q 0) hf (fun v => stage (v 0) _)
  have inNumbers : @membershipOf R.B R.str 7 x (R.embedding (names numberSet)) :=
    pair_read 7 f (fun _ => names numberSet) hf (constant_support _) (fun v => number (marker (v 0)))
  obtain ⟨D,a,ha,unequal,edges,stages⟩ := countable_diagram_retaining_marker m q hs ho names R
    x slot fixed separate
  exact ⟨D,a,ha,unequal,(stages 0).mpr inStage,(edges 7 numberSet).mpr inNumbers⟩

end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.shiftResultFromPattern
#print axioms MLEST.HUInfinity.ER.countable_diagram_retaining_marker
#print axioms MLEST.HUInfinity.ER.exists_countable_ER_diagram_with_block_marker
#print axioms MLEST.HUInfinity.ER.exists_countable_ER_diagram_with_numeric_block_marker
