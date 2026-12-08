import MLEST.HUInfinity.ERHull
import MLEST.AuxiliaryStageLaws

/-! The Erdős–Rado shift followed by the original countable reduction.
Named ground parameters, the countable fiber, the positive auxiliary
relations, and the integer-indexed ordered stages survive together.
The finite partition relation is an explicit input. This does not assert
that the large ground array or its small-subset laws have been built. -/
noncomputable section
namespace MLEST.HUInfinity.ER
open FirstOrder FirstOrder.Language
open MLEST.Reference

variable {I A : Type} [LinearOrder I] [Nonempty A]

structure CountableDiagram (m : Membership A) (names : Nat → A) where
  B : Type
  inhabited : Nonempty B
  countable : Countable B
  r : Membership B
  j : B ≃ B
  c : Int → B
  named : Nat → B
  distinct : Function.Injective c
  shift : ∀ i, j (c i) = c (i-1)
  named_fixed : ∀ i, j (named i) = named i
  preserves : ∀ n x y, 1 ≤ n → (r n x y ↔ r n (j x) (j y))
  sort : ∀ i, r 1 (c i) (c i)
  ordered : ∀ i k, i < k → r 4 (c i) (c k)
  namedTransfer : ∀ (p : MLEST.Formula Nat) n, p.belowLevel n →
    ((∀ a, (mapFormula names p).sat m a) ↔ ∀ a, (mapFormula named p).sat r a)
  fiberFixed : ∀ ℓ i, ({x : A | m ℓ x (names i)} : Set A).Countable →
    ∀ x, r ℓ x (named i) → j x = x

/-- This constructs the countable elementary shifted auxiliary diagram.
It does not take such a diagram as a premise. All named laws can be
transferred as finite positive formulas, with a common list of names. -/
theorem exists_countable_ER_diagram (H : SingleER I) (m : Membership A)
    (q : I → A) (hq : Function.Injective q)
    (hs : ∀ i, m 1 (q i) (q i))
    (ho : ∀ i k, i < k → m 4 (q i) (q k))
    (names : Nat → A) : Nonempty (CountableDiagram m names) := by
  classical
  letI : L.Structure A := structureOf m
  obtain ⟨R⟩ := exists_ER_shift H q hq
  letI : L.Structure R.B := R.str
  let r := membershipOf R.B
  letI : Infinite R.B := Infinite.of_injective R.c R.distinct
  let seed : Set R.B := Set.range R.c ∪ Set.range (R.embedding ∘ names)
  have hseed : seed.Countable := (Set.countable_range _).union (Set.countable_range _)
  have hne : seed.Nonempty := ⟨R.c 0,Or.inl ⟨0,rfl⟩⟩
  obtain ⟨C⟩ := exists_countable_shift_reduction r R.j seed hseed hne
  let c : Int → ↥C.H := fun i => ⟨R.c i,C.contains (Or.inl ⟨i,rfl⟩)⟩
  let t : Nat → ↥C.H := fun i => ⟨R.embedding (names i),C.contains (Or.inr ⟨i,rfl⟩)⟩
  have hrel (n : Nat) (x y : R.B) : r n x y ↔ r n (R.j x) (R.j y) := by
    simpa [r,mem_realize,Function.comp_apply] using
      R.preserves 2 (atomMem n (0 : Fin 2) 1) ![x,y]
  have hsort : ∀ i, r 1 (R.c i) (R.c i) := by
    intro i
    have hh := R.pointUnary (atomMem 1 (0 : Fin 1) 0) (by
      intro k
      simpa [mem_realize,membership_structure] using hs k) i
    simpa [r,mem_realize] using hh
  have horder : ∀ i k, i < k → r 4 (R.c i) (R.c k) := by
    intro i k hik
    have hh := R.pointOrdered (atomMem 4 (0 : Fin 2) 1) (by
      intro a b hab
      simpa [mem_realize,membership_structure] using ho a b hab) i k hik
    simpa [r,mem_realize] using hh
  refine ⟨⟨↥C.H,C.nonempty,C.countable.to_subtype,C.reduct,C.shift,c,t,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i k h
    exact R.distinct (congrArg Subtype.val h)
  · intro i
    apply Subtype.ext
    exact (C.commute _).trans (R.step i)
  · intro i
    apply Subtype.ext
    exact (C.commute _).trans (R.groundFixed (names i))
  · intro n x y hn
    exact C.shift_preserves (fun n x y _ => hrel n x y) n hn x y
  · intro i
    exact hsort i
  · intro i k h
    exact horder i k h
  · intro p n hp
    have h₁ := elem_all_sat R.embedding (mapFormula names p)
    rw [map_comp,membership_structure] at h₁
    have h₂ := C.all_iff (mapFormula t p) n ((map_below _ _ _).mpr hp)
    rw [map_comp] at h₂
    have he : (Subtype.val ∘ t) = (R.embedding ∘ names) := rfl
    rw [he] at h₂
    exact h₁.symm.trans h₂
  · intro ℓ i hsmall x hx
    let p := atomMem ℓ (1 : Fin 2) 0
    let a : Fin 1 → A := fun _ => names i
    have hground (y : A) : p.Realize (Fin.snoc a y) ↔ m ℓ y (names i) := by
      have h0 : (Fin.snoc a y : Fin 2 → A) 0 = names i := by simp [a,Fin.snoc]
      have h1 : (Fin.snoc a y : Fin 2 → A) 1 = y := by simp [Fin.snoc]
      simp only [p,mem_realize,membership_structure,h0,h1]
    have hset : ({y : A | p.Realize (Fin.snoc a y)} : Set A) =
        {y : A | m ℓ y (names i)} := Set.ext hground
    have htarget : p.Realize (Fin.snoc (R.embedding ∘ a) x.val) := by
      have h0 : (Fin.snoc (R.embedding ∘ a) x.val : Fin 2 → R.B) 0 = R.embedding (names i) := by
        simp [a,Fin.snoc,Function.comp_apply]
      have h1 : (Fin.snoc (R.embedding ∘ a) x.val : Fin 2 → R.B) 1 = x.val := by
        simp [Fin.snoc]
      simp only [p,mem_realize,h0,h1]
      exact hx
    have hsmall' : ({y : A | p.Realize (Fin.snoc a y)} : Set A).Countable := by
      rw [hset]
      exact hsmall
    apply Subtype.ext
    exact (C.commute x).trans (R.fixedFiber 1 p a hsmall' x.val htarget)

/-- Parameter-free positive laws are included in the named transfer. -/
theorem CountableDiagram.transfer {m : Membership A} {names : Nat → A}
    (D : CountableDiagram m names) (p : MLEST.Formula Empty) (n : Nat)
    (hp : p.belowLevel n) : AuxValid m p ↔ AuxValid D.r p := by
  let e : Empty → Nat := Empty.elim
  have hh := D.namedTransfer (mapFormula e p) n ((map_below _ _ _).mpr hp)
  have h₁ : names ∘ e = (Empty.elim : Empty → A) := funext (fun x => x.elim)
  have h₂ : D.named ∘ e = (Empty.elim : Empty → D.B) := funext (fun x => x.elim)
  simpa only [AuxValid,map_comp,h₁,h₂] using hh

end MLEST.HUInfinity.ER
