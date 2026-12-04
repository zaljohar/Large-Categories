import MLEST.Enlargement

/-! Forcing-free reservoirs. A countable elementary hull of the two-sorted
structure of a countable carrier and its powerset retains all carrier labels
and any prescribed countable collection of subsets. The sum type encodes the
two sorts. Later applications must translate their relativized formulas;
this theorem does not assert external powerset closure of the hull. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language

abbrev ReservoirDomain (X : Type) := X ⊕ Set X

/-- 1 = first membership of labels; 2 = label in subset; 3 = label-sort
marker on the diagonal. All other relation values are false. -/
def reservoirMembership {X : Type} (r : X → X → Prop) : Membership (ReservoirDomain X)
  | 1, .inl x, .inl y => r x y
  | 2, .inl x, .inr s => x ∈ s
  | 3, .inl x, .inl y => x = y
  | _, _, _ => False

@[simp] theorem reservoir_label {X : Type} (r : X → X → Prop) (x y : X) :
    reservoirMembership r 1 (.inl x) (.inl y) ↔ r x y := Iff.rfl

@[simp] theorem reservoir_test {X : Type} (r : X → X → Prop) (x : X) (s : Set X) :
    reservoirMembership r 2 (.inl x) (.inr s) ↔ x ∈ s := Iff.rfl

/-- Existence of a countable elementary substructure with all original
labels and all seed subsets. The `ElementarySubstructure` field is the
actual Mathlib elementary embedding, not an assumed transfer predicate. -/
theorem exists_reservoir_hull {X : Type} [Countable X] [Infinite X]
    (r : X → X → Prop) (seed : Set (Set X)) (hs : seed.Countable) :
    letI : L.Structure (ReservoirDomain X) := structureOf (reservoirMembership r)
    ∃ H : L.ElementarySubstructure (ReservoirDomain X),
      (∀ x : X, (Sum.inl x : ReservoirDomain X) ∈ H) ∧
      (∀ s ∈ seed, (Sum.inr s : ReservoirDomain X) ∈ H) ∧
      ({s : Set X | (Sum.inr s : ReservoirDomain X) ∈ H} : Set (Set X)).Countable := by
  classical
  let Z := ReservoirDomain X
  letI : L.Structure Z := structureOf (reservoirMembership r)
  let T : Set Z := Set.range (Sum.inl : X → Z) ∪ (Sum.inr : Set X → Z) '' seed
  have hT : T.Countable := (Set.countable_range _).union (hs.image _)
  have hsmall : Cardinal.mk ↥T ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hT
  letI : Infinite Z := Infinite.of_injective (Sum.inl : X → Z) (fun _ _ h => Sum.inl.inj h)
  obtain ⟨H,hH,hcard⟩ := L.exists_elementarySubstructure_card_eq
    T (Cardinal.aleph0 : Cardinal.{0}) le_rfl (by simpa using hsmall)
    (by simpa using language_countable) (by simpa using Cardinal.aleph0_le_mk Z)
  have hcount : (H : Set Z).Countable := by simpa using hcard.le
  letI : Countable ↥H := hcount.to_subtype
  refine ⟨H,?_,?_,?_⟩
  · intro x
    exact hH (Or.inl ⟨x,rfl⟩)
  · intro s hs'
    exact hH (Or.inr ⟨s,hs',rfl⟩)
  · let R : Set (Set X) := {s | (Sum.inr s : Z) ∈ H}
    change Countable ↥R
    let f : ↥R → ↥H := fun s => ⟨Sum.inr s.val,s.property⟩
    apply Function.Injective.countable (f := f)
    intro s t h
    apply Subtype.ext
    exact Sum.inr.inj (congrArg Subtype.val h)

/-- A first-order assertion saying that a set-sort object is the exact
collection of label-sort realizations of a formula. The two free argument
names of the wrapper are distinct from the literal parameter names. -/
noncomputable def reservoirRepF {P : Type} (q : MLEST.Formula P) : F P :=
  (memV 3 1 1).not ⊓ aQ 0 ((memV 3 0 0).imp ((memV 2 0 1).iff (unary q 0)))

theorem reservoirRepF_realize {P Z : Type} [L.Structure Z]
    (q : MLEST.Formula P) (w : P ⊕ Nat → Z) :
    (reservoirRepF q).Realize w ↔
      ¬ membershipOf Z 3 (w (v 1)) (w (v 1)) ∧
        ∀ x, membershipOf Z 3 x x →
          (membershipOf Z 2 x (w (v 1)) ↔
            (mapFormula (w ∘ prm) q).sat (membershipOf Z) x) := by
  simp [reservoirRepF,aQ]

/-- Elementarity supplies every subset of the label sort defined by a
first-order query with parameters in the hull. The formula is evaluated
in the FULL two-sorted structure; its truth on labels also agrees with
its truth in the hull by elementary embedding. This includes queries
quantifying over both sorts, not just fixed-container queries. -/
theorem reservoir_hull_separation {X : Type} [L.Structure (ReservoirDomain X)]
    (r : X → X → Prop)
    (hr : membershipOf (ReservoirDomain X) = reservoirMembership r)
    (H : L.ElementarySubstructure (ReservoirDomain X))
    (hlabels : ∀ x : X, (Sum.inl x : ReservoirDomain X) ∈ H)
    (q : MLEST.Formula ↥H) [Nonempty ↥H] :
    ∃ s : Set X, (Sum.inr s : ReservoirDomain X) ∈ H ∧
      ∀ x, x ∈ s ↔ (mapFormula (H.subtype : ↥H → ReservoirDomain X) q).sat
        (membershipOf (ReservoirDomain X)) (Sum.inl x) := by
  classical
  let Z := ReservoirDomain X
  let f : L.ElementaryEmbedding ↥H Z := H.subtype
  let w : ↥H ⊕ Nat → ↥H := ownVal
  let s : Set X := {x | (mapFormula f q).sat (membershipOf Z) (Sum.inl x)}
  have hprm : (f ∘ w) ∘ prm = f := rfl
  have hf : (eQ 1 (reservoirRepF q)).Realize (f ∘ w) := by
    apply (exF_realize _ _ _).mpr
    refine ⟨(Sum.inr s : Z),?_⟩
    apply (reservoirRepF_realize q _).mpr
    have hp : overwrite (f ∘ w) (v 1) (Sum.inr s) ∘ prm = f :=
      (overwrite_prm _ _ _).trans hprm
    simp only [hp,overwrite_v,if_true]
    constructor
    · rw [hr]
      exact id
    · intro x hx
      cases x with
      | inl a =>
        have ht : membershipOf Z 2 (Sum.inl a) (Sum.inr s) ↔ a ∈ s := by rw [hr]; rfl
        exact ht
      | inr a =>
        rw [hr] at hx
        exact False.elim hx
  have hh := (f.map_formula (eQ 1 (reservoirRepF q)) w).mp hf
  obtain ⟨a,ha⟩ := (exF_realize _ _ _).mp hh
  have hfull := (f.map_formula (reservoirRepF q) (overwrite w (v 1) a)).mpr ha
  have hw : f ∘ overwrite w (v 1) a = overwrite (f ∘ w) (v 1) (f a) := by
    funext j
    by_cases hj : j = v 1 <;> simp [overwrite,hj,Function.comp_def]
  rw [hw] at hfull
  have hrep := (reservoirRepF_realize q _).mp hfull
  have hp : overwrite (f ∘ w) (v 1) (f a) ∘ prm = f :=
    (overwrite_prm _ _ _).trans hprm
  simp only [hp,overwrite_v,if_true] at hrep
  cases he : f a with
  | inl x =>
    exfalso
    apply hrep.1
    rw [he,hr]
    rfl
  | inr t =>
    refine ⟨t,?_,?_⟩
    · rw [← he]
      exact a.property
    · intro x
      have hm : membershipOf Z 3 (Sum.inl x) (Sum.inl x) := by rw [hr]; rfl
      have h := hrep.2 (Sum.inl x) hm
      rw [he] at h
      have ht : membershipOf Z 2 (Sum.inl x) (Sum.inr t) ↔ x ∈ t := by rw [hr]; rfl
      exact ht.symm.trans h

end MLEST.Reference
