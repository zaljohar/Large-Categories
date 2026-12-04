import MLEST.GroundArrays

/-! A concrete common label sort for the typed ground stages.  A newly
introduced element is labelled by its stage and value; an old element
retains the unique label of its predecessor.  This construction avoids a
quotient by the direct-limit equivalence and does not change any stage. -/
noncomputable section
namespace MLEST.Reference

namespace NestedLabels
variable (X : Nat → Type) (step : ∀ n, X n → X (n+1))

abbrev Label := Σ n, X n

noncomputable def label : (n : Nat) → X n → Label X
  | 0, x => ⟨0,x⟩
  | n+1, x => by
    classical
    exact if h : ∃ y, step n y = x then label n (Classical.choose h) else ⟨n+1,x⟩

theorem tag_le (n : Nat) (x : X n) : (label X step n x).1 ≤ n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label]
    split
    · exact Nat.le_trans (ih _) (Nat.le_succ _)
    · exact le_rfl

variable (hinj : ∀ n, Function.Injective (step n))

include hinj in
theorem label_step (n : Nat) (x : X n) : label X step (n+1) (step n x) = label X step n x := by
  classical
  have h : ∃ y, step n y = step n x := ⟨x,rfl⟩
  rw [label,dif_pos h,hinj n (Classical.choose_spec h)]

include hinj in
theorem label_injective (n : Nat) : Function.Injective (label X step n) := by
  classical
  induction n with
  | zero => intro x y h; cases h; rfl
  | succ n ih =>
    intro x y hxy
    by_cases hx : ∃ z, step n z = x
    · by_cases hy : ∃ z, step n z = y
      · have h : label X step n (Classical.choose hx) = label X step n (Classical.choose hy) := by
          simpa only [label,dif_pos hx,dif_pos hy] using hxy
        exact (Classical.choose_spec hx).symm.trans ((congrArg (step n) (ih h)).trans (Classical.choose_spec hy))
      · have h : label X step n (Classical.choose hx) = (⟨n+1,y⟩ : Label X) := by
          simpa only [label,dif_pos hx,dif_neg hy] using hxy
        have hh := tag_le X step n (Classical.choose hx)
        rw [h] at hh
        exact False.elim (Nat.not_succ_le_self n hh)
    · by_cases hy : ∃ z, step n z = y
      · have h : (⟨n+1,x⟩ : Label X) = label X step n (Classical.choose hy) := by
          simpa only [label,dif_neg hx,dif_pos hy] using hxy
        have hh := tag_le X step n (Classical.choose hy)
        rw [← h] at hh
        exact False.elim (Nat.not_succ_le_self n hh)
      · have h : (⟨n+1,x⟩ : Label X) = ⟨n+1,y⟩ := by
          simpa only [label,dif_neg hx,dif_neg hy] using hxy
        cases h
        rfl

/-- The literal stage carrier in the common label space. -/
def carrier (n : Nat) : Set (Label X) := Set.range (label X step n)

include hinj in
theorem carrier_step (n : Nat) : carrier X step n ⊆ carrier X step (n+1) := by
  rintro z ⟨x,rfl⟩
  exact ⟨step n x,label_step X step hinj n x⟩

include hinj in
theorem carrier_mono : Monotone (carrier X step) := by
  exact monotone_nat_of_le_succ (carrier_step X step hinj)

noncomputable def carrierEquiv (n : Nat) : X n ≃ ↥(carrier X step n) :=
  Equiv.ofInjective _ (label_injective X step hinj n)

end NestedLabels

/-- Instantiate the nested labels on the actual ground chain. -/
abbrev GroundLabel (S : FiniteStage 1) := NestedLabels.Label (fun n => (groundStage S n).A)

noncomputable def groundLabel (S : FiniteStage 1) (n : Nat) : (groundStage S n).A → GroundLabel S :=
  NestedLabels.label (fun n => (groundStage S n).A) (fun n => (groundStep S n).copy.f) n

theorem groundLabel_injective (S : FiniteStage 1) (n : Nat) : Function.Injective (groundLabel S n) :=
  NestedLabels.label_injective _ _ (fun n => (groundStep S n).copy.inj) n

theorem groundLabel_step (S : FiniteStage 1) (n : Nat) (a : (groundStage S n).A) :
    groundLabel S (n+1) ((groundStep S n).copy.f a) = groundLabel S n a :=
  NestedLabels.label_step _ _ (fun n => (groundStep S n).copy.inj) n a

theorem groundLabel_path (S : FiniteStage 1) (i n : Nat) (a : (groundStage S i).A) :
    groundLabel S (i+n+1) ((groundPath S i n).copy.f a) = groundLabel S i a := by
  induction n with
  | zero => exact groundLabel_step S i a
  | succ n ih =>
    change groundLabel S (i+n+1+1)
      ((groundStep S (i+n+1)).copy.f ((groundPath S i n).copy.f a)) = _
    rw [groundLabel_step,ih]

/-- Canonical pair-path coherence, including the casts introduced by
`pathBetween` in the array recursion. -/
theorem groundLabel_between (S : FiniteStage 1) (i k : Nat) (h : i < k) (a : (groundStage S i).A) :
    groundLabel S k ((pathBetween S i k h).copy.f a) = groundLabel S i a := by
  have move (d target : Nat) (he : i + d + 1 = target) :
      groundLabel S target ((he ▸ groundPath S i d :
        GroundLink (groundStage S i) (groundStage S target)).copy.f a) =
        groundLabel S i a := by
    cases he
    exact groundLabel_path S i d a
  exact move (k - i - 1) k (by omega)

def labelledCarrier (S : FiniteStage 1) (n : Nat) : Set (GroundLabel S) := Set.range (groundLabel S n)

theorem labelledCarrier_mono (S : FiniteStage 1) : Monotone (labelledCarrier S) :=
  NestedLabels.carrier_mono _ _ (fun n => (groundStep S n).copy.inj)

/-- Elementary copies preserve first-membership atoms. -/
theorem Copy.first_atom {A B : Type} {m : Membership A} {m' : Membership B}
    (e : Copy m m' 2) (x y : A) : m' 1 (e.f x) (e.f y) ↔ m 1 x y := by
  let p : MLEST.Formula A := .mem 1 (.par x) (.par y)
  have hp : p.belowLevel 2 := by simp [p,Formula.belowLevel]
  simpa only [p,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval] using e.sat p hp x

/-- One ambient first membership relation, rather than a different
relation for each pair of stages. It is well defined because any two
stage witnesses can be compared in the larger stage. -/
def labelledFirst (S : FiniteStage 1) (x y : GroundLabel S) : Prop :=
  ∃ (k : Nat) (a b : (groundStage S k).A),
    groundLabel S k a = x ∧ groundLabel S k b = y ∧ (groundStage S k).m 1 a b

theorem labelledFirst_correct (S : FiniteStage 1) (i : Nat) (a b : (groundStage S i).A) :
    labelledFirst S (groundLabel S i a) (groundLabel S i b) ↔ (groundStage S i).m 1 a b := by
  constructor
  · rintro ⟨k,x,y,hx,hy,hm⟩
    rcases lt_trichotomy i k with hik | heq | hki
    · let e := (pathBetween S i k hik).copy
      have h₁ : x = e.f a := groundLabel_injective S k (hx.trans (groundLabel_between S i k hik a).symm)
      have h₂ : y = e.f b := groundLabel_injective S k (hy.trans (groundLabel_between S i k hik b).symm)
      rw [h₁,h₂] at hm
      exact (e.first_atom a b).mp hm
    · subst k
      have h₁ : x = a := groundLabel_injective S i hx
      have h₂ : y = b := groundLabel_injective S i hy
      simpa [h₁,h₂] using hm
    · let e := (pathBetween S k i hki).copy
      have h₁ : e.f x = a := groundLabel_injective S i ((groundLabel_between S k i hki x).trans hx)
      have h₂ : e.f y = b := groundLabel_injective S i ((groundLabel_between S k i hki y).trans hy)
      have hh := (e.first_atom x y).mpr hm
      simpa only [h₁,h₂] using hh
  · intro h
    exact ⟨i,a,b,rfl,rfl,h⟩

/-- Global set codes are actual subsets of the common label space.  This
identifies identical extensions even when they belong to different
reservoirs; extensionality is not merely stage-relative. -/
def labelSet (S : FiniteStage 1) (i : Nat) (s : Set (groundStage S i).A) : Set (GroundLabel S) :=
  groundLabel S i '' s

theorem labelSet_mem (S : FiniteStage 1) (i : Nat) (s : Set (groundStage S i).A) (x : (groundStage S i).A) :
    groundLabel S i x ∈ labelSet S i s ↔ x ∈ s := by
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [groundLabel_injective S i he] at hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem labelSet_inj (S : FiniteStage 1) (i : Nat) : Function.Injective (labelSet S i) := by
  intro s t he
  ext x
  rw [← labelSet_mem S i s x,← labelSet_mem S i t x,he]

theorem labelSet_subset (S : FiniteStage 1) (i : Nat) (s : Set (groundStage S i).A) :
    labelSet S i s ⊆ labelledCarrier S i := by
  rintro x ⟨y,_,rfl⟩
  exact ⟨y,rfl⟩

/-- Literal first extensions of internally finite objects are stable as
sets of labels, not just bijective to their earlier extensions. This is
the ground assertion needed in the unrestricted UC₂ argument. -/
theorem labelSet_finite_stable (S : FiniteStage 1) (i k : Nat) (h : i < k)
    (a : (groundStage S i).A) (hf : Covered (oldMap (groundStage S i).m 2 a)) :
    labelSet S k (oldMap (groundStage S k).m 2 ((pathBetween S i k h).copy.f a)) =
      labelSet S i (oldMap (groundStage S i).m 2 a) := by
  rw [(pathBetween S i k h).copy.finite_extension_stable a hf]
  unfold labelSet
  rw [Set.image_image]
  have he : groundLabel S k ∘ (pathBetween S i k h).copy.f = groundLabel S i :=
    funext (groundLabel_between S i k h)
  change (groundLabel S k ∘ (pathBetween S i k h).copy.f) '' _ = _
  rw [he]

end MLEST.Reference
