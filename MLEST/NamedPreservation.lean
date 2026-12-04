import MLEST.AdvanceWithAgreement
import MLEST.Limit

/-! Preservation of ANY fixed family of level-1/2 first-order sentences
with a common tuple of named constants. No assumption that a schema
already has such a translation is hidden here. A later theorem must
identify its translations and establish satisfaction equivalence. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language Filter
open scoped Filter

variable {K : Type}

def NamedValid {A : Type} (m : Membership A) (t : K → A)
    (laws : Set (MLEST.Formula K)) : Prop :=
  ∀ p ∈ laws, ∀ x, (mapFormula t p).sat m x

def LowLaws (laws : Set (MLEST.Formula K)) : Prop :=
  ∀ p ∈ laws, p.belowLevel 3

theorem Copy.namedValid {A B : Type} {m : Membership A} {m' : Membership B}
    {n : Nat} (C : Copy m m' n) (t : K → A)
    {laws : Set (MLEST.Formula K)}
    (hbelow : ∀ p ∈ laws, p.belowLevel n) (h : NamedValid m t laws) :
    NamedValid m' (C.f ∘ t) laws := by
  intro p hp b
  rw [← map_comp]
  exact C.all (mapFormula t p) ((map_below _ _ _).mpr (hbelow p hp)) (h p hp) b

theorem map_eval_equiv {A B : Type} {m : Membership A} {m' : Membership B}
    (e : A ≃ B) {n : Nat}
    (h : ∀ i, 1 ≤ i → i < n → ∀ x y, m' i (e x) (e y) ↔ m i x y)
    (p : MLEST.Formula A) (v : Nat → A) (hp : p.belowLevel n) :
    (mapFormula e p).eval m' (e ∘ v) ↔ p.eval m v := by
  have ht (t : MLEST.Term A) (v : Nat → A) :
      (mapTerm e t).eval (e ∘ v) = e (t.eval v) := by
    cases t <;> rfl
  have hput (v : Nat → A) (i : Nat) (a : A) :
      put (e ∘ v) i (e a) = e ∘ put v i a := by
    funext j
    by_cases hj : j = i <;> simp [put, hj, Function.comp_def]
  induction p generalizing v with
  | eq a b =>
    change (mapTerm e a).eval (e ∘ v) = (mapTerm e b).eval (e ∘ v) ↔ _
    rw [ht, ht]
    exact ⟨fun h => e.injective h,congrArg e⟩
  | mem i a b =>
    change m' i ((mapTerm e a).eval (e ∘ v)) ((mapTerm e b).eval (e ∘ v)) ↔ _
    rw [ht, ht]
    exact h i hp.1 hp.2 _ _
  | neg p ih => exact not_congr (ih v hp)
  | conj p q ihp ihq => exact and_congr (ihp v hp.1) (ihq v hp.2)
  | disj p q ihp ihq => exact or_congr (ihp v hp.1) (ihq v hp.2)
  | impl p q ihp ihq => exact imp_congr (ihp v hp.1) (ihq v hp.2)
  | iff p q ihp ihq => exact iff_congr (ihp v hp.1) (ihq v hp.2)
  | all i p ih =>
    change (∀ b, (mapFormula e p).eval m' (put (e ∘ v) i b)) ↔
      ∀ a, p.eval m (put v i a)
    constructor
    · intro H a
      have H' := H (e a)
      rw [hput] at H'
      exact (ih (put v i a) hp).mp H'
    · intro H b
      obtain ⟨a,rfl⟩ := e.surjective b
      rw [hput]
      exact (ih (put v i a) hp).mpr (H a)
  | ex i p ih =>
    change (∃ b, (mapFormula e p).eval m' (put (e ∘ v) i b)) ↔
      ∃ a, p.eval m (put v i a)
    constructor
    · rintro ⟨b,H⟩
      obtain ⟨a,rfl⟩ := e.surjective b
      rw [hput] at H
      exact ⟨a,(ih (put v i a) hp).mp H⟩
    · rintro ⟨a,H⟩
      refine ⟨e a,?_⟩
      rw [hput]
      exact (ih (put v i a) hp).mpr H

theorem namedValid_equiv {A B : Type} {m : Membership A} {m' : Membership B}
    (e : A ≃ B) {n : Nat}
    (h : ∀ i, 1 ≤ i → i < n → ∀ x y, m' i (e x) (e y) ↔ m i x y)
    (t : K → A) {laws : Set (MLEST.Formula K)}
    (hbelow : ∀ p ∈ laws, p.belowLevel n)
    (H : NamedValid m t laws) : NamedValid m' (e ∘ t) laws := by
  intro p hp b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [← map_comp]
  exact (map_eval_equiv e h (mapFormula t p) (fun _ => a)
    ((map_below _ _ _).mpr (hbelow p hp))).mpr (H p hp a)

theorem below_mono {A : Type} {n k : Nat} (h : n ≤ k) (p : MLEST.Formula A) :
    p.belowLevel n → p.belowLevel k := by
  induction p with
  | eq _ _ => exact id
  | mem i a b => exact fun hp => ⟨hp.1,lt_of_lt_of_le hp.2 h⟩
  | neg p ih | all _ p ih | ex _ p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact fun hp => ⟨ihp hp.1,ihq hp.2⟩

structure NamedStage (K : Type) (laws : Set (MLEST.Formula K)) (d : Nat) where
  stage : FiniteStage d
  names : K → stage.A
  valid : NamedValid stage.m names laws

theorem advance_named {laws : Set (MLEST.Formula K)} (hlow : LowLaws laws)
    {d : Nat} (hd : 2 ≤ d) (S : NamedStage K laws d) :
    Nonempty (NamedStage K laws (d+1)) := by
  obtain ⟨I,⟨C⟩⟩ := enlarge_stage_with_copy d (by omega) S.stage
  obtain ⟨T,e,he⟩ := advance_with_agreement (by omega : 1 ≤ d) I
  have hl : ∀ p ∈ laws, p.belowLevel (d+1) :=
    fun p hp => below_mono (by omega : 3 ≤ d+1) p (hlow p hp)
  have H := C.namedValid S.names hl S.valid
  refine ⟨⟨T,e ∘ (C.f ∘ S.names),?_⟩⟩
  exact namedValid_equiv e (n := d+1) (fun i _ hi => he i (by omega)) _ hl H

theorem all_named_stages {laws : Set (MLEST.Formula K)} (hlow : LowLaws laws)
    (S : NamedStage K laws 2) : ∀ i : Nat, Nonempty (NamedStage K laws (i+2)) := by
  intro i
  induction i with
  | zero => exact ⟨S⟩
  | succ i ih =>
    obtain ⟨T⟩ := ih
    exact advance_named hlow (by omega : 2 ≤ i+2) T

/-- The named parameters are chosen pointwise in the ultraproduct. In
particular a single tuple, not different witnesses for different schema
instances, survives. The family of formulas need not be finite. -/
theorem named_limit {laws : Set (MLEST.Formula K)}
    (h : ∀ i : Nat, Nonempty (NamedStage K laws (i+2))) :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B) (t : K → B),
      Theory m ∧ FiniteRepAt m 1 ∧ NamedValid m t laws := by
  classical
  let S : (i : Nat) → NamedStage K laws (i+2) := fun i => Classical.choice (h i)
  let A : Nat → Type := fun i => (S i).stage.A
  letI : ∀ i, Nonempty (A i) := fun i => (S i).stage.inhabited
  letI : ∀ i, L.Structure (A i) := fun i => structureOf (S i).stage.m
  let B := Product A
  letI : Nonempty B := ⟨mk (fun i => Classical.choice (S i).stage.inhabited)⟩
  have H (d : Nat) (hd : 1 ≤ d) : Core (membershipOf B) d := by
    apply core_of_valid hd
    intro P c hc w
    apply product_valid c.formula _ w
    filter_upwards [eventual_tail d] with i hi
    intro val
    have Hc : Core (membershipOf (A i)) (i+2) := by
      change Core (@membershipOf (A i) (structureOf (S i).stage.m)) (i+2)
      rw [membership_structure]
      exact coreOf (S i).stage
    exact core_valid Hc c (Code.allowed_mono (by omega) c hc) val
  let t : K → B := fun k => mk (fun i => (S i).names k)
  refine ⟨B,inferInstance,membershipOf B,t,
    ⟨(H 1 le_rfl).ext1,fun n hn => (H n (by omega)).levels n hn le_rfl,
      (H 1 le_rfl).induction⟩,(H 1 le_rfl).finiteSets 1 le_rfl le_rfl,?_⟩
  intro p hp x
  let q : K ⊕ Nat → (i : Nat) → A i := Sum.elim
    (fun k i => (S i).names k) (fun _ => representative x)
  let w : K ⊕ Nat → B := fun a => mk (q a)
  have hw : w ∘ prm = t := rfl
  have hx : w (v 0) = x := mk_representative x
  have hf : (unary p 0).Realize w := by
    apply (Ultraproduct.realize_formula_cast (u := UF) (unary p 0) q).mpr
    apply Filter.Eventually.of_forall
    intro i
    apply (unary_realize p 0 (fun a => q a i)).mpr
    change (mapFormula (S i).names p).sat
      (@membershipOf (A i) (structureOf (S i).stage.m)) (representative x i)
    rw [membership_structure]
    exact (S i).valid p hp _
  simpa only [unary_realize,hw,hx] using hf

/-- Generic higher-level completion from ONE countable two-level stage.
This is not yet ExpandedModelExists: the named laws and their semantic
adequacy must be provided, as must the concrete starting stage. -/
theorem extend_named_theory {laws : Set (MLEST.Formula K)}
    (hlow : LowLaws laws) (S : NamedStage K laws 2) :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B) (t : K → B),
      Theory m ∧ FiniteRepAt m 1 ∧ NamedValid m t laws :=
  named_limit (all_named_stages hlow S)

end MLEST.Reference
