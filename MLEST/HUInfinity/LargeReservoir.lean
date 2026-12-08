import MLEST.ReservoirHull
import MLEST.Soundness
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
Actual arbitrary-cardinal reservoir construction.

The elementary hull is obtained from Mathlib's downward Löwenheim–Skolem
theorem.  Cardinal bounds on the frozen formula syntax and Cantor's theorem
provide a full-size family of nondefinable subsets, which is retained in
the hull along with all definitions and prescribed incoming tables.
No existence of an elementary reservoir or of nondefinable subsets is
assumed in the conclusions below.
-/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference FirstOrder FirstOrder.Language
open Cardinal

variable {X : Type}

/-- The frozen syntax is reconstructed from its finite parameter list
and the formula obtained by replacing each parameter by its list index. -/
theorem formula_finite_parameter_injective [Nonempty X] :
    Function.Injective (fun p : MLEST.Formula X =>
      (formulaParams p, mapFormula (fun a => label a (formulaParams p)) p)) := by
  let d : X := Classical.choice inferInstance
  have recover (p : MLEST.Formula X) :
      mapFormula (decode d (formulaParams p))
        (mapFormula (fun a => label a (formulaParams p)) p) = p := by
    rw [map_comp]
    exact map_fixed _ p
      (Formula.good_mono (fun a ha => decode_label d a (formulaParams p) ha)
        p (params_good p))
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp only at h₁ h₂
  have h₃ := congrArg (mapFormula (decode d (formulaParams p))) h₂
  rw [recover p,h₁,recover q] at h₃
  exact h₃

/-- There are at most `#X` formulas with finitely many parameters from an
infinite carrier, including the frozen lexical-variable conventions. -/
theorem mk_formula_le [Infinite X] : #(MLEST.Formula X) ≤ #X := by
  letI : Nonempty X := Infinite.nonempty X
  have h := mk_le_of_injective (formula_finite_parameter_injective (X := X))
  refine h.trans ?_
  simp only [mk_prod,lift_id,mk_list_eq_mk]
  exact mul_le_of_le (aleph0_le_mk X) le_rfl
    (mk_le_aleph0.trans (aleph0_le_mk X))

/-- The first-order definable subsets, with arbitrary finite parameter
lists, occupy at most the cardinality of an infinite carrier. -/
theorem mk_defFamily_le [Infinite X] (m : Membership X) (n : Nat) :
    #(DefFamily m n) ≤ #X := by
  have hsub : DefFamily m n ⊆
      Set.range (fun p : MLEST.Formula X => ({x | p.sat m x} : Set X)) := by
    rintro s ⟨p,_,hp⟩
    exact ⟨p,Set.ext hp⟩
  exact (mk_le_mk_of_subset hsub).trans
    (mk_range_le.trans (mk_formula_le (X := X)))

/-- Removing at most `#X` subsets from the powerset still leaves an
injective family indexed by `X`.  In the intended use `D` is DefFamily. -/
theorem exists_free_subsets [Infinite X] (D : Set (Set X)) (hD : #D ≤ #X) :
    ∃ f : X → Set X, Function.Injective f ∧ ∀ x, f x ∉ D := by
  classical
  have hlt : #D < #(Set X) := by
    rw [mk_set]
    exact hD.trans_lt (cantor #X)
  have hc : #(Dᶜ : Set (Set X)) = #(Set X) :=
    mk_compl_of_infinite D hlt
  have hle : #X ≤ #(Dᶜ : Set (Set X)) := by
    rw [hc,mk_set]
    exact (cantor #X).le
  obtain ⟨e⟩ := (Cardinal.le_def X ↥(Dᶜ)).mp hle
  refine ⟨fun x => (e x).val,?_,fun x => (e x).property⟩
  intro x y h
  exact e.injective (Subtype.ext h)

/-- Arbitrary infinite-cardinal version of `exists_reservoir_hull`.
The individual sort is retained in its entirety; the selected subset sort
has cardinal at most κ, and the actual elementary hull has cardinal κ. -/
theorem exists_reservoir_hull_card (r : X → X → Prop)
    (κ : Cardinal.{0}) (hκ : aleph0 ≤ κ) (hX : #X = κ)
    (seed : Set (Set X)) (hs : #seed ≤ κ) :
    letI : L.Structure (ReservoirDomain X) := structureOf (reservoirMembership r)
    ∃ H : L.ElementarySubstructure (ReservoirDomain X),
      (∀ x : X, (Sum.inl x : ReservoirDomain X) ∈ H) ∧
      (∀ s ∈ seed, (Sum.inr s : ReservoirDomain X) ∈ H) ∧
      #H = κ ∧
      #({s : Set X | (Sum.inr s : ReservoirDomain X) ∈ H} : Set (Set X)) ≤ κ := by
  classical
  let Z := ReservoirDomain X
  letI : L.Structure Z := structureOf (reservoirMembership r)
  let T : Set Z := Set.range (Sum.inl : X → Z) ∪ (Sum.inr : Set X → Z) '' seed
  have hT : #T ≤ κ :=
    (mk_union_le _ _).trans
      (add_le_of_le hκ (mk_range_le.trans hX.le) (mk_image_le.trans hs))
  have hZ : κ ≤ #Z := by
    rw [← hX]
    exact mk_le_of_injective (Sum.inl_injective : Function.Injective (Sum.inl : X → Z))
  obtain ⟨H,hH,hcard⟩ := L.exists_elementarySubstructure_card_eq
    T κ hκ (by simpa using hT)
    (by simpa using language_countable.trans hκ) (by simpa using hZ)
  have hcard' : #H = κ := by simpa using hcard
  refine ⟨H,?_,?_,hcard',?_⟩
  · intro x
    exact hH (Or.inl ⟨x,rfl⟩)
  · intro s hs'
    exact hH (Or.inr ⟨s,hs',rfl⟩)
  · let R : Set (Set X) := {s | (Sum.inr s : Z) ∈ H}
    let f : ↥R → ↥H := fun s => ⟨Sum.inr s.val,s.property⟩
    have hf : Function.Injective f := by
      intro s t h
      apply Subtype.ext
      exact Sum.inr.inj (congrArg Subtype.val h)
    exact (mk_le_of_injective hf).trans hcard'.le

/-- Construct an elementary reservoir of exactly κ subsets, retaining
every definable subset, κ distinct nondefinable subsets, and every supplied
extra subset (such as an already computed incoming mixed table). -/
theorem exists_large_reservoir (m : Membership X) (n : Nat)
    (κ : Cardinal.{0}) (hκ : aleph0 ≤ κ) (hX : #X = κ)
    (extra : Set (Set X)) (he : #extra ≤ κ) :
    letI : L.Structure (ReservoirDomain X) :=
      structureOf (reservoirMembership (m 1))
    ∃ H : L.ElementarySubstructure (ReservoirDomain X),
      (∀ x : X, (Sum.inl x : ReservoirDomain X) ∈ H) ∧
      #H = κ ∧
      (∀ s ∈ DefFamily m n, (Sum.inr s : ReservoirDomain X) ∈ H) ∧
      (∀ s ∈ extra, (Sum.inr s : ReservoirDomain X) ∈ H) ∧
      #({s : Set X | (Sum.inr s : ReservoirDomain X) ∈ H} : Set (Set X)) = κ ∧
      ∃ free : X → Set X, Function.Injective free ∧
        (∀ x, (Sum.inr (free x) : ReservoirDomain X) ∈ H) ∧
        (∀ x, free x ∉ DefFamily m n) := by
  classical
  letI : Infinite X := Cardinal.infinite_iff.mpr (by rwa [hX])
  obtain ⟨free,hfree,hnot⟩ := exists_free_subsets (DefFamily m n) (mk_defFamily_le m n)
  let seed : Set (Set X) := (DefFamily m n ∪ Set.range free) ∪ extra
  have hd : #(DefFamily m n) ≤ κ := (mk_defFamily_le m n).trans hX.le
  have hf : #(Set.range free) ≤ κ := mk_range_le.trans hX.le
  have hs : #seed ≤ κ :=
    (mk_union_le _ _).trans (add_le_of_le hκ
      ((mk_union_le _ _).trans (add_le_of_le hκ hd hf)) he)
  letI : L.Structure (ReservoirDomain X) :=
    structureOf (reservoirMembership (m 1))
  obtain ⟨H,hl,hs',hc,hr⟩ := exists_reservoir_hull_card (m 1) κ hκ hX seed hs
  have hfreeIn : ∀ x, (Sum.inr (free x) : ReservoirDomain X) ∈ H :=
    fun x => hs' _ (Or.inl (Or.inr ⟨x,rfl⟩))
  let R : Set (Set X) := {s | (Sum.inr s : ReservoirDomain X) ∈ H}
  let f : X → ↥R := fun x => ⟨free x,hfreeIn x⟩
  have hfinj : Function.Injective f :=
    fun _ _ h => hfree (congrArg Subtype.val h)
  have hR : #R = κ := le_antisymm hr (by
    rw [← hX]
    exact mk_le_of_injective hfinj)
  refine ⟨H,hl,hc,?_,?_,hR,free,hfree,hfreeIn,hnot⟩
  · intro s hs
    exact hs' _ (Or.inl (Or.inl hs))
  · intro s hs
    exact hs' _ (Or.inr hs)

end MLEST.HUInfinity
