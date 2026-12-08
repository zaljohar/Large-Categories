import MLEST.HUInfinity.LargeGroundRows
import MLEST.AuxiliarySeparation
import MLEST.Feferman.SecondChoice

/-! Query separation and choice in the actual large elementary reservoirs.
The full subset sort supplies witnesses; elementarity reflects their
first-order descriptions into the constructed reservoir. -/
noncomputable section
namespace MLEST.HUInfinity.LargeGroundRows
open MLEST.Reference MLEST.Reference.StageQuery MLEST.CompositionArithmetic
open MLEST.Feferman FirstOrder FirstOrder.Language
variable {κ : Cardinal.{0}}

theorem hull_query {X P : Type} [Nonempty X] (m : Membership X)
    (R : Reservoir m κ) (H : IsHull m R.R) (p : MLEST.Formula P) (hp : FixedContainerFormula p)
    (t : P → X) (s : P → Set X) (hs : ∀ a, s a ∈ R.R) :
    query m t s p ∈ R.R := by
  classical
  let Z := ReservoirDomain X
  let M := reservoirMembership (m 1)
  letI : L.Structure Z := structureOf M
  obtain ⟨H₀,hlabels,hR⟩ := H
  let d : X := Classical.choice (inferInstance : Nonempty X)
  letI : Nonempty ↥H₀ := ⟨⟨Sum.inl d,hlabels d⟩⟩
  let ρ : Params P → ↥H₀
    | none => ⟨Sum.inl d,hlabels d⟩
    | some (.inl a) => ⟨Sum.inl (t a),hlabels (t a)⟩
    | some (.inr a) => ⟨Sum.inr (s a),by have h := hs a; rw [hR] at h; exact h⟩
  let q := compile .hull p (fun _ => 0)
  obtain ⟨u,hu,hdef⟩ := reservoir_hull_separation (m 1)
    (membership_structure M) H₀ hlabels (mapFormula ρ q)
  have hEq : u = query m t s p := by
    ext x
    have h := hdef x
    rw [map_comp,membership_structure] at h
    apply h.trans
    apply unary_correct .hull m M (Sum.inl : X → Z) (fun _ _ h => Sum.inl.inj h)
      t s (H₀.subtype ∘ ρ) _ _ _ _ p hp (fun _ => Sum.inl x) x rfl
    · intro a; rfl
    · intro y; cases y <;> simp [Mode.guardSem,M,reservoirMembership]
    · intro a b; rfl
    · intro a b; rfl
  rw [← hEq,hR]
  exact hu

theorem selector_closed {X : Type} [Nonempty X] (m : Membership X)
    (R : Reservoir m κ) (hH : IsHull m R.R) : SelectorClosed m R.R := by
  classical
  intro s hs
  let Z := ReservoirDomain X
  let M := reservoirMembership (m 1)
  letI : L.Structure Z := structureOf M
  obtain ⟨H,hlabels,hR⟩ := hH
  let a := Classical.choice (inferInstance : Nonempty X)
  let d : ↥H := ⟨Sum.inl a,hlabels a⟩
  let r : ↥H := ⟨Sum.inr s,by rw [hR] at hs; exact hs⟩
  letI : Nonempty ↥H := ⟨d⟩
  let q : MLEST.Formula ↥H := hullSelector r d
  let f : L.ElementaryEmbedding ↥H Z := H.subtype
  obtain ⟨v,hv⟩ := full_selector m s
  have read (y : Z) : (mapFormula f q).sat (membershipOf Z) y ↔
      ∃ v : Set X, y = .inr v ∧ IsSelector m s v := by
    rw [membership_structure]
    exact hullSelector_correct m f r d s rfl y
  have hex : ∃ y, (mapFormula f q).sat (membershipOf Z) y := ⟨.inr v,(read _).mpr ⟨v,rfl,hv⟩⟩
  obtain ⟨y,hy⟩ := (elem_exists_sat f q).mp hex
  obtain ⟨v',he,hv'⟩ := (read (f y)).mp ((elem_sat f q y).mpr hy)
  refine ⟨v',?_,hv'⟩
  rw [hR]
  change (Sum.inr v' : Z) ∈ H
  rw [← he]
  exact y.property

end MLEST.HUInfinity.LargeGroundRows
