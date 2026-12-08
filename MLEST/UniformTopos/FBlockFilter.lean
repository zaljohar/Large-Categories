import MLEST.HUInfinity.ERHull
import Mathlib.Order.Prod.Lex.Basic

/-! The finite-pattern filter can keep a coordinate's natural-number marker
above every standard bound while preserving all shift comparisons. -/
noncomputable section
namespace MLEST.HUInfinity.ER

open Filter
open scoped Filter

variable {I J : Type} [LinearOrder I] [LinearOrder J]

private theorem pull_generator (e : I ↪o J) {S : Set (Assign J)}
    (hS : S ∈ generators J) :
    (fun (v : Assign I) i => e (v i)) ⁻¹' S ∈ generators I := by
  rcases hS with ⟨r,rfl⟩
  cases r with
  | order i j =>
    refine ⟨.order i j,Set.ext fun v => ?_⟩
    simp [Request.holds, e.lt_iff_lt]
  | same c i j =>
    let restrict : Coloring I := ⟨c.arity,fun a => c.color (e ∘ a)⟩
    exact ⟨.same restrict i j,rfl⟩

private def markerTails (marker : J → Nat) : Set (Set (Assign J)) :=
  Set.range fun k : Int × Nat => {v | k.2 ≤ marker (v k.1)}

/-- Every finite list of pattern and marker demands remains satisfiable:
restrict the pattern tests to a copy of the original index whose markers
all exceed the largest requested bound. -/
private theorem generators_with_tails_fip (H : SingleER I) (marker : J → Nat)
    (block : Nat → I ↪o J) (high : ∀ n x, n ≤ marker (block n x))
    (T : Finset (Set (Assign J)))
    (hT : (T : Set (Set (Assign J))) ⊆ generators J ∪ markerTails marker) :
    (⋂₀ (T : Set (Set (Assign J)))).Nonempty := by
  classical
  have tail (S : T) (notPattern : S.val ∉ generators J) :
      ∃ k : Int × Nat, {v : Assign J | k.2 ≤ marker (v k.1)} = S.val :=
    (hT S.property).resolve_left notPattern
  let bound (S : T) : Nat :=
    if h : S.val ∉ generators J then (tail S h).choose.2 else 0
  let n := T.attach.sup bound
  let liftAssign (v : Assign I) : Assign J := fun i => block n (v i)
  let patterns := (T.filter (· ∈ generators J)).image (Set.preimage liftAssign)
  have hp : (patterns : Set (Set (Assign I))) ⊆ generators I := by
    intro S hS
    obtain ⟨S',hS',rfl⟩ := Finset.mem_image.mp hS
    exact pull_generator (block n) (Finset.mem_filter.mp hS').2
  obtain ⟨v,hv⟩ := generators_fip (finiteER_of_singleER H) patterns hp
  refine ⟨liftAssign v,Set.mem_sInter.mpr ?_⟩
  intro S hS
  by_cases pat : S ∈ generators J
  · exact Set.mem_sInter.mp hv _ (Finset.mem_image.mpr
      ⟨S,Finset.mem_filter.mpr ⟨hS,pat⟩,rfl⟩)
  · let t : T := ⟨S,hS⟩
    let k := (tail t pat).choose
    have hk : k.2 ≤ n := by
      have hle : bound t ≤ n := Finset.le_sup (by simp [t])
      simpa [bound,pat,k,t] using hle
    have hs : {w : Assign J | k.2 ≤ marker (w k.1)} = S :=
      (tail t pat).choose_spec
    rw [← hs]
    exact hk.trans (high n (v k.1))

/-- One ordinary ultrafilter satisfies all finite-pattern conditions and
keeps the marker at every coordinate above every standard bound. -/
theorem exists_patternFilter_with_unbounded_marker (H : SingleER I) (marker : J → Nat)
    (block : Nat → I ↪o J) (high : ∀ n x, n ≤ marker (block n x)) :
    ∃ D : PatternFilter J, ∀ i n,
      ∀ᶠ v in (↑D.uf : Filter (Assign J)), n ≤ marker (v i) := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    (generators J ∪ markerTails marker) (generators_with_tails_fip H marker block high)
  refine ⟨⟨u,fun _ h => hu (Or.inl h)⟩,?_⟩
  intro i n
  exact hu (Or.inr ⟨(i,n),rfl⟩)

variable (I) in
/-- The block index of a lexicographically ordered countable family of
copies of the ER index is an example of such a marker. -/
theorem exists_patternFilter_on_blocks (H : SingleER I) :
    ∃ D : PatternFilter (Nat ×ₗ I), ∀ i n,
      ∀ᶠ v in (↑D.uf : Filter (Assign (Nat ×ₗ I))), n ≤ (ofLex (v i)).1 := by
  let block (n : Nat) : I ↪o Nat ×ₗ I :=
    OrderEmbedding.ofStrictMono (fun x => toLex (n,x))
      (fun _ _ h => Prod.Lex.right _ h)
  exact exists_patternFilter_with_unbounded_marker H (fun x => (ofLex x).1)
    block (fun _ _ => le_rfl)

/-- An injectively labelled block marker yields a fixed finite-support
ultrapower point which differs from every standard numerical label. -/
theorem block_marker_fixed_nonstandard
    {A : Type} [MLEST.Reference.L.Structure A] [Nonempty A] [ChosenPattern J]
    (marker : J → Nat)
    (unbounded : ∀ n, ∀ᶠ v in (↑(chosenUF (I := J)) : Filter (Assign J)), n ≤ marker (v 0))
    (numeral : Nat → A) (inj : Function.Injective numeral) :
    ∃ a : Hull (I := J) A, translate (-1) a = a ∧
      ∀ n, a ≠ hullCast (fun _ : Assign J => numeral n) (constant_support _) := by
  let f : Assign J → A := fun v => numeral (marker (v 0))
  have hf : FiniteSupport f := coordinate_support (numeral ∘ marker) 0
  refine ⟨hullCast f hf,?_ ,?_⟩
  · rw [translate_cast]
    apply (hullCast_eq _ _ _ _).mpr
    apply (castFun_eq _ _).mpr
    have hm : ValueSupport {0} (fun v : Assign J => marker (v 0)) := by
      intro v w h
      exact congrArg marker (h 0 (by simp))
    exact (color_move (ChosenPattern.data (I := J)) hm (-1)).mono
      (fun _ h => congrArg numeral h.symm)
  · intro n h
    have he := (castFun_eq _ _).mp ((hullCast_eq _ _ _ _).mp h)
    have he' : ∀ᶠ v in (↑(chosenUF (I := J)) : Filter (Assign J)), False := by
      filter_upwards [unbounded (n+1),he] with v hv hn
      exact (Nat.not_succ_le_self n) ((inj hn) ▸ hv)
    exact (Filter.NeBot.ne inferInstance) (eventually_false_iff_eq_bot.mp he')

end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.exists_patternFilter_with_unbounded_marker
#print axioms MLEST.HUInfinity.ER.exists_patternFilter_on_blocks
#print axioms MLEST.HUInfinity.ER.block_marker_fixed_nonstandard
