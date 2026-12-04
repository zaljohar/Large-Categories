import MLEST.FirstArithmeticSyntax

/-! Keep the proof of first PA at the very seed used for the arithmetic
and composition arrays. This is not yet first PA at later stages. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic

theorem exists_standard_seed_with_firstPA : ∃ S : FiniteStage 1,
    FirstPowersets S.m ∧ Nonempty (StandardNumerals S.m) ∧ HasFirstPA S.m := by
  obtain ⟨f,hf⟩ := Base.rest_bij
  let S : FiniteStage 1 := {
    A := Base.B
    inhabited := ⟨Base.v⟩
    enum := Base.enumerationOfCountable Base.B
    m := FiniteUniversalSeed.m f
    ext1 := by
      intro a b h
      apply FiniteUniversalSeed.E_inj hf.1
      ext x
      exact h x
    levels := by intro n hn hle; omega
    finiteSets := by
      intro n hn hle s hs
      have he : n = 1 := by omega
      subst n
      obtain ⟨a,ha⟩ := FiniteUniversalSeed.E_finite_rep hf.2 s hs
      exact ⟨a,fun x => by change x ∈ FiniteUniversalSeed.E f a ↔ x ∈ s; rw [ha]⟩
    universal := ⟨Base.v,fun _ => trivial⟩
    induction := FiniteUniversalSeed.base_induction hf.1 }
  exact ⟨S,FiniteUniversalSeed.firstPowersets hf,
    ⟨⟨Base.numeral,Base.numeral_inj,fun _ _ => Iff.rfl⟩⟩,
    FiniteUniversalSeed.seed_firstPA hf⟩

/-- Same array construction, with an additional proved fact about its seed.
The arithmetic reservoir and all mixed tables are still reserved. -/
theorem exists_ground_arrays_with_firstPA_seed : ∃ G : GroundArrayData,
    ∃ N : StandardNumerals G.seed.m,
      HasFirstPA G.seed.m ∧
      ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R := by
  obtain ⟨S,hP,⟨N⟩,hPA⟩ := exists_standard_seed_with_firstPA
  let extra : (k : Nat) → Set (Set (groundStage S k).A) := fun k =>
    ArithmeticSeed.seeds (stageNumerals S N k)
  have he : ∀ k, (extra k).Countable := fun k => ArithmeticSeed.seeds_countable _
  let G : GroundArrayData := ⟨S,ground_powersets S hP,reservoirAt S extra he,
    all_ground_hulls S extra he,fun k i => (rowAt S extra he k).incoming i,
    all_ground_tables_reserved S extra he⟩
  refine ⟨G,N,hPA,?_⟩
  intro k
  change extra k ⊆ (reservoirAt S extra he k).R
  rw [rowAt_reservoir]
  exact (rowAt S extra he k).extraIn

end MLEST.Reference
