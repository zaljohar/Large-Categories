import MLEST.HUInfinity.LargeAuxiliaryUniformity
import MLEST.HUInfinity.ERArithmeticReadout
import MLEST.HUInfinity.LargeArithmeticReading
import MLEST.HUInfinity.LargeArithmeticLaws

/-! Standard numerals and their actual countable graph subsets occur in
every closed stage. Their auxiliary names are literal common subsets,
independent of the stage. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat Cardinal
variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}
namespace LargeArrayData
variable (G : LargeArrayData I m κ δ)

theorem stage_finite_sets (hδ : ℵ₀ ≤ δ) (i : I) : FirstFiniteSets (G.first i) := by
  intro l
  let s : Set (G.Stage i) := {x | x ∈ l}
  have hf : s.Finite := by
    classical
    simpa [s] using l.toFinset.finite_toSet
  have hi : (G.labelSet i s).Finite := hf.image Subtype.val
  have hcard : #(G.labelSet i s) < δ := (Cardinal.mk_lt_aleph0_iff.mpr hi).trans_le hδ
  have hsub : G.labelSet i s ⊆ (G.stage i).hull := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨a,ha,hrep⟩ := (G.stage i).smallRep (G.labelSet i s) hsub hcard
  refine ⟨⟨a,ha⟩,fun x => (hrep x.val).trans ?_⟩
  exact G.labelSet_mem i s x

theorem stage_numeral_mem (N : StandardNumerals m) (hδ : ℵ₀ ≤ δ) (i : I) (n : Nat) :
    N.label n ∈ (G.stage i).hull := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let s : Set A := N.label '' (Finset.range n : Set Nat)
    have hfinite : s.Finite := (Finset.finite_toSet _).image _
    have hsub : s ⊆ (G.stage i).hull := by
      rintro _ ⟨k,hk,rfl⟩
      exact ih k (Finset.mem_range.mp hk)
    have hc : #s < δ := (Cardinal.mk_lt_aleph0_iff.mpr hfinite).trans_le hδ
    obtain ⟨a,ha,hrep⟩ := (G.stage i).smallRep s hsub hc
    have he : a = N.label n := by
      apply G.ext1
      intro x
      rw [hrep,N.members]
      simp [s]
    exact he ▸ ha

def stageNumerals (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) : StandardNumerals (G.first i) where
  label n := ⟨N.label n,G.stage_numeral_mem N hδ.le i n⟩
  inj := fun _ _ h => N.inj (congrArg Subtype.val h)
  members := by
    intro n x
    change m 1 x.val (N.label n) ↔ _
    rw [N.members]
    constructor
    · rintro ⟨k,hk,he⟩
      exact ⟨k,hk,Subtype.ext he⟩
    · rintro ⟨k,hk,he⟩
      exact ⟨k,hk,congrArg Subtype.val he⟩

theorem countable_in_reservoir (hδ : ℵ₀ < δ) (i : I) (s : Set (G.Stage i))
    (hs : s.Countable) : s ∈ (G.reservoir i).R := by
  have hc : #(G.labelSet i s) < δ :=
    (Cardinal.le_aleph0_iff_set_countable.mpr (hs.image Subtype.val)).trans_lt hδ
  have hsub : G.labelSet i s ⊆ (G.stage i).hull := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨a,ha,hrep⟩ := (G.stage i).smallRep (G.labelSet i s) hsub hc
  let b : G.Stage i := ⟨a,ha⟩
  have he : oldMap (G.first i) 2 b = s := by
    apply Set.ext
    intro x
    exact (hrep x.val).trans (G.labelSet_mem i s x)
  rw [← he]
  exact (G.reservoir i).allDef (old_def _ _ le_rfl b)

private theorem triple_unique {X : Type} {r : Membership X} (he : Ext r 1)
    {x y z p q : X} (hp : Triple1 r x y z p) (hq : Triple1 r x y z q) : p = q := by
  obtain ⟨a,ha,hpa⟩ := hp
  obtain ⟨b,hb,hqb⟩ := hq
  have hab := pair_code_unique he ha hb
  subst b
  exact pair_code_unique he hpa hqb

private theorem succ_countable {X : Type} {r : Membership X} (he : Ext r 1)
    (hf : FirstFiniteSets r) (K : StandardNumerals r) : (ArithmeticSeed.succGraph K).Countable := by
  let f (n : Nat) := pairLabel hf (K.label n) (K.label (n+1))
  have hs : ArithmeticSeed.succGraph K = Set.range f := by
    ext p
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,(pairLabel_eq he hf hn).symm⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n,pairLabel_spec hf _ _⟩
  rw [hs]
  exact Set.countable_range f

private theorem binary_countable {X : Type} {r : Membership X} (he : Ext r 1)
    (hf : FirstFiniteSets r) (K : StandardNumerals r) (op : Nat → Nat → Nat) :
    ({p | ∃ i j, Triple1 r (K.label i) (K.label j) (K.label (op i j)) p} : Set X).Countable := by
  let f (ij : Nat × Nat) := Classical.choose (exists_triple hf (K.label ij.1) (K.label ij.2) (K.label (op ij.1 ij.2)))
  have hspec (ij : Nat × Nat) : Triple1 r (K.label ij.1) (K.label ij.2) (K.label (op ij.1 ij.2)) (f ij) :=
    Classical.choose_spec (exists_triple hf _ _ _)
  have hs : {p | ∃ i j, Triple1 r (K.label i) (K.label j) (K.label (op i j)) p} = Set.range f := by
    ext p
    constructor
    · rintro ⟨i,j,hp⟩
      exact ⟨(i,j),(triple_unique he hp (hspec (i,j))).symm⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨i,j,hspec (i,j)⟩
  rw [hs]
  exact Set.countable_range f

theorem arithmetic_seeds (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) :
    ArithmeticSeed.seeds (G.stageNumerals N hδ i) ⊆ (G.reservoir i).R := by
  intro s hs
  have hf := G.stage_finite_sets hδ.le i
  have he := G.stage_ext i
  simp only [ArithmeticSeed.seeds,Set.mem_insert_iff,Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact G.countable_in_reservoir hδ i _ (Set.countable_range _)
  · exact G.countable_in_reservoir hδ i _ (succ_countable he hf _)
  · exact G.countable_in_reservoir hδ i _ (binary_countable he hf _ (·+·))
  · exact G.countable_in_reservoir hδ i _ (binary_countable he hf _ (·*·))
  · exact G.countable_in_reservoir hδ i _ Set.countable_empty

theorem stage_pair_iff (i : I) (x y p : G.Stage i) :
    Pair1 (G.first i) x y p ↔ Pair1 m x.val y.val p.val := by
  have h := (G.stage i).stage_sat (pairFormula (.par x) (.par y) (.par p)) p
  simpa [pairFormula,singletonFormula,doubletonFormula,mapFormula,mapTerm,MLEST.Formula.sat,
    MLEST.Formula.eval,MLEST.Term.eval,put,Pair1,Singleton1,Doubleton1,Rep] using h.symm

theorem stage_triple_iff (i : I) (x y z p : G.Stage i) :
    Triple1 (G.first i) x y z p ↔ Triple1 m x.val y.val z.val p.val := by
  let q : MLEST.Formula (G.Stage i) :=
    .ex 0 (.conj (pairFormula (.par y) (.par z) (.var 0)) (pairFormula (.par x) (.var 0) (.par p)))
  have h := (G.stage i).stage_sat q p
  simpa [q,pairFormula,singletonFormula,doubletonFormula,mapFormula,mapTerm,MLEST.Formula.sat,
    MLEST.Formula.eval,MLEST.Term.eval,put,Triple1,Pair1,Singleton1,Doubleton1,Rep] using h.symm

theorem number_labels (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) :
    G.labelSet i (ArithmeticSeed.numbers (G.stageNumerals N hδ i)) = ArithmeticSeed.numbers N := by
  ext x
  constructor
  · rintro ⟨a,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact ⟨(G.stageNumerals N hδ i).label n,⟨n,rfl⟩,rfl⟩

theorem succ_labels (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) :
    G.labelSet i (ArithmeticSeed.succGraph (G.stageNumerals N hδ i)) = ArithmeticSeed.succGraph N := by
  ext p
  constructor
  · rintro ⟨a,⟨n,hn⟩,rfl⟩
    exact ⟨n,(G.stage_pair_iff i _ _ _).mp hn⟩
  · rintro ⟨n,hn⟩
    let K := G.stageNumerals N hδ i
    obtain ⟨a,ha⟩ := exists_pair (G.stage_finite_sets hδ.le i) (K.label n) (K.label (n+1))
    have he : a.val = p := pair_code_unique G.ext1 ((G.stage_pair_iff i _ _ _).mp ha) hn
    exact ⟨a,⟨n,ha⟩,he⟩

theorem binary_labels (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) (op : Nat → Nat → Nat) :
    G.labelSet i {p | ∃ n k, Triple1 (G.first i) ((G.stageNumerals N hδ i).label n)
      ((G.stageNumerals N hδ i).label k) ((G.stageNumerals N hδ i).label (op n k)) p} =
      {p | ∃ n k, Triple1 m (N.label n) (N.label k) (N.label (op n k)) p} := by
  ext p
  constructor
  · rintro ⟨a,⟨n,k,hn⟩,rfl⟩
    exact ⟨n,k,(G.stage_triple_iff i _ _ _ _).mp hn⟩
  · rintro ⟨n,k,hn⟩
    let K := G.stageNumerals N hδ i
    obtain ⟨a,ha⟩ := exists_triple (G.stage_finite_sets hδ.le i) (K.label n) (K.label k) (K.label (op n k))
    have he : a.val = p := triple_unique G.ext1 ((G.stage_triple_iff i _ _ _ _).mp ha) hn
    exact ⟨a,⟨n,k,ha⟩,he⟩

def arithmeticNames (N : StandardNumerals m) (hδ : ℵ₀ < δ) : Fin 6 → I → G.Node := fun a i =>
  let K := G.stageNumerals N hδ i
  (![G.indexNode i,
      G.codeNode (G.code i (ArithmeticSeed.numbers K) (G.arithmetic_seeds N hδ i (by simp [K,ArithmeticSeed.seeds]))),
      G.atNode i (K.label 0),
      G.codeNode (G.code i (ArithmeticSeed.succGraph K) (G.arithmetic_seeds N hδ i (by simp [K,ArithmeticSeed.seeds]))),
      G.codeNode (G.code i (ArithmeticSeed.addGraph K) (G.arithmetic_seeds N hδ i (by simp [K,ArithmeticSeed.seeds]))),
      G.codeNode (G.code i (ArithmeticSeed.mulGraph K) (G.arithmetic_seeds N hδ i (by simp [K,ArithmeticSeed.seeds]))) ] : Fin 6 → G.Node) a

@[simp] theorem arithmeticNames_stage (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) :
    G.arithmeticNames N hδ 0 i = G.indexNode i := rfl

theorem arithmeticNames_code (N : StandardNumerals m) (hδ : ℵ₀ < δ) (a : Fin 6)
    (ha : GroundArrayData.ArithCodeSlot a) (i : I) :
    G.auxiliaryMembership 6 (G.indexNode i) (G.arithmeticNames N hδ a i) := by
  rcases ha with rfl | rfl | rfl | rfl <;> exact G.codeNode_at i _ _

theorem arithmeticNames_zero (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) :
    G.auxiliaryMembership 5 (G.indexNode i) (G.arithmeticNames N hδ 2 i) :=
  G.atNode_stage i _

theorem arithmeticNames_zero_in (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i : I) :
    G.auxiliaryMembership 8 (G.arithmeticNames N hδ 2 i) (G.arithmeticNames N hδ 1 i) :=
  (G.codeNode_test i _ _ _).mpr ⟨0,rfl⟩

theorem arithmeticNames_coherent (N : StandardNumerals m) (hδ : ℵ₀ < δ)
    (a : Fin 6) (ha : a ≠ 0) (i j : I) :
    G.arithmeticNames N hδ a i = G.arithmeticNames N hδ a j := by
  fin_cases a
  · contradiction
  · apply congrArg G.codeNode
    apply Subtype.ext
    exact (G.number_labels N hδ i).trans (G.number_labels N hδ j).symm
  · rfl
  · apply congrArg G.codeNode
    apply Subtype.ext
    exact (G.succ_labels N hδ i).trans (G.succ_labels N hδ j).symm
  · apply congrArg G.codeNode
    apply Subtype.ext
    exact (G.binary_labels N hδ i (·+·)).trans (G.binary_labels N hδ j (·+·)).symm
  · apply congrArg G.codeNode
    apply Subtype.ext
    exact (G.binary_labels N hδ i (·*·)).trans (G.binary_labels N hδ j (·*·)).symm

def fixedArithmeticNames (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i₀ : I) : Nat → G.Node :=
  fun n => if h : n < 6 then G.arithmeticNames N hδ ⟨n,h⟩ i₀ else G.indexNode i₀

theorem fixedArithmeticNames_stageVal (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i₀ i : I) :
    ER.ArithmeticSyntax.stageVal (G.fixedArithmeticNames N hδ i₀) (G.indexNode i) =
      fun a => G.arithmeticNames N hδ a i := by
  funext a
  by_cases h : a = 0
  · subst a
    simp [ER.ArithmeticSyntax.stageVal]
  · simp only [ER.ArithmeticSyntax.stageVal,h,↓reduceIte,fixedArithmeticNames,a.isLt]
    exact G.arithmeticNames_coherent N hδ a h i₀ i

theorem fixedArithmeticNames_tuple (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i₀ i : I) :
    ER.ArithmeticSyntax.stageVal (G.fixedArithmeticNames N hδ i₀) (G.indexNode i) =
      G.arithmeticTuple i (G.stageNumerals N hδ i) (G.arithmetic_seeds N hδ i) :=
  G.fixedArithmeticNames_stageVal N hδ i₀ i

/-- All named arithmetic ground laws from the actual rank-stage data,
with no arithmetic truth or reservoir-closure assumption. -/
theorem fixedArithmeticLaws (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i₀ : I)
    (hPA : HasFirstPA m) : ER.ArithmeticLaws G.auxiliaryMembership (G.fixedArithmeticNames N hδ i₀) :=
  G.arithmeticLaws_of_tuple (G.stageNumerals N hδ) (G.arithmetic_seeds N hδ)
    (G.stage_finite_sets hδ.le) (G.fixedArithmeticNames N hδ i₀)
    (G.fixedArithmeticNames_tuple N hδ i₀) hPA

/-- Extra common names (for example the first-membership NNO labels)
can be added without changing the five arithmetic names. -/
theorem arithmeticLaws_of_names (N : StandardNumerals m) (hδ : ℵ₀ < δ) (i₀ : I)
    (hPA : HasFirstPA m) (names : Nat → G.Node)
    (hn : ∀ a : Fin 6, a ≠ 0 → names a.val = G.arithmeticNames N hδ a i₀) :
    ER.ArithmeticLaws G.auxiliaryMembership names := by
  apply G.arithmeticLaws_of_tuple (G.stageNumerals N hδ) (G.arithmetic_seeds N hδ)
    (G.stage_finite_sets hδ.le) names ?_ hPA
  intro i
  funext a
  by_cases ha : a = 0
  · subst a
    rfl
  · change (if a = 0 then G.indexNode i else names a.val) = G.arithmeticNames N hδ a i
    rw [if_neg ha,hn a ha]
    exact G.arithmeticNames_coherent N hδ a ha i₀ i

end LargeArrayData
end MLEST.HUInfinity
