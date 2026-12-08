import MLEST.HUInfinity.LargeArithmeticReading
import MLEST.HUInfinity.LargeFirstPA
import MLEST.HUInfinity.ERArithmeticReadout

/-! The complete named arithmetic ground laws, derived from literal
stage numerals and elementary reservoirs. The tuple coherence is an
equality of actual names; it carries no arithmetic truth assertion. -/
noncomputable section
namespace MLEST.HUInfinity.LargeArrayData
open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.CompositionArithmetic.ArithmeticRelational
open MLEST.Reference.StageArithmetic MLEST.HUInfinity.ER

variable {A I : Type} [Nonempty A] [LinearOrder I]
  {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) (k : I)
variable (K : StandardNumerals (G.first k))
variable (hs : ArithmeticSeed.seeds K ⊆ (G.reservoir k).R)
local notation "r" => G.auxiliaryMembership
local notation "ρ" => G.arithmeticTuple k K hs

theorem arithmeticDomainsAt (w : Nat → G.Node) :
    (mapFormula ρ ArithmeticSyntax.domains).eval r w := by
  change r 6 (G.indexNode k) (ρ 1) ∧ r 5 (G.indexNode k) (ρ 2) ∧
    r 6 (G.indexNode k) (ρ 3) ∧ r 6 (G.indexNode k) (ρ 4) ∧
    r 6 (G.indexNode k) (ρ 5)
  exact ⟨G.codeNode_at k _ _,(G.atNode_guard k _).mpr ⟨K.label 0,rfl⟩,
    G.codeNode_at k _ _,G.codeNode_at k _ _,G.codeNode_at k _ _⟩

theorem arithmeticGraphAt (finite : FirstFiniteSets (G.first k)) (w : Nat → G.Node) :
    (mapFormula ρ (ArithmeticGraphLaws.compile ArithmeticGraphLaws.law)).eval r w := by
  let s := ArithmeticGraphLaws.standardSeeds K
  let L := G.arithmeticLabelsAt k K hs
  have ht : ∀ j x, r 8 (L.label x) (ρ (ArithmeticGraphLaws.slot j)) ↔
      x ∈ ArithmeticGraphLaws.seedSet s j := by
    intro j x
    by_cases h2 : j = 2
    · subst j; exact G.codeNode_test k _ _ x
    by_cases h3 : j = 3
    · subst j; exact G.codeNode_test k _ _ x
    by_cases h4 : j = 4
    · subst j; exact G.codeNode_test k _ _ x
    simp only [ArithmeticGraphLaws.slot,ArithmeticGraphLaws.seedSet,h2,h3,h4,if_false]
    exact G.codeNode_test k _ _ x
  apply (ArithmeticGraphLaws.compile_correct L s rfl ht ArithmeticGraphLaws.law
    (fun _ => s.zero) w (by
      intro i hi; rw [ArithmeticGraphLaws.law_closed] at hi; simp at hi)).mpr
  exact (ArithmeticGraphLaws.law_correct _ _ _).mpr (ArithmeticGraphLaws.standard_laws K finite)

theorem ground_named_tuple
    (K : (i : I) → StandardNumerals (G.first i))
    (hs : ∀ i, ArithmeticSeed.seeds (K i) ⊆ (G.reservoir i).R)
    (names : Nat → G.Node)
    (hnames : ∀ i, ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (K i) (hs i))
    (p : MLEST.Formula (Fin 6))
    (hp : ∀ i w, (mapFormula (G.arithmeticTuple i (K i) (hs i)) p).eval r w) :
    ∀ x, (mapFormula names (ArithmeticSyntax.stageNamed p)).sat r x := by
  intro x
  apply (ArithmeticSyntax.stageNamed_correct r names p (fun _ => x)).mpr
  intro i hi w
  obtain ⟨i,rfl⟩ := G.index_view hi
  rw [hnames i]
  exact hp i w

/-- Every field of the exact ER arithmetic interface, including the full
impredicative comprehension scheme, follows from the constructed stages. -/
theorem arithmeticLaws_of_tuple
    (K : (i : I) → StandardNumerals (G.first i))
    (hs : ∀ i, ArithmeticSeed.seeds (K i) ⊆ (G.reservoir i).R)
    (finite : ∀ i, FirstFiniteSets (G.first i))
    (names : Nat → G.Node)
    (hnames : ∀ i, ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (K i) (hs i)) (HPA : HasFirstPA m) :
    ArithmeticLaws r names where
  firstPA := G.ground_paStage HPA
  domains := G.ground_named_tuple K hs names hnames _
    (fun i => G.arithmeticDomainsAt i (K i) (hs i))
  graph := G.ground_named_tuple K hs names hnames _
    (fun i => G.arithmeticGraphAt i (K i) (hs i) (finite i))
  base := G.ground_arithmetic_base K hs finite names hnames
  comprehension := G.ground_arithmetic_comprehension K hs finite names hnames
  induction := G.ground_arithmetic_induction K hs finite names hnames

end MLEST.HUInfinity.LargeArrayData
