import MLEST.HUInfinity.LargeAuxiliarySeparation
import MLEST.HUInfinity.LargeArithmeticReservoir
import MLEST.StageArithmeticBase
import MLEST.HUInfinity.ERNamedSyntax

/-! Exact interpretation of the arithmetic compiler in any actual large
stage and its elementary reservoir. Subset quantifiers range over all
available represented subsets, with no arithmetic truth predicate. -/
noncomputable section
namespace MLEST.HUInfinity.LargeArrayData
open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.CompositionArithmetic.ArithmeticRelational
open MLEST.Reference.StageArithmetic

variable {A I : Type} [Nonempty A] [LinearOrder I]
  {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) (k : I)
variable (K : StandardNumerals (G.first k))
variable (hs : ArithmeticSeed.seeds K ⊆ (G.reservoir k).R)
local notation "r" => G.auxiliaryMembership

/-- The literal six-parameter tuple for this stage. -/
def arithmeticTuple : Fin 6 → G.Node :=
  ![G.indexNode k,
    G.codeNode (G.code k (ArithmeticSeed.numbers K) (hs (by simp [ArithmeticSeed.seeds]))),
    G.atNode k (K.label 0),
    G.codeNode (G.code k (ArithmeticSeed.succGraph K) (hs (by simp [ArithmeticSeed.seeds]))),
    G.codeNode (G.code k (ArithmeticSeed.addGraph K) (hs (by simp [ArithmeticSeed.seeds]))),
    G.codeNode (G.code k (ArithmeticSeed.mulGraph K) (hs (by simp [ArithmeticSeed.seeds])))]

local notation "ρ" => G.arithmeticTuple k K hs

@[simp] theorem arithmeticTuple_stage : ρ 0 = G.indexNode k := rfl

def arithmeticLabelsAt : StageArithmetic.Labels (G.first k) r ρ where
  label := G.atNode k
  injective := G.atNode_injective k
  guard := G.atNode_guard k
  first := G.atNode_mem k

abbrev arithmeticSetsAt := ArithmeticSeed.AvailableSets K (G.reservoir k).R

def arithmeticSetNodeAt (s : G.arithmeticSetsAt k K) : G.Node :=
  G.codeNode (G.code k s.val s.property.1)

def arithmeticTopAt : G.arithmeticSetsAt k K :=
  ⟨ArithmeticSeed.numbers K,hs (by simp [ArithmeticSeed.seeds]),fun _ h => h⟩

theorem arithmeticTopAt_name :
    G.arithmeticSetNodeAt k K (G.arithmeticTopAt k K hs) = ρ 1 := rfl

def arithmeticReadingAt (finite : FirstFiniteSets (G.first k)) :
    StageArithmetic.Reading (ArithmeticSeed.model K (G.reservoir k).R) r ρ where
  num n := G.atNode k (K.label n)
  sets := G.arithmeticSetNodeAt k K
  num_inj := (G.atNode_injective k).comp K.inj
  zero := rfl
  number := by
    intro y
    rw [G.arithmeticTuple_stage,G.atNode_guard]
    constructor
    · rintro ⟨⟨a,rfl⟩,ha⟩
      have h : a ∈ ArithmeticSeed.numbers K := (G.codeNode_test k _ _ a).mp ha
      obtain ⟨n,rfl⟩ := h
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨⟨_,rfl⟩,(G.codeNode_test k _ _ _).mpr ⟨n,rfl⟩⟩
  subset := by
    intro w t ht
    rw [(G.arithmeticLabelsAt k K hs).setGuard_correct w t ht,G.arithmeticTuple_stage]
    constructor
    · rintro ⟨hc,hu⟩
      obtain ⟨s,hR,he⟩ := G.codeNode_at_view k _ hc
      have hsub : s ⊆ ArithmeticSeed.numbers K := by
        intro a ha
        have h := hu a (by
          change r 8 (G.atNode k a) (value ρ w t)
          rw [he]
          exact (G.codeNode_test k s hR a).mpr ha)
        exact (G.codeNode_test k _ _ a).mp h
      exact ⟨⟨s,hR,hsub⟩,he.symm⟩
    · rintro ⟨s,he⟩
      rw [← he]
      refine ⟨G.codeNode_at k s.val s.property.1,?_⟩
      intro a ha
      exact (G.codeNode_test k _ _ a).mpr
        (s.property.2 ((G.codeNode_test k s.val s.property.1 a).mp ha))
  succ := by
    intro w t u a b ht hu ha hb
    have h := (G.arithmeticLabelsAt k K hs).graph2_correct w succCode t u
      (K.label a) (K.label b) (ArithmeticSeed.succGraph K) (by trivial) ht hu ha hb
      (fun x => G.codeNode_test k _ _ x)
    rw [h,ArithmeticSeed.succ_test K finite]
    constructor
    · rintro ⟨i,hi,hj⟩
      have he := K.inj hi
      subst i; exact K.inj hj
    · intro h; exact ⟨a,rfl,congrArg K.label h⟩
  add := by
    intro w t u v a b c ht hu hv ha hb hc
    have h := (G.arithmeticLabelsAt k K hs).graph3_correct w addCode t u v
      (K.label a) (K.label b) (K.label c) (ArithmeticSeed.addGraph K) (by trivial)
      ht hu hv ha hb hc (fun x => G.codeNode_test k _ _ x)
    rw [h,ArithmeticSeed.add_test K finite]
    constructor
    · rintro ⟨i,j,hi,hj,hk⟩
      have he := K.inj hi
      have hf := K.inj hj
      subst i; subst j; exact K.inj hk
    · intro h; exact ⟨a,b,rfl,rfl,congrArg K.label h⟩
  mul := by
    intro w t u v a b c ht hu hv ha hb hc
    have h := (G.arithmeticLabelsAt k K hs).graph3_correct w mulCode t u v
      (K.label a) (K.label b) (K.label c) (ArithmeticSeed.mulGraph K) (by trivial)
      ht hu hv ha hb hc (fun x => G.codeNode_test k _ _ x)
    rw [h,ArithmeticSeed.mul_test K finite]
    constructor
    · rintro ⟨i,j,hi,hj,hk⟩
      have he := K.inj hi
      have hf := K.inj hj
      subst i; subst j; exact K.inj hk
    · intro h; exact ⟨a,b,rfl,rfl,congrArg K.label h⟩
  mem a b := G.codeNode_test k b.val b.property.1 (K.label a)

theorem arithmeticSentenceAt (finite : FirstFiniteSets (G.first k))
    (p : RelFormula) (w : Nat → G.Node) :
    (mapFormula ρ (sentence p)).eval r w ↔
      ∀ v u, p.eval (ArithmeticSeed.model K (G.reservoir k).R) v u :=
  (G.arithmeticReadingAt k K hs finite).sentence_correct (G.arithmeticTopAt k K hs)
    (G.arithmeticTopAt_name k K hs) p w

include hs in
theorem arithmeticZ2At (finite : FirstFiniteSets (G.first k)) :
    Z2 (ArithmeticSeed.model K (G.reservoir k).R) :=
  LargeGroundRows.hull_z2 (G.first k) (G.reservoir k) (G.reservoir k).hull K finite hs

theorem arithmeticBaseAt (finite : FirstFiniteSets (G.first k)) (w : Nat → G.Node) :
    (mapFormula ρ (sentence baseQ)).eval r w :=
  (G.arithmeticSentenceAt k K hs finite baseQ w).mpr
    (fun v u => (baseQ_correct _ v u).mpr (G.arithmeticZ2At k K hs finite).2.1)

theorem arithmeticCompAt (finite : FirstFiniteSets (G.first k))
    (p : ArithFormula) (w : Nat → G.Node) :
    (mapFormula ρ (sentence (ArithmeticReservoir.compQ p))).eval r w :=
  (G.arithmeticSentenceAt k K hs finite _ w).mpr
    (fun v u => (ArithmeticReservoir.compQ_correct _ p v u).mpr
      ((G.arithmeticZ2At k K hs finite).2.2.2.1 p v u))

theorem arithmeticIndAt (finite : FirstFiniteSets (G.first k))
    (p : ArithFormula) (w : Nat → G.Node) :
    (mapFormula ρ (sentence (indQ p))).eval r w :=
  (G.arithmeticSentenceAt k K hs finite _ w).mpr
    (fun v u => (indQ_correct _ p v u).mpr
      ((G.arithmeticZ2At k K hs finite).2.2.2.2 p v u))

/-- A coherent common naming map turns all actual stage truths into the
single finite named ground sentence used by the ER transfer theorem. -/
theorem ground_arithmetic_named
    (K : (i : I) → StandardNumerals (G.first i))
    (hs : ∀ i, ArithmeticSeed.seeds (K i) ⊆ (G.reservoir i).R)
    (finite : ∀ i, FirstFiniteSets (G.first i))
    (names : Nat → G.Node)
    (hnames : ∀ i, ER.ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (K i) (hs i))
    (p : RelFormula)
    (htruth : ∀ i v u, p.eval (ArithmeticSeed.model (K i) (G.reservoir i).R) v u) :
    ∀ x, (mapFormula names (ER.ArithmeticSyntax.stageNamed (sentence p))).sat r x := by
  intro x
  apply (ER.ArithmeticSyntax.stageNamed_correct r names (sentence p) (fun _ => x)).mpr
  intro i hi w
  obtain ⟨i,rfl⟩ := G.index_view hi
  rw [hnames i]
  exact (G.arithmeticSentenceAt i (K i) (hs i) (finite i) p w).mpr (htruth i)

theorem ground_arithmetic_base
    (K : (i : I) → StandardNumerals (G.first i))
    (hs : ∀ i, ArithmeticSeed.seeds (K i) ⊆ (G.reservoir i).R)
    (finite : ∀ i, FirstFiniteSets (G.first i))
    (names : Nat → G.Node)
    (hnames : ∀ i, ER.ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (K i) (hs i)) :
    ∀ x, (mapFormula names (ER.ArithmeticSyntax.stageNamed (sentence baseQ))).sat r x :=
  G.ground_arithmetic_named K hs finite names hnames baseQ
    (fun i v u => (baseQ_correct _ v u).mpr (G.arithmeticZ2At i (K i) (hs i) (finite i)).2.1)

theorem ground_arithmetic_comprehension
    (K : (i : I) → StandardNumerals (G.first i))
    (hs : ∀ i, ArithmeticSeed.seeds (K i) ⊆ (G.reservoir i).R)
    (finite : ∀ i, FirstFiniteSets (G.first i))
    (names : Nat → G.Node)
    (hnames : ∀ i, ER.ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (K i) (hs i)) (p : ArithFormula) :
    ∀ x, (mapFormula names (ER.ArithmeticSyntax.stageNamed
      (sentence (ArithmeticReservoir.compQ p)))).sat r x :=
  G.ground_arithmetic_named K hs finite names hnames _
    (fun i v u => (ArithmeticReservoir.compQ_correct _ p v u).mpr
      ((G.arithmeticZ2At i (K i) (hs i) (finite i)).2.2.2.1 p v u))

theorem ground_arithmetic_induction
    (K : (i : I) → StandardNumerals (G.first i))
    (hs : ∀ i, ArithmeticSeed.seeds (K i) ⊆ (G.reservoir i).R)
    (finite : ∀ i, FirstFiniteSets (G.first i))
    (names : Nat → G.Node)
    (hnames : ∀ i, ER.ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (K i) (hs i)) (p : ArithFormula) :
    ∀ x, (mapFormula names (ER.ArithmeticSyntax.stageNamed
      (sentence (indQ p)))).sat r x :=
  G.ground_arithmetic_named K hs finite names hnames _
    (fun i v u => (indQ_correct _ p v u).mpr
      ((G.arithmeticZ2At i (K i) (hs i) (finite i)).2.2.2.2 p v u))

end MLEST.HUInfinity.LargeArrayData
