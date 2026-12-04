import MLEST.ArithmeticGraphLaws

/-! Obtain the named arithmetic data on the very same diagram as the
composition table. The functions are defined by unique graph outputs,
not selected as additional arithmetic hypotheses. -/
noncomputable section
namespace MLEST.Reference.ArithmeticGraphLaws
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {X : Type} {m : Membership X}

/-- Exact standard numeral graphs give the semantic graph laws. -/
theorem unary_standard (K : StandardNumerals m) (finite : FirstFiniteSets m) :
    Unary m (ArithmeticSeed.numbers K) (ArithmeticSeed.succGraph K) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := hx
    let y : ↥(ArithmeticSeed.numbers K) := ⟨K.label (i+1),⟨i+1,rfl⟩⟩
    refine ⟨y,?_,?_⟩
    · exact (ArithmeticSeed.succ_test K finite _ _).mpr ⟨i,rfl,rfl⟩
    · intro z hz
      obtain ⟨j,hj,hz'⟩ := (ArithmeticSeed.succ_test K finite _ _).mp hz
      have he := K.inj hj
      subst j
      exact Subtype.ext hz'.symm
  · intro p hp
    obtain ⟨i,hi⟩ := hp
    exact ⟨⟨K.label i,⟨i,rfl⟩⟩,⟨K.label (i+1),⟨i+1,rfl⟩⟩,hi⟩

theorem binary_standard (K : StandardNumerals m) (finite : FirstFiniteSets m) (op : Nat → Nat → Nat) :
    Binary m (ArithmeticSeed.numbers K) {p | ∃ i j, Triple1 m (K.label i) (K.label j) (K.label (op i j)) p} := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    let z : ↥(ArithmeticSeed.numbers K) := ⟨K.label (op i j),⟨op i j,rfl⟩⟩
    refine ⟨z,?_,?_⟩
    · obtain ⟨p,hp⟩ := exists_triple finite (K.label i) (K.label j) (K.label (op i j))
      exact ⟨p,hp,i,j,hp⟩
    · rintro w ⟨p,hp,k,l,hkl⟩
      obtain ⟨hi,hj,hw⟩ := triple_coordinates hkl hp
      have he := K.inj hi
      have hf := K.inj hj
      subst k; subst l
      exact Subtype.ext hw.symm
  · rintro p ⟨i,j,hp⟩
    exact ⟨⟨K.label i,⟨i,rfl⟩⟩,⟨K.label j,⟨j,rfl⟩⟩,
      ⟨K.label (op i j),⟨op i j,rfl⟩⟩,hp⟩

def standardSeeds (K : StandardNumerals m) : Seeds X :=
  ⟨ArithmeticSeed.numbers K,K.label 0,ArithmeticSeed.succGraph K,
    ArithmeticSeed.addGraph K,ArithmeticSeed.mulGraph K⟩

theorem standard_laws (K : StandardNumerals m) (finite : FirstFiniteSets m) :
    Laws m (standardSeeds K) := by
  refine ⟨?_,⟨0,rfl⟩,K.zero,unary_standard K finite,?_,
    binary_standard K finite (·+·),binary_standard K finite (·*·)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := hx
    exact K.natural i
  · intro x y h
    obtain ⟨i,hx,hy⟩ := (ArithmeticSeed.succ_test K finite _ _).mp h
    rw [← hx,← hy]
    exact K.succ i

namespace Unary
variable {n g : Set X} (h : Unary m n g)

def op (x : ↥n) : ↥n := Classical.choose (h.1 x)

theorem op_spec (x : ↥n) : R2 m g x.val (h.op x).val :=
  (Classical.choose_spec (h.1 x)).1

theorem op_eq (x y : ↥n) (hy : R2 m g x.val y.val) : y = h.op x :=
  (Classical.choose_spec (h.1 x)).2 y hy

theorem exact_graph (ext : Ext m 1) (p : X) : p ∈ g ↔ ∃ x : ↥n, Pair1 m x.val (h.op x).val p := by
  constructor
  · intro hp
    obtain ⟨x,y,hp'⟩ := h.2 p hp
    have he := h.op_eq x y ⟨p,hp',hp⟩
    exact ⟨x,he ▸ hp'⟩
  · rintro ⟨x,hp⟩
    obtain ⟨q,hq,hg⟩ := h.op_spec x
    have he := pair_code_unique ext hp hq
    exact he.symm ▸ hg
end Unary

namespace Binary
variable {n g : Set X} (h : Binary m n g)

def op (x y : ↥n) : ↥n := Classical.choose (h.1 x y)

theorem op_spec (x y : ↥n) : R3 m g x.val y.val (h.op x y).val :=
  (Classical.choose_spec (h.1 x y)).1

theorem op_eq (x y z : ↥n) (hz : R3 m g x.val y.val z.val) : z = h.op x y :=
  (Classical.choose_spec (h.1 x y)).2 z hz

theorem exact_graph (ext : Ext m 1) (p : X) : p ∈ g ↔ ∃ x y : ↥n, Triple1 m x.val y.val (h.op x y).val p := by
  constructor
  · intro hp
    obtain ⟨x,y,z,hp'⟩ := h.2 p hp
    have he := h.op_eq x y z ⟨p,hp',hp⟩
    exact ⟨x,y,he ▸ hp'⟩
  · rintro ⟨x,y,hp⟩
    obtain ⟨q,hq,hg⟩ := h.op_spec x y
    obtain ⟨r,hr,hpr⟩ := hp
    obtain ⟨t,ht,hqt⟩ := hq
    have he := pair_code_unique ext hr ht
    subst t
    have he' := pair_code_unique ext hpr hqt
    exact he'.symm ▸ hg
end Binary
end MLEST.Reference.ArithmeticGraphLaws

namespace MLEST.Reference.GroundArrayData
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open ArithmeticGraphLaws
variable (G : GroundArrayData) (N : StandardNumerals G.seed.m)
variable (hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R)

/-- Ground instances are true for the actual named graph codes. -/
theorem graph_law_ground (k : Nat) :
    (mapFormula (fun a => G.arithmeticNames N hs a k) (compile law)).sat
      G.auxiliaryMembership (G.indexNode k) := by
  let K := stageNumerals G.seed N k
  let s := standardSeeds K
  let L := G.arithmeticLabels N hs k
  have ht : ∀ j x, G.auxiliaryMembership 8 (L.label x)
      (G.arithmeticNames N hs (slot j) k) ↔ x ∈ seedSet s j := by
    intro j x
    by_cases h2 : j = 2
    · subst j; exact G.codeNode_test k _ _ x
    by_cases h3 : j = 3
    · subst j; exact G.codeNode_test k _ _ x
    by_cases h4 : j = 4
    · subst j; exact G.codeNode_test k _ _ x
    simp only [slot,seedSet,h2,h3,h4,if_false]
    exact G.codeNode_test k _ _ x
  have hf : FirstFiniteSets (groundStage G.seed k).m := by
    intro l
    exact (groundStage G.seed k).finiteSets 1 le_rfl le_rfl {x | x ∈ l} ⟨l,fun _ h => h⟩
  apply (compile_correct L s rfl ht law (fun _ => s.zero) (fun _ => G.indexNode k)
    (by intro i hi; rw [law_closed] at hi; simp at hi)).mpr
  exact (law_correct _ _ _).mpr (standard_laws K hf)
end MLEST.Reference.GroundArrayData

namespace MLEST.Reference.NamedStageDiagram
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open ArithmeticGraphLaws
variable {G : GroundArrayData} {N : StandardNumerals G.seed.m}
variable {hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R}
variable (E : NamedStageDiagram G (G.arithmeticNames N hs))
local notation "D" => E.diagram
local notation "ρ" => E.names (-1)

/-- All four sets come from the named seeds, not arbitrary new subsets. -/
def extractedSeeds : Seeds (D).Lower :=
  ⟨E.lowerNamedSet 1, E.lowerZero.val, E.lowerNamedSet 3,
    E.lowerNamedSet 4, E.lowerNamedSet 5⟩

def extractedLabels : StageArithmetic.Labels (D).frame.firstB (D).m ρ where
  label := Subtype.val
  injective := Subtype.val_injective
  guard := by
    intro y; rw [E.stageName]
    constructor
    · intro h; exact ⟨⟨y,h⟩,rfl⟩
    · rintro ⟨x,rfl⟩; exact x.property
  first := fun a b => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

theorem extracted_laws : Laws (D).frame.firstB E.extractedSeeds := by
  have ht : ∀ k x, (D).m 8 x.val (ρ (slot k)) ↔ x ∈ seedSet E.extractedSeeds k := by
    intro k x
    by_cases h2 : k = 2
    · subst k; rfl
    by_cases h3 : k = 3
    · subst k; rfl
    by_cases h4 : k = 4
    · subst k; rfl
    simp only [slot,seedSet,h2,h3,h4,if_false]
    rfl
  have H := E.transferAt (compile law) 9 (compile_low law)
    (G.graph_law_ground N hs) (-1)
  have h := (compile_correct E.extractedLabels E.extractedSeeds rfl ht law
    (fun _ => E.lowerZero.val) (fun _ => (D).c (-1))
    (by intro i hi; rw [law_closed] at hi; simp at hi)).mp H
  exact (law_correct _ _ _).mp h

/-- The construction of NamedLowerData uses only transferred graph laws.
In particular it does not use Z2 as a premise. -/
def exactLowerData : NamedLowerData E := by
  let s := E.extractedSeeds
  have h : Laws (D).frame.firstB s := E.extracted_laws
  have hU := h.2.2.2.1
  have hS := h.2.2.2.2.1
  have hA := h.2.2.2.2.2.1
  have hM := h.2.2.2.2.2.2
  have he : Ext (D).frame.firstB 1 := (D).first_ext (-1)
  let C : LowerArithmetic (D).frame := {
    numbers := s.numbers
    zero := ⟨s.zero,h.2.1⟩
    succ := hU.op
    add := hA.op
    mul := hM.op
    succGraph := s.succ
    addGraph := s.add
    mulGraph := s.mul
    numbersIn := E.lower_named_represented 1 (Or.inl rfl)
    succIn := E.lower_named_represented 3 (Or.inr (Or.inl rfl))
    addIn := E.lower_named_represented 4 (Or.inr (Or.inr (Or.inl rfl)))
    mulIn := E.lower_named_represented 5 (Or.inr (Or.inr (Or.inr rfl)))
    natural := h.1
    zeroFirst := h.2.2.1
    succFirst := fun x => hS x (hU.op x) (hU.op_spec x)
    succExact := hU.exact_graph he
    addExact := hA.exact_graph he
    mulExact := hM.exact_graph he }
  exact ⟨C,rfl,rfl,rfl,rfl,rfl⟩

theorem frame_hasZ2 (hZ : ∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R)) :
    HasZ2 (D).frame.membership := E.exactLowerData.internal_z2 hZ
end MLEST.Reference.NamedStageDiagram

