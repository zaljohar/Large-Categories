import MLEST.StageArithmeticCompiler

/-! Interpretation of the new stage-local compiler on the actual ground
arrays. Both the number and set quantifiers have their exact ranges. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational
open StageArithmetic

namespace GroundArrayData
variable (G : GroundArrayData) (N : StandardNumerals G.seed.m)
variable (hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R)
variable (k : Nat)
local notation "D" => (groundStage G.seed k)
local notation "K" => (stageNumerals G.seed N k)
local notation "r" => G.auxiliaryMembership
local notation "ρ" => (fun a => G.arithmeticNames N hs a k)

private theorem finite_stage : FirstFiniteSets (D).m := by
  intro l
  exact (D).finiteSets 1 le_rfl le_rfl {x | x ∈ l} ⟨l,fun _ h => h⟩

def arithmeticLabels : StageArithmetic.Labels (D).m r ρ where
  label := G.atNode k
  injective := G.atNode_injective k
  guard := by intro y; rw [G.arithmeticNames_stage]; exact G.atNode_guard k y
  first := G.atNode_mem k

abbrev groundSets := ArithmeticSeed.AvailableSets K (G.R k).R

def groundSetNode (s : G.groundSets N k) : G.Node := G.codeNode (G.code k s.val s.property.1)

def groundTop : G.groundSets N k :=
  ⟨ArithmeticSeed.numbers K,hs k (by simp [ArithmeticSeed.seeds]),fun _ h => h⟩

theorem groundTop_name : G.groundSetNode N k (G.groundTop N hs k) = ρ 1 := rfl

/-- All the guard and graph conditions are consequences of the actual
reservation laws on the ground array. -/
def stageArithmeticReading : StageArithmetic.Reading (ArithmeticSeed.model K (G.R k).R) r ρ where
  num n := G.atNode k ((K).label n)
  sets := G.groundSetNode N k
  num_inj := (G.atNode_injective k).comp (K).inj
  zero := rfl
  number := by
    intro y
    rw [G.arithmeticNames_stage,G.atNode_guard]
    constructor
    · rintro ⟨⟨a,rfl⟩,ha⟩
      have h : a ∈ ArithmeticSeed.numbers K := (G.codeNode_test k _ _ a).mp ha
      obtain ⟨n,rfl⟩ := h
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨⟨_,rfl⟩,(G.codeNode_test k _ _ _).mpr ⟨n,rfl⟩⟩
  subset := by
    intro w t ht
    rw [(G.arithmeticLabels N hs k).setGuard_correct w t ht,G.arithmeticNames_stage]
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
    have h := (G.arithmeticLabels N hs k).graph2_correct w succCode t u
      ((K).label a) ((K).label b) (ArithmeticSeed.succGraph K) (by trivial) ht hu ha hb
      (fun x => G.codeNode_test k _ _ x)
    rw [h,ArithmeticSeed.succ_test K (G.finite_stage k)]
    constructor
    · rintro ⟨i,hi,hj⟩
      have he := (K).inj hi
      subst i; exact (K).inj hj
    · intro h; exact ⟨a,rfl,congrArg (K).label h⟩
  add := by
    intro w t u v a b c ht hu hv ha hb hc
    have h := (G.arithmeticLabels N hs k).graph3_correct w addCode t u v
      ((K).label a) ((K).label b) ((K).label c) (ArithmeticSeed.addGraph K) (by trivial) ht hu hv ha hb hc
      (fun x => G.codeNode_test k _ _ x)
    rw [h,ArithmeticSeed.add_test K (G.finite_stage k)]
    constructor
    · rintro ⟨i,j,hi,hj,hk⟩
      have he := (K).inj hi
      have hf := (K).inj hj
      subst i; subst j; exact (K).inj hk
    · intro h; exact ⟨a,b,rfl,rfl,congrArg (K).label h⟩
  mul := by
    intro w t u v a b c ht hu hv ha hb hc
    have h := (G.arithmeticLabels N hs k).graph3_correct w mulCode t u v
      ((K).label a) ((K).label b) ((K).label c) (ArithmeticSeed.mulGraph K) (by trivial) ht hu hv ha hb hc
      (fun x => G.codeNode_test k _ _ x)
    rw [h,ArithmeticSeed.mul_test K (G.finite_stage k)]
    constructor
    · rintro ⟨i,j,hi,hj,hk⟩
      have he := (K).inj hi
      have hf := (K).inj hj
      subst i; subst j; exact (K).inj hk
    · intro h; exact ⟨a,b,rfl,rfl,congrArg (K).label h⟩
  mem a b := G.codeNode_test k b.val b.property.1 ((K).label a)

/-- Truth of a finite universally closed relational instance on the ground
stage is truth of its actual translated first-order auxiliary sentence. -/
theorem arithmetic_sentence_ground (p : RelFormula) :
    (mapFormula ρ (sentence p)).sat r (G.indexNode k) ↔
      ∀ v u, p.eval (ArithmeticSeed.model K (G.R k).R) v u :=
  (G.stageArithmeticReading N hs k).sentence_correct (G.groundTop N hs k)
    (G.groundTop_name N hs k) p (fun _ => G.indexNode k)

end GroundArrayData

namespace NamedStageDiagram
variable {G : GroundArrayData} {N : StandardNumerals G.seed.m}
variable {hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R}
variable (E : NamedStageDiagram G (G.arithmeticNames N hs))

/-- The auxiliary sentence itself is proved in the shifted model, with
one common tuple of names for ALL arithmetic instances. -/
theorem transfer_arithmetic_sentence (p : RelFormula)
    (h : ∀ k v u, p.eval (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R) v u)
    (i : Int) : (mapFormula (E.names i) (sentence p)).sat E.diagram.m (E.diagram.c i) :=
  E.transferAt (sentence p) 9 (sentence_low p)
    (fun k => (G.arithmetic_sentence_ground N hs k p).mpr (h k)) i

/-- Both full schemas transfer to any exact reading of the named lower
arithmetic graphs. Constructing that reading is a separate obligation. -/
theorem shifted_arithmetic_schemas
    (hZ : ∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R))
    {X S : Type} {M : ArithModel X S}
    (R : StageArithmetic.Reading M E.diagram.m (E.names (-1)))
    (top : S) (htop : R.sets top = E.names (-1) 1) : Z2Comp M ∧ Z2Ind M := by
  constructor
  · intro p v u
    have ht := E.transfer_arithmetic_sentence (ArithmeticReservoir.compQ p)
      (fun k v u => (ArithmeticReservoir.compQ_correct _ p v u).mpr ((hZ k).2.2.2.1 p v u)) (-1)
    exact (ArithmeticReservoir.compQ_correct M p v u).mp
      ((R.sentence_correct top htop _ (fun _ => E.diagram.c (-1))).mp ht v u)
  · intro p v u
    have ht := E.transfer_arithmetic_sentence (indQ p)
      (fun k v u => (indQ_correct _ p v u).mpr ((hZ k).2.2.2.2 p v u)) (-1)
    exact (indQ_correct M p v u).mp
      ((R.sentence_correct top htop _ (fun _ => E.diagram.c (-1))).mp ht v u)

end NamedStageDiagram
end MLEST.Reference
