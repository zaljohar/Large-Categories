import MLEST.NestedLabels
import MLEST.FiniteSupportShift

/-! The ground auxiliary array as a single relational structure. Finite
arity relations are coded by finite lists of sorted atoms and binary
projection relations. Index 0 is reserved for a later shift graph.
This module gives concrete data, not yet all first-order translations of
the ground assertions. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language

structure GroundArrayData where
  seed : FiniteStage 1
  powers : ∀ k, CompositionArithmetic.FirstPowersets (groundStage seed k).m
  R : (k : Nat) → GroundReservoir (groundStage seed k)
  hulls : ∀ k, IsGroundHull (groundStage seed k) (R k)
  b : (k : Nat) → (i : Fin k) → PairAssignment seed k i (R i.val)
  tables : ∀ k i, incomingTable seed k i (b k i) ∈ (R k).R

theorem exists_groundArrayData : Nonempty GroundArrayData := by
  obtain ⟨S,hP,R,hR,b,hb⟩ := exists_ground_composition_arrays
  exact ⟨⟨S,hP,R,hR,b,hb⟩⟩

namespace GroundArrayData
variable (G : GroundArrayData)

abbrev Labels := GroundLabel G.seed

def reservoirAtLabel (i : Nat) : Set (Set G.Labels) := labelSet G.seed i '' (G.R i).R

def allCodes : Set (Set G.Labels) := ⋃ i : Nat, G.reservoirAtLabel i

abbrev Code := ↥G.allCodes

/-- The set code for a reservoir member, independent of the stage used to
present it. Extensionality holds over the common label sort. -/
def code (i : Nat) (s : Set (groundStage G.seed i).A) (hs : s ∈ (G.R i).R) : G.Code :=
  ⟨labelSet G.seed i s, Set.mem_iUnion.mpr ⟨i,⟨s,hs,rfl⟩⟩⟩

theorem code_ext (s t : G.Code) (h : ∀ x : G.Labels, x ∈ s.val ↔ x ∈ t.val) : s = t :=
  Subtype.ext (Set.ext h)

theorem label_countable : Countable G.Labels := by
  letI (n : Nat) : Countable (groundStage G.seed n).A := countable_of_enum (groundStage G.seed n).enum
  infer_instance

theorem codes_countable : G.allCodes.Countable := by
  unfold allCodes
  exact Set.countable_iUnion (fun i => (G.R i).countable.image (labelSet G.seed i))

def hasCodeAt (i : Nat) (s : G.Code) : Prop := s.val ∈ G.reservoirAtLabel i

def firstExtension (i : Nat) (a : (groundStage G.seed i).A) : G.Code :=
  G.code i (oldMap (groundStage G.seed i).m 2 a) ((G.R i).allDef (old_def _ _ le_rfl a))

def assignedCode (k : Nat) (i : Fin k) (a : (groundStage G.seed k).A) : G.Code :=
  G.code i.val ((G.b k i).b a) (Set.range_subset_iff.mp (le_of_eq (G.b k i).range_eq) a)

def tableCode (k : Nat) (i : Fin k) : G.Code :=
  G.code k (incomingTable G.seed k i (G.b k i)) (G.tables k i)

theorem assigned_injective (k : Nat) (i : Fin k) : Function.Injective (G.assignedCode k i) := by
  intro a b h
  exact (G.b k i).injective (labelSet_inj G.seed i.val (congrArg Subtype.val h))

theorem assigned_surjective (k : Nat) (i : Fin k) (s : G.Code) (hs : G.hasCodeAt i.val s) :
    ∃ a, G.assignedCode k i a = s := by
  obtain ⟨t,ht,he⟩ := hs
  rw [← (G.b k i).range_eq] at ht
  obtain ⟨a,rfl⟩ := ht
  exact ⟨a,Subtype.ext he⟩

theorem assigned_reserved (k : Nat) (i : Fin k) (a : (groundStage G.seed i.val).A) :
    G.assignedCode k i ((pathBetween G.seed i.val k i.isLt).copy.f a) = G.firstExtension i.val a := by
  apply Subtype.ext
  change labelSet G.seed i.val ((G.b k i).b ((pathBetween G.seed i.val k i.isLt).copy.f a)) = _
  rw [(G.b k i).reserved]
  rfl

theorem firstExtension_finite_stable (i k : Nat) (h : i < k) (a : (groundStage G.seed i).A)
    (hf : Covered (oldMap (groundStage G.seed i).m 2 a)) :
    G.firstExtension k ((pathBetween G.seed i k h).copy.f a) = G.firstExtension i a :=
  Subtype.ext (labelSet_finite_stable G.seed i k h a hf)

theorem code_subset_stage (i : Nat) (s : G.Code) (hs : G.hasCodeAt i s) :
    s.val ⊆ labelledCarrier G.seed i := by
  obtain ⟨t,_,he⟩ := hs
  rw [← he]
  exact labelSet_subset G.seed i t

/-- Ground enumeration of every infinite coded subset. It uses the same
Nat sort as the stage indices. We do not require the enumeration to be
the least one or to enumerate finite sets. Its graph will be an auxiliary
relation, so the shift preserves it in the elementary model. -/
noncomputable def enumInfinite (s : G.Code) (h : s.val.Infinite) : Nat ↪ ↥s.val := by
  letI : Infinite ↥s.val := h.to_subtype
  exact Infinite.natEmbedding _

def enumTest (s : G.Code) (n : Nat) (x : G.Labels) : Prop :=
  ∃ h : s.val.Infinite, (G.enumInfinite s h n).val = x

theorem enum_total (s : G.Code) (h : ¬ s.val.Finite) (n : Nat) : ∃ x, G.enumTest s n x :=
  ⟨(G.enumInfinite s h n).val,h,rfl⟩

theorem enum_mem (s : G.Code) (n : Nat) (x : G.Labels) (h : G.enumTest s n x) : x ∈ s.val := by
  obtain ⟨hi,rfl⟩ := h
  exact (G.enumInfinite s hi n).property

theorem enum_inj (s : G.Code) (n k : Nat) (x : G.Labels)
    (hn : G.enumTest s n x) (hk : G.enumTest s k x) : n = k := by
  obtain ⟨hi,hni⟩ := hn
  obtain ⟨hj,hkj⟩ := hk
  have he : G.enumInfinite s hi n = G.enumInfinite s hi k := Subtype.ext (hni.trans hkj.symm)
  exact (G.enumInfinite s hi).injective he

/-- The sorts in the common ground structure. Code equality is literal
set equality and does not depend on which reservoir produced the code. -/
inductive Atom where
  | index : Nat → Atom
  | label : G.Labels → Atom
  | code : G.Code → Atom

abbrev Node := G.Atom ⊕ List G.Atom

def indexNode (n : Nat) : G.Node := .inl (.index n)
def labelNode (x : G.Labels) : G.Node := .inl (.label x)
def codeNode (s : G.Code) : G.Node := .inl (.code s)

theorem indexNode_inj : Function.Injective G.indexNode := by
  intro n k h
  exact Atom.index.inj (Sum.inl.inj h)

/-- Functional relation tests on atoms, before tuple coding. -/
def assignTest (i k : Nat) (a : G.Labels) (s : G.Code) : Prop :=
  ∃ (h : i < k) (x : (groundStage G.seed k).A), groundLabel G.seed k x = a ∧ G.assignedCode k ⟨i,h⟩ x = s

def firstExtTest (i : Nat) (a : G.Labels) (s : G.Code) : Prop :=
  ∃ x : (groundStage G.seed i).A, groundLabel G.seed i x = a ∧ G.firstExtension i x = s

def tableTest (i k : Nat) (s : G.Code) : Prop := ∃ h : i < k, G.tableCode k ⟨i,h⟩ = s

/-- Binary presentation of all sorts and finite-arity ground relations.
Indices 1..3 are sort markers, 4 is index order, 5..8 are stage and
membership tests, 9 is internal finiteness, 10..13 are tuple tests.
Projection at position n uses index 100+n. -/
def auxiliaryMembership : Membership G.Node
  | 1, .inl (.index _), .inl (.index _) => True
  | 2, .inl (.label _), .inl (.label _) => True
  | 3, .inl (.code _), .inl (.code _) => True
  | 4, .inl (.index i), .inl (.index k) => i < k
  | 5, .inl (.index i), .inl (.label x) => x ∈ labelledCarrier G.seed i
  | 6, .inl (.index i), .inl (.code s) => G.hasCodeAt i s
  | 7, .inl (.label x), .inl (.label y) => labelledFirst G.seed x y
  | 8, .inl (.label x), .inl (.code s) => x ∈ s.val
  | 9, .inl (.code s), .inl (.code _) => s.val.Finite
  | 10, .inr [.index i,.index k,.label a,.code s], .inr _ => G.assignTest i k a s
  | 11, .inr [.index i,.label a,.code s], .inr _ => G.firstExtTest i a s
  | 12, .inr [.index i,.index k,.code s], .inr _ => G.tableTest i k s
  | 13, .inr [.code s,.index i,.label x], .inr _ => G.enumTest s i x
  | n, .inr xs, .inl a => 100 ≤ n ∧ xs[n-100]? = some a
  | _, _, _ => False

/-- The actual concrete auxiliary shift construction is now available
for this array presentation. The semantic reification and extraction of
ShiftFrame are NOT yet part of this theorem. -/
noncomputable def shiftedStructure : Type :=
  letI : L.Structure G.Node := structureOf G.auxiliaryMembership
  letI : Nonempty G.Node := ⟨G.indexNode 0⟩
  OrderedCylinder.Hull G.Node

/-- The concrete array admits a shifted elementary extension. This is
not yet extraction of the MLEST model or transfer of all array axioms. -/
theorem exists_auxiliary_shift :
    letI : L.Structure G.Node := structureOf G.auxiliaryMembership
    letI : Nonempty G.Node := ⟨G.indexNode 0⟩
    ∃ (B : Type) (str : L.Structure B)
      (e : @L.ElementaryEmbedding G.Node B (structureOf G.auxiliaryMembership) str)
      (j : B ≃ B) (c : Int → B),
      Function.Injective c ∧ (∀ a, j (e a) = e a) ∧
      (∀ i, j (c i) = c (i-1)) ∧
      (∀ (n : Nat) (p : L.Formula (Fin n)) (v : Fin n → B),
        @FirstOrder.Language.Formula.Realize L B str (Fin n) p v ↔
        @FirstOrder.Language.Formula.Realize L B str (Fin n) p (j ∘ v)) ∧
      (∀ i, @membershipOf B str 1 (c i) (c i)) ∧
      (∀ i k, i < k → @membershipOf B str 4 (c i) (c k)) := by
  letI : L.Structure G.Node := structureOf G.auxiliaryMembership
  letI : Nonempty G.Node := ⟨G.indexNode 0⟩
  refine ⟨OrderedCylinder.Hull G.Node,inferInstance,
    OrderedCylinder.groundEmbedding,OrderedCylinder.shiftEquiv (-1),
    OrderedCylinder.point G.indexNode,OrderedCylinder.point_injective G.indexNode_inj,
    OrderedCylinder.translate_ground (-1),?_,?_,?_,?_⟩
  · intro i
    simpa [OrderedCylinder.shiftEquiv,sub_eq_add_neg] using OrderedCylinder.translate_point G.indexNode i (-1)
  · intro n p v
    exact OrderedCylinder.translate_formula p v (-1)
  · intro i
    have h := OrderedCylinder.point_unary (atomMem 1 (0 : Fin 1) 0) G.indexNode
      (by intro n; rw [mem_realize,membership_structure]; trivial) i
    exact (mem_realize _ _ _ _).mp h
  · intro i k hik
    have h := OrderedCylinder.point_ordered_pair (atomMem 4 (0 : Fin 2) 1) G.indexNode
      (by intro n m hnm; simpa [mem_realize,indexNode,auxiliaryMembership] using hnm) hik
    simpa [mem_realize] using h

end GroundArrayData
end MLEST.Reference
