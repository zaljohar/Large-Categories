import MLEST.StageArithmeticBase

/-! Connect the actual named reservoir semantics to LowerArithmetic.
The sole remaining arithmetic construction input here is the exact lower
record, aligned with the transferred seeds. Neither Z2 nor any of its
axioms is assumed of that record. -/
noncomputable section
namespace MLEST.Reference.NamedStageDiagram
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open StageArithmetic
variable {G : GroundArrayData} {N : StandardNumerals G.seed.m}
variable {hs : ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R}
variable (E : NamedStageDiagram G (G.arithmeticNames N hs))

/-- Exact alignment with the SAME tuple of names used in the schema
transfer. An unrelated arithmetic structure would not suffice. -/
structure NamedLowerData where
  arith : LowerArithmetic E.diagram.frame
  numbers_eq : arith.numbers = E.lowerNamedSet 1
  zero_eq : arith.zero.val.val = E.names (-1) 2
  succ_eq : arith.succGraph = E.lowerNamedSet 3
  add_eq : arith.addGraph = E.lowerNamedSet 4
  mul_eq : arith.mulGraph = E.lowerNamedSet 5

namespace NamedLowerData
variable {E} (C : NamedLowerData E)
local notation "D" => E.diagram
local notation "A" => C.arith
local notation "ρ" => (E.names (-1))

def labels : StageArithmetic.Labels (D).frame.firstB (D).m ρ where
  label := Subtype.val
  injective := Subtype.val_injective
  guard := by
    intro y; rw [E.stageName]
    constructor
    · intro h; exact ⟨⟨y,h⟩,rfl⟩
    · rintro ⟨x,rfl⟩; exact x.property
  first := fun a b => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

/-- A represented subset can be read by its unique assigned reservoir
code. The range of this map will be the entire restricted reservoir. -/
def setRep (s : (A).Sets) : (D).Upper := Classical.choose s.property.1

theorem setRep_spec (s : (A).Sets) : (D).frame.b (C.setRep s) = s.val :=
  Classical.choose_spec s.property.1

def setNode (s : (A).Sets) : (D).B := (D).assigned (C.setRep s)

theorem setNode_test (s : (A).Sets) (x : (D).Lower) : (D).m 8 x.val (C.setNode s) ↔ x ∈ s.val := by
  change x ∈ (D).frame.b (C.setRep s) ↔ x ∈ s.val
  rw [C.setRep_spec]

theorem setNode_at (s : (A).Sets) : (D).m 6 ((D).c (-1)) (C.setNode s) :=
  ((D).assigned_spec (C.setRep s)).1

theorem setNode_of_code (s : (A).Sets) (q : (D).B) (hq : (D).m 6 ((D).c (-1)) q)
    (ht : ∀ x : (D).Lower, x ∈ s.val ↔ (D).m 8 x.val q) : C.setNode s = q := by
  obtain ⟨a,ha⟩ := (D).reservoir_represented q hq
  have he : (D).frame.b a = s.val := by
    ext x
    change (D).m 8 x.val ((D).assigned a) ↔ x ∈ s.val
    rw [ha]; exact (ht x).symm
  have he' : C.setRep s = a := (D).frame.bInj ((C.setRep_spec s).trans he.symm)
  exact (congrArg (D).assigned he').trans ha

def top : (A).Sets := ⟨(A).numbers,(A).numbersIn,fun _ h => h⟩

theorem top_name : C.setNode C.top = ρ 1 := by
  apply C.setNode_of_code _ _ (E.arith_code_at (-1) 1 (Or.inl rfl))
  intro x
  change x ∈ (A).numbers ↔ (D).m 8 x.val (ρ 1)
  rw [C.numbers_eq] <;> rfl

theorem number_test (x : (D).Lower) : (D).m 8 x.val (ρ 1) ↔ x ∈ (A).numbers := by
  rw [C.numbers_eq] <;> rfl

/-- All guards and graph-atom equivalences are proved using the existing
assignment bijection and exact lower graph equations. -/
def reading : StageArithmetic.Reading (A).model (D).m ρ where
  num a := a.val.val
  sets := C.setNode
  num_inj := fun _ _ h => Subtype.ext (Subtype.ext h)
  zero := C.zero_eq.symm
  number := by
    intro y; rw [E.stageName]
    constructor
    · rintro ⟨hy,hn⟩
      let x : (D).Lower := ⟨y,hy⟩
      exact ⟨⟨x,(C.number_test x).mp hn⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.val.property,(C.number_test a.val).mpr a.property⟩
  subset := by
    intro w t ht
    rw [(labels (E := E)).setGuard_correct w t ht,E.stageName]
    constructor
    · rintro ⟨hq,hsub⟩
      obtain ⟨a,ha⟩ := (D).reservoir_represented _ hq
      let s : (A).Sets := ⟨(D).frame.b a,⟨a,rfl⟩,by
        intro x hx
        change (D).m 8 x.val ((D).assigned a) at hx
        rw [ha] at hx
        exact (C.number_test x).mp (hsub x hx)⟩
      exact ⟨s,C.setNode_of_code s _ hq (fun x => by
        change (D).m 8 x.val ((D).assigned a) ↔ _; rw [ha])⟩
    · rintro ⟨s,he⟩
      rw [← he]
      exact ⟨C.setNode_at s,fun x hx => (C.number_test x).mpr (s.property.2 ((C.setNode_test s x).mp hx))⟩
  succ := by
    intro w t u a b ht hu ha hb
    rw [(labels (E := E)).graph2_correct w succCode t u a.val b.val (A).succGraph (by trivial) ht hu ha hb (fun x => by
      change (D).m 8 x.val (ρ 3) ↔ x ∈ (A).succGraph
      rw [C.succ_eq] <;> rfl)]
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨q,hq⟩ := ((A).succExact p).mp hm
      obtain ⟨hx,hy⟩ := pair_coordinates hq hp
      have he : q = a := Subtype.ext hx
      subst q; exact Subtype.ext hy
    · intro h
      change (A).succ a = b at h
      obtain ⟨p,hp⟩ := exists_pair ((D).stage_first_finite_sets (-1)) a.val b.val
      exact ⟨p,hp,((A).succExact p).mpr ⟨a,by rw [h]; exact hp⟩⟩
  add := by
    intro w t u v a b c ht hu hv ha hb hc
    rw [(labels (E := E)).graph3_correct w addCode t u v a.val b.val c.val (A).addGraph (by trivial) ht hu hv ha hb hc (fun x => by
      change (D).m 8 x.val (ρ 4) ↔ x ∈ (A).addGraph
      rw [C.add_eq] <;> rfl)]
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨q,r,hq⟩ := ((A).addExact p).mp hm
      obtain ⟨hx,hy,hz⟩ := triple_coordinates hq hp
      have he : q = a := Subtype.ext hx
      have hf : r = b := Subtype.ext hy
      subst q; subst r; exact Subtype.ext hz
    · intro h
      change (A).add a b = c at h
      obtain ⟨p,hp⟩ := exists_triple ((D).stage_first_finite_sets (-1)) a.val b.val c.val
      exact ⟨p,hp,((A).addExact p).mpr ⟨a,b,by rw [h]; exact hp⟩⟩
  mul := by
    intro w t u v a b c ht hu hv ha hb hc
    rw [(labels (E := E)).graph3_correct w mulCode t u v a.val b.val c.val (A).mulGraph (by trivial) ht hu hv ha hb hc (fun x => by
      change (D).m 8 x.val (ρ 5) ↔ x ∈ (A).mulGraph
      rw [C.mul_eq] <;> rfl)]
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨q,r,hq⟩ := ((A).mulExact p).mp hm
      obtain ⟨hx,hy,hz⟩ := triple_coordinates hq hp
      have he : q = a := Subtype.ext hx
      have hf : r = b := Subtype.ext hy
      subst q; subst r; exact Subtype.ext hz
    · intro h
      change (A).mul a b = c at h
      obtain ⟨p,hp⟩ := exists_triple ((D).stage_first_finite_sets (-1)) a.val b.val c.val
      exact ⟨p,hp,((A).mulExact p).mpr ⟨a,b,by rw [h]; exact hp⟩⟩
  mem a b := C.setNode_test b a.val

theorem extensional : ∀ s t : (A).Sets, (∀ n, (A).model.mem n s ↔ (A).model.mem n t) → s = t := by
  intro s t h
  apply Subtype.ext
  ext x
  constructor
  · intro hx; exact (h ⟨x,s.property.2 hx⟩).mp hx
  · intro hx; exact (h ⟨x,t.property.2 hx⟩).mpr hx

/-- The lower model satisfies full Z2 by the transferred sentences, not
by adding Z2 as a premise. Only the named graph extraction remains. -/
theorem lower_z2 (hZ : ∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R)) :
    Z2 (A).model := E.shifted_arithmetic_z2_of_reading hZ C.reading C.top C.top_name C.extensional

include C in
theorem internal_z2 (hZ : ∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R)) :
    HasZ2 E.diagram.frame.membership := by
  exact (C.arith).hasZ2 E.diagram.frame_first_finite_sets (C.lower_z2 hZ)

end NamedLowerData
end MLEST.Reference.NamedStageDiagram
