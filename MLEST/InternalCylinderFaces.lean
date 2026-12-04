import MLEST.InternalCylinderCoherence

/-! Concrete finite face maps and every equation in CylinderGeometry.
    Fillers are intentionally not included in this module. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

namespace CylinderIndex
-- Inclusions from [1] into [2].
def e01 : IntervalVertex 1 → IntervalVertex 2 := ![0,1]
def e12 : IntervalVertex 1 → IntervalVertex 2 := ![1,2]
def e02 : IntervalVertex 1 → IntervalVertex 2 := ![0,2]
-- Inclusions from [2] into [3].
def d012 : IntervalVertex 2 → IntervalVertex 3 := ![0,1,2]
def d123 : IntervalVertex 2 → IntervalVertex 3 := ![1,2,3]
def d023 : IntervalVertex 2 → IntervalVertex 3 := ![0,2,3]
def d013 : IntervalVertex 2 → IntervalVertex 3 := ![0,1,3]
-- Degeneracies from [2] onto [1].
def collapse0 : IntervalVertex 2 → IntervalVertex 1 := ![0,0,1]
def collapse1 : IntervalVertex 2 → IntervalVertex 1 := ![0,1,1]

private theorem mono_of_explicit {n k : Nat} {f : IntervalVertex n → IntervalVertex k}
    (h : ∀ i j, i ≤ j → f i ≤ f j) : Monotone f := fun _ _ hij => h _ _ hij

theorem e01_mono : Monotone e01 := mono_of_explicit (by decide)
theorem e12_mono : Monotone e12 := mono_of_explicit (by decide)
theorem e02_mono : Monotone e02 := mono_of_explicit (by decide)
theorem d012_mono : Monotone d012 := mono_of_explicit (by decide)
theorem d123_mono : Monotone d123 := mono_of_explicit (by decide)
theorem d023_mono : Monotone d023 := mono_of_explicit (by decide)
theorem d013_mono : Monotone d013 := mono_of_explicit (by decide)
theorem collapse0_mono : Monotone collapse0 := mono_of_explicit (by decide)
theorem collapse1_mono : Monotone collapse1 := mono_of_explicit (by decide)

/-- Edge maps agree whenever the two vertex composites agree. -/
theorem edge_composite_eq {n p q r : Nat}
    {f : IntervalVertex n → IntervalVertex p} {g : IntervalVertex p → IntervalVertex r}
    {f' : IntervalVertex n → IntervalVertex q} {g' : IntervalVertex q → IntervalVertex r}
    (hf : Monotone f) (hg : Monotone g) (hf' : Monotone f') (hg' : Monotone g')
    (h : ∀ i, g (f i) = g' (f' i)) (e : IntervalArrow n) :
    mapEdge g hg (mapEdge f hf e) = mapEdge g' hg' (mapEdge f' hf' e) := by
  exact edge_eq (h (edgeSource e)) (h (edgeTarget e))

/-- The composite edge map is the identity when its vertex map is. -/
theorem edge_composite_id {n p : Nat}
    {f : IntervalVertex n → IntervalVertex p} {g : IntervalVertex p → IntervalVertex n}
    (hf : Monotone f) (hg : Monotone g) (h : ∀ i, g (f i) = i) (e : IntervalArrow n) :
    mapEdge g hg (mapEdge f hf e) = e :=
  edge_eq (h (edgeSource e)) (h (edgeTarget e))

/-- A constant vertex composite induces the corresponding identity edge. -/
theorem edge_composite_const {n p q : Nat}
    {f : IntervalVertex n → IntervalVertex p} {g : IntervalVertex p → IntervalVertex q}
    (hf : Monotone f) (hg : Monotone g) (j : IntervalVertex q)
    (h : ∀ i, g (f i) = j) (e : IntervalArrow n) :
    mapEdge g hg (mapEdge f hf e) = edgeIdent j :=
  edge_eq (h (edgeSource e)) (h (edgeTarget e))
end CylinderIndex

open CylinderIndex in
/-- All choices of the records and maps are retained in a single data
    structure. In particular, a face shared by two equations is literally
    the same represented functor in both equations. -/
structure ConcreteCylinderSystem (m : Membership A) {a : A} {c : CatFields A}
    (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (hc : CatRecord m a c) (hl : CatLaws m c) where
  one : ConcreteCylinder m c 1
  two : ConcreteCylinder m c 2
  three : ConcreteCylinder m c 3
  s0 : IndexedFunctor (IndexedCategory.trivial hc hl) (one.chart ext1 finite)
    (fun _ => 0) (fun _ => edgeIdent 0)
  s1 : IndexedFunctor (IndexedCategory.trivial hc hl) (one.chart ext1 finite)
    (fun _ => 1) (fun _ => edgeIdent 1)
  pr : IndexedFunctor (one.chart ext1 finite) (IndexedCategory.trivial hc hl)
    (fun _ => ()) (fun _ => ())
  edge01 : IndexedFunctor (one.chart ext1 finite) (two.chart ext1 finite) e01 (mapEdge e01 e01_mono)
  edge12 : IndexedFunctor (one.chart ext1 finite) (two.chart ext1 finite) e12 (mapEdge e12 e12_mono)
  edge02 : IndexedFunctor (one.chart ext1 finite) (two.chart ext1 finite) e02 (mapEdge e02 e02_mono)
  face012 : IndexedFunctor (two.chart ext1 finite) (three.chart ext1 finite) d012 (mapEdge d012 d012_mono)
  face123 : IndexedFunctor (two.chart ext1 finite) (three.chart ext1 finite) d123 (mapEdge d123 d123_mono)
  face023 : IndexedFunctor (two.chart ext1 finite) (three.chart ext1 finite) d023 (mapEdge d023 d023_mono)
  face013 : IndexedFunctor (two.chart ext1 finite) (three.chart ext1 finite) d013 (mapEdge d013 d013_mono)
  col0 : IndexedFunctor (two.chart ext1 finite) (one.chart ext1 finite) collapse0 (mapEdge collapse0 collapse0_mono)
  col1 : IndexedFunctor (two.chart ext1 finite) (one.chart ext1 finite) collapse1 (mapEdge collapse1 collapse1_mono)
  identityA : IndexedFunctor (IndexedCategory.trivial hc hl) (IndexedCategory.trivial hc hl) id id
  identityOne : IndexedFunctor (one.chart ext1 finite) (one.chart ext1 finite) id id
  identityARecord : FunRecord m identityA.code (idFields sep finite a c)
  identityOneRecord : FunRecord m identityOne.code (idFields sep finite one.code one.fields)

namespace ConcreteCylinderSystem
open CylinderIndex
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

theorem exists_system : Nonempty (ConcreteCylinderSystem m ext1 sep finite hc hl) := by
  obtain ⟨P⟩ := ConcreteCylinder.exists_cylinder ext1 sep finite hl 1
  obtain ⟨Q⟩ := ConcreteCylinder.exists_cylinder ext1 sep finite hl 2
  obtain ⟨R⟩ := ConcreteCylinder.exists_cylinder ext1 sep finite hl 3
  obtain ⟨s0⟩ := P.slice_exists ext1 sep finite hc hl 0
  obtain ⟨s1⟩ := P.slice_exists ext1 sep finite hc hl 1
  obtain ⟨pr⟩ := P.projection_exists ext1 sep finite hc hl
  obtain ⟨ia,hia⟩ := IndexedFunctor.identity_exists sep finite (IndexedCategory.trivial hc hl)
  obtain ⟨io,hio⟩ := IndexedFunctor.identity_exists sep finite (P.chart ext1 finite)
  exact ⟨⟨P,Q,R,s0,s1,pr,
    P.map ext1 sep finite hc hl Q e01 e01_mono,
    P.map ext1 sep finite hc hl Q e12 e12_mono,
    P.map ext1 sep finite hc hl Q e02 e02_mono,
    Q.map ext1 sep finite hc hl R d012 d012_mono,
    Q.map ext1 sep finite hc hl R d123 d123_mono,
    Q.map ext1 sep finite hc hl R d023 d023_mono,
    Q.map ext1 sep finite hc hl R d013 d013_mono,
    Q.map ext1 sep finite hc hl P collapse0 collapse0_mono,
    Q.map ext1 sep finite hc hl P collapse1 collapse1_mono,
    ia,io,hia,hio⟩⟩

set_option maxHeartbeats 4000000 in
/-- Discharge every structural equation of CylinderGeometry from the finite
    maps. No filler, composition table, or arithmetic hypothesis is used. -/
noncomputable def geometry (ext2 : Ext m 2)
    (S : ConcreteCylinderSystem m ext1 sep finite hc hl) : CylinderGeometry m a where
  one := S.one.code
  two := S.two.code
  three := S.three.code
  s0 := S.s0.code
  s1 := S.s1.code
  pr := S.pr.code
  e01 := S.edge01.code
  e12 := S.edge12.code
  e02 := S.edge02.code
  d012 := S.face012.code
  d123 := S.face123.code
  d023 := S.face023.code
  d013 := S.face013.code
  collapse0 := S.col0.code
  collapse1 := S.col1.code
  idA := S.identityA.code
  idOne := S.identityOne.code
  s0Typed := S.s0.between
  s1Typed := S.s1.between
  prTyped := S.pr.between
  e01Typed := S.edge01.between
  e12Typed := S.edge12.between
  e02Typed := S.edge02.between
  d012Typed := S.face012.between
  d123Typed := S.face123.between
  d023Typed := S.face023.between
  d013Typed := S.face013.between
  collapse0Typed := S.col0.between
  collapse1Typed := S.col1.between
  unitA := canonical_unit ext1 ext2 sep finite hc hl S.identityARecord
  unitOne := canonical_unit ext1 ext2 sep finite S.one.record S.one.laws S.identityOneRecord
  vertex0 := IndexedFunctor.face_agree ext1 ext2 sep finite S.s0 S.edge01 S.s0 S.edge02
    (by decide) (by intro i; exact edge_eq (by decide) (by decide))
  vertex1 := IndexedFunctor.face_agree ext1 ext2 sep finite S.s1 S.edge01 S.s0 S.edge12
    (by decide) (by intro i; exact edge_eq (by decide) (by decide))
  vertex2 := IndexedFunctor.face_agree ext1 ext2 sep finite S.s1 S.edge12 S.s1 S.edge02
    (by decide) (by intro i; exact edge_eq (by decide) (by decide))
  section0 := IndexedFunctor.comp_to ext1 ext2 sep finite S.s0 S.pr S.identityA
    (fun i => Subsingleton.elim _ _) (fun i => Subsingleton.elim _ _)
  section1 := IndexedFunctor.comp_to ext1 ext2 sep finite S.s1 S.pr S.identityA
    (fun i => Subsingleton.elim _ _) (fun i => Subsingleton.elim _ _)
  collapse00 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge01 S.col0 S.pr S.s0
    (by decide) (edge_composite_const e01_mono collapse0_mono 0 (by decide))
  collapse01 := IndexedFunctor.comp_to ext1 ext2 sep finite S.edge12 S.col0 S.identityOne
    (by decide) (edge_composite_id e12_mono collapse0_mono (by decide))
  collapse02 := IndexedFunctor.comp_to ext1 ext2 sep finite S.edge02 S.col0 S.identityOne
    (by decide) (edge_composite_id e02_mono collapse0_mono (by decide))
  collapse11 := IndexedFunctor.comp_to ext1 ext2 sep finite S.edge01 S.col1 S.identityOne
    (by decide) (edge_composite_id e01_mono collapse1_mono (by decide))
  collapse12 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge12 S.col1 S.pr S.s1
    (by decide) (edge_composite_const e12_mono collapse1_mono 1 (by decide))
  collapse13 := IndexedFunctor.comp_to ext1 ext2 sep finite S.edge02 S.col1 S.identityOne
    (by decide) (edge_composite_id e02_mono collapse1_mono (by decide))
  shared01 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge01 S.face012 S.edge01 S.face013
    (by decide) (edge_composite_eq e01_mono d012_mono e01_mono d013_mono (by decide))
  shared12 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge12 S.face012 S.edge01 S.face123
    (by decide) (edge_composite_eq e12_mono d012_mono e01_mono d123_mono (by decide))
  shared23 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge12 S.face123 S.edge12 S.face023
    (by decide) (edge_composite_eq e12_mono d123_mono e12_mono d023_mono (by decide))
  shared02 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge02 S.face012 S.edge01 S.face023
    (by decide) (edge_composite_eq e02_mono d012_mono e01_mono d023_mono (by decide))
  shared13 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge02 S.face123 S.edge12 S.face013
    (by decide) (edge_composite_eq e02_mono d123_mono e12_mono d013_mono (by decide))
  shared03 := IndexedFunctor.face_agree ext1 ext2 sep finite S.edge02 S.face023 S.edge02 S.face013
    (by decide) (edge_composite_eq e02_mono d023_mono e02_mono d013_mono (by decide))
end ConcreteCylinderSystem

/-- This is the structural half of HasCylinderGeometry. Its conclusion
    deliberately does not assert any filler. -/
theorem concrete_face_geometry (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m) :
    ∀ a, Category2 m a → Nonempty (CylinderGeometry m a) := by
  intro a ha
  obtain ⟨c,hc,hl⟩ := ha
  obtain ⟨S⟩ := ConcreteCylinderSystem.exists_system (ext1 := ext1) (sep := sep)
    (finite := finite) (hc := hc) (hl := hl)
  exact ⟨S.geometry ext2⟩

end MLEST.CompositionArithmetic.InternalCat
