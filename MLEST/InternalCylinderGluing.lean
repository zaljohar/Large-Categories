import MLEST.InternalFunctorCategoryRelations

/-! The categorical argument for cylinders. The explicit remaining input is
construction of these finite products and their two/three-simplex fillers
in the model. Neither a functor category nor its category laws are inputs. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- Two composites of fixed face maps give the same inclusion. -/
def FaceAgree (m : Membership A) (s t u v : A) : Prop :=
  ∃ q, Comp2 m s t q ∧ Comp2 m u v q

theorem chain_composite (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {f g h p q : A} (hp : Comp2 m f g p) (hq : Comp2 m g h q) : ∃ r, Comp2 m p h r := by
  obtain ⟨d,e,k,hd,hdl,he,hel,hk,hkl,_,_,hkc,_⟩ := hp
  obtain ⟨e',v,l,he',hel',hv,hvl,_,_,hm,_⟩ := hq
  have eq := funRecord_unique he he'
  subst e'
  exact composite_functor sep finite hk hkl hv hvl (hkc.trans hm)

theorem agree_restrictions (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {s t u v w f g x y : A} (h : FaceAgree m s t u v)
    (hf : Restrict m t w f) (hg : Restrict m v w g)
    (hx : Restrict m s f x) (hy : Restrict m u g y) : x = y := by
  obtain ⟨q,hq,hq'⟩ := h
  obtain ⟨r,hr⟩ := chain_composite sep finite hq hf
  exact (restrict_coherent ext1 ext2 hq hf hx hr).trans
    (restrict_coherent ext1 ext2 hq' hg hy hr).symm

theorem restrict_unit (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a b i f : A} (hi : UnitAt m a i) (hf : Between m a b f) : Restrict m i f f := by
  obtain ⟨g,hg,_⟩ := restrict_exists_unique ext1 ext2 sep finite
    (show Between m a a i from hi.1) hf
  have e := hi.2.1 f g hg
  simpa [e] using hg

/-- Fixed finite product cylinders of a source category a. All fields after
    the labels are finite categorical equations, not collection axioms. -/
structure CylinderGeometry (m : Membership A) (a : A) where
  one : A
  two : A
  three : A
  s0 : A
  s1 : A
  pr : A
  e01 : A
  e12 : A
  e02 : A
  d012 : A
  d123 : A
  d023 : A
  d013 : A
  collapse0 : A
  collapse1 : A
  idA : A
  idOne : A
  s0Typed : Between m a one s0
  s1Typed : Between m a one s1
  prTyped : Between m one a pr
  e01Typed : Between m one two e01
  e12Typed : Between m one two e12
  e02Typed : Between m one two e02
  d012Typed : Between m two three d012
  d123Typed : Between m two three d123
  d023Typed : Between m two three d023
  d013Typed : Between m two three d013
  collapse0Typed : Between m two one collapse0
  collapse1Typed : Between m two one collapse1
  unitA : UnitAt m a idA
  unitOne : UnitAt m one idOne
  vertex0 : FaceAgree m s0 e01 s0 e02
  vertex1 : FaceAgree m s1 e01 s0 e12
  vertex2 : FaceAgree m s1 e12 s1 e02
  section0 : Comp2 m s0 pr idA
  section1 : Comp2 m s1 pr idA
  -- collapsing 0,1 to 0 or 1,2 to 1
  collapse00 : FaceAgree m e01 collapse0 pr s0
  collapse01 : Comp2 m e12 collapse0 idOne
  collapse02 : Comp2 m e02 collapse0 idOne
  collapse11 : Comp2 m e01 collapse1 idOne
  collapse12 : FaceAgree m e12 collapse1 pr s1
  collapse13 : Comp2 m e02 collapse1 idOne
  -- the six shared edges of the four faces of a three-simplex
  shared01 : FaceAgree m e01 d012 e01 d013
  shared12 : FaceAgree m e12 d012 e01 d123
  shared23 : FaceAgree m e12 d123 e12 d023
  shared02 : FaceAgree m e02 d012 e01 d023
  shared13 : FaceAgree m e02 d123 e12 d013
  shared03 : FaceAgree m e02 d023 e02 d013

namespace CylinderGeometry
variable {a b : A} (C : CylinderGeometry m a)

def Compatible (f g : A) : Prop := ∃ x, Restrict m C.s1 f x ∧ Restrict m C.s0 g x

def Triangle (b f g h : A) : Prop := ∃ w, Between m C.two b w ∧
  Restrict m C.e01 w f ∧ Restrict m C.e12 w g ∧ Restrict m C.e02 w h

/-- Only the finite gluing statements remain to be constructed. The
    three-simplex condition concerns a single represented functor on C.three,
    not four unrelated triangles or an assumed associativity law. -/
structure Fillers (b : A) : Prop where
  pair : ∀ f g, Between m C.one b f → Between m C.one b g → C.Compatible f g →
    ∃! w, Between m C.two b w ∧ Restrict m C.e01 w f ∧ Restrict m C.e12 w g
  triple : ∀ f g k, Between m C.one b f → Between m C.one b g → Between m C.one b k →
    C.Compatible f g → C.Compatible g k →
    ∃ w t u, Between m C.three b w ∧ Restrict m C.d012 w t ∧ Restrict m C.d123 w u ∧
      Restrict m C.e01 t f ∧ Restrict m C.e12 t g ∧ Restrict m C.e12 u k

variable (ext1 : Ext m 1) (ext2 : Ext m 2) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)

/-- All three edges of a triangle are exactly represented functors of
    the required type. -/
theorem triangle_typed {f g h : A} (T : C.Triangle b f g h) :
    Between m C.one b f ∧ Between m C.one b g ∧ Between m C.one b h := by
  obtain ⟨w,hw,hf,hg,hh⟩ := T
  exact ⟨restrict_between C.e01Typed hw hf,restrict_between C.e12Typed hw hg,
    restrict_between C.e02Typed hw hh⟩

include ext1 ext2 sep finite

theorem boundary_equal {s e t e' w f g x : A}
    (ha : FaceAgree m s e t e') (ht : Between m a C.one t)
    (hg : Between m C.one b g) (hf : Restrict m e w f)
    (hg' : Restrict m e' w g) (hx : Restrict m s f x) : Restrict m t g x := by
  obtain ⟨y,hy,_⟩ := restrict_exists_unique ext1 ext2 sep finite ht hg
  have eq := agree_restrictions ext1 ext2 sep finite ha hf hg' hx hy
  simpa [eq] using hy

theorem triangle_compatible {f g h : A} (T : C.Triangle b f g h) : C.Compatible f g := by
  obtain ⟨hf,hg,_⟩ := C.triangle_typed T
  obtain ⟨w,hw,h1,h2,h3⟩ := T
  obtain ⟨x,hx,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.s1Typed hf
  exact ⟨x,hx,C.boundary_equal ext1 ext2 sep finite C.vertex1 C.s0Typed hg h1 h2 hx⟩

theorem triangle_source {f g h x : A} (T : C.Triangle b f g h) :
    Restrict m C.s0 h x ↔ Restrict m C.s0 f x := by
  obtain ⟨hf,_,hh⟩ := C.triangle_typed T
  obtain ⟨w,hw,h1,h2,h3⟩ := T
  obtain ⟨q,hq,hq'⟩ := C.vertex0
  exact ⟨C.boundary_equal ext1 ext2 sep finite ⟨q,hq',hq⟩ C.s0Typed hf h3 h1,
    C.boundary_equal ext1 ext2 sep finite ⟨q,hq,hq'⟩ C.s0Typed hh h1 h3⟩

theorem triangle_target {f g h x : A} (T : C.Triangle b f g h) :
    Restrict m C.s1 h x ↔ Restrict m C.s1 g x := by
  obtain ⟨_,hg,hh⟩ := C.triangle_typed T
  obtain ⟨w,hw,h1,h2,h3⟩ := T
  obtain ⟨q,hq,hq'⟩ := C.vertex2
  exact ⟨C.boundary_equal ext1 ext2 sep finite ⟨q,hq',hq⟩ C.s1Typed hg h3 h2,
    C.boundary_equal ext1 ext2 sep finite ⟨q,hq,hq'⟩ C.s1Typed hh h2 h3⟩

theorem triangle_exists_unique (fill : C.Fillers b) {f g : A}
    (hf : Between m C.one b f) (hg : Between m C.one b g) (hc : C.Compatible f g) :
    ∃! h, C.Triangle b f g h := by
  obtain ⟨w,⟨hw,h1,h2⟩,hu⟩ := fill.pair f g hf hg hc
  obtain ⟨h,hh,huniq⟩ := restrict_exists_unique ext1 ext2 sep finite C.e02Typed hw
  refine ⟨h,⟨w,hw,h1,h2,hh⟩,?_⟩
  rintro k ⟨v,hv,h3,h4,hk⟩
  have he := hu v ⟨hv,h3,h4⟩
  subst v
  exact huniq k hk

/-- The constant cylinder of a functor has that functor as both endpoints. -/
theorem constant_endpoints {f i : A} (hf : Between m a b f) (hi : Restrict m C.pr f i) :
    Restrict m C.s0 i f ∧ Restrict m C.s1 i f := by
  have hi' := restrict_between C.prTyped hf hi
  have hunit := restrict_unit ext1 ext2 sep finite C.unitA hf
  constructor
  · obtain ⟨g,hg,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.s0Typed hi'
    have eq := restrict_coherent ext1 ext2 C.section0 hi hg hunit
    simpa [eq] using hg
  · obtain ⟨g,hg,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.s1Typed hi'
    have eq := restrict_coherent ext1 ext2 C.section1 hi hg hunit
    simpa [eq] using hg

/-- Left unit by pullback along the collapse of the first two vertices. -/
theorem triangle_left_unit {f x i : A} (hf : Between m C.one b f)
    (hx : Restrict m C.s0 f x) (hi : Restrict m C.pr x i) : C.Triangle b i f f := by
  obtain ⟨w,hw,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.collapse0Typed hf
  have hw' := restrict_between C.collapse0Typed hf hw
  obtain ⟨g,hg,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e01Typed hw'
  have eq := agree_restrictions ext1 ext2 sep finite C.collapse00 hw hx hg hi
  have hunit := restrict_unit ext1 ext2 sep finite C.unitOne hf
  obtain ⟨u,hu,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e12Typed hw'
  obtain ⟨v,hv,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e02Typed hw'
  have eu := restrict_coherent ext1 ext2 C.collapse01 hw hu hunit
  have ev := restrict_coherent ext1 ext2 C.collapse02 hw hv hunit
  exact ⟨w,hw',eq ▸ hg,eu ▸ hu,ev ▸ hv⟩

theorem triangle_right_unit {f x i : A} (hf : Between m C.one b f)
    (hx : Restrict m C.s1 f x) (hi : Restrict m C.pr x i) : C.Triangle b f i f := by
  obtain ⟨w,hw,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.collapse1Typed hf
  have hw' := restrict_between C.collapse1Typed hf hw
  obtain ⟨g,hg,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e12Typed hw'
  have eq := agree_restrictions ext1 ext2 sep finite C.collapse12 hw hx hg hi
  have hunit := restrict_unit ext1 ext2 sep finite C.unitOne hf
  obtain ⟨u,hu,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e01Typed hw'
  obtain ⟨v,hv,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e02Typed hw'
  have eu := restrict_coherent ext1 ext2 C.collapse11 hw hu hunit
  have ev := restrict_coherent ext1 ext2 C.collapse13 hw hv hunit
  exact ⟨w,hw',eu ▸ hu,eq ▸ hg,ev ▸ hv⟩

/-- Shared edges of one three-simplex prove associativity, using only
    uniqueness of the two-simplex fillers. -/
theorem triangles_associative (fill : C.Fillers b) {f g k u v w z : A}
    (T1 : C.Triangle b f g u) (T2 : C.Triangle b g k v)
    (T3 : C.Triangle b u k w) (T4 : C.Triangle b f v z) : w = z := by
  obtain ⟨hf,hg,_⟩ := C.triangle_typed T1
  obtain ⟨_,hk,_⟩ := C.triangle_typed T2
  have hfg := C.triangle_compatible ext1 ext2 sep finite T1
  have hgk := C.triangle_compatible ext1 ext2 sep finite T2
  obtain ⟨W,t,l,hW,ht,hl,hft,hgt,hkl⟩ := fill.triple f g k hf hg hk hfg hgk
  have ht' := restrict_between C.d012Typed hW ht
  have hl' := restrict_between C.d123Typed hW hl
  obtain ⟨u',hu',_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e02Typed ht'
  obtain ⟨g',hg',_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e01Typed hl'
  have eg := agree_restrictions ext1 ext2 sep finite C.shared12 ht hl hgt hg'
  have hgl : Restrict m C.e01 l g := eg.symm ▸ hg'
  obtain ⟨v',hv',_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e02Typed hl'
  obtain ⟨u0,_,uniqU⟩ := C.triangle_exists_unique ext1 ext2 sep finite fill hf hg hfg
  obtain ⟨v0,_,uniqV⟩ := C.triangle_exists_unique ext1 ext2 sep finite fill hg hk hgk
  have eu : u' = u := (uniqU u' ⟨t,ht',hft,hgt,hu'⟩).trans (uniqU u T1).symm
  have ev : v' = v := (uniqV v' ⟨l,hl',hgl,hkl,hv'⟩).trans (uniqV v T2).symm
  have hut : Restrict m C.e02 t u := eu ▸ hu'
  have hvl : Restrict m C.e02 l v := ev ▸ hv'
  obtain ⟨r,hr,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.d023Typed hW
  obtain ⟨s,hs,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.d013Typed hW
  have hr' := restrict_between C.d023Typed hW hr
  have hs' := restrict_between C.d013Typed hW hs
  obtain ⟨uR,huR,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e01Typed hr'
  obtain ⟨kR,hkR,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e12Typed hr'
  obtain ⟨fS,hfS,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e01Typed hs'
  obtain ⟨vS,hvS,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e12Typed hs'
  obtain ⟨wR,hwR,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e02Typed hr'
  obtain ⟨zS,hzS,_⟩ := restrict_exists_unique ext1 ext2 sep finite C.e02Typed hs'
  have eUR := agree_restrictions ext1 ext2 sep finite C.shared02 ht hr hut huR
  have eKR := agree_restrictions ext1 ext2 sep finite C.shared23 hl hr hkl hkR
  have eFS := agree_restrictions ext1 ext2 sep finite C.shared01 ht hs hft hfS
  have eVS := agree_restrictions ext1 ext2 sep finite C.shared13 hl hs hvl hvS
  have eWZ := agree_restrictions ext1 ext2 sep finite C.shared03 hr hs hwR hzS
  have T3' : C.Triangle b u k wR := ⟨r,hr',eUR.symm ▸ huR,eKR.symm ▸ hkR,hwR⟩
  have T4' : C.Triangle b f v zS := ⟨s,hs',eFS.symm ▸ hfS,eVS.symm ▸ hvS,hzS⟩
  obtain ⟨hu,hk',_⟩ := C.triangle_typed T3
  obtain ⟨hf',hv,_⟩ := C.triangle_typed T4
  obtain ⟨w0,_,uniqW⟩ := C.triangle_exists_unique ext1 ext2 sep finite fill hu hk'
    (C.triangle_compatible ext1 ext2 sep finite T3)
  obtain ⟨z0,_,uniqZ⟩ := C.triangle_exists_unique ext1 ext2 sep finite fill hf' hv
    (C.triangle_compatible ext1 ext2 sep finite T4)
  exact ((uniqW w T3).trans (uniqW wR T3').symm).trans
    (eWZ.trans ((uniqZ zS T4').trans (uniqZ z T4).symm))

end CylinderGeometry
end MLEST.CompositionArithmetic.InternalCat
