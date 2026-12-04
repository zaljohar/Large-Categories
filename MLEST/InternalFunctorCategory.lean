import MLEST.InternalCylinderGluing

/-! Internal functor category from finite cylinder geometry and gluing.
This module is deliberately conditional on concrete cylinder construction,
not a new axiom in ExpandedTheory and not a model-existence theorem. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

namespace CylinderGeometry
variable {a b : A} (C : CylinderGeometry m a)

/-- An internal functor category with exact functors as objects and exact
    cylinder-coded transformations as arrows. Its graphs are represented
    at membership 2. The code does not include an evaluation functor. -/
def HasFunctorCategory (b : A) : Prop :=
  ∃ K d, CatRecord m K d ∧ CatLaws m d ∧
    Rep m 2 d.objects (Between m a b) ∧ Rep m 2 d.arrows (Between m C.one b) ∧
    (∀ x y, Graph2 m d.source x y ↔ Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s0 x y) ∧
    (∀ x y, Graph2 m d.target x y ↔ Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s1 x y) ∧
    (∀ x y, Graph2 m d.ident x y ↔ Between m a b x ∧ Between m C.one b y ∧ Restrict m C.pr x y) ∧
    (∀ g f h, Graph3 m d.comp g f h ↔ C.Triangle b f g h)

variable (ext1 : Ext m 1) (ext2 : Ext m 2) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)

/-- Exactness of the filler collection and typing of the face maps let us
    remove all redundant membership guards from the vertical query. -/
theorem vertical_iff {ar fillers : A} (ha : Rep m 2 ar (Between m C.one b))
    (hf : Rep m 2 fillers (Between m C.two b)) (g f h : A) :
    Vertical m ar fillers C.e01 C.e12 C.e02 g f h ↔ C.Triangle b f g h := by
  constructor
  · rintro ⟨_,_,_,w,hw,h1,h2,h3⟩
    exact ⟨w,(hf w).mp hw,h1,h2,h3⟩
  · intro T
    obtain ⟨h1,h2,h3⟩ := C.triangle_typed T
    obtain ⟨w,hw,h4,h5,h6⟩ := T
    exact ⟨(ha g).mpr h2,(ha f).mpr h1,(ha h).mpr h3,w,(hf w).mpr hw,h4,h5,h6⟩

include ext1 ext2 sep finite in
set_option maxHeartbeats 8000000 in
theorem functor_category (table : HasCompositionTable m) (fill : C.Fillers b) :
    C.HasFunctorCategory b := by
  obtain ⟨Γ,hΓ⟩ := table
  obtain ⟨allF,hall⟩ := functors_rep sep finite hΓ
  obtain ⟨ob,hob⟩ := between_rep sep hall a b
  obtain ⟨ar,har⟩ := between_rep sep hall C.one b
  obtain ⟨fil,hfil⟩ := between_rep sep hall C.two b
  obtain ⟨src,hs⟩ := restriction_rep sep finite hΓ ar ob C.s0
  obtain ⟨tgt,ht⟩ := restriction_rep sep finite hΓ ar ob C.s1
  obtain ⟨idt,hi⟩ := restriction_rep sep finite hΓ ob ar C.pr
  obtain ⟨cmp,hc⟩ := vertical_rep sep finite hΓ ar fil C.e01 C.e12 C.e02
  have sSpec (x y : A) : Graph2 m src x y ↔
      Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s0 x y := by
    rw [exact_pair_graph finite hs x y]
    exact and_congr (har x) (and_congr (hob y) Iff.rfl)
  have tSpec (x y : A) : Graph2 m tgt x y ↔
      Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s1 x y := by
    rw [exact_pair_graph finite ht x y]
    exact and_congr (har x) (and_congr (hob y) Iff.rfl)
  have iSpec (x y : A) : Graph2 m idt x y ↔
      Between m a b x ∧ Between m C.one b y ∧ Restrict m C.pr x y := by
    rw [exact_pair_graph finite hi x y]
    exact and_congr (hob x) (and_congr (har y) Iff.rfl)
  have cSpec (g f h : A) : Graph3 m cmp g f h ↔ C.Triangle b f g h :=
    (exact_triple_graph finite hc g f h).trans (C.vertical_iff har hfil g f h)
  let d : CatFields A := ⟨ob,ar,src,tgt,idt,cmp⟩
  have composable (g f : A) : Composable m d g f ↔
      Between m C.one b g ∧ Between m C.one b f ∧ C.Compatible f g := by
    constructor
    · rintro ⟨hg,hf,x,hx,hy⟩
      exact ⟨(har g).mp hg,(har f).mp hf,x,((tSpec f x).mp hx).2.2,((sSpec g x).mp hy).2.2⟩
    · rintro ⟨hg,hf,x,hx,hy⟩
      have hxb := restrict_between C.s1Typed hf hx
      exact ⟨(har g).mpr hg,(har f).mpr hf,x,(tSpec f x).mpr ⟨hf,hxb,hx⟩,
        (sSpec g x).mpr ⟨hg,hxb,hy⟩⟩
  have laws : CatLaws m d := by
    refine ⟨restriction_map ext1 ext2 sep finite C.s0Typed har hob hs,
      restriction_map ext1 ext2 sep finite C.s1Typed har hob ht,
      restriction_map ext1 ext2 sep finite C.prTyped hob har hi,?_,?_,?_,?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨g,f,h,hp',hv⟩ := (hc p).mp hp
      have T := (C.vertical_iff har hfil g f h).mp hv
      obtain ⟨hf,hg,hh⟩ := C.triangle_typed T
      exact ⟨g,f,h,hp',(composable g f).mpr ⟨hg,hf,C.triangle_compatible ext1 ext2 sep finite T⟩,
        (har h).mpr hh⟩
    · intro g f hg
      obtain ⟨hg,hf,hfg⟩ := (composable g f).mp hg
      obtain ⟨h,hT,huniq⟩ := C.triangle_exists_unique ext1 ext2 sep finite fill hf hg hfg
      refine ⟨h,⟨(har h).mpr (C.triangle_typed hT).2.2,(cSpec g f h).mpr hT⟩,?_⟩
      intro k hk
      exact huniq k ((cSpec g f k).mp hk.2)
    · intro g f h x hc'
      have T := (cSpec g f h).mp hc'
      obtain ⟨hf,hg,hh⟩ := C.triangle_typed T
      have hsrc := C.triangle_source ext1 ext2 sep finite (x := x) T
      have htgt := C.triangle_target ext1 ext2 sep finite (x := x) T
      constructor
      · rw [sSpec h x,sSpec f x]
        exact ⟨fun h' => ⟨hf,h'.2.1,hsrc.mp h'.2.2⟩,fun h' => ⟨hh,h'.2.1,hsrc.mpr h'.2.2⟩⟩
      · rw [tSpec h x,tSpec g x]
        exact ⟨fun h' => ⟨hg,h'.2.1,htgt.mp h'.2.2⟩,fun h' => ⟨hh,h'.2.1,htgt.mpr h'.2.2⟩⟩
    · intro x i hi'
      obtain ⟨hx,h_i,hi'⟩ := (iSpec x i).mp hi'
      obtain ⟨h0,h1⟩ := C.constant_endpoints ext1 ext2 sep finite hx hi'
      exact ⟨(sSpec i x).mpr ⟨h_i,hx,h0⟩,(tSpec i x).mpr ⟨h_i,hx,h1⟩⟩
    · intro f x i hf hi'
      obtain ⟨hf,_,hx⟩ := (tSpec f x).mp hf
      obtain ⟨_,_,hi'⟩ := (iSpec x i).mp hi'
      exact (cSpec i f f).mpr (C.triangle_right_unit ext1 ext2 sep finite hf hx hi')
    · intro f x i hf hi'
      obtain ⟨hf,_,hx⟩ := (sSpec f x).mp hf
      obtain ⟨_,_,hi'⟩ := (iSpec x i).mp hi'
      exact (cSpec f i f).mpr (C.triangle_left_unit ext1 ext2 sep finite hf hx hi')
    · intro k g f u v w z h1 h2 h3 h4
      exact C.triangles_associative ext1 ext2 sep finite fill ((cSpec g f u).mp h1)
        ((cSpec k g v).mp h2) ((cSpec k u w).mp h3) ((cSpec v f z).mp h4)
  obtain ⟨K,hK⟩ := catRecord_exists finite d
  exact ⟨K,d,hK,laws,hob,har,sSpec,tSpec,iSpec,cSpec⟩

end CylinderGeometry

/-- The actual outstanding geometric obligation, not an axiom silently
    added to MLEST. It requires concrete cylinders for every source, with
    fillers for every target category. -/
def HasCylinderGeometry (m : Membership A) : Prop :=
  ∀ a, Category2 m a → ∃ C : CylinderGeometry m a, ∀ b, Category2 m b → C.Fillers b

/-- Consequence of the cylinder construction. This is an explicitly
    conditional endpoint until HasCylinderGeometry is proved. -/
theorem all_internal_functor_categories (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m) (table : HasCompositionTable m)
    (geometry : HasCylinderGeometry m) :
    ∀ a b, Category2 m a → Category2 m b → ∃ C : CylinderGeometry m a, C.HasFunctorCategory b := by
  intro a b ha hb
  obtain ⟨C,hC⟩ := geometry a ha
  exact ⟨C,C.functor_category ext1 ext2 sep finite table (hC b hb)⟩

/-- In particular, the same construction works with Cat2 itself as both
    source and target. No evaluation or uniform global choice of cylinders
    is part of the conclusion. -/
theorem internal_cat_endofunctor_category (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m) (table : HasCompositionTable m)
    (geometry : HasCylinderGeometry m) :
    ∃ (a : A) (d : CatFields A) (C : CylinderGeometry m a), CatRecord m a d ∧ CatLaws m d ∧
      Rep m 2 d.objects (Category2 m) ∧ Rep m 2 d.arrows (Functor2 m) ∧
      m 2 a d.objects ∧ C.HasFunctorCategory a := by
  obtain ⟨a,d,hr,hl,ho,ha,hs⟩ := internal_cat ext1 ext2 sep finite table
  have hcat : Category2 m a := ⟨d,hr,hl⟩
  obtain ⟨C,hC⟩ := all_internal_functor_categories ext1 ext2 sep finite table geometry a a hcat hcat
  exact ⟨a,d,C,hr,hl,ho,ha,hs,hC⟩

end MLEST.CompositionArithmetic.InternalCat
