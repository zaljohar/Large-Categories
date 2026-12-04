import MLEST.InternalCategoryCollections

namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- Read composition using arbitrary specified records; uniqueness of first
record decoding removes the existential choices in Comp2. -/
theorem comp_fields {f g h : A} {d e k : FunFields A}
    (hd : FunRecord m f d) (he : FunRecord m g e) (hk : FunRecord m h k)
    (hc : Comp2 m f g h) :
    d.cod = e.dom ∧ k.dom = d.dom ∧ k.cod = e.cod ∧
    PointwiseComposite m d.objMap e.objMap k.objMap ∧
    PointwiseComposite m d.arrMap e.arrMap k.arrMap := by
  obtain ⟨d',e',k',hd',_,he',_,hk',_,rest⟩ := hc
  have h1 := funRecord_unique hd hd'
  have h2 := funRecord_unique he he'
  have h3 := funRecord_unique hk hk'
  subst d'; subst e'; subst k'
  exact rest

/-- Exactness of both graph fields, not only agreement on their domains,
is needed to recover equality of the functor codes. -/
theorem functor_ext (ext1 : Ext m 1) (ext2 : Ext m 2)
    {f g : A} {d e : FunFields A}
    (hd : FunRecord m f d) (he : FunRecord m g e)
    (hl : FunLaws m d) (hk : FunLaws m e)
    (hdom : d.dom = e.dom) (hcod : d.cod = e.cod)
    (ho : ∀ x y, Graph2 m d.objMap x y ↔ Graph2 m e.objMap x y)
    (hr : ∀ x y, Graph2 m d.arrMap x y ↔ Graph2 m e.arrMap x y) : f = g := by
  obtain ⟨a,b,ha,_,hb,_,hdo,hda,_⟩ := hl
  obtain ⟨a',b',ha',_,hb',_,heo,hea,_⟩ := hk
  have eq1 : a = a' := catRecord_unique ha (hdom.symm ▸ ha')
  have eq2 : b = b' := catRecord_unique hb (hcod.symm ▸ hb')
  subst a'; subst b'
  have eq3 := graph_ext ext1 ext2 hdo heo ho
  have eq4 := graph_ext ext1 ext2 hda hea hr
  have eq : d = e := by
    cases d; cases e; simp_all
  subst e
  exact funRecord_code_unique ext1 hd he

theorem comp_unique (ext1 : Ext m 1) (ext2 : Ext m 2) {f g h k : A}
    (hc : Comp2 m f g h) (hk : Comp2 m f g k) : h = k := by
  obtain ⟨d,e,u,hd,hdL,he,heL,hu,huL,_,hdom,hcod,ho,hr⟩ := hc
  obtain ⟨d',e',v,hd',hdL',he',heL',hv,hvL,_,hdom',hcod',ho',hr'⟩ := hk
  have eq1 := funRecord_unique hd hd'
  have eq2 := funRecord_unique he he'
  subst d'; subst e'
  exact functor_ext ext1 ext2 hu hv huL hvL (hdom.trans hdom'.symm) (hcod.trans hcod'.symm)
    (fun x y => (ho x y).trans (ho' x y).symm) (fun x y => (hr x y).trans (hr' x y).symm)

theorem comp_associative (ext1 : Ext m 1) (ext2 : Ext m 2) {f g k u v w z : A}
    (h1 : Comp2 m f g u) (h2 : Comp2 m g k v)
    (h3 : Comp2 m u k w) (h4 : Comp2 m f v z) : w = z := by
  obtain ⟨df,dg,du,hf,hfL,hg,hgL,hu,huL,_,hdu,hcu,hou,hru⟩ := h1
  obtain ⟨dg',dk,dv,hg',hgL',hk,hkL,hv,hvL,_,hdv,hcv,hov,hrv⟩ := h2
  have eq := funRecord_unique hg hg'; subst dg'
  obtain ⟨du',dk',dw,hu',huL',hk',hkL',hw,hwL,_,hdw,hcw,how,hrw⟩ := h3
  have eq := funRecord_unique hu hu'; subst du'
  have eq := funRecord_unique hk hk'; subst dk'
  obtain ⟨df',dv',dz,hf',hfL',hv',hvL',hz,hzL,_,hdz,hcz,hoz,hrz⟩ := h4
  have eq := funRecord_unique hf hf'; subst df'
  have eq := funRecord_unique hv hv'; subst dv'
  apply functor_ext ext1 ext2 hw hz hwL hzL
    (hdw.trans (hdu.trans hdz.symm)) (hcw.trans (hcv.symm.trans hcz.symm))
  · intro x y
    rw [how x y,hoz x y]
    constructor
    · rintro ⟨q,hq,hkq⟩
      obtain ⟨p,hfp,hgp⟩ := (hou x q).mp hq
      exact ⟨p,hfp,(hov p y).mpr ⟨q,hgp,hkq⟩⟩
    · rintro ⟨p,hfp,hp⟩
      obtain ⟨q,hgp,hkq⟩ := (hov p y).mp hp
      exact ⟨q,(hou x q).mpr ⟨p,hfp,hgp⟩,hkq⟩
  · intro x y
    rw [hrw x y,hrz x y]
    constructor
    · rintro ⟨q,hq,hkq⟩
      obtain ⟨p,hfp,hgp⟩ := (hru x q).mp hq
      exact ⟨p,hfp,(hrv p y).mpr ⟨q,hgp,hkq⟩⟩
    · rintro ⟨p,hfp,hp⟩
      obtain ⟨q,hgp,hkq⟩ := (hrv p y).mp hp
      exact ⟨q,(hru x q).mpr ⟨p,hfp,hgp⟩,hkq⟩

/-- A canonical identity can be composed on either side with the original
functor code itself as the result. -/
theorem canonical_before (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a i f : A} {c : CatFields A} {d : FunFields A}
    (hc : CatRecord m a c) (hl : CatLaws m c)
    (hi : FunRecord m i (idFields sep finite a c))
    (hf : FunRecord m f d) (hfl : FunLaws m d) (hd : d.dom = a) : Comp2 m i f f := by
  obtain ⟨c',e,hc',hcl',he,hel,ho,hr,rest⟩ := hfl
  have eq := catRecord_unique hc (hd ▸ hc')
  subst c'
  refine ⟨idFields sep finite a c,d,d,hi,idFields_laws sep finite hc hl,hf,
    ⟨c,e,hc',hcl',he,hel,ho,hr,rest⟩,hf,⟨c,e,hc',hcl',he,hel,ho,hr,rest⟩,
    hd.symm,hd,rfl,?_,?_⟩
  · intro x y
    simp only [idFields,identity_graph]
    constructor
    · intro h; exact ⟨x,⟨(graph_endpoints ho h).1,rfl⟩,h⟩
    · rintro ⟨z,⟨_,rfl⟩,h⟩; exact h
  · intro x y
    simp only [idFields,identity_graph]
    constructor
    · intro h; exact ⟨x,⟨(graph_endpoints hr h).1,rfl⟩,h⟩
    · rintro ⟨z,⟨_,rfl⟩,h⟩; exact h

theorem canonical_after (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a i f : A} {c : CatFields A} {d : FunFields A}
    (hc : CatRecord m a c) (hl : CatLaws m c)
    (hi : FunRecord m i (idFields sep finite a c))
    (hf : FunRecord m f d) (hfl : FunLaws m d) (hd : d.cod = a) : Comp2 m f i f := by
  obtain ⟨e,c',he,hel,hc',hcl',ho,hr,rest⟩ := hfl
  have eq := catRecord_unique hc (hd ▸ hc')
  subst c'
  refine ⟨d,idFields sep finite a c,d,hf,⟨e,c,he,hel,hc',hcl',ho,hr,rest⟩,
    hi,idFields_laws sep finite hc hl,hf,⟨e,c,he,hel,hc',hcl',ho,hr,rest⟩,
    hd,rfl,hd,?_,?_⟩
  · intro x y
    simp only [idFields,identity_graph]
    constructor
    · intro h; exact ⟨y,h,⟨(graph_endpoints ho h).2,rfl⟩⟩
    · rintro ⟨z,h,⟨_,rfl⟩⟩; exact h
  · intro x y
    simp only [idFields,identity_graph]
    constructor
    · intro h; exact ⟨y,h,⟨(graph_endpoints hr h).2,rfl⟩⟩
    · rintro ⟨z,h,⟨_,rfl⟩⟩; exact h

/-- Identity recognized purely by the table and the first record.
No variable graph field is read by the identity-collection formula. -/
def UnitAt (m : Membership A) (a i : A) : Prop :=
  (∃ d, FunRecord m i d ∧ FunLaws m d ∧ d.dom = a ∧ d.cod = a) ∧
    (∀ f h, Comp2 m i f h → h = f) ∧ (∀ f h, Comp2 m f i h → h = f)

theorem canonical_unit (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a i : A} {c : CatFields A} (hc : CatRecord m a c) (hl : CatLaws m c)
    (hi : FunRecord m i (idFields sep finite a c)) : UnitAt m a i := by
  refine ⟨⟨_,hi,idFields_laws sep finite hc hl,rfl,rfl⟩,?_,?_⟩
  · intro f h hh
    have hhCopy := hh
    obtain ⟨d,e,k,hd,hdL,he,heL,hk,hkL,hm,_⟩ := hhCopy
    have eq := funRecord_unique hi hd
    subst d
    exact comp_unique ext1 ext2 hh (canonical_before sep finite hc hl hi he heL hm.symm)
  · intro f h hh
    have hhCopy := hh
    obtain ⟨d,e,k,hd,hdL,he,heL,hk,hkL,hm,_⟩ := hhCopy
    have eq := funRecord_unique hi he
    subst e
    exact comp_unique ext1 ext2 hh (canonical_after sep finite hc hl hi hd hdL hm)

theorem unit_exists_unique (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m) {a : A} (ha : Category2 m a) :
    ∃! i, UnitAt m a i := by
  obtain ⟨c,hc,hl⟩ := ha
  obtain ⟨i,hi⟩ := funRecord_exists finite (idFields sep finite a c)
  refine ⟨i,canonical_unit ext1 ext2 sep finite hc hl hi,?_⟩
  intro j hj
  obtain ⟨d,hd,hld,hdom,hcod⟩ := hj.1
  exact (hj.2.1 i j (canonical_after sep finite hc hl hi hd hld hcod))

end MLEST.CompositionArithmetic.InternalCat
