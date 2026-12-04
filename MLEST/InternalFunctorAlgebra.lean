import MLEST.InternalGraphAlgebra

/-! Algebra of the exact internal category and functor records.  Unlike
SetCategory.lean this module works with arbitrary CatRecord/FunRecord codes. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

 theorem triple_coordinates {p x y z a b c : A}
    (h : Triple1 m x y z p) (k : Triple1 m a b c p) : x = a ∧ y = b ∧ z = c := by
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨t,hu,hv⟩ := k
  obtain ⟨hx,he⟩ := pair_coordinates ht hv
  subst t
  exact ⟨hx,pair_coordinates hs hu⟩

theorem exists_triple (finite : FirstFiniteSets m) (x y z : A) : ∃ p, Triple1 m x y z p := by
  obtain ⟨q,hq⟩ := exists_pair finite y z
  obtain ⟨p,hp⟩ := exists_pair finite x q
  exact ⟨p,q,hq,hp⟩

theorem catRecord_unique {a : A} {d e : CatFields A}
    (h : CatRecord m a d) (k : CatRecord m a e) : d = e := by
  cases d with | mk ob ar src tgt idt cmp =>
    cases e with | mk ob' ar' src' tgt' idt' cmp' =>
      obtain ⟨p,q,r,s,h1,h2,h3,h4,h5⟩ := h
      obtain ⟨p',q',r',s',k1,k2,k3,k4,k5⟩ := k
      obtain ⟨rfl,rfl⟩ := pair_coordinates h5 k5
      obtain ⟨rfl,rfl⟩ := pair_coordinates h4 k4
      obtain ⟨rfl,rfl⟩ := pair_coordinates h3 k3
      obtain ⟨rfl,rfl⟩ := pair_coordinates h2 k2
      obtain ⟨rfl,rfl⟩ := pair_coordinates h1 k1
      rfl

theorem funRecord_unique {a : A} {d e : FunFields A}
    (h : FunRecord m a d) (k : FunRecord m a e) : d = e := by
  cases d with | mk dom cod obj arr =>
    cases e with | mk dom' cod' obj' arr' =>
      obtain ⟨p,q,h1,h2,h3⟩ := h
      obtain ⟨p',q',k1,k2,k3⟩ := k
      obtain ⟨rfl,rfl⟩ := pair_coordinates h3 k3
      obtain ⟨rfl,rfl⟩ := pair_coordinates h2 k2
      obtain ⟨rfl,rfl⟩ := pair_coordinates h1 k1
      rfl

theorem funRecord_code_unique (ext1 : Ext m 1) {a b : A} {d : FunFields A}
    (h : FunRecord m a d) (k : FunRecord m b d) : a = b := by
  obtain ⟨p,q,h1,h2,h3⟩ := h
  obtain ⟨p',q',k1,k2,k3⟩ := k
  have eq : q = q' := pair_code_unique ext1 h1 k1
  subst q'
  have eq : p = p' := pair_code_unique ext1 h2 k2
  subst p'
  exact pair_code_unique ext1 h3 k3

theorem funRecord_exists (finite : FirstFiniteSets m) (d : FunFields A) : ∃ a, FunRecord m a d := by
  obtain ⟨q,hq⟩ := exists_pair finite d.objMap d.arrMap
  obtain ⟨p,hp⟩ := exists_pair finite d.cod q
  obtain ⟨a,ha⟩ := exists_pair finite d.dom p
  exact ⟨a,p,q,hq,hp,ha⟩

theorem catRecord_exists (finite : FirstFiniteSets m) (d : CatFields A) : ∃ a, CatRecord m a d := by
  obtain ⟨s,hs⟩ := exists_pair finite d.ident d.comp
  obtain ⟨r,hr⟩ := exists_pair finite d.target s
  obtain ⟨q,hq⟩ := exists_pair finite d.source r
  obtain ⟨p,hp⟩ := exists_pair finite d.arrows q
  obtain ⟨a,ha⟩ := exists_pair finite d.objects p
  exact ⟨a,p,q,r,s,hs,hr,hq,hp,ha⟩

/-- Canonical identity fields, on the original exact record language. -/
noncomputable def idFields (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (a : A) (c : CatFields A) : FunFields A :=
  ⟨a,a,(identity sep finite ⟨c.objects⟩).val,(identity sep finite ⟨c.arrows⟩).val⟩

theorem idFields_laws (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a : A} {c : CatFields A} (hc : CatRecord m a c) (hl : CatLaws m c) :
    FunLaws m (idFields sep finite a c) := by
  refine ⟨c,c,hc,hl,hc,hl,(identity sep finite ⟨c.objects⟩).property,
    (identity sep finite ⟨c.arrows⟩).property,?_⟩
  simp only [idFields, identity_graph]
  refine ⟨?_,?_,?_,?_⟩
  · rintro f f' x x' ⟨_,rfl⟩ ⟨_,rfl⟩ h; exact h
  · rintro f f' x x' ⟨_,rfl⟩ ⟨_,rfl⟩ h; exact h
  · rintro x x' i i' ⟨_,rfl⟩ h ⟨_,rfl⟩; exact h
  · rintro g f h g' f' h' hcomp ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩; exact hcomp

/-- The original functor predicates contain exactly the represented maps,
so an identity code exists for every coded category. -/
theorem identity_functor (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a : A} (ha : Category2 m a) : ∃ i d, FunRecord m i d ∧ FunLaws m d ∧ d.dom = a ∧ d.cod = a := by
  obtain ⟨c,hc,hl⟩ := ha
  obtain ⟨i,hi⟩ := funRecord_exists finite (idFields sep finite a c)
  exact ⟨i,_,hi,idFields_laws sep finite hc hl,rfl,rfl⟩

/-- Align the middle category records before composing the represented maps. -/
theorem composite_functor (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {f g : A} {d e : FunFields A} (hd : FunRecord m f d) (hld : FunLaws m d)
    (he : FunRecord m g e) (hle : FunLaws m e) (matchEnd : d.cod = e.dom) :
    ∃ h, Comp2 m f g h := by
  obtain ⟨a,b,ha,hal,hb,hbl,doMap,daMap,ds,dt,di,dc⟩ := hld
  obtain ⟨b',c,hb',hbl',hc,hcl,eoMap,eaMap,es,et,ei,ec⟩ := hle
  have hmid : b = b' := catRecord_unique hb (matchEnd.symm ▸ hb')
  subst b'
  let o := composite sep finite (a := ⟨a.objects⟩) (b := ⟨b.objects⟩) (c := ⟨c.objects⟩)
    ⟨d.objMap,doMap⟩ ⟨e.objMap,eoMap⟩
  let r := composite sep finite (a := ⟨a.arrows⟩) (b := ⟨b.arrows⟩) (c := ⟨c.arrows⟩)
    ⟨d.arrMap,daMap⟩ ⟨e.arrMap,eaMap⟩
  have ho (x z : A) : Graph2 m o.val x z ↔ ∃ y, Graph2 m d.objMap x y ∧ Graph2 m e.objMap y z :=
    composite_graph sep finite _ _ x z
  have hr (x z : A) : Graph2 m r.val x z ↔ ∃ y, Graph2 m d.arrMap x y ∧ Graph2 m e.arrMap y z :=
    composite_graph sep finite _ _ x z
  let k : FunFields A := ⟨d.dom,e.cod,o.val,r.val⟩
  have hk : FunLaws m k := by
    refine ⟨a,c,ha,hal,hc,hcl,o.property,r.property,?_,?_,?_,?_⟩
    · intro f f' x x' hf hx hs
      obtain ⟨y,hy,hy'⟩ := (hr f f').mp hf
      obtain ⟨z,hz,hz'⟩ := (ho x x').mp hx
      exact es y f' z x' hy' hz' (ds f y x z hy hz hs)
    · intro f f' x x' hf hx ht
      obtain ⟨y,hy,hy'⟩ := (hr f f').mp hf
      obtain ⟨z,hz,hz'⟩ := (ho x x').mp hx
      exact et y f' z x' hy' hz' (dt f y x z hy hz ht)
    · intro x x' i i' hx hi hf
      obtain ⟨y,hy,hy'⟩ := (ho x x').mp hx
      obtain ⟨j,hj,hj'⟩ := (hr i i').mp hf
      exact ei y x' j i' hy' (di x y i j hy hi hj) hj'
    · intro g f h g' f' h' hc0 hg hf hh
      obtain ⟨a1,ha1,ha2⟩ := (hr g g').mp hg
      obtain ⟨b1,hb1,hb2⟩ := (hr f f').mp hf
      obtain ⟨c1,hc1,hc2⟩ := (hr h h').mp hh
      exact ec a1 b1 c1 g' f' h' (dc g f h a1 b1 c1 hc0 ha1 hb1 hc1) ha2 hb2 hc2
  obtain ⟨h,hrec⟩ := funRecord_exists finite k
  exact ⟨h,d,e,k,hd,⟨a,b,ha,hal,hb,hbl,doMap,daMap,ds,dt,di,dc⟩,
    he,⟨b,c,hb',hbl',hc,hcl,eoMap,eaMap,es,et,ei,ec⟩,hrec,hk,matchEnd,rfl,rfl,ho,hr⟩

/-- Every functor occurs as a first coordinate of the composition table.
This is needed to justify the projection; merely defining ExactTable would
not by itself show that every functor participates. -/
theorem every_functor_composes (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {f : A} (hf : Functor2 m f) : ∃ g h, Comp2 m f g h := by
  obtain ⟨d,hd,hl⟩ := hf
  have hcod : Category2 m d.cod := by
    obtain ⟨c, e, hc, hcl, he, hel, _⟩ := hl
    exact ⟨e, he, hel⟩
  obtain ⟨i,k,hi,hk,hdom,_⟩ := identity_functor sep finite hcod
  obtain ⟨h,hh⟩ := composite_functor sep finite hd hl hi hk hdom.symm
  exact ⟨i,h,hh⟩

theorem comp_first_functor {f g h : A} (hcomp : Comp2 m f g h) : Functor2 m f := by
  obtain ⟨d,e,k,hd,hl,_⟩ := hcomp
  exact ⟨d,hd,hl⟩

theorem functor_domain_category {f : A} {d : FunFields A}
    (hl : FunLaws m d) : Category2 m d.dom := by
  obtain ⟨c,e,hc,hcl,_⟩ := hl
  exact ⟨c,hc,hcl⟩

theorem functor_codomain_category {d : FunFields A} (hl : FunLaws m d) : Category2 m d.cod := by
  obtain ⟨c,e,hc,hcl,he,hel,_⟩ := hl
  exact ⟨e,he,hel⟩

end MLEST.CompositionArithmetic.InternalCat
