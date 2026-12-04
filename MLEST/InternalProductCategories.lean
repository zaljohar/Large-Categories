import MLEST.InternalCylinderProducts
import MLEST.InternalPairLabels

/-! Concrete category products using first-pair labels and only fixed-container
comprehension. In particular the composition graph is not postulated. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- Componentwise composition, in the category-field order (g,f,h). -/
def ProductCompRel (m : Membership A) (c d g f h : A) : Prop :=
  ∃ g₁ g₂ f₁ f₂ h₁ h₂, Pair1 m g₁ g₂ g ∧ Pair1 m f₁ f₂ f ∧
    Pair1 m h₁ h₂ h ∧ Graph3 m c g₁ f₁ h₁ ∧ Graph3 m d g₂ f₂ h₂

def productCompTest (c : A) (g f h : Term A) : Formula A :=
  .ex 10 (.conj (cTriple g f h (.var 10)) (.mem 2 (.var 10) (.par c)))

def productCompFormula (c d : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 (.ex 8 (.ex 9
    (.conj (cTriple (.var 1) (.var 2) (.var 3) (.var 0))
      (.conj (cPair (.var 4) (.var 5) (.var 1))
        (.conj (cPair (.var 6) (.var 7) (.var 2))
          (.conj (cPair (.var 8) (.var 9) (.var 3))
            (.conj (productCompTest c (.var 4) (.var 6) (.var 8))
              (productCompTest d (.var 5) (.var 7) (.var 9)))))))))))))))

set_option maxHeartbeats 16000000 in
theorem product_comp_rep (sep : FixedContainerComp m) (c d : A) :
    ∃ p, Rep m 2 p (fun z => ∃ g f h, Triple1 m g f h z ∧ ProductCompRel m c d g f h) := by
  obtain ⟨p,hp⟩ := sep (productCompFormula c d) (by
    simp [productCompFormula,productCompTest,cTriple,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨p,fun z => (hp z).trans ?_⟩
  simp [productCompFormula,productCompTest,ProductCompRel,cTriple,cPair,cSingle,cDouble,
    Formula.sat,Formula.eval,Term.eval,put,Pair1,Triple1,Singleton1,Doubleton1,Graph3,Rep]

theorem product_comp_components {c d p g f h g₁ g₂ f₁ f₂ h₁ h₂ : A}
    (hp : ∀ g f h, Graph3 m p g f h ↔ ProductCompRel m c d g f h)
    (hg : Pair1 m g₁ g₂ g) (hf : Pair1 m f₁ f₂ f) (hh : Pair1 m h₁ h₂ h) :
    Graph3 m p g f h ↔ Graph3 m c g₁ f₁ h₁ ∧ Graph3 m d g₂ f₂ h₂ := by
  constructor
  · intro hcomp
    obtain ⟨g₁',g₂',f₁',f₂',h₁',h₂',hg',hf',hh',hc,hd⟩ := (hp g f h).mp hcomp
    obtain ⟨rfl,rfl⟩ := pair_coordinates hg hg'
    obtain ⟨rfl,rfl⟩ := pair_coordinates hf hf'
    obtain ⟨rfl,rfl⟩ := pair_coordinates hh hh'
    exact ⟨hc,hd⟩
  · intro hc
    exact (hp g f h).mpr ⟨g₁,g₂,f₁,f₂,h₁,h₂,hg,hf,hh,hc.1,hc.2⟩

/-- Every composition entry in an exact category graph is typed. -/
theorem category_comp_typed {c : CatFields A} (hc : CatLaws m c) {g f h : A}
    (hcomp : Graph3 m c.comp g f h) : Composable m c g f ∧ m 2 h c.arrows := by
  obtain ⟨p,hp,hm⟩ := hcomp
  obtain ⟨g',f',h',hp',hgf,hh⟩ := hc.2.2.2.1 p hm
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hp'
  exact ⟨hgf,hh⟩

theorem category_comp_functional {c : CatFields A} (hc : CatLaws m c) {g f h k : A}
    (hh : Graph3 m c.comp g f h) (hk : Graph3 m c.comp g f k) : h = k := by
  have ht := category_comp_typed hc hh
  have kt := category_comp_typed hc hk
  obtain ⟨w,_,hu⟩ := hc.2.2.2.2.1 g f ht.1
  exact (hu h ⟨ht.2,hh⟩).trans (hu k ⟨kt.2,hk⟩).symm

/-- Exact presentation of the product; these are graph equations, not
assumed category laws. The representation of the composition *members*
is retained for no-junk in CatLaws. -/
structure ProductPresentation (m : Membership A) (c d e : CatFields A) : Prop where
  objects : Rep m 2 e.objects (ProductMember m c.objects d.objects)
  arrows : Rep m 2 e.arrows (ProductMember m c.arrows d.arrows)
  sourceMap : MapOn m e.source e.arrows e.objects
  targetMap : MapOn m e.target e.arrows e.objects
  identMap : MapOn m e.ident e.objects e.arrows
  source : ∀ x y, Graph2 m e.source x y ↔ ProductMapRel m c.source d.source x y
  target : ∀ x y, Graph2 m e.target x y ↔ ProductMapRel m c.target d.target x y
  ident : ∀ x y, Graph2 m e.ident x y ↔ ProductMapRel m c.ident d.ident x y
  comp : Rep m 2 e.comp (fun z => ∃ g f h, Triple1 m g f h z ∧ ProductCompRel m c.comp d.comp g f h)

namespace ProductPresentation
variable {c d e : CatFields A} (P : ProductPresentation m c d e)
variable (ext1 : Ext m 1) (finite : FirstFiniteSets m)

include P

include finite in
/-- Every componentwise composition entry has the exact paired graph. -/
theorem comp_spec (g f h : A) : Graph3 m e.comp g f h ↔ ProductCompRel m c.comp d.comp g f h :=
  exact_triple_graph finite P.comp g f h

theorem comp_pair (g₁ g₂ f₁ f₂ h₁ h₂ : A) :
    Graph3 m e.comp (pairLabel finite g₁ g₂) (pairLabel finite f₁ f₂) (pairLabel finite h₁ h₂) ↔
      Graph3 m c.comp g₁ f₁ h₁ ∧ Graph3 m d.comp g₂ f₂ h₂ :=
  product_comp_components (P.comp_spec finite) (pairLabel_spec finite _ _)
    (pairLabel_spec finite _ _) (pairLabel_spec finite _ _)

theorem obj_pair (x y : A) : m 2 (pairLabel finite x y) e.objects ↔ m 2 x c.objects ∧ m 2 y d.objects :=
  product_pair_mem P.objects (pairLabel_spec finite x y)

theorem arr_pair (x y : A) : m 2 (pairLabel finite x y) e.arrows ↔ m 2 x c.arrows ∧ m 2 y d.arrows :=
  product_pair_mem P.arrows (pairLabel_spec finite x y)

theorem src_pair (x y z w : A) :
    Graph2 m e.source (pairLabel finite x y) (pairLabel finite z w) ↔
      Graph2 m c.source x z ∧ Graph2 m d.source y w :=
  product_map_components P.source (pairLabel_spec finite x y) (pairLabel_spec finite z w)

theorem tgt_pair (x y z w : A) :
    Graph2 m e.target (pairLabel finite x y) (pairLabel finite z w) ↔
      Graph2 m c.target x z ∧ Graph2 m d.target y w :=
  product_map_components P.target (pairLabel_spec finite x y) (pairLabel_spec finite z w)

theorem id_pair (x y z w : A) :
    Graph2 m e.ident (pairLabel finite x y) (pairLabel finite z w) ↔
      Graph2 m c.ident x z ∧ Graph2 m d.ident y w :=
  product_map_components P.ident (pairLabel_spec finite x y) (pairLabel_spec finite z w)

include ext1

theorem decode_object {p : A} (hp : m 2 p e.objects) :
    ∃ x y, p = pairLabel finite x y ∧ m 2 x c.objects ∧ m 2 y d.objects := by
  obtain ⟨x,y,h, hx,hy⟩ := (P.objects p).mp hp
  exact ⟨x,y,pairLabel_eq ext1 finite h,hx,hy⟩

theorem decode_arrow {p : A} (hp : m 2 p e.arrows) :
    ∃ x y, p = pairLabel finite x y ∧ m 2 x c.arrows ∧ m 2 y d.arrows := by
  obtain ⟨x,y,h,hx,hy⟩ := (P.arrows p).mp hp
  exact ⟨x,y,pairLabel_eq ext1 finite h,hx,hy⟩

theorem decode_comp {g f h : A} (hc : Graph3 m e.comp g f h) :
    ∃ g₁ g₂ f₁ f₂ h₁ h₂, g = pairLabel finite g₁ g₂ ∧ f = pairLabel finite f₁ f₂ ∧
      h = pairLabel finite h₁ h₂ ∧ Graph3 m c.comp g₁ f₁ h₁ ∧ Graph3 m d.comp g₂ f₂ h₂ := by
  obtain ⟨g₁,g₂,f₁,f₂,h₁,h₂,hg,hf,hh,hc,hd⟩ := (P.comp_spec finite g f h).mp hc
  exact ⟨g₁,g₂,f₁,f₂,h₁,h₂,pairLabel_eq ext1 finite hg,pairLabel_eq ext1 finite hf,
    pairLabel_eq ext1 finite hh,hc,hd⟩

theorem composable_pair (hc : CatLaws m c) (hd : CatLaws m d) (g₁ g₂ f₁ f₂ : A) :
    Composable m e (pairLabel finite g₁ g₂) (pairLabel finite f₁ f₂) ↔
      Composable m c g₁ f₁ ∧ Composable m d g₂ f₂ := by
  constructor
  · rintro ⟨hg,hf,x,ht,hs⟩
    obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite (graph_endpoints P.targetMap ht).2
    obtain ⟨hg₁,hg₂⟩ := (P.arr_pair finite g₁ g₂).mp hg
    obtain ⟨hf₁,hf₂⟩ := (P.arr_pair finite f₁ f₂).mp hf
    obtain ⟨ht₁,ht₂⟩ := (P.tgt_pair finite f₁ f₂ x₁ x₂).mp ht
    obtain ⟨hs₁,hs₂⟩ := (P.src_pair finite g₁ g₂ x₁ x₂).mp hs
    exact ⟨⟨hg₁,hf₁,x₁,ht₁,hs₁⟩,⟨hg₂,hf₂,x₂,ht₂,hs₂⟩⟩
  · rintro ⟨⟨hg₁,hf₁,x₁,ht₁,hs₁⟩,⟨hg₂,hf₂,x₂,ht₂,hs₂⟩⟩
    exact ⟨(P.arr_pair finite g₁ g₂).mpr ⟨hg₁,hg₂⟩,(P.arr_pair finite f₁ f₂).mpr ⟨hf₁,hf₂⟩,
      pairLabel finite x₁ x₂,(P.tgt_pair finite f₁ f₂ x₁ x₂).mpr ⟨ht₁,ht₂⟩,
      (P.src_pair finite g₁ g₂ x₁ x₂).mpr ⟨hs₁,hs₂⟩⟩

include finite

/-- Category laws for the componentwise presentation. No cylinder or
composition-table hypothesis is used. -/
theorem laws (hc : CatLaws m c) (hd : CatLaws m d) : CatLaws m e := by
  have hcCopy := hc
  have hdCopy := hd
  obtain ⟨cs,ct,ci,cjunk,ctot,cends,ciends,crunit,clunit,cassoc⟩ := hcCopy
  obtain ⟨ds,dt,di,djunk,dtot,dends,diends,drunit,dlunit,dassoc⟩ := hdCopy
  refine ⟨P.sourceMap,P.targetMap,P.identMap,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨g,f,h,hp',g₁,g₂,f₁,f₂,h₁,h₂,hg,hf,hh,hc',hd'⟩ := (P.comp p).mp hp
    have eg := pairLabel_eq ext1 finite hg
    have ef := pairLabel_eq ext1 finite hf
    have eh := pairLabel_eq ext1 finite hh
    subst g; subst f; subst h
    obtain ⟨hgc,hhc⟩ := category_comp_typed hc hc'
    obtain ⟨hgd,hhd⟩ := category_comp_typed hd hd'
    exact ⟨_,_,_,hp',(P.composable_pair ext1 finite hc hd _ _ _ _).mpr ⟨hgc,hgd⟩,
      (P.arr_pair finite _ _).mpr ⟨hhc,hhd⟩⟩
  · intro g f hgf
    obtain ⟨g₁,g₂,rfl,_,_⟩ := P.decode_arrow ext1 finite hgf.1
    obtain ⟨f₁,f₂,rfl,_,_⟩ := P.decode_arrow ext1 finite hgf.2.1
    obtain ⟨hc',hd'⟩ := (P.composable_pair ext1 finite hc hd _ _ _ _).mp hgf
    obtain ⟨h₁,⟨hh₁,hc₁⟩,_⟩ := ctot g₁ f₁ hc'
    obtain ⟨h₂,⟨hh₂,hc₂⟩,_⟩ := dtot g₂ f₂ hd'
    refine ⟨pairLabel finite h₁ h₂,⟨(P.arr_pair finite _ _).mpr ⟨hh₁,hh₂⟩,
      (P.comp_pair finite _ _ _ _ _ _).mpr ⟨hc₁,hc₂⟩⟩,?_⟩
    intro k hk
    obtain ⟨k₁,k₂,rfl,_,_⟩ := P.decode_arrow ext1 finite hk.1
    obtain ⟨kc,kd⟩ := (P.comp_pair finite _ _ _ _ _ _).mp hk.2
    rw [category_comp_functional hc kc hc₁,category_comp_functional hd kd hc₂]
  · intro g f h x hh
    obtain ⟨g₁,g₂,f₁,f₂,h₁,h₂,rfl,rfl,rfl,hc',hd'⟩ := P.decode_comp ext1 finite hh
    constructor
    · constructor
      · intro hs
        obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite (graph_endpoints P.sourceMap hs).2
        obtain ⟨hc₁,hd₁⟩ := (P.src_pair finite _ _ _ _).mp hs
        exact (P.src_pair finite _ _ _ _).mpr ⟨(cends _ _ _ _ hc').1.mp hc₁,(dends _ _ _ _ hd').1.mp hd₁⟩
      · intro hs
        obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite (graph_endpoints P.sourceMap hs).2
        obtain ⟨hc₁,hd₁⟩ := (P.src_pair finite _ _ _ _).mp hs
        exact (P.src_pair finite _ _ _ _).mpr ⟨(cends _ _ _ _ hc').1.mpr hc₁,(dends _ _ _ _ hd').1.mpr hd₁⟩
    · constructor
      · intro hs
        obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite (graph_endpoints P.targetMap hs).2
        obtain ⟨hc₁,hd₁⟩ := (P.tgt_pair finite _ _ _ _).mp hs
        exact (P.tgt_pair finite _ _ _ _).mpr ⟨(cends _ _ _ _ hc').2.mp hc₁,(dends _ _ _ _ hd').2.mp hd₁⟩
      · intro hs
        obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite (graph_endpoints P.targetMap hs).2
        obtain ⟨hc₁,hd₁⟩ := (P.tgt_pair finite _ _ _ _).mp hs
        exact (P.tgt_pair finite _ _ _ _).mpr ⟨(cends _ _ _ _ hc').2.mpr hc₁,(dends _ _ _ _ hd').2.mpr hd₁⟩
  · intro x i hi
    obtain ⟨hx,hi'⟩ := graph_endpoints P.identMap hi
    obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite hx
    obtain ⟨i₁,i₂,rfl,_,_⟩ := P.decode_arrow ext1 finite hi'
    obtain ⟨hc',hd'⟩ := (P.id_pair finite _ _ _ _).mp hi
    exact ⟨(P.src_pair finite _ _ _ _).mpr ⟨(ciends _ _ hc').1,(diends _ _ hd').1⟩,
      (P.tgt_pair finite _ _ _ _).mpr ⟨(ciends _ _ hc').2,(diends _ _ hd').2⟩⟩
  · intro f x i hf hi
    obtain ⟨hf',hx⟩ := graph_endpoints P.targetMap hf
    obtain ⟨f₁,f₂,rfl,_,_⟩ := P.decode_arrow ext1 finite hf'
    obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite hx
    obtain ⟨i₁,i₂,rfl,_,_⟩ := P.decode_arrow ext1 finite (graph_endpoints P.identMap hi).2
    obtain ⟨hc',hd'⟩ := (P.tgt_pair finite _ _ _ _).mp hf
    obtain ⟨hc'',hd''⟩ := (P.id_pair finite _ _ _ _).mp hi
    exact (P.comp_pair finite _ _ _ _ _ _).mpr ⟨crunit _ _ _ hc' hc'',drunit _ _ _ hd' hd''⟩
  · intro f x i hf hi
    obtain ⟨hf',hx⟩ := graph_endpoints P.sourceMap hf
    obtain ⟨f₁,f₂,rfl,_,_⟩ := P.decode_arrow ext1 finite hf'
    obtain ⟨x₁,x₂,rfl,_,_⟩ := P.decode_object ext1 finite hx
    obtain ⟨i₁,i₂,rfl,_,_⟩ := P.decode_arrow ext1 finite (graph_endpoints P.identMap hi).2
    obtain ⟨hc',hd'⟩ := (P.src_pair finite _ _ _ _).mp hf
    obtain ⟨hc'',hd''⟩ := (P.id_pair finite _ _ _ _).mp hi
    exact (P.comp_pair finite _ _ _ _ _ _).mpr ⟨clunit _ _ _ hc' hc'',dlunit _ _ _ hd' hd''⟩
  · intro k g f u v w z h1 h2 h3 h4
    obtain ⟨g₁,g₂,f₁,f₂,u₁,u₂,rfl,rfl,rfl,hc1,hd1⟩ := P.decode_comp ext1 finite h1
    obtain ⟨k₁,k₂,g₁',g₂',v₁,v₂,rfl,hg,rfl,hc2,hd2⟩ := P.decode_comp ext1 finite h2
    obtain ⟨rfl,rfl⟩ := pairLabel_inj finite hg
    obtain ⟨k₁',k₂',u₁',u₂',w₁,w₂,hk,hu,rfl,hc3,hd3⟩ := P.decode_comp ext1 finite h3
    obtain ⟨rfl,rfl⟩ := pairLabel_inj finite hk
    obtain ⟨rfl,rfl⟩ := pairLabel_inj finite hu
    obtain ⟨v₁',v₂',f₁',f₂',z₁,z₂,hv,hf,rfl,hc4,hd4⟩ := P.decode_comp ext1 finite h4
    obtain ⟨rfl,rfl⟩ := pairLabel_inj finite hv
    obtain ⟨rfl,rfl⟩ := pairLabel_inj finite hf
    rw [cassoc _ _ _ _ _ _ _ hc1 hc2 hc3 hc4,dassoc _ _ _ _ _ _ _ hd1 hd2 hd3 hd4]

end ProductPresentation

/-- Construct all six fields and the exact paired product presentation. -/
theorem product_category_fields (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {c d : CatFields A} (hc : CatLaws m c) (hd : CatLaws m d) :
    ∃ e, ProductPresentation m c d e ∧ CatLaws m e := by
  obtain ⟨ob,hob⟩ := product_rep sep c.objects d.objects
  obtain ⟨ar,har⟩ := product_rep sep c.arrows d.arrows
  obtain ⟨s,hs,hss⟩ := product_map ext1 sep finite har hob hc.1 hd.1
  obtain ⟨t,ht,hts⟩ := product_map ext1 sep finite har hob hc.2.1 hd.2.1
  obtain ⟨i,hi,his⟩ := product_map ext1 sep finite hob har hc.2.2.1 hd.2.2.1
  obtain ⟨cmp,hcmp⟩ := product_comp_rep sep c.comp d.comp
  let e : CatFields A := ⟨ob,ar,s,t,i,cmp⟩
  have P : ProductPresentation m c d e := ⟨hob,har,hs,ht,hi,hss,hts,his,hcmp⟩
  exact ⟨e,P,P.laws ext1 finite hc hd⟩

theorem represented_category_product (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {c d : CatFields A} (hc : CatLaws m c) (hd : CatLaws m d) :
    ∃ p e, CatRecord m p e ∧ CatLaws m e ∧ ProductPresentation m c d e := by
  obtain ⟨e,P,he⟩ := product_category_fields ext1 sep finite hc hd
  obtain ⟨p,hp⟩ := catRecord_exists finite e
  exact ⟨p,e,hp,he,P⟩

end MLEST.CompositionArithmetic.InternalCat
