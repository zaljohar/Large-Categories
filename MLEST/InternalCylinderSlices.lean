import MLEST.InternalProductFunctors

/-! Projections and slices are explicit represented maps, not external maps
postulated to have second-extension graphs. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

def ProjectionRel (m : Membership A) (dom x y : A) : Prop :=
  m 2 x dom ∧ ∃ t, Pair1 m y t x

def projectionFormula (dom : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.conj (cPair (.var 1) (.var 2) (.var 0))
    (.conj (.mem 2 (.var 1) (.par dom)) (cPair (.var 2) (.var 3) (.var 1))))))

theorem projection_rep (sep : FixedContainerComp m) (dom : A) :
    ∃ g, Rep m 2 g (fun p => ∃ x y, Pair1 m x y p ∧ ProjectionRel m dom x y) := by
  obtain ⟨g,hg⟩ := sep (projectionFormula dom) (by
    simp [projectionFormula,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨g,fun p => (hg p).trans ?_⟩
  simp [projectionFormula,ProjectionRel,cPair,cSingle,cDouble,Formula.sat,Formula.eval,Term.eval,
    put,Pair1,Singleton1,Doubleton1,Rep]

theorem projection_map (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {dom a b : A} (hd : Rep m 2 dom (ProductMember m a b)) :
    ∃ g, MapOn m g dom a ∧ ∀ x y, Graph2 m g x y ↔ ProjectionRel m dom x y := by
  obtain ⟨g,hg⟩ := projection_rep sep dom
  have hs (x y : A) := exact_pair_graph finite hg x y
  refine ⟨g,⟨?_,?_⟩,hs⟩
  · intro p hp
    obtain ⟨x,y,hp',hx,t,ht⟩ := (hg p).mp hp
    exact ⟨x,y,hp',hx,((product_pair_mem hd ht).mp hx).1⟩
  · intro x hx
    obtain ⟨y,t,hp,hy,_⟩ := (hd x).mp hx
    refine ⟨y,⟨hy,(hs x y).mpr ⟨hx,t,hp⟩⟩,?_⟩
    intro z hz
    obtain ⟨_,v,hv⟩ := (hs x z).mp hz.2
    exact (pair_coordinates hv hp).1

theorem projection_pair (finite : FirstFiniteSets m) {g dom x y z : A}
    (hg : ∀ x y, Graph2 m g x y ↔ ProjectionRel m dom x y) :
    Graph2 m g (pairLabel finite x y) z ↔ m 2 (pairLabel finite x y) dom ∧ x = z := by
  rw [hg]
  constructor
  · rintro ⟨h,t,ht⟩
    exact ⟨h,(pair_coordinates (pairLabel_spec finite x y) ht).1⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h,y,pairLabel_spec finite x y⟩

def SliceRel (m : Membership A) (dom t x y : A) : Prop := m 2 x dom ∧ Pair1 m x t y

def sliceFormula (dom t : A) : Formula A :=
  .ex 1 (.ex 2 (.conj (cPair (.var 1) (.var 2) (.var 0))
    (.conj (.mem 2 (.var 1) (.par dom)) (cPair (.var 1) (.par t) (.var 2)))))

theorem slice_rep (sep : FixedContainerComp m) (dom t : A) :
    ∃ g, Rep m 2 g (fun p => ∃ x y, Pair1 m x y p ∧ SliceRel m dom t x y) := by
  obtain ⟨g,hg⟩ := sep (sliceFormula dom t) (by
    simp [sliceFormula,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨g,fun p => (hg p).trans ?_⟩
  simp [sliceFormula,SliceRel,cPair,cSingle,cDouble,Formula.sat,Formula.eval,Term.eval,
    put,Pair1,Singleton1,Doubleton1,Rep]

theorem slice_map (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a b dom t : A} (hd : Rep m 2 dom (ProductMember m a b)) (ht : m 2 t b) :
    ∃ g, MapOn m g a dom ∧ ∀ x y, Graph2 m g x y ↔ SliceRel m a t x y := by
  obtain ⟨g,hg⟩ := slice_rep sep a t
  have hs (x y : A) := exact_pair_graph finite hg x y
  refine ⟨g,⟨?_,?_⟩,hs⟩
  · intro p hp
    obtain ⟨x,y,hp',hx,hy⟩ := (hg p).mp hp
    exact ⟨x,y,hp',hx,(product_pair_mem hd hy).mpr ⟨hx,ht⟩⟩
  · intro x hx
    let y := pairLabel finite x t
    have hp : Pair1 m x t y := pairLabel_spec finite x t
    refine ⟨y,⟨(product_pair_mem hd hp).mpr ⟨hx,ht⟩,(hs x y).mpr ⟨hx,hp⟩⟩,?_⟩
    intro z hz
    exact pair_code_unique ext1 ((hs x z).mp hz.2).2 hp

/-- The represented projection from the concrete product to the first factor. -/
theorem product_projection_functor (ext1 : Ext m 1) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) {a p : A} {c d e : CatFields A}
    (hc : CatRecord m a c) (he : CatRecord m p e) (hcl : CatLaws m c) (hdl : CatLaws m d)
    (P : ProductPresentation m c d e) :
    ∃ (f : A) (v : FunFields A), FunRecord m f v ∧ FunLaws m v ∧ v.dom = p ∧ v.cod = a ∧
      (∀ x y, Graph2 m v.objMap x y ↔ ProjectionRel m e.objects x y) ∧
      (∀ x y, Graph2 m v.arrMap x y ↔ ProjectionRel m e.arrows x y) := by
  obtain ⟨o,ho,hos⟩ := projection_map sep finite P.objects
  obtain ⟨r,hr,hrs⟩ := projection_map sep finite P.arrows
  let v : FunFields A := ⟨p,a,o,r⟩
  have hL : FunLaws m v := by
    refine ⟨e,c,he,P.laws ext1 finite hcl hdl,hc,hcl,ho,hr,?_,?_,?_,?_⟩
    · intro f f' x x' hf hx hs
      obtain ⟨hf',t,ht⟩ := (hrs f f').mp hf
      obtain ⟨hx',u,hu⟩ := (hos x x').mp hx
      exact ((product_map_components P.source ht hu).mp hs).1
    · intro f f' x x' hf hx ht
      obtain ⟨hf',t,hp⟩ := (hrs f f').mp hf
      obtain ⟨hx',u,hq⟩ := (hos x x').mp hx
      exact ((product_map_components P.target hp hq).mp ht).1
    · intro x x' i i' hx hi hii
      obtain ⟨hx',t,hp⟩ := (hos x x').mp hx
      obtain ⟨hi',u,hq⟩ := (hrs i i').mp hii
      exact ((product_map_components P.ident hp hq).mp hi).1
    · intro g f h g' f' h' hc hg hf hh
      obtain ⟨_,u,hu⟩ := (hrs g g').mp hg
      obtain ⟨_,v,hv⟩ := (hrs f f').mp hf
      obtain ⟨_,w,hw⟩ := (hrs h h').mp hh
      exact ((product_comp_components (P.comp_spec finite) hu hv hw).mp hc).1
  obtain ⟨f,hf⟩ := funRecord_exists finite v
  exact ⟨f,v,hf,hL,rfl,rfl,hos,hrs⟩

/-- A slice at any chosen vertex of the second factor, using its identity
arrow as the constant arrow component. -/
theorem product_slice_functor (ext1 : Ext m 1) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) {a p t i : A} {c d e : CatFields A}
    (hc : CatRecord m a c) (he : CatRecord m p e) (hcl : CatLaws m c) (hdl : CatLaws m d)
    (P : ProductPresentation m c d e) (hi : Graph2 m d.ident t i) :
    ∃ (f : A) (v : FunFields A), FunRecord m f v ∧ FunLaws m v ∧ v.dom = a ∧ v.cod = p ∧
      (∀ x y, Graph2 m v.objMap x y ↔ SliceRel m c.objects t x y) ∧
      (∀ x y, Graph2 m v.arrMap x y ↔ SliceRel m c.arrows i x y) := by
  have hdlCopy := hdl
  obtain ⟨ds,dt,di,_,_,_,ends,unit,_,_⟩ := hdlCopy
  obtain ⟨ht,him⟩ := graph_endpoints di hi
  obtain ⟨his,hit⟩ := ends t i hi
  have hcomp : Graph3 m d.comp i i i := unit i t i hit hi
  obtain ⟨o,ho,hos⟩ := slice_map ext1 sep finite P.objects ht
  obtain ⟨r,hr,hrs⟩ := slice_map ext1 sep finite P.arrows him
  let v : FunFields A := ⟨a,p,o,r⟩
  have hL : FunLaws m v := by
    refine ⟨c,e,hc,hcl,he,P.laws ext1 finite hcl hdl,ho,hr,?_,?_,?_,?_⟩
    · intro f f' x x' hf hx hs
      exact (product_map_components P.source ((hrs f f').mp hf).2 ((hos x x').mp hx).2).mpr ⟨hs,his⟩
    · intro f f' x x' hf hx ht
      exact (product_map_components P.target ((hrs f f').mp hf).2 ((hos x x').mp hx).2).mpr ⟨ht,hit⟩
    · intro x x' j j' hx hj hja
      exact (product_map_components P.ident ((hos x x').mp hx).2 ((hrs j j').mp hja).2).mpr ⟨hj,hi⟩
    · intro g f h g' f' h' hc hg hf hh
      exact (product_comp_components (P.comp_spec finite) ((hrs g g').mp hg).2
        ((hrs f f').mp hf).2 ((hrs h h').mp hh).2).mpr ⟨hc,hcomp⟩
  obtain ⟨f,hf⟩ := funRecord_exists finite v
  exact ⟨f,v,hf,hL,rfl,rfl,hos,hrs⟩

/-- The pointwise section equation needed to identify projection after
slice with the identity functor on the first factor. -/
theorem slice_projection_pointwise (finite : FirstFiniteSets m) {a b dom t s p : A}
    (hd : Rep m 2 dom (ProductMember m a b)) (ht : m 2 t b)
    (hs : ∀ x y, Graph2 m s x y ↔ SliceRel m a t x y)
    (hp : ∀ x y, Graph2 m p x y ↔ ProjectionRel m dom x y) (x z : A) :
    (∃ y, Graph2 m s x y ∧ Graph2 m p y z) ↔ m 2 x a ∧ x = z := by
  constructor
  · rintro ⟨y,h1,h2⟩
    obtain ⟨hx,hxy⟩ := (hs x y).mp h1
    obtain ⟨_,u,hzu⟩ := (hp y z).mp h2
    exact ⟨hx,(pair_coordinates hxy hzu).1⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨y,hy⟩ := exists_pair finite x t
    exact ⟨y,(hs x y).mpr ⟨hx,hy⟩,(hp y x).mpr ⟨(product_pair_mem hd hy).mpr ⟨hx,ht⟩,t,hy⟩⟩

/-- The section equation as an actual entry of the exact functor-composition
relation, not merely an equality of external functions. -/
theorem projection_after_slice (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a p s q i t j : A} {c d e : CatFields A} {sf pf : FunFields A}
    (hc : CatRecord m a c) (hcl : CatLaws m c) (P : ProductPresentation m c d e)
    (ht : m 2 t d.objects) (hj : m 2 j d.arrows)
    (hs : FunRecord m s sf) (hsl : FunLaws m sf) (hsd : sf.dom = a) (hsc : sf.cod = p)
    (hq : FunRecord m q pf) (hql : FunLaws m pf) (hqd : pf.dom = p) (hqc : pf.cod = a)
    (hi : FunRecord m i (idFields sep finite a c))
    (hso : ∀ x y, Graph2 m sf.objMap x y ↔ SliceRel m c.objects t x y)
    (hsr : ∀ x y, Graph2 m sf.arrMap x y ↔ SliceRel m c.arrows j x y)
    (hqo : ∀ x y, Graph2 m pf.objMap x y ↔ ProjectionRel m e.objects x y)
    (hqr : ∀ x y, Graph2 m pf.arrMap x y ↔ ProjectionRel m e.arrows x y) :
    Comp2 m s q i := by
  refine ⟨sf,pf,idFields sep finite a c,hs,hsl,hq,hql,hi,
    idFields_laws sep finite hc hcl,hsc.trans hqd.symm,hsd.symm,hqc.symm,?_,?_⟩
  · intro x z
    exact (identity_graph sep finite ⟨c.objects⟩ x z).trans
      (slice_projection_pointwise finite P.objects ht hso hqo x z).symm
  · intro x z
    exact (identity_graph sep finite ⟨c.arrows⟩ x z).trans
      (slice_projection_pointwise finite P.arrows hj hsr hqr x z).symm

end MLEST.CompositionArithmetic.InternalCat
