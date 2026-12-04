import MLEST.InternalCylinderSlices
import MLEST.InternalCylinderGluing
import Mathlib.Data.Fin.VecNotation

/-! Exact labelled-map calculus. The external indices are finite tags, not
    additional objects or membership relations of the model. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

structure LabelAxis (m : Membership A) (base carrier : A) (I : Type) where
  label : A → I → A
  injective : ∀ {x y i j}, label x i = label y j → x = y ∧ i = j
  cover : ∀ z, m 2 z carrier ↔ ∃ x i, m 2 x base ∧ z = label x i

namespace LabelAxis
variable {base a b c : A} {I J K : Type}

def GraphSpec (P : LabelAxis m base a I) (Q : LabelAxis m base b J)
    (g : A) (f : I → J) : Prop :=
  ∀ x y, Graph2 m g x y ↔ ∃ z i, m 2 z base ∧ x = P.label z i ∧ y = Q.label z (f i)

theorem mem_label (P : LabelAxis m base a I) (x : A) (i : I) :
    m 2 (P.label x i) a ↔ m 2 x base := by
  constructor
  · intro h
    obtain ⟨z,j,hz,e⟩ := (P.cover _).mp h
    exact (P.injective e).1.symm ▸ hz
  · intro h; exact (P.cover _).mpr ⟨x,i,h,rfl⟩

/-- Recover the exact whole graph, including absence of off-domain entries,
    from a specification on explicit labels and exact MapOn. -/
theorem of_pointwise (P : LabelAxis m base a I) (Q : LabelAxis m base b J)
    {g : A} (f : I → J) (hg : MapOn m g a b)
    (h : ∀ x y i j, Graph2 m g (P.label x i) (Q.label y j) ↔
      (m 2 x base ∧ x = y) ∧ f i = j) : P.GraphSpec Q g f := by
  intro x y
  constructor
  · intro hxy
    obtain ⟨hx,hy⟩ := graph_endpoints hg hxy
    obtain ⟨z,i,hz,rfl⟩ := (P.cover x).mp hx
    obtain ⟨w,j,hw,rfl⟩ := (Q.cover y).mp hy
    obtain ⟨⟨_,e⟩,ej⟩ := (h z w i j).mp hxy
    subst w; subst j
    exact ⟨z,i,hz,rfl,rfl⟩
  · rintro ⟨z,i,hz,rfl,rfl⟩
    exact (h z z i (f i)).mpr ⟨⟨hz,rfl⟩,rfl⟩

/-- A composition of exact labelled graphs is the exact graph of the
    composite index map, even outside the represented carriers. -/
theorem compose_iff (P : LabelAxis m base a I) (Q : LabelAxis m base b J)
    (R : LabelAxis m base c K) {g h : A} {f : I → J} {k : J → K}
    (hg : P.GraphSpec Q g f) (hh : Q.GraphSpec R h k) (x y : A) :
    (∃ t, Graph2 m g x t ∧ Graph2 m h t y) ↔
      ∃ z i, m 2 z base ∧ x = P.label z i ∧ y = R.label z (k (f i)) := by
  constructor
  · rintro ⟨t,ht,hy⟩
    obtain ⟨z,i,hz,hx,h1⟩ := (hg x t).mp ht
    obtain ⟨w,j,hw,h2,h3⟩ := (hh t y).mp hy
    obtain ⟨e,e'⟩ := Q.injective (h1.symm.trans h2)
    subst w; subst j
    exact ⟨z,i,hz,hx,h3⟩
  · rintro ⟨z,i,hz,hx,hy⟩
    exact ⟨Q.label z (f i),(hg _ _).mpr ⟨z,i,hz,hx,rfl⟩,
      (hh _ _).mpr ⟨z,f i,hz,rfl,hy⟩⟩

theorem graph_congr (P : LabelAxis m base a I) (Q : LabelAxis m base b J)
    {g h : A} {f k : I → J} (hg : P.GraphSpec Q g f) (hh : P.GraphSpec Q h k)
    (eq : ∀ i, f i = k i) : ∀ x y, Graph2 m g x y ↔ Graph2 m h x y := by
  intro x y
  rw [hg x y,hh x y]
  constructor <;> rintro ⟨z,i,hz,hx,hy⟩
  · exact ⟨z,i,hz,hx,by simpa [eq i] using hy⟩
  · exact ⟨z,i,hz,hx,by simpa [eq i] using hy⟩

noncomputable def product (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    {d : A} (r : I → A) (hr : Function.Injective r)
    (D : Rep m 2 d (fun y => ∃ i, r i = y))
    (P : Rep m 2 a (ProductMember m base d)) : LabelAxis m base a I where
  label x i := pairLabel finite x (r i)
  injective := by
    intro x y i j h
    obtain ⟨e,e'⟩ := pairLabel_inj finite h
    exact ⟨e,hr e'⟩
  cover := by
    intro z
    constructor
    · intro hz
      obtain ⟨x,y,hxy,hx,hy⟩ := (P z).mp hz
      obtain ⟨i,rfl⟩ := (D y).mp hy
      exact ⟨x,i,hx,pairLabel_eq ext1 finite hxy⟩
    · rintro ⟨x,i,hx,rfl⟩
      exact (product_pair_mem P (pairLabel_spec finite _ _)).mpr ⟨hx,(D _).mpr ⟨i,rfl⟩⟩

def trivial (base : A) : LabelAxis m base base Unit where
  label x _ := x
  injective := by intro x y i j h; exact ⟨h,Subsingleton.elim _ _⟩
  cover := by
    intro z
    exact ⟨fun h => ⟨z,(),h,rfl⟩,by rintro ⟨x,_,hx,rfl⟩; exact hx⟩
end LabelAxis

/-- Exact category record with two explicit label axes over a fixed base. -/
structure IndexedCategory (m : Membership A) (base : CatFields A) (I J : Type) where
  code : A
  fields : CatFields A
  record : CatRecord m code fields
  laws : CatLaws m fields
  objects : LabelAxis m base.objects fields.objects I
  arrows : LabelAxis m base.arrows fields.arrows J

namespace IndexedCategory
variable {c : CatFields A}
def trivial {a : A} (hc : CatRecord m a c) (hl : CatLaws m c) : IndexedCategory m c Unit Unit :=
  ⟨a,c,hc,hl,LabelAxis.trivial _,LabelAxis.trivial _⟩
end IndexedCategory

/-- A represented functor with exact graph equations, not an arbitrary
    external function that is assumed to have a graph code. -/
structure IndexedFunctor {c : CatFields A} {I J I' J' : Type}
    (P : IndexedCategory m c I J) (Q : IndexedCategory m c I' J')
    (fo : I → I') (fa : J → J') where
  code : A
  fields : FunFields A
  record : FunRecord m code fields
  laws : FunLaws m fields
  dom : fields.dom = P.code
  cod : fields.cod = Q.code
  objects : P.objects.GraphSpec Q.objects fields.objMap fo
  arrows : P.arrows.GraphSpec Q.arrows fields.arrMap fa

namespace IndexedFunctor
variable {c : CatFields A} {I J I' J' I'' J'' I₁ J₁ : Type}
variable {P : IndexedCategory m c I J} {Q : IndexedCategory m c I' J'}
variable {R : IndexedCategory m c I'' J''} {T : IndexedCategory m c I₁ J₁}
variable {f : I → I'} {g : J → J'} {k : I' → I''} {l : J' → J''}
variable {fo : I → I''} {fa : J → J''}

theorem between (F : IndexedFunctor P Q f g) : Between m P.code Q.code F.code :=
  ⟨_,F.record,F.laws,F.dom,F.cod⟩

/-- Identify the actual domain and codomain of the graph fields with the
    retained category records. -/
theorem maps {p q : A} {d : FunFields A} (h : FunLaws m d)
    (hd : d.dom = p) (hc : d.cod = q) {u v : CatFields A}
    (hu : CatRecord m p u) (hv : CatRecord m q v) :
    MapOn m d.objMap u.objects v.objects ∧ MapOn m d.arrMap u.arrows v.arrows := by
  obtain ⟨u',v',hu',_,hv',_,ho,ha,_⟩ := h
  have e := catRecord_unique hu (hd ▸ hu'); subst u'
  have e := catRecord_unique hv (hc ▸ hv'); subst v'
  exact ⟨ho,ha⟩

theorem of_pointwise {h : A} {d : FunFields A}
    (hr : FunRecord m h d) (hl : FunLaws m d) (hd : d.dom = P.code) (hc : d.cod = Q.code)
    (ho : ∀ x y i j, Graph2 m d.objMap (P.objects.label x i) (Q.objects.label y j) ↔
      (m 2 x c.objects ∧ x = y) ∧ f i = j)
    (ha : ∀ x y i j, Graph2 m d.arrMap (P.arrows.label x i) (Q.arrows.label y j) ↔
      (m 2 x c.arrows ∧ x = y) ∧ g i = j) : Nonempty (IndexedFunctor P Q f g) := by
  obtain ⟨hmo,hma⟩ := maps hl hd hc P.record Q.record
  exact ⟨⟨h,d,hr,hl,hd,hc,P.objects.of_pointwise Q.objects f hmo ho,
    P.arrows.of_pointwise Q.arrows g hma ha⟩⟩

theorem compose (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (F : IndexedFunctor P Q f g) (G : IndexedFunctor Q R k l) :
    ∃ H : IndexedFunctor P R (k ∘ f) (l ∘ g), Comp2 m F.code G.code H.code := by
  obtain ⟨h,hh⟩ := composite_functor sep finite F.record F.laws G.record G.laws (F.cod.trans G.dom.symm)
  have hh' := hh
  obtain ⟨d,e,v,hd,_,he,_,hv,hvl,_,hvd,hvc,ho,ha⟩ := hh'
  have eq := funRecord_unique F.record hd; subst d
  have eq := funRecord_unique G.record he; subst e
  let H : IndexedFunctor P R (k ∘ f) (l ∘ g) :=
    ⟨h,v,hv,hvl,hvd.trans F.dom,hvc.trans G.cod,
      fun x y => (ho x y).trans (P.objects.compose_iff Q.objects R.objects F.objects G.objects x y),
      fun x y => (ha x y).trans (P.arrows.compose_iff Q.arrows R.arrows F.arrows G.arrows x y)⟩
  exact ⟨H,hh⟩

/-- Exact code equality follows from equality of both finite index maps. -/
theorem code_eq (ext1 : Ext m 1) (ext2 : Ext m 2)
    (F : IndexedFunctor P R fo fa) {fo' : I → I''} {fa' : J → J''}
    (G : IndexedFunctor P R fo' fa') (eo : ∀ i, fo i = fo' i) (ea : ∀ i, fa i = fa' i) :
    F.code = G.code :=
  functor_ext ext1 ext2 F.record G.record F.laws G.laws (F.dom.trans G.dom.symm)
    (F.cod.trans G.cod.symm) (P.objects.graph_congr R.objects F.objects G.objects eo)
    (P.arrows.graph_congr R.arrows F.arrows G.arrows ea)

theorem comp_to (ext1 : Ext m 1) (ext2 : Ext m 2) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) (F : IndexedFunctor P Q f g) (G : IndexedFunctor Q R k l)
    (H : IndexedFunctor P R fo fa) (eo : ∀ i, k (f i) = fo i) (ea : ∀ i, l (g i) = fa i) :
    Comp2 m F.code G.code H.code := by
  obtain ⟨V,hV⟩ := compose sep finite F G
  have e := code_eq ext1 ext2 V H eo ea
  exact e ▸ hV

theorem face_agree (ext1 : Ext m 1) (ext2 : Ext m 2) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) (F : IndexedFunctor P Q f g) (G : IndexedFunctor Q R k l)
    {f' : I → I₁} {g' : J → J₁} {k' : I₁ → I''} {l' : J₁ → J''}
    (F' : IndexedFunctor P T f' g') (G' : IndexedFunctor T R k' l')
    (eo : ∀ i, k (f i) = k' (f' i)) (ea : ∀ i, l (g i) = l' (g' i)) :
    FaceAgree m F.code G.code F'.code G'.code := by
  obtain ⟨V,hV⟩ := compose sep finite F G
  obtain ⟨W,hW⟩ := compose sep finite F' G'
  have e := code_eq ext1 ext2 V W eo ea
  exact ⟨V.code,hV,e.symm ▸ hW⟩

/-- Identity on either kind of chart, retaining the exact graph fields. -/
theorem identity_exists (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (P : IndexedCategory m c I J) :
    ∃ F : IndexedFunctor P P id id, FunRecord m F.code (idFields sep finite P.code P.fields) := by
  obtain ⟨h,hh⟩ := funRecord_exists finite (idFields sep finite P.code P.fields)
  let v := idFields sep finite P.code P.fields
  have go : P.objects.GraphSpec P.objects v.objMap id := by
    intro x y
    rw [show Graph2 m v.objMap x y ↔ m 2 x P.fields.objects ∧ x = y from
      identity_graph sep finite ⟨P.fields.objects⟩ x y]
    constructor
    · rintro ⟨hx,rfl⟩
      obtain ⟨z,i,hz,e⟩ := (P.objects.cover x).mp hx
      exact ⟨z,i,hz,e,e⟩
    · rintro ⟨z,i,hz,e,e'⟩
      exact ⟨(P.objects.cover _).mpr ⟨z,i,hz,e⟩,e.trans e'.symm⟩
  have ga : P.arrows.GraphSpec P.arrows v.arrMap id := by
    intro x y
    rw [show Graph2 m v.arrMap x y ↔ m 2 x P.fields.arrows ∧ x = y from
      identity_graph sep finite ⟨P.fields.arrows⟩ x y]
    constructor
    · rintro ⟨hx,rfl⟩
      obtain ⟨z,i,hz,e⟩ := (P.arrows.cover x).mp hx
      exact ⟨z,i,hz,e,e⟩
    · rintro ⟨z,i,hz,e,e'⟩
      exact ⟨(P.arrows.cover _).mpr ⟨z,i,hz,e⟩,e.trans e'.symm⟩
  exact ⟨⟨h,v,hh,idFields_laws sep finite P.record P.laws,rfl,rfl,go,ga⟩,hh⟩
end IndexedFunctor

/-- The retained presentations make the choice of each cylinder consistent
    throughout all face maps. -/
structure ConcreteCylinder (m : Membership A) (c : CatFields A) (n : Nat) where
  interval : A
  intervalFields : CatFields A
  code : A
  fields : CatFields A
  vertices : IntervalVertex n → A
  edges : IntervalArrow n → A
  vertexInj : Function.Injective vertices
  edgeInj : Function.Injective edges
  intervalRecord : CatRecord m interval intervalFields
  intervalLaws : CatLaws m intervalFields
  intervalPresentation : IntervalPresentation m n vertices edges intervalFields
  record : CatRecord m code fields
  laws : CatLaws m fields
  presentation : ProductPresentation m c intervalFields fields

namespace ConcreteCylinder
variable {c : CatFields A} {n k : Nat}

theorem exists_cylinder (ext1 : Ext m 1) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) (hc : CatLaws m c) (n : Nat) : Nonempty (ConcreteCylinder m c n) := by
  obtain ⟨i,d,l,r,hl,hr,hi,hdl,Q⟩ := represented_interval_category ext1 sep finite n
  obtain ⟨p,e,hp,hel,P⟩ := represented_category_product ext1 sep finite hc hdl
  exact ⟨⟨i,d,p,e,l,r,hl,hr,hi,hdl,Q,hp,hel,P⟩⟩

noncomputable def chart (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    (P : ConcreteCylinder m c n) : IndexedCategory m c (IntervalVertex n) (IntervalArrow n) :=
  ⟨P.code,P.fields,P.record,P.laws,
    LabelAxis.product ext1 finite P.vertices P.vertexInj P.intervalPresentation.objects P.presentation.objects,
    LabelAxis.product ext1 finite P.edges P.edgeInj P.intervalPresentation.arrows P.presentation.arrows⟩

theorem map_exists (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a : A} (hc : CatRecord m a c) (hl : CatLaws m c)
    (P : ConcreteCylinder m c n) (Q : ConcreteCylinder m c k)
    (f : IntervalVertex n → IntervalVertex k) (hf : Monotone f) :
    Nonempty (IndexedFunctor (P.chart ext1 finite) (Q.chart ext1 finite) f (mapEdge f hf)) := by
  obtain ⟨h,v,hr,hL,hd,hc',ho,ha⟩ := represented_cylinder_map ext1 sep finite hc hl
    P.intervalRecord Q.intervalRecord P.record Q.record P.intervalPresentation Q.intervalPresentation
    P.vertexInj P.edgeInj Q.vertexInj Q.edgeInj P.presentation Q.presentation f hf
  exact IndexedFunctor.of_pointwise hr hL hd hc' ho ha

noncomputable def map (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a : A} (hc : CatRecord m a c) (hl : CatLaws m c)
    (P : ConcreteCylinder m c n) (Q : ConcreteCylinder m c k)
    (f : IntervalVertex n → IntervalVertex k) (hf : Monotone f) :
    IndexedFunctor (P.chart ext1 finite) (Q.chart ext1 finite) f (mapEdge f hf) :=
  Classical.choice (map_exists ext1 sep finite hc hl P Q f hf)

theorem slice_exists (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a : A} (hc : CatRecord m a c) (hl : CatLaws m c)
    (P : ConcreteCylinder m c n) (i : IntervalVertex n) :
    Nonempty (IndexedFunctor (IndexedCategory.trivial hc hl) (P.chart ext1 finite)
      (fun _ => i) (fun _ => edgeIdent i)) := by
  have hi := (P.intervalPresentation.id_spec P.vertexInj i _).mpr rfl
  obtain ⟨h,v,hr,hL,hd,hc',ho,ha⟩ := product_slice_functor ext1 sep finite hc P.record hl P.intervalLaws
    P.presentation hi
  apply IndexedFunctor.of_pointwise hr hL hd hc'
  · intro x y _ j
    change Graph2 m v.objMap x (pairLabel finite y (P.vertices j)) ↔ _
    rw [ho]
    constructor
    · rintro ⟨hx,hp⟩
      obtain ⟨e,e'⟩ := pair_coordinates hp (pairLabel_spec finite y (P.vertices j))
      exact ⟨⟨hx,e⟩,P.vertexInj e'⟩
    · rintro ⟨⟨hx,rfl⟩,rfl⟩; exact ⟨hx,pairLabel_spec finite _ _⟩
  · intro x y _ j
    change Graph2 m v.arrMap x (pairLabel finite y (P.edges j)) ↔ _
    rw [ha]
    constructor
    · rintro ⟨hx,hp⟩
      obtain ⟨e,e'⟩ := pair_coordinates hp (pairLabel_spec finite y (P.edges j))
      exact ⟨⟨hx,e⟩,P.edgeInj e'⟩
    · rintro ⟨⟨hx,rfl⟩,rfl⟩; exact ⟨hx,pairLabel_spec finite _ _⟩

theorem projection_exists (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a : A} (hc : CatRecord m a c) (hl : CatLaws m c) (P : ConcreteCylinder m c n) :
    Nonempty (IndexedFunctor (P.chart ext1 finite) (IndexedCategory.trivial hc hl)
      (fun _ => ()) (fun _ => ())) := by
  obtain ⟨h,v,hr,hL,hd,hc',ho,ha⟩ := product_projection_functor ext1 sep finite hc P.record hl
    P.intervalLaws P.presentation
  apply IndexedFunctor.of_pointwise hr hL hd hc'
  · intro x y i j
    cases j
    change Graph2 m v.objMap (pairLabel finite x (P.vertices i)) y ↔ _
    rw [ho]
    constructor
    · rintro ⟨hm,t,ht⟩
      exact ⟨⟨((product_pair_mem P.presentation.objects (pairLabel_spec finite _ _)).mp hm).1,
        (pair_coordinates (pairLabel_spec finite _ _) ht).1⟩,rfl⟩
    · rintro ⟨⟨hx,rfl⟩,_⟩
      exact ⟨(product_pair_mem P.presentation.objects (pairLabel_spec finite _ _)).mpr
        ⟨hx,(P.intervalPresentation.objects _).mpr ⟨i,rfl⟩⟩,_,pairLabel_spec finite _ _⟩
  · intro x y i j
    cases j
    change Graph2 m v.arrMap (pairLabel finite x (P.edges i)) y ↔ _
    rw [ha]
    constructor
    · rintro ⟨hm,t,ht⟩
      exact ⟨⟨((product_pair_mem P.presentation.arrows (pairLabel_spec finite _ _)).mp hm).1,
        (pair_coordinates (pairLabel_spec finite _ _) ht).1⟩,rfl⟩
    · rintro ⟨⟨hx,rfl⟩,_⟩
      exact ⟨(product_pair_mem P.presentation.arrows (pairLabel_spec finite _ _)).mpr
        ⟨hx,(P.intervalPresentation.arrows _).mpr ⟨i,rfl⟩⟩,_,pairLabel_spec finite _ _⟩
end ConcreteCylinder
end MLEST.CompositionArithmetic.InternalCat
