import MLEST.InternalCylinderFillerGraphs

/-! The long edge is computed by a fixed-container formula. The proof of
    its totality uses compatibility of the two given cylinder functors;
    no gluing or filler-existence hypothesis is used. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- The image of an arrow on the long edge, computed from the first
    cylinder's vertical identity and the second cylinder's given arrow. -/
def LongEdgeRel (m : Membership A) (src ident f g cmp x y : A) : Prop :=
  ∃ a i v w, Graph2 m src x a ∧ Graph2 m ident a i ∧
    Graph2 m f i v ∧ Graph2 m g x w ∧ Graph3 m cmp w v y

def longEdgeFormula (src ident f g cmp : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6
    (.conj (cPair (.var 1) (.var 2) (.var 0))
      (.conj (productGraphTest src (.var 1) (.var 3))
        (.conj (productGraphTest ident (.var 3) (.var 4))
          (.conj (productGraphTest f (.var 4) (.var 5))
            (.conj (productGraphTest g (.var 1) (.var 6))
              (productCompTest cmp (.var 6) (.var 5) (.var 2))))))))))))

set_option maxHeartbeats 16000000 in
theorem long_edge_rep (sep : FixedContainerComp m) (src ident f g cmp : A) :
    ∃ r, Rep m 2 r (fun p => ∃ x y, Pair1 m x y p ∧ LongEdgeRel m src ident f g cmp x y) := by
  obtain ⟨r,hr⟩ := sep (longEdgeFormula src ident f g cmp) (by
    simp [longEdgeFormula,productGraphTest,productCompTest,cTriple,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨r,fun p => (hr p).trans ?_⟩
  simp [longEdgeFormula,LongEdgeRel,productGraphTest,productCompTest,cTriple,cPair,cSingle,cDouble,
    Formula.sat,Formula.eval,Term.eval,put,Pair1,Triple1,Singleton1,Doubleton1,Graph2,Graph3,Rep]

/-- If the two represented base maps have compatible endpoints at the
    designated source identity, the computed long-edge relation is itself
    an exact represented map. -/
theorem long_edge_map (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {c t : CatFields A} (hc : CatLaws m c) (ht : CatLaws m t) {f g : A}
    (hf : MapOn m f c.arrows t.arrows) (hg : MapOn m g c.arrows t.arrows)
    (compatible : ∀ x a i v w, Graph2 m c.source x a → Graph2 m c.ident a i →
      Graph2 m f i v → Graph2 m g x w → Composable m t w v) :
    ∃ r, MapOn m r c.arrows t.arrows ∧ ∀ x y,
      Graph2 m r x y ↔ LongEdgeRel m c.source c.ident f g t.comp x y := by
  obtain ⟨r,hr⟩ := long_edge_rep sep c.source c.ident f g t.comp
  have hsrc := hc.1
  have hid := hc.2.2.1
  refine ⟨r,mapOn_of_exact_relation finite hr ?_ ?_,fun x y => exact_pair_graph finite hr x y⟩
  · rintro x y ⟨a,i,v,w,hxa,hai,hiv,hxw,hcomp⟩
    exact ⟨(graph_endpoints hsrc hxa).1,(category_comp_typed ht hcomp).2⟩
  · intro x hx
    obtain ⟨a,⟨ha,hxa⟩,_⟩ := hsrc.2 x hx
    obtain ⟨i,⟨hi,hai⟩,_⟩ := hid.2 a ha
    obtain ⟨v,⟨_,hiv⟩,_⟩ := hf.2 i hi
    obtain ⟨w,⟨_,hxw⟩,_⟩ := hg.2 x hx
    obtain ⟨y,⟨_,hcomp⟩,_⟩ := ht.2.2.2.2.1 w v (compatible x a i v w hxa hai hiv hxw)
    refine ⟨y,⟨a,i,v,w,hxa,hai,hiv,hxw,hcomp⟩,?_⟩
    rintro z ⟨a',i',v',w',hxa',hai',hiv',hxw',hcomp'⟩
    have ea := graph_functional hsrc hxa' hxa
    subst a'
    have ei := graph_functional hid hai' hai
    subst i'
    have ev := graph_functional hf hiv' hiv
    subst v'
    have ew := graph_functional hg hxw' hxw
    subst w'
    exact category_comp_functional ht hcomp' hcomp

/-- Align the category records before using endpoint preservation. -/
theorem preserves_given_endpoints {p q : A} {d : FunFields A} {c t : CatFields A}
    (hd : FunLaws m d) (hp : d.dom = p) (hq : d.cod = q)
    (hc : CatRecord m p c) (ht : CatRecord m q t) :
    (∀ f f' x x', Graph2 m d.arrMap f f' → Graph2 m d.objMap x x' →
      Graph2 m c.source f x → Graph2 m t.source f' x') ∧
    (∀ f f' x x', Graph2 m d.arrMap f f' → Graph2 m d.objMap x x' →
      Graph2 m c.target f x → Graph2 m t.target f' x') := by
  obtain ⟨c',t',hc',_,ht',_,_,_,hs,htg,_,_⟩ := hd
  have e := catRecord_unique hc (hp ▸ hc'); subst c'
  have e := catRecord_unique ht (hq ▸ ht'); subst t'
  exact ⟨hs,htg⟩

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

/-- Shared-slice compatibility is agreement on every represented object
    and arrow of the base category. The common restriction is a single
    functor code, rather than two merely pointwise related codes. -/
theorem middle_slice_agreement (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    {b f g p : A} {d e : FunFields A}
    (hf : FunRecord m f d) (hg : FunRecord m g e)
    (hfb : Between m S.one.code b f) (hgb : Between m S.one.code b g)
    (h1 : Restrict m S.s1.code f p) (h0 : Restrict m S.s0.code g p) :
    (∀ x, m 2 x c.objects → ∀ y,
      Graph2 m d.objMap ((S.one.chart ext1 finite).objects.label x 1) y ↔
      Graph2 m e.objMap ((S.one.chart ext1 finite).objects.label x 0) y) ∧
    (∀ x, m 2 x c.arrows → ∀ y,
      Graph2 m d.arrMap ((S.one.chart ext1 finite).arrows.label x (edgeIdent 1)) y ↔
      Graph2 m e.arrMap ((S.one.chart ext1 finite).arrows.label x (edgeIdent 0)) y) := by
  obtain ⟨v,hv,_,_,_⟩ := restrict_between S.s1.between hfb h1
  obtain ⟨_,_,_,hfo,hfa⟩ := comp_fields S.s1.record hf hv h1
  obtain ⟨_,_,_,hgo,hga⟩ := comp_fields S.s0.record hg hv h0
  let P := IndexedCategory.trivial hc hl
  let Q := S.one.chart ext1 finite
  constructor
  · intro x hx y
    exact (P.objects.restriction_at Q.objects S.s1.objects hfo x () hx y).symm.trans
      (P.objects.restriction_at Q.objects S.s0.objects hgo x () hx y)
  · intro x hx y
    exact (P.arrows.restriction_at Q.arrows S.s1.arrows hfa x () hx y).symm.trans
      (P.arrows.restriction_at Q.arrows S.s0.arrows hga x () hx y)

/-- The nondegenerate arrow of the one-simplex. -/
def unitEdge : IntervalArrow 1 := edge 0 1 (by decide)

set_option maxHeartbeats 8000000 in
/-- The concrete long edge exists as a represented base map. Its exact
    equation retains both original cylinder graph fields and the target
    category composition graph. This is the new branch needed for [2]. -/
theorem long_edge_exists (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    {b f g p : A} {d e : FunFields A} {t : CatFields A}
    (hf : FunRecord m f d) (hg : FunRecord m g e)
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) (htl : CatLaws m t)
    (h1 : Restrict m S.s1.code f p) (h0 : Restrict m S.s0.code g p) :
    ∃ r, MapOn m r c.arrows t.arrows ∧ ∀ x y, Graph2 m r x y ↔
      ∃ a i v w, Graph2 m c.source x a ∧ Graph2 m c.ident a i ∧
        Graph2 m d.arrMap ((S.one.chart ext1 finite).arrows.label i unitEdge) v ∧
        Graph2 m e.arrMap ((S.one.chart ext1 finite).arrows.label x unitEdge) w ∧
        Graph3 m t.comp w v y := by
  let Q := S.one.chart ext1 finite
  obtain ⟨doMap,daMap⟩ := IndexedFunctor.maps hfd hdom hcod S.one.record ht
  obtain ⟨eoMap,eaMap⟩ := IndexedFunctor.maps hgd gdom gcod S.one.record ht
  have mid := S.middle_slice_agreement hf hg ⟨d,hf,hfd,hdom,hcod⟩ ⟨e,hg,hgd,gdom,gcod⟩ h1 h0
  have pd := preserves_given_endpoints hfd hdom hcod S.one.record ht
  have pe := preserves_given_endpoints hgd gdom gcod S.one.record ht
  obtain ⟨f',hf',fspec⟩ := slice_read_map ext1 finite sep Q.arrows S.one.edges (fun _ _ => rfl) unitEdge daMap
  obtain ⟨g',hg',gspec⟩ := slice_read_map ext1 finite sep Q.arrows S.one.edges (fun _ _ => rfl) unitEdge eaMap
  have compatible (x a i v w : A) (hxa : Graph2 m c.source x a) (hai : Graph2 m c.ident a i)
      (hiv : Graph2 m f' i v) (hxw : Graph2 m g' x w) : Composable m t w v := by
    have ha := (graph_endpoints hl.1 hxa).2
    have hidTarget := (hl.2.2.2.2.2.2.1 a i hai).2
    have it : Graph2 m S.one.fields.target (Q.arrows.label i unitEdge) (Q.objects.label a 1) :=
      (S.one.presentation.tgt_pair finite i (S.one.edges unitEdge) a (S.one.vertices 1)).mpr
        ⟨hidTarget,(S.one.intervalPresentation.tgt_spec S.one.edgeInj unitEdge _).mpr rfl⟩
    have xs : Graph2 m S.one.fields.source (Q.arrows.label x unitEdge) (Q.objects.label a 0) :=
      (S.one.presentation.src_pair finite x (S.one.edges unitEdge) a (S.one.vertices 0)).mpr
        ⟨hxa,(S.one.intervalPresentation.src_spec S.one.edgeInj unitEdge _).mpr rfl⟩
    obtain ⟨z,⟨_,hdz⟩,_⟩ := doMap.2 _ ((Q.objects.mem_label a 1).mpr ha)
    have hez := (mid.1 a ha z).mp hdz
    have hv := (fspec i v).mp hiv
    have hw := (gspec x w).mp hxw
    exact ⟨(graph_endpoints eaMap hw).2,(graph_endpoints daMap hv).2,z,
      pd.2 _ _ _ _ hv hdz it,pe.1 _ _ _ _ hw hez xs⟩
  obtain ⟨r,hr,rspec⟩ := long_edge_map sep finite hl htl hf' hg' compatible
  refine ⟨r,hr,?_⟩
  intro x y
  rw [rspec x y]
  simpa only [LongEdgeRel,fspec,gspec,Q]

end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
