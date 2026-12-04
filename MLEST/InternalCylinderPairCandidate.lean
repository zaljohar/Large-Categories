import MLEST.InternalCylinderLongEdge

/-! Construct both exact map fields of the prospective two-simplex filler.
    All their restrictions and their long-edge equation are retained. The
    functoriality equations are separate: this theorem is NOT filler existence. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

set_option maxHeartbeats 8000000 in
/-- Glue the labelled restrictions of two represented graphs. Each extra
    tag must have its own represented base map. Agreement on the overlap is
    all that is needed to assemble the resulting exact functional graph. -/
theorem assemble_face_maps {I J K : Type} [Fintype I]
    (ext1 : Ext m 1) (finite : FirstFiniteSets m) (sep : FixedContainerComp m)
    {base dom ldom rdom cod f g : A}
    (P : LabelAxis m base dom I) (L : LabelAxis m base ldom J) (R : LabelAxis m base rdom K)
    (pt : I → A) (lt : J → A) (rt : K → A)
    (pl : ∀ x i, P.label x i = pairLabel finite x (pt i))
    (ll : ∀ x j, L.label x j = pairLabel finite x (lt j))
    (rl : ∀ x k, R.label x k = pairLabel finite x (rt k))
    (lf : J → I) (rf : K → I) (li : Function.Injective lf) (ri : Function.Injective rf)
    (hf : MapOn m f ldom cod) (hg : MapOn m g rdom cod)
    (overlap : ∀ j k, lf j = rf k → ∀ x, m 2 x base → ∀ y,
      Graph2 m f (L.label x j) y ↔ Graph2 m g (R.label x k) y)
    (extra : I → A → A → Prop)
    (extras : ∀ i, (¬ ∃ j, lf j = i) → (¬ ∃ k, rf k = i) →
      ∃ r, MapOn m r base cod ∧ ∀ x y, Graph2 m r x y ↔ extra i x y) :
    ∃ w, MapOn m w dom cod ∧
      (∀ x j y, Graph2 m w (P.label x (lf j)) y ↔ Graph2 m f (L.label x j) y) ∧
      (∀ x k y, Graph2 m w (P.label x (rf k)) y ↔ Graph2 m g (R.label x k) y) ∧
      (∀ i, (¬ ∃ j, lf j = i) → (¬ ∃ k, rf k = i) → ∀ x y,
        Graph2 m w (P.label x i) y ↔ extra i x y) := by
  classical
  have overlap_all (j k) (he : lf j = rf k) (x y : A) :
      Graph2 m f (L.label x j) y ↔ Graph2 m g (R.label x k) y := by
    by_cases hx : m 2 x base
    · exact overlap j k he x hx y
    · constructor
      · intro h
        exact False.elim (hx ((L.mem_label x j).mp (graph_endpoints hf h).1))
      · intro h
        exact False.elim (hx ((R.mem_label x k).mp (graph_endpoints hg h).1))
  have branches : ∀ i : I, ∃ r, MapOn m r base cod ∧
      (∀ j, lf j = i → ∀ x y, Graph2 m r x y ↔ Graph2 m f (L.label x j) y) ∧
      (∀ k, rf k = i → ∀ x y, Graph2 m r x y ↔ Graph2 m g (R.label x k) y) ∧
      ((¬ ∃ j, lf j = i) → (¬ ∃ k, rf k = i) → ∀ x y, Graph2 m r x y ↔ extra i x y) := by
    intro i
    by_cases hleft : ∃ j, lf j = i
    · obtain ⟨j,hj⟩ := hleft
      obtain ⟨r,hr,hs⟩ := slice_read_map ext1 finite sep L lt ll j hf
      refine ⟨r,hr,?_,?_,?_⟩
      · intro j' hj' x y
        have he := li (hj'.trans hj.symm)
        subst j'
        exact hs x y
      · intro k hk x y
        exact (hs x y).trans (overlap_all j k (hj.trans hk.symm) x y)
      · intro hno _
        exact False.elim (hno ⟨j,hj⟩)
    · by_cases hright : ∃ k, rf k = i
      · obtain ⟨k,hk⟩ := hright
        obtain ⟨r,hr,hs⟩ := slice_read_map ext1 finite sep R rt rl k hg
        refine ⟨r,hr,?_,?_,?_⟩
        · intro j hj
          exact False.elim (hleft ⟨j,hj⟩)
        · intro k' hk' x y
          have he := ri (hk'.trans hk.symm)
          subst k'
          exact hs x y
        · intro _ hno
          exact False.elim (hno ⟨k,hk⟩)
      · obtain ⟨r,hr,hs⟩ := extras i hleft hright
        refine ⟨r,hr,?_,?_,fun _ _ => hs⟩
        · intro j hj
          exact False.elim (hleft ⟨j,hj⟩)
        · intro k hk
          exact False.elim (hright ⟨k,hk⟩)
  let r : I → A := fun i => Classical.choose (branches i)
  have hspec (i : I) := Classical.choose_spec (branches i)
  obtain ⟨w,hw,hs⟩ := assemble_axis_maps ext1 finite sep P pt pl r (fun i => (hspec i).1)
  exact ⟨w,hw,
    fun x j y => (hs x (lf j) y).trans ((hspec (lf j)).2.1 j rfl x y),
    fun x k y => (hs x (rf k) y).trans ((hspec (rf k)).2.2.1 k rfl x y),
    fun i hL hR x y => (hs x i y).trans ((hspec i).2.2.2 hL hR x y)⟩

open CylinderIndex

theorem vertex_overlap_two : ∀ i j : IntervalVertex 1, e01 i = e12 j → i = 1 ∧ j = 0 := by decide

theorem arrow_overlap_two : ∀ i j : IntervalArrow 1,
    mapEdge e01 e01_mono i = mapEdge e12 e12_mono j →
    i = edgeIdent 1 ∧ j = edgeIdent 0 := by decide

theorem e01_injective : Function.Injective e01 := by decide

theorem e12_injective : Function.Injective e12 := by decide

theorem edge01_injective : Function.Injective (mapEdge e01 e01_mono) := by decide

theorem edge12_injective : Function.Injective (mapEdge e12 e12_mono) := by decide

theorem long_not_left : ¬ ∃ j, mapEdge e01 e01_mono j = long02 := by decide

theorem long_not_right : ¬ ∃ j, mapEdge e12 e12_mono j = long02 := by decide

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

/-- Exact total object and arrow maps of the candidate filler, with all
    six short-edge and long-edge equations. The remaining obligation is
    preservation of source, target, identities and composition. -/
structure PairCandidate (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    (d e : FunFields A) (t : CatFields A) where
  objMap : A
  arrMap : A
  objTyped : MapOn m objMap S.two.fields.objects t.objects
  arrTyped : MapOn m arrMap S.two.fields.arrows t.arrows
  objLeft : ∀ x i y, Graph2 m objMap ((S.two.chart ext1 finite).objects.label x (e01 i)) y ↔
    Graph2 m d.objMap ((S.one.chart ext1 finite).objects.label x i) y
  objRight : ∀ x i y, Graph2 m objMap ((S.two.chart ext1 finite).objects.label x (e12 i)) y ↔
    Graph2 m e.objMap ((S.one.chart ext1 finite).objects.label x i) y
  arrLeft : ∀ x i y, Graph2 m arrMap ((S.two.chart ext1 finite).arrows.label x (mapEdge e01 e01_mono i)) y ↔
    Graph2 m d.arrMap ((S.one.chart ext1 finite).arrows.label x i) y
  arrRight : ∀ x i y, Graph2 m arrMap ((S.two.chart ext1 finite).arrows.label x (mapEdge e12 e12_mono i)) y ↔
    Graph2 m e.arrMap ((S.one.chart ext1 finite).arrows.label x i) y
  arrLong : ∀ x y, Graph2 m arrMap ((S.two.chart ext1 finite).arrows.label x long02) y ↔
    ∃ a i v w, Graph2 m c.source x a ∧ Graph2 m c.ident a i ∧
      Graph2 m d.arrMap ((S.one.chart ext1 finite).arrows.label i unitEdge) v ∧
      Graph2 m e.arrMap ((S.one.chart ext1 finite).arrows.label x unitEdge) w ∧ Graph3 m t.comp w v y

set_option maxHeartbeats 16000000 in
theorem pair_candidate_exists (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    {b f g p : A} {d e : FunFields A} {t : CatFields A}
    (hf : FunRecord m f d) (hg : FunRecord m g e)
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) (htl : CatLaws m t)
    (h1 : Restrict m S.s1.code f p) (h0 : Restrict m S.s0.code g p) :
    Nonempty (S.PairCandidate d e t) := by
  let P := S.two.chart ext1 finite
  let Q := S.one.chart ext1 finite
  obtain ⟨ho,ha⟩ := IndexedFunctor.maps hfd hdom hcod S.one.record ht
  obtain ⟨go,ga⟩ := IndexedFunctor.maps hgd gdom gcod S.one.record ht
  have mid := S.middle_slice_agreement hf hg ⟨d,hf,hfd,hdom,hcod⟩ ⟨e,hg,hgd,gdom,gcod⟩ h1 h0
  obtain ⟨long,hlong,lspec⟩ := S.long_edge_exists hf hg hfd hgd hdom hcod gdom gcod ht htl h1 h0
  have objOverlap (i j : IntervalVertex 1) (h : e01 i = e12 j) (x : A) (hx : m 2 x c.objects) (y : A) :
      Graph2 m d.objMap (Q.objects.label x i) y ↔ Graph2 m e.objMap (Q.objects.label x j) y := by
    obtain ⟨rfl,rfl⟩ := vertex_overlap_two i j h
    exact mid.1 x hx y
  have arrOverlap (i j : IntervalArrow 1) (h : mapEdge e01 e01_mono i = mapEdge e12 e12_mono j)
      (x : A) (hx : m 2 x c.arrows) (y : A) :
      Graph2 m d.arrMap (Q.arrows.label x i) y ↔ Graph2 m e.arrMap (Q.arrows.label x j) y := by
    obtain ⟨rfl,rfl⟩ := arrow_overlap_two i j h
    exact mid.2 x hx y
  have objExtra (i : IntervalVertex 2) (hL : ¬ ∃ j, e01 j = i) (hR : ¬ ∃ j, e12 j = i) :
      ∃ r, MapOn m r c.objects t.objects ∧ ∀ x y, Graph2 m r x y ↔ False := by
    rcases vertex_cover_two i with h | h
    · exact False.elim (hL h)
    · exact False.elim (hR h)
  let Extra : IntervalArrow 2 → A → A → Prop := fun _ x y =>
    ∃ a i v w, Graph2 m c.source x a ∧ Graph2 m c.ident a i ∧
      Graph2 m d.arrMap (Q.arrows.label i unitEdge) v ∧
      Graph2 m e.arrMap (Q.arrows.label x unitEdge) w ∧ Graph3 m t.comp w v y
  obtain ⟨o,hot,ol,orr,_⟩ := assemble_face_maps ext1 finite sep P.objects Q.objects Q.objects
    S.two.vertices S.one.vertices S.one.vertices (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    e01 e12 e01_injective e12_injective ho go objOverlap (fun _ _ _ => False) objExtra
  obtain ⟨r,hrt,al,ar,ax⟩ := assemble_face_maps ext1 finite sep P.arrows Q.arrows Q.arrows
    S.two.edges S.one.edges S.one.edges (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (mapEdge e01 e01_mono) (mapEdge e12 e12_mono) edge01_injective edge12_injective ha ga arrOverlap
    Extra (fun _ _ _ => ⟨long,hlong,lspec⟩)
  exact ⟨⟨o,r,hot,hrt,ol,orr,al,ar,ax long02 long_not_left long_not_right⟩⟩

end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
