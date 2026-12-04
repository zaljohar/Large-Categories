import MLEST.InternalCylinderPairCandidate

/-! Source, target and identity preservation for the candidate filler.
    Composition preservation is a separate remaining obligation. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

namespace ConcreteCylinder
variable {c : CatFields A} {n : Nat}

theorem chart_source (P : ConcreteCylinder m c n) (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    (f x : A) (i : IntervalArrow n) (j : IntervalVertex n) :
    Graph2 m P.fields.source ((P.chart ext1 finite).arrows.label f i) ((P.chart ext1 finite).objects.label x j) ↔
      Graph2 m c.source f x ∧ edgeSource i = j := by
  change Graph2 m P.fields.source (pairLabel finite f (P.edges i)) (pairLabel finite x (P.vertices j)) ↔ _
  rw [P.presentation.src_pair finite, P.intervalPresentation.src_spec P.edgeInj]
  exact and_congr Iff.rfl ⟨fun h => P.vertexInj h,congrArg P.vertices⟩

theorem chart_target (P : ConcreteCylinder m c n) (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    (f x : A) (i : IntervalArrow n) (j : IntervalVertex n) :
    Graph2 m P.fields.target ((P.chart ext1 finite).arrows.label f i) ((P.chart ext1 finite).objects.label x j) ↔
      Graph2 m c.target f x ∧ edgeTarget i = j := by
  change Graph2 m P.fields.target (pairLabel finite f (P.edges i)) (pairLabel finite x (P.vertices j)) ↔ _
  rw [P.presentation.tgt_pair finite, P.intervalPresentation.tgt_spec P.edgeInj]
  exact and_congr Iff.rfl ⟨fun h => P.vertexInj h,congrArg P.vertices⟩

theorem chart_identity (P : ConcreteCylinder m c n) (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    (x f : A) (j : IntervalVertex n) (i : IntervalArrow n) :
    Graph2 m P.fields.ident ((P.chart ext1 finite).objects.label x j) ((P.chart ext1 finite).arrows.label f i) ↔
      Graph2 m c.ident x f ∧ edgeIdent j = i := by
  change Graph2 m P.fields.ident (pairLabel finite x (P.vertices j)) (pairLabel finite f (P.edges i)) ↔ _
  rw [P.presentation.id_pair finite, P.intervalPresentation.id_spec P.vertexInj]
  exact and_congr Iff.rfl ⟨fun h => P.edgeInj h,congrArg P.edges⟩
end ConcreteCylinder

theorem preserves_given_identity {p q : A} {d : FunFields A} {c t : CatFields A}
    (hd : FunLaws m d) (hp : d.dom = p) (hq : d.cod = q)
    (hc : CatRecord m p c) (ht : CatRecord m q t) :
    ∀ x x' i i', Graph2 m d.objMap x x' → Graph2 m c.ident x i →
      Graph2 m d.arrMap i i' → Graph2 m t.ident x' i' := by
  obtain ⟨c',t',hc',_,ht',_,_,_,_,_,hId,_⟩ := hd
  have eq := catRecord_unique hc (hp ▸ hc'); subst c'
  have eq := catRecord_unique ht (hq ▸ ht'); subst t'
  exact hId

open CylinderIndex
namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

namespace PairCandidate
variable {S : ConcreteCylinderSystem m ext1 sep finite hc hl}
variable {d e : FunFields A} {t : CatFields A} (W : S.PairCandidate d e t)

set_option maxHeartbeats 8000000 in
/-- Preservation of source by the represented candidate maps. The long edge
    uses the source of its first vertical factor; short edges use their
    original cylinder functor. -/
theorem preserves_source {b : A}
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) (htl : CatLaws m t) :
    ∀ f f' x x', Graph2 m W.arrMap f f' → Graph2 m W.objMap x x' →
      Graph2 m S.two.fields.source f x → Graph2 m t.source f' x' := by
  let P := S.two.chart ext1 finite
  let Q := S.one.chart ext1 finite
  have hd := (preserves_given_endpoints hfd hdom hcod S.one.record ht).1
  have he := (preserves_given_endpoints hgd gdom gcod S.one.record ht).1
  intro f f' x x' hf hx hs
  obtain ⟨v,i,_,rfl⟩ := (P.arrows.cover f).mp (graph_endpoints W.arrTyped hf).1
  obtain ⟨z,j,_,rfl⟩ := (P.objects.cover x).mp (graph_endpoints W.objTyped hx).1
  obtain ⟨hbase,hj⟩ := (S.two.chart_source ext1 finite v z i j).mp hs
  subst j
  rcases arrow_cover_two i with ⟨k,rfl⟩ | ⟨k,rfl⟩ | rfl
  · have ha := (W.arrLeft v k f').mp hf
    have ho := (W.objLeft z (edgeSource k) x').mp hx
    exact hd _ _ _ _ ha ho ((S.one.chart_source ext1 finite v z k (edgeSource k)).mpr ⟨hbase,rfl⟩)
  · have ha := (W.arrRight v k f').mp hf
    have ho := (W.objRight z (edgeSource k) x').mp hx
    exact he _ _ _ _ ha ho ((S.one.chart_source ext1 finite v z k (edgeSource k)).mpr ⟨hbase,rfl⟩)
  · obtain ⟨q,id,u,w,hvq,hid,hu,hw,hcomp⟩ := (W.arrLong v f').mp hf
    have eq := graph_functional hl.1 hvq hbase
    subst q
    have ho := (W.objLeft z 0 x').mp hx
    have hsrc := (hl.2.2.2.2.2.2.1 z id hid).1
    have hv := hd _ _ _ _ hu ho ((S.one.chart_source ext1 finite id z unitEdge 0).mpr ⟨hsrc,rfl⟩)
    exact ((htl.2.2.2.2.2.1 w u f' x' hcomp).1).mpr hv

set_option maxHeartbeats 8000000 in
/-- Preservation of target, using the last factor of the long edge. -/
theorem preserves_target {b : A}
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) (htl : CatLaws m t) :
    ∀ f f' x x', Graph2 m W.arrMap f f' → Graph2 m W.objMap x x' →
      Graph2 m S.two.fields.target f x → Graph2 m t.target f' x' := by
  let P := S.two.chart ext1 finite
  let Q := S.one.chart ext1 finite
  have hd := (preserves_given_endpoints hfd hdom hcod S.one.record ht).2
  have he := (preserves_given_endpoints hgd gdom gcod S.one.record ht).2
  intro f f' x x' hf hx hs
  obtain ⟨v,i,_,rfl⟩ := (P.arrows.cover f).mp (graph_endpoints W.arrTyped hf).1
  obtain ⟨z,j,_,rfl⟩ := (P.objects.cover x).mp (graph_endpoints W.objTyped hx).1
  obtain ⟨hbase,hj⟩ := (S.two.chart_target ext1 finite v z i j).mp hs
  subst j
  rcases arrow_cover_two i with ⟨k,rfl⟩ | ⟨k,rfl⟩ | rfl
  · have ha := (W.arrLeft v k f').mp hf
    have ho := (W.objLeft z (edgeTarget k) x').mp hx
    exact hd _ _ _ _ ha ho ((S.one.chart_target ext1 finite v z k (edgeTarget k)).mpr ⟨hbase,rfl⟩)
  · have ha := (W.arrRight v k f').mp hf
    have ho := (W.objRight z (edgeTarget k) x').mp hx
    exact he _ _ _ _ ha ho ((S.one.chart_target ext1 finite v z k (edgeTarget k)).mpr ⟨hbase,rfl⟩)
  · obtain ⟨q,id,u,w,hvq,hid,hu,hw,hcomp⟩ := (W.arrLong v f').mp hf
    have ho := (W.objRight z 1 x').mp hx
    have hv := he _ _ _ _ hw ho ((S.one.chart_target ext1 finite v z unitEdge 1).mpr ⟨hbase,rfl⟩)
    exact ((htl.2.2.2.2.2.1 w u f' x' hcomp).2).mpr hv

set_option maxHeartbeats 8000000 in
/-- Identity preservation uses the covering of all three vertices by the
    two old slices, including their shared vertex. -/
theorem preserves_identity {b : A}
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) :
    ∀ x x' i i', Graph2 m W.objMap x x' → Graph2 m S.two.fields.ident x i →
      Graph2 m W.arrMap i i' → Graph2 m t.ident x' i' := by
  let P := S.two.chart ext1 finite
  let Q := S.one.chart ext1 finite
  have hd := preserves_given_identity hfd hdom hcod S.one.record ht
  have he := preserves_given_identity hgd gdom gcod S.one.record ht
  intro x x' i i' hx hid hi
  obtain ⟨z,j,_,rfl⟩ := (P.objects.cover x).mp (graph_endpoints W.objTyped hx).1
  obtain ⟨v,k,_,rfl⟩ := (P.arrows.cover i).mp (graph_endpoints W.arrTyped hi).1
  obtain ⟨hbase,hk⟩ := (S.two.chart_identity ext1 finite z v j k).mp hid
  subst k
  rcases vertex_cover_two j with ⟨l,rfl⟩ | ⟨l,rfl⟩
  · have ho := (W.objLeft z l x').mp hx
    have ha := (W.arrLeft v (edgeIdent l) i').mp (by
      rw [mapEdge_ident]; exact hi)
    exact hd _ _ _ _ ho ((S.one.chart_identity ext1 finite z v l (edgeIdent l)).mpr ⟨hbase,rfl⟩) ha
  · have ho := (W.objRight z l x').mp hx
    have ha := (W.arrRight v (edgeIdent l) i').mp (by
      rw [mapEdge_ident]; exact hi)
    exact he _ _ _ _ ho ((S.one.chart_identity ext1 finite z v l (edgeIdent l)).mpr ⟨hbase,rfl⟩) ha

/-- Assemble a functor record once the remaining composition-preservation
    equation is supplied. No new axiom is introduced by this conditional lemma. -/
theorem functor_record_of_composition {b : A}
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) (htl : CatLaws m t)
    (pres : ∀ g f h g' f' h', Graph3 m S.two.fields.comp g f h →
      Graph2 m W.arrMap g g' → Graph2 m W.arrMap f f' → Graph2 m W.arrMap h h' →
      Graph3 m t.comp g' f' h') :
    ∃ w, FunRecord m w ⟨S.two.code,b,W.objMap,W.arrMap⟩ ∧
      FunLaws m ⟨S.two.code,b,W.objMap,W.arrMap⟩ := by
  obtain ⟨w,hw⟩ := funRecord_exists finite ⟨S.two.code,b,W.objMap,W.arrMap⟩
  exact ⟨w,hw,S.two.fields,t,S.two.record,S.two.laws,ht,htl,W.objTyped,W.arrTyped,
    W.preserves_source hfd hgd hdom hcod gdom gcod ht htl,
    W.preserves_target hfd hgd hdom hcod gdom gcod ht htl,
    W.preserves_identity hfd hgd hdom hcod gdom gcod ht,pres⟩

end PairCandidate
end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
