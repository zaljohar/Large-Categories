import MLEST.InternalCylinderTripleCandidate

/-! All category laws for the three-face candidate. The only missing triangle
is 023; its equation follows from the other three triangles and associativity. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}
open CylinderIndex

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}
namespace TripleCandidate
variable {S : ConcreteCylinderSystem m ext1 sep finite hc hl}
variable {b f g k : A} {F : S.TripleFaces b f g k} {t : CatFields A} (W : S.TripleCandidate F t)

set_option maxHeartbeats 8000000 in
theorem preserves_source (ht : CatRecord m b t) :
    ∀ f f' x x', Graph2 m W.arrMap f f' → Graph2 m W.objMap x x' →
      Graph2 m S.three.fields.source f x → Graph2 m t.source f' x' := by
  let P := S.three.chart ext1 finite
  intro f f' x x' hf hx hs
  obtain ⟨v,i,_,rfl⟩ := (P.arrows.cover f).mp (graph_endpoints W.arrTyped hf).1
  obtain ⟨z,j,_,rfl⟩ := (P.objects.cover x).mp (graph_endpoints W.objTyped hx).1
  obtain ⟨hbase,hj⟩ := (S.three.chart_source ext1 finite v z i j).mp hs
  subst j
  obtain ⟨p,r,rfl⟩ := triple_arrow_cover i
  have ha := (W.arrFace p v r f').mp hf
  have ho := (W.objFace p z (edgeSource r) x').mp hx
  exact (preserves_given_endpoints (F.laws p) (F.dom p) (F.cod p) S.two.record ht).1 _ _ _ _ ha ho
    ((S.two.chart_source ext1 finite v z r (edgeSource r)).mpr ⟨hbase,rfl⟩)

set_option maxHeartbeats 8000000 in
theorem preserves_target (ht : CatRecord m b t) :
    ∀ f f' x x', Graph2 m W.arrMap f f' → Graph2 m W.objMap x x' →
      Graph2 m S.three.fields.target f x → Graph2 m t.target f' x' := by
  let P := S.three.chart ext1 finite
  intro f f' x x' hf hx hs
  obtain ⟨v,i,_,rfl⟩ := (P.arrows.cover f).mp (graph_endpoints W.arrTyped hf).1
  obtain ⟨z,j,_,rfl⟩ := (P.objects.cover x).mp (graph_endpoints W.objTyped hx).1
  obtain ⟨hbase,hj⟩ := (S.three.chart_target ext1 finite v z i j).mp hs
  subst j
  obtain ⟨p,r,rfl⟩ := triple_arrow_cover i
  have ha := (W.arrFace p v r f').mp hf
  have ho := (W.objFace p z (edgeTarget r) x').mp hx
  exact (preserves_given_endpoints (F.laws p) (F.dom p) (F.cod p) S.two.record ht).2 _ _ _ _ ha ho
    ((S.two.chart_target ext1 finite v z r (edgeTarget r)).mpr ⟨hbase,rfl⟩)

set_option maxHeartbeats 8000000 in
theorem preserves_identity (ht : CatRecord m b t) :
    ∀ x x' i i', Graph2 m W.objMap x x' → Graph2 m S.three.fields.ident x i →
      Graph2 m W.arrMap i i' → Graph2 m t.ident x' i' := by
  let P := S.three.chart ext1 finite
  intro x x' i i' hx hi ha
  obtain ⟨z,j,_,rfl⟩ := (P.objects.cover x).mp (graph_endpoints W.objTyped hx).1
  obtain ⟨v,r,_,rfl⟩ := (P.arrows.cover i).mp (graph_endpoints W.arrTyped ha).1
  obtain ⟨hbase,hr⟩ := (S.three.chart_identity ext1 finite z v j r).mp hi
  subst r
  obtain ⟨p,q,rfl⟩ := triple_vertex_cover j
  have ho := (W.objFace p z q x').mp hx
  have he : tripleEdge p (edgeIdent q) = edgeIdent (tripleFace p q) := by
    unfold tripleEdge
    exact mapEdge_ident _ _ _
  have hia := (W.arrFace p v (edgeIdent q) i').mp (by rw [he]; exact ha)
  exact preserves_given_identity (F.laws p) (F.dom p) (F.cod p) S.two.record ht _ _ _ _ ho
    ((S.two.chart_identity ext1 finite z v q (edgeIdent q)).mpr ⟨hbase,rfl⟩) hia

/-- A triangle in one of the three given faces already preserves composition. -/
theorem face_comp (ht : CatRecord m b t) (p : Fin 3)
    {g f h g' f' h' : A} {i j l : IntervalArrow 2}
    (hbase : Graph3 m c.comp g f h) (hc : IntervalComposite i j l)
    (hg : Graph2 m W.arrMap ((S.three.chart ext1 finite).arrows.label g (tripleEdge p i)) g')
    (hf : Graph2 m W.arrMap ((S.three.chart ext1 finite).arrows.label f (tripleEdge p j)) f')
    (hh : Graph2 m W.arrMap ((S.three.chart ext1 finite).arrows.label h (tripleEdge p l)) h') :
    Graph3 m t.comp g' f' h' :=
  preserves_given_comp (F.laws p) (F.dom p) (F.cod p) S.two.record ht
    ((S.two.chart_comp ext1 finite g f h i j l).mpr ⟨hbase,hc⟩)
    ((W.arrFace p g i g').mp hg) ((W.arrFace p f j f').mp hf) ((W.arrFace p h l h').mp hh)

set_option maxHeartbeats 8000000 in
/-- The omitted triangle 023. Factor the first arrow through vertex 1 using
    the source identity. Apply the three given face equations (012,123,013)
    and reassociate in the target category. -/
theorem missing_triangle (ht : CatRecord m b t) (htl : CatLaws m t)
    {g f h g' f' h' : A} (comp : Graph3 m c.comp g f h)
    (hg : Graph2 m W.arrMap ((S.three.chart ext1 finite).arrows.label g edge23three) g')
    (hf : Graph2 m W.arrMap ((S.three.chart ext1 finite).arrows.label f edge02three) f')
    (hh : Graph2 m W.arrMap ((S.three.chart ext1 finite).arrows.label h edge03) h') :
    Graph3 m t.comp g' f' h' := by
  let P := S.three.chart ext1 finite
  obtain ⟨⟨_,hfm,_,_,_⟩,hhm⟩ := category_comp_typed hl comp
  obtain ⟨x,⟨hx,hfx⟩,_⟩ := hl.1.2 f hfm
  obtain ⟨i,⟨hi,hix⟩,_⟩ := hl.2.2.1.2 x hx
  have hhx := (hl.2.2.2.2.2.1 g f h x comp).1.mpr hfx
  have fi := hl.2.2.2.2.2.2.2.2.1 f x i hfx hix
  have hiComp := hl.2.2.2.2.2.2.2.2.1 h x i hhx hix
  have val (r : A) (hr : m 2 r c.arrows) (j : IntervalArrow 3) :
      ∃ y, Graph2 m W.arrMap (P.arrows.label r j) y := by
    obtain ⟨y,⟨_,hy⟩,_⟩ := W.arrTyped.2 _ ((P.arrows.mem_label r j).mpr hr)
    exact ⟨y,hy⟩
  obtain ⟨u,hu⟩ := val i hi edge01three
  obtain ⟨v,hv⟩ := val f hfm edge12three
  obtain ⟨w,hw⟩ := val h hhm edge13three
  -- Explicit local edge maps in the three retained faces.
  have e01_0 : tripleEdge 0 short01 = edge01three := by decide
  have e12_0 : tripleEdge 0 short12 = edge12three := by decide
  have e02_0 : tripleEdge 0 long02 = edge02three := by decide
  have e01_1 : tripleEdge 1 short01 = edge12three := by decide
  have e12_1 : tripleEdge 1 short12 = edge23three := by decide
  have e02_1 : tripleEdge 1 long02 = edge13three := by decide
  have e01_2 : tripleEdge 2 short01 = edge01three := by decide
  have e12_2 : tripleEdge 2 short12 = edge13three := by decide
  have e02_2 : tripleEdge 2 long02 = edge03 := by decide
  have H012 : Graph3 m t.comp v u f' := W.face_comp ht 0 fi long_composite
    (by simpa only [e12_0] using hv) (by simpa only [e01_0] using hu)
    (by simpa only [e02_0] using hf)
  have H123 : Graph3 m t.comp g' v w := W.face_comp ht 1 comp long_composite
    (by simpa only [e12_1] using hg) (by simpa only [e01_1] using hv)
    (by simpa only [e02_1] using hw)
  have H013 : Graph3 m t.comp w u h' := W.face_comp ht 2 hiComp long_composite
    (by simpa only [e12_2] using hw) (by simpa only [e01_2] using hu)
    (by simpa only [e02_2] using hh)
  exact associate_to_left htl H012 H123 H013

set_option maxHeartbeats 16000000 in
theorem preserves_composition (ht : CatRecord m b t) (htl : CatLaws m t) :
    ∀ g f h g' f' h', Graph3 m S.three.fields.comp g f h →
      Graph2 m W.arrMap g g' → Graph2 m W.arrMap f f' → Graph2 m W.arrMap h h' →
      Graph3 m t.comp g' f' h' := by
  let P := S.three.chart ext1 finite
  intro g f h g' f' h' hc0 hg hf hh
  obtain ⟨u,i,_,rfl⟩ := (P.arrows.cover g).mp (graph_endpoints W.arrTyped hg).1
  obtain ⟨v,j,_,rfl⟩ := (P.arrows.cover f).mp (graph_endpoints W.arrTyped hf).1
  obtain ⟨w,l,_,rfl⟩ := (P.arrows.cover h).mp (graph_endpoints W.arrTyped hh).1
  obtain ⟨hc1,hic⟩ := (S.three.chart_comp ext1 finite u v w i j l).mp hc0
  rcases triple_triangle_cover i j l hic with ⟨p,r,s,t0,rfl,rfl,rfl,ht0⟩ | ⟨rfl,rfl,rfl⟩
  · exact W.face_comp ht p hc1 ht0 hg hf hh
  · exact W.missing_triangle ht htl hc1 hg hf hh

theorem functor_record (ht : CatRecord m b t) (htl : CatLaws m t) :
    ∃ w, FunRecord m w ⟨S.three.code,b,W.objMap,W.arrMap⟩ ∧
      FunLaws m ⟨S.three.code,b,W.objMap,W.arrMap⟩ := by
  obtain ⟨w,hw⟩ := funRecord_exists finite ⟨S.three.code,b,W.objMap,W.arrMap⟩
  exact ⟨w,hw,S.three.fields,t,S.three.record,S.three.laws,ht,htl,W.objTyped,W.arrTyped,
    W.preserves_source ht,W.preserves_target ht,W.preserves_identity ht,W.preserves_composition ht htl⟩

end TripleCandidate
end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
