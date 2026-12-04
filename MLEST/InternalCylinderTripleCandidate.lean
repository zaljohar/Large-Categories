import MLEST.InternalCylinderTripleCover
import Mathlib.Tactic.FinCases

namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}
open CylinderIndex

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

/-- A family of actual represented two-face functors, with common-edge
    agreement certified at the level of graph fields. -/
structure TripleFaces (S : ConcreteCylinderSystem m ext1 sep finite hc hl) (b f g k : A) where
  codes : Fin 3 → A
  fields : Fin 3 → FunFields A
  record : ∀ i, FunRecord m (codes i) (fields i)
  laws : ∀ i, FunLaws m (fields i)
  dom : ∀ i, (fields i).dom = S.two.code
  cod : ∀ i, (fields i).cod = b
  first : Restrict m S.edge01.code (codes 0) f
  second : Restrict m S.edge12.code (codes 0) g
  third : Restrict m S.edge12.code (codes 1) k
  objAgree : ∀ p q i j, tripleFace p i = tripleFace q j → ∀ x, m 2 x c.objects → ∀ y,
    Graph2 m (fields p).objMap ((S.two.chart ext1 finite).objects.label x i) y ↔
    Graph2 m (fields q).objMap ((S.two.chart ext1 finite).objects.label x j) y
  arrAgree : ∀ p q i j, tripleEdge p i = tripleEdge q j → ∀ x, m 2 x c.arrows → ∀ y,
    Graph2 m (fields p).arrMap ((S.two.chart ext1 finite).arrows.label x i) y ↔
    Graph2 m (fields q).arrMap ((S.two.chart ext1 finite).arrows.label x j) y

/-- If two two-faces have a common restriction, their maps coincide on the
    corresponding edge, including its two vertices. -/
theorem common_edge (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    {w v r : A} {d e l : FunFields A}
    {α β : IntervalVertex 1 → IntervalVertex 2} {hα : Monotone α} {hβ : Monotone β}
    (L : IndexedFunctor (S.one.chart ext1 finite) (S.two.chart ext1 finite) α (mapEdge α hα))
    (R : IndexedFunctor (S.one.chart ext1 finite) (S.two.chart ext1 finite) β (mapEdge β hβ))
    (hw : FunRecord m w d) (hv : FunRecord m v e) (hr : FunRecord m r l)
    (hL : Restrict m L.code w r) (hR : Restrict m R.code v r) :
    (∀ x i, m 2 x c.objects → ∀ y,
      Graph2 m d.objMap ((S.two.chart ext1 finite).objects.label x (α i)) y ↔
      Graph2 m e.objMap ((S.two.chart ext1 finite).objects.label x (β i)) y) ∧
    (∀ x i, m 2 x c.arrows → ∀ y,
      Graph2 m d.arrMap ((S.two.chart ext1 finite).arrows.label x (mapEdge α hα i)) y ↔
      Graph2 m e.arrMap ((S.two.chart ext1 finite).arrows.label x (mapEdge β hβ i)) y) := by
  obtain ⟨_,_,_,ho,ha⟩ := comp_fields L.record hw hr hL
  obtain ⟨_,_,_,ho',ha'⟩ := comp_fields R.record hv hr hR
  let P := S.one.chart ext1 finite
  let Q := S.two.chart ext1 finite
  exact ⟨fun x i hx y => (P.objects.restriction_at Q.objects L.objects ho x i hx y).symm.trans
      (P.objects.restriction_at Q.objects R.objects ho' x i hx y),
    fun x i hx y => (P.arrows.restriction_at Q.arrows L.arrows ha x i hx y).symm.trans
      (P.arrows.restriction_at Q.arrows R.arrows ha' x i hx y)⟩

set_option maxHeartbeats 16000000 in
theorem triple_faces_exists (ext2 : Ext m 2)
    (S : ConcreteCylinderSystem m ext1 sep finite hc hl) {b f g k : A}
    (hb : Category2 m b) (hf : Between m S.one.code b f) (hg : Between m S.one.code b g)
    (hk : Between m S.one.code b k) (hfg : (S.geometry ext2).Compatible f g)
    (hgk : (S.geometry ext2).Compatible g k) : Nonempty (S.TripleFaces b f g k) := by
  obtain ⟨w,hw,hwf,hwg⟩ := S.pair_filler_exists ext2 hb hf hg hfg
  obtain ⟨v,hv,hvg,hvk⟩ := S.pair_filler_exists ext2 hb hg hk hgk
  obtain ⟨q,hq,_⟩ := restrict_exists_unique ext1 ext2 sep finite S.edge02.between hv
  have hqb := restrict_between S.edge02.between hv hq
  have hqcompat : (S.geometry ext2).Compatible f q := by
    obtain ⟨x,hfx,hgx⟩ := hfg
    have htri : (S.geometry ext2).Triangle b g k q := ⟨v,hv,hvg,hvk,hq⟩
    exact ⟨x,hfx,((S.geometry ext2).triangle_source ext1 ext2 sep finite htri).mpr hgx⟩
  obtain ⟨z,hz,hzf,hzq⟩ := S.pair_filler_exists ext2 hb hf hqb hqcompat
  obtain ⟨d,hd,hdl,hdd,hdc⟩ := hw
  obtain ⟨e,he,hel,hed,hec⟩ := hv
  obtain ⟨l,h_l,hll,hld,hlc⟩ := hz
  obtain ⟨fg,h_fg,_,_,_⟩ := hg
  obtain ⟨ff,h_ff,_,_,_⟩ := hf
  obtain ⟨fq,h_fq,_,_,_⟩ := hqb
  have ag01 := S.common_edge S.edge12 S.edge01 hd he h_fg hwg hvg
  have ag02 := S.common_edge S.edge01 S.edge01 hd h_l h_ff hwf hzf
  have ag12 := S.common_edge S.edge02 S.edge12 he h_l h_fq hq hzq
  let codes : Fin 3 → A := ![w,v,z]
  let fields : Fin 3 → FunFields A := ![d,e,l]
  refine ⟨⟨codes,fields,?_,?_,?_,?_,hwf,hwg,hvk,?_,?_⟩⟩
  · intro i; fin_cases i
    · exact hd
    · exact he
    · exact h_l
  · intro i; fin_cases i
    · exact hdl
    · exact hel
    · exact hll
  · intro i; fin_cases i
    · exact hdd
    · exact hed
    · exact hld
  · intro i; fin_cases i
    · exact hdc
    · exact hec
    · exact hlc
  · intro p q i j eq x hx y
    rcases overlap_vertices p q i j eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩ |
      ⟨rfl,rfl,o,rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩ |
      ⟨rfl,rfl,o,rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩
    · exact Iff.rfl
    · exact ag01.1 x o hx y
    · exact (ag01.1 x o hx y).symm
    · exact ag02.1 x o hx y
    · exact (ag02.1 x o hx y).symm
    · exact ag12.1 x o hx y
    · exact (ag12.1 x o hx y).symm
  · intro p q i j eq x hx y
    rcases overlap_arrows p q i j eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩ |
      ⟨rfl,rfl,o,rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩ |
      ⟨rfl,rfl,o,rfl,rfl⟩ | ⟨rfl,rfl,o,rfl,rfl⟩
    · exact Iff.rfl
    · exact ag01.2 x o hx y
    · exact (ag01.2 x o hx y).symm
    · exact ag02.2 x o hx y
    · exact (ag02.2 x o hx y).symm
    · exact ag12.2 x o hx y
    · exact (ag12.2 x o hx y).symm

structure TripleCandidate (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    {b f g k : A} (F : S.TripleFaces b f g k) (t : CatFields A) where
  objMap : A
  arrMap : A
  objTyped : MapOn m objMap S.three.fields.objects t.objects
  arrTyped : MapOn m arrMap S.three.fields.arrows t.arrows
  objFace : ∀ p x i y, Graph2 m objMap ((S.three.chart ext1 finite).objects.label x (tripleFace p i)) y ↔
    Graph2 m (F.fields p).objMap ((S.two.chart ext1 finite).objects.label x i) y
  arrFace : ∀ p x i y, Graph2 m arrMap ((S.three.chart ext1 finite).arrows.label x (tripleEdge p i)) y ↔
    Graph2 m (F.fields p).arrMap ((S.two.chart ext1 finite).arrows.label x i) y

set_option maxHeartbeats 8000000 in
theorem triple_candidate_exists (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    {b f g k : A} (F : S.TripleFaces b f g k) {t : CatFields A} (ht : CatRecord m b t) :
    Nonempty (S.TripleCandidate F t) := by
  let P := S.three.chart ext1 finite
  let Q := S.two.chart ext1 finite
  have maps (p : Fin 3) := IndexedFunctor.maps (F.laws p) (F.dom p) (F.cod p) S.two.record ht
  obtain ⟨o,ho,os⟩ := assemble_cover_maps ext1 finite sep P.objects Q.objects S.three.vertices S.two.vertices
    (fun _ _ => rfl) (fun _ _ => rfl) tripleFace (fun p => (F.fields p).objMap)
    (fun p => (maps p).1) triple_vertex_cover F.objAgree
  obtain ⟨r,hr,rs⟩ := assemble_cover_maps ext1 finite sep P.arrows Q.arrows S.three.edges S.two.edges
    (fun _ _ => rfl) (fun _ _ => rfl) tripleEdge (fun p => (F.fields p).arrMap)
    (fun p => (maps p).2) triple_arrow_cover F.arrAgree
  exact ⟨⟨o,r,ho,hr,os,rs⟩⟩

end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
