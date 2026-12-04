import MLEST.InternalCylinderPairComposition

/-! Existence and uniqueness of the represented two-simplex filler.
    The three-simplex filler is still separate; this file does not assert
    HasCylinderGeometry or the expanded consistency endpoint. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

namespace LabelAxis
variable {base dom cod : A} {I J : Type}

/-- Exact pointwise composition from the labelled restriction equations.
    The off-domain direction uses the exact graph of the face inclusion. -/
theorem restriction_of_equations (P : LabelAxis m base dom I) (Q : LabelAxis m base cod J)
    {face f w target : A} {i : I → J} (hf : P.GraphSpec Q face i)
    (hm : MapOn m f dom target)
    (eq : ∀ x j y, Graph2 m w (Q.label x (i j)) y ↔ Graph2 m f (P.label x j) y) :
    PointwiseComposite m face w f := by
  intro x y
  constructor
  · intro h
    obtain ⟨z,j,hz,rfl⟩ := (P.cover x).mp (graph_endpoints hm h).1
    exact ⟨Q.label z (i j),(hf _ _).mpr ⟨z,j,hz,rfl,rfl⟩,(eq z j y).mpr h⟩
  · rintro ⟨v,hv,hy⟩
    obtain ⟨z,j,_,rfl,rfl⟩ := (hf _ _).mp hv
    exact (eq z j y).mp hy
end LabelAxis

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

set_option maxHeartbeats 16000000 in
/-- A compatible pair of represented cylinder functors has an actual
    represented two-simplex filler, using no extra comprehension scheme. -/
theorem pair_filler_exists (ext2 : Ext m 2)
    (S : ConcreteCylinderSystem m ext1 sep finite hc hl) {b f g : A}
    (hb : Category2 m b) (hf : Between m S.one.code b f) (hg : Between m S.one.code b g)
    (hcompat : (S.geometry ext2).Compatible f g) :
    ∃ w, Between m S.two.code b w ∧ Restrict m S.edge01.code w f ∧ Restrict m S.edge12.code w g := by
  obtain ⟨p,h1,h0⟩ := hcompat
  obtain ⟨d,hd,hfd,hdom,hcod⟩ := hf
  obtain ⟨e,he,hgd,gdom,gcod⟩ := hg
  obtain ⟨t,ht,htl⟩ := hb
  obtain ⟨W⟩ := S.pair_candidate_exists hd he hfd hgd hdom hcod gdom gcod ht htl h1 h0
  obtain ⟨w,hw,hwl⟩ := W.functor_record_of_composition hfd hgd hdom hcod gdom gcod ht htl
    (W.preserves_composition hfd hgd hdom hcod gdom gcod ht htl)
  let k : FunFields A := ⟨S.two.code,b,W.objMap,W.arrMap⟩
  let P := S.one.chart ext1 finite
  let Q := S.two.chart ext1 finite
  obtain ⟨dmo,dma⟩ := IndexedFunctor.maps hfd hdom hcod S.one.record ht
  obtain ⟨emo,ema⟩ := IndexedFunctor.maps hgd gdom gcod S.one.record ht
  refine ⟨w,⟨k,hw,hwl,rfl,rfl⟩,?_,?_⟩
  · exact ⟨S.edge01.fields,k,d,S.edge01.record,S.edge01.laws,hw,hwl,hd,hfd,
      S.edge01.cod,hdom.trans S.edge01.dom.symm,hcod,
      P.objects.restriction_of_equations Q.objects S.edge01.objects dmo W.objLeft,
      P.arrows.restriction_of_equations Q.arrows S.edge01.arrows dma W.arrLeft⟩
  · exact ⟨S.edge12.fields,k,e,S.edge12.record,S.edge12.laws,hw,hwl,he,hgd,
      S.edge12.cod,gdom.trans S.edge12.dom.symm,gcod,
      P.objects.restriction_of_equations Q.objects S.edge12.objects emo W.objRight,
      P.arrows.restriction_of_equations Q.arrows S.edge12.arrows ema W.arrRight⟩

/-- Exact pair field of CylinderGeometry.Fillers. The triple field is not
    included in this endpoint and remains a separate mathematical task. -/
theorem pair_filler_exists_unique (ext2 : Ext m 2)
    (S : ConcreteCylinderSystem m ext1 sep finite hc hl) {b f g : A}
    (hb : Category2 m b) (hf : Between m (S.geometry ext2).one b f)
    (hg : Between m (S.geometry ext2).one b g) (hcompat : (S.geometry ext2).Compatible f g) :
    ∃! w, Between m (S.geometry ext2).two b w ∧
      Restrict m (S.geometry ext2).e01 w f ∧ Restrict m (S.geometry ext2).e12 w g := by
  obtain ⟨w,hw⟩ := S.pair_filler_exists ext2 hb hf hg hcompat
  refine ⟨w,hw,?_⟩
  intro v hv
  exact S.pair_filler_at_most_one ext2 hb hv hw

end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
