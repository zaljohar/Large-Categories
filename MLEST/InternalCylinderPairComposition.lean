import MLEST.InternalCylinderCandidateLaws
import Mathlib.Data.Fintype.Sets

/-! Composition preservation for the prospective two-simplex filler.
    No represented filler is assumed: the input is the already constructed
    exact candidate maps and the two original compatible functors. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- Reassociate three composable arrows in either direction, with all
    existence and typing conditions supplied by the exact category laws. -/
theorem associate_to_right {t : CatFields A} (ht : CatLaws m t)
    {k g f u v w : A} (h1 : Graph3 m t.comp g f u) (h2 : Graph3 m t.comp k g v)
    (h3 : Graph3 m t.comp k u w) : Graph3 m t.comp v f w := by
  have htCopy := ht
  obtain ⟨_,_,_,_,total,ends,_,_,_,assoc⟩ := htCopy
  obtain ⟨⟨_,hf,x,hfx,hgx⟩,_⟩ := category_comp_typed ht h1
  have hv := (category_comp_typed ht h2).2
  have hvx := (ends k g v x h2).1.mpr hgx
  obtain ⟨z,⟨_,hz⟩,_⟩ := total v f ⟨hv,hf,x,hfx,hvx⟩
  have eq := assoc k g f u v w z h1 h2 h3 hz
  exact eq.symm ▸ hz

theorem associate_to_left {t : CatFields A} (ht : CatLaws m t)
    {k g f u v z : A} (h1 : Graph3 m t.comp g f u) (h2 : Graph3 m t.comp k g v)
    (h3 : Graph3 m t.comp v f z) : Graph3 m t.comp k u z := by
  have htCopy := ht
  obtain ⟨_,_,_,_,total,ends,_,_,_,assoc⟩ := htCopy
  obtain ⟨⟨hk,_,x,hgx,hkx⟩,_⟩ := category_comp_typed ht h2
  have hu := (category_comp_typed ht h1).2
  have hux := (ends g f u x h1).2.mpr hgx
  obtain ⟨w,⟨_,hw⟩,_⟩ := total k u ⟨hk,hu,x,hux,hkx⟩
  have eq := assoc k g f u v w z h1 h2 hw h3
  exact eq ▸ hw

namespace ConcreteCylinder
variable {c : CatFields A} {n : Nat}

theorem chart_comp (P : ConcreteCylinder m c n) (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    (g f h : A) (i j k : IntervalArrow n) :
    Graph3 m P.fields.comp ((P.chart ext1 finite).arrows.label g i)
      ((P.chart ext1 finite).arrows.label f j) ((P.chart ext1 finite).arrows.label h k) ↔
      Graph3 m c.comp g f h ∧ IntervalComposite i j k := by
  change Graph3 m P.fields.comp (pairLabel finite g (P.edges i))
    (pairLabel finite f (P.edges j)) (pairLabel finite h (P.edges k)) ↔ _
  rw [P.presentation.comp_pair finite, P.intervalPresentation.comp_spec P.edgeInj finite]
end ConcreteCylinder

open CylinderIndex
open ConcreteCylinderSystem

def zeroLoop : IntervalArrow 2 := edgeIdent 0
def twoLoop : IntervalArrow 2 := edgeIdent 2

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxSize 1024 in
theorem image_cases_two : ∀ g f h : IntervalArrow 2, IntervalComposite g f h →
    (∃ p q r : IntervalArrow 1, mapEdge e01 e01_mono p = g ∧ mapEdge e01 e01_mono q = f ∧
      mapEdge e01 e01_mono r = h ∧ IntervalComposite p q r) ∨
    (∃ p q r : IntervalArrow 1, mapEdge e12 e12_mono p = g ∧ mapEdge e12 e12_mono q = f ∧
      mapEdge e12 e12_mono r = h ∧ IntervalComposite p q r) ∨
    (h = long02 ∧ ((g = long02 ∧ f = zeroLoop) ∨
      (g = short12 ∧ f = short01) ∨ (g = twoLoop ∧ f = long02))) := by
  unfold IntervalComposite
  decide

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}
namespace PairCandidate
variable {S : ConcreteCylinderSystem m ext1 sep finite hc hl}
variable {d e : FunFields A} {t : CatFields A} (W : S.PairCandidate d e t)

/-- Read the long-edge equation using already selected source, identity and
    vertical-arrow values. This is justified by graph functionality. -/
theorem long_value {b : A} (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b) (ht : CatRecord m b t)
    {f x i v w h : A} (hsrc : Graph2 m c.source f x) (hid : Graph2 m c.ident x i)
    (hv : Graph2 m d.arrMap ((S.one.chart ext1 finite).arrows.label i unitEdge) v)
    (hw : Graph2 m e.arrMap ((S.one.chart ext1 finite).arrows.label f unitEdge) w)
    (hh : Graph2 m W.arrMap ((S.two.chart ext1 finite).arrows.label f long02) h) :
    Graph3 m t.comp w v h := by
  have dm := (IndexedFunctor.maps hfd hdom hcod S.one.record ht).2
  have em := (IndexedFunctor.maps hgd gdom gcod S.one.record ht).2
  obtain ⟨x',i',v',w',hs',hi',hv',hw',hcomp⟩ := (W.arrLong f h).mp hh
  have ex := graph_functional hl.1 hs' hsrc; subst x'
  have ei := graph_functional hl.2.2.1 hi' hid; subst i'
  have ev := graph_functional dm hv' hv; subst v'
  have ew := graph_functional em hw' hw; subst w'
  exact hcomp

set_option maxHeartbeats 16000000 in
/-- The three mixed triangles are obtained by associativity in the target.
    The common middle slice is read from the exact candidate equations. -/
theorem mixed_composition {b : A}
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) (htl : CatLaws m t)
    {g f h : A} (comp : Graph3 m c.comp g f h) :
    ∀ i j : IntervalArrow 2,
      ((i = long02 ∧ j = zeroLoop) ∨ (i = short12 ∧ j = short01) ∨
        (i = twoLoop ∧ j = long02)) →
      ∀ g' f' h', Graph2 m W.arrMap ((S.two.chart ext1 finite).arrows.label g i) g' →
        Graph2 m W.arrMap ((S.two.chart ext1 finite).arrows.label f j) f' →
        Graph2 m W.arrMap ((S.two.chart ext1 finite).arrows.label h long02) h' →
        Graph3 m t.comp g' f' h' := by
  let P := S.two.chart ext1 finite
  let Q := S.one.chart ext1 finite
  have dm := (IndexedFunctor.maps hfd hdom hcod S.one.record ht).2
  have em := (IndexedFunctor.maps hgd gdom gcod S.one.record ht).2
  have dp {g f h u v w : A} :=
    @preserves_given_comp _ _ _ _ _ _ _ hfd hdom hcod S.one.record ht g f h u v w
  have ep {g f h u v w : A} :=
    @preserves_given_comp _ _ _ _ _ _ _ hgd gdom gcod S.one.record ht g f h u v w
  obtain ⟨⟨hg,hf,y,hfy,hgy⟩,hh⟩ := category_comp_typed hl comp
  obtain ⟨x,⟨hx,hfx⟩,_⟩ := hl.1.2 f hf
  have hy := (graph_endpoints hl.1 hgy).2
  obtain ⟨ix,⟨hix,hIx⟩,_⟩ := hl.2.2.1.2 x hx
  obtain ⟨iy,⟨hiy,hIy⟩,_⟩ := hl.2.2.1.2 y hy
  have hhx := (hl.2.2.2.2.2.1 g f h x comp).1.mpr hfx
  have fRight := hl.2.2.2.2.2.2.2.2.1 f x ix hfx hIx
  have fLeft := hl.2.2.2.2.2.2.2.1 f y iy hfy hIy
  -- Select all values from their already represented graph fields.
  have dval (v : A) (hv : m 2 v c.arrows) (k : IntervalArrow 1) :
      ∃ z, Graph2 m d.arrMap (Q.arrows.label v k) z := by
    obtain ⟨z,⟨_,hz⟩,_⟩ := dm.2 _ ((Q.arrows.mem_label v k).mpr hv)
    exact ⟨z,hz⟩
  have eval (v : A) (hv : m 2 v c.arrows) (k : IntervalArrow 1) :
      ∃ z, Graph2 m e.arrMap (Q.arrows.label v k) z := by
    obtain ⟨z,⟨_,hz⟩,_⟩ := em.2 _ ((Q.arrows.mem_label v k).mpr hv)
    exact ⟨z,hz⟩
  have wval (v : A) (hv : m 2 v c.arrows) (k : IntervalArrow 2) :
      ∃ z, Graph2 m W.arrMap (P.arrows.label v k) z := by
    obtain ⟨z,⟨_,hz⟩,_⟩ := W.arrTyped.2 _ ((P.arrows.mem_label v k).mpr hv)
    exact ⟨z,hz⟩
  obtain ⟨vx,hvx⟩ := dval ix hix unitEdge
  obtain ⟨vy,hvy⟩ := dval iy hiy unitEdge
  obtain ⟨f0,hf0⟩ := dval f hf (edgeIdent 0)
  obtain ⟨fm,hfm⟩ := dval f hf (edgeIdent 1)
  obtain ⟨fv,hfv⟩ := dval f hf unitEdge
  obtain ⟨gv,hgv⟩ := eval g hg unitEdge
  obtain ⟨hv,hhv⟩ := eval h hh unitEdge
  obtain ⟨efv,hefv⟩ := eval f hf unitEdge
  obtain ⟨g2,hg2⟩ := eval g hg (edgeIdent 1)
  -- Middle slice: the two candidate equations give the same graph value.
  have efm : Graph2 m e.arrMap (Q.arrows.label f (edgeIdent 0)) fm := by
    have h := (W.arrLeft f (edgeIdent 1) fm).mpr hfm
    apply (W.arrRight f (edgeIdent 0) fm).mp
    have eq : mapEdge e01 e01_mono (edgeIdent 1) = mapEdge e12 e12_mono (edgeIdent 0) := by decide
    simpa only [eq] using h
  have cF1 : Graph3 m t.comp fm vx fv :=
    dp ((S.one.chart_comp ext1 finite f ix f (edgeIdent 1) unitEdge unitEdge).mpr
      ⟨fRight,⟨rfl,rfl,rfl⟩⟩) hfm hvx hfv
  have cF2 : Graph3 m t.comp vy f0 fv :=
    dp ((S.one.chart_comp ext1 finite iy f f unitEdge (edgeIdent 0) unitEdge).mpr
      ⟨fLeft,⟨rfl,rfl,rfl⟩⟩) hvy hf0 hfv
  have cG1 : Graph3 m t.comp gv fm hv :=
    ep ((S.one.chart_comp ext1 finite g f h unitEdge (edgeIdent 0) unitEdge).mpr
      ⟨comp,⟨rfl,rfl,rfl⟩⟩) hgv efm hhv
  have cG2 : Graph3 m t.comp g2 efv hv :=
    ep ((S.one.chart_comp ext1 finite g f h (edgeIdent 1) unitEdge unitEdge).mpr
      ⟨comp,⟨rfl,rfl,rfl⟩⟩) hg2 hefv hhv
  obtain ⟨G,hG⟩ := wval g hg long02
  obtain ⟨F,hF⟩ := wval f hf long02
  have cG : Graph3 m t.comp gv vy G := W.long_value hfd hgd hdom hcod gdom gcod ht hgy hIy hvy hgv hG
  have cF : Graph3 m t.comp efv vx F := W.long_value hfd hgd hdom hcod gdom gcod ht hfx hIx hvx hefv hF
  intro i j cases' g' f' h' hg' hf' hh'
  have cH : Graph3 m t.comp hv vx h' := W.long_value hfd hgd hdom hcod gdom gcod ht hhx hIx hvx hhv hh'
  have cMiddle := associate_to_left htl cF1 cG1 cH
  rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hf0' : Graph2 m W.arrMap (P.arrows.label f zeroLoop) f0 := by
      have q := (W.arrLeft f (edgeIdent 0) f0).mpr hf0
      have e0 : mapEdge e01 e01_mono (edgeIdent 0) = zeroLoop := by decide
      simpa only [e0] using q
    have eg := graph_functional W.arrTyped hg' hG; subst g'
    have ef := graph_functional W.arrTyped hf' hf0'; subst f'
    exact associate_to_right htl cF2 cG cMiddle
  · have hg0 : Graph2 m W.arrMap (P.arrows.label g short12) gv := by
      have q := (W.arrRight g unitEdge gv).mpr hgv
      have e0 : mapEdge e12 e12_mono unitEdge = short12 := by decide
      simpa only [e0] using q
    have hf0 : Graph2 m W.arrMap (P.arrows.label f short01) fv := by
      have q := (W.arrLeft f unitEdge fv).mpr hfv
      have e0 : mapEdge e01 e01_mono unitEdge = short01 := by decide
      simpa only [e0] using q
    have eg := graph_functional W.arrTyped hg' hg0; subst g'
    have ef := graph_functional W.arrTyped hf' hf0; subst f'
    exact cMiddle
  · have hg0 : Graph2 m W.arrMap (P.arrows.label g twoLoop) g2 := by
      have q := (W.arrRight g (edgeIdent 1) g2).mpr hg2
      have e0 : mapEdge e12 e12_mono (edgeIdent 1) = twoLoop := by decide
      simpa only [e0] using q
    have eg := graph_functional W.arrTyped hg' hg0; subst g'
    have ef := graph_functional W.arrTyped hf' hF; subst f'
    exact associate_to_left htl cF cG2 cH

set_option maxHeartbeats 16000000 in
/-- All ten interval triangles: two families lie wholly in an original
    face, and the three mixed cases are handled by the preceding lemma. -/
theorem preserves_composition {b : A}
    (hfd : FunLaws m d) (hgd : FunLaws m e)
    (hdom : d.dom = S.one.code) (hcod : d.cod = b)
    (gdom : e.dom = S.one.code) (gcod : e.cod = b)
    (ht : CatRecord m b t) (htl : CatLaws m t) :
    ∀ g f h g' f' h', Graph3 m S.two.fields.comp g f h →
      Graph2 m W.arrMap g g' → Graph2 m W.arrMap f f' → Graph2 m W.arrMap h h' →
      Graph3 m t.comp g' f' h' := by
  let P := S.two.chart ext1 finite
  let Q := S.one.chart ext1 finite
  have dp {g f h u v w : A} :=
    @preserves_given_comp _ _ _ _ _ _ _ hfd hdom hcod S.one.record ht g f h u v w
  have ep {g f h u v w : A} :=
    @preserves_given_comp _ _ _ _ _ _ _ hgd gdom gcod S.one.record ht g f h u v w
  intro g f h g' f' h' hc0 hg hf hh
  obtain ⟨u,i,_,rfl⟩ := (P.arrows.cover g).mp (graph_endpoints W.arrTyped hg).1
  obtain ⟨v,j,_,rfl⟩ := (P.arrows.cover f).mp (graph_endpoints W.arrTyped hf).1
  obtain ⟨w,k,_,rfl⟩ := (P.arrows.cover h).mp (graph_endpoints W.arrTyped hh).1
  obtain ⟨hc1,hic⟩ := (S.two.chart_comp ext1 finite u v w i j k).mp hc0
  rcases image_cases_two i j k hic with ⟨r,s,t0,rfl,rfl,rfl,hsmall⟩ |
      ⟨r,s,t0,rfl,rfl,rfl,hsmall⟩ | ⟨rfl,hmix⟩
  · exact dp ((S.one.chart_comp ext1 finite u v w r s t0).mpr ⟨hc1,hsmall⟩)
      ((W.arrLeft u r g').mp hg) ((W.arrLeft v s f').mp hf) ((W.arrLeft w t0 h').mp hh)
  · exact ep ((S.one.chart_comp ext1 finite u v w r s t0).mpr ⟨hc1,hsmall⟩)
      ((W.arrRight u r g').mp hg) ((W.arrRight v s f').mp hf) ((W.arrRight w t0 h').mp hh)
  · exact W.mixed_composition hfd hgd hdom hcod gdom gcod ht htl hc1 i j hmix g' f' h' hg hf hh

end PairCandidate
end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
