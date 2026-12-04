import MLEST.InternalCylinderFaces

/-! Uniqueness of the concrete two-simplex filler. Existence of a represented
    filler is a separate obligation. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

namespace LabelAxis
variable {base a b : A} {I J : Type}

theorem graph_at (P : LabelAxis m base a I) (Q : LabelAxis m base b J)
    {g : A} {f : I → J} (h : P.GraphSpec Q g f) (x : A) (i : I) (y : A) :
    Graph2 m g (P.label x i) y ↔ m 2 x base ∧ y = Q.label x (f i) := by
  rw [h]
  constructor
  · rintro ⟨z,j,hz,e,ey⟩
    obtain ⟨e',ej⟩ := P.injective e
    subst z; subst j
    exact ⟨hz,ey⟩
  · rintro ⟨hx,hy⟩; exact ⟨x,i,hx,rfl,hy⟩

/-- Evaluation after a fixed face is evaluation at its exact labelled image. -/
theorem restriction_at (P : LabelAxis m base a I) (Q : LabelAxis m base b J)
    {g h k : A} {f : I → J} (hg : P.GraphSpec Q g f) (hk : PointwiseComposite m g h k)
    (x : A) (i : I) (hx : m 2 x base) (y : A) :
    Graph2 m k (P.label x i) y ↔ Graph2 m h (Q.label x (f i)) y := by
  rw [hk]
  constructor
  · rintro ⟨t,ht,hy⟩
    have e := ((P.graph_at Q hg x i t).mp ht).2
    simpa [e] using hy
  · intro hy
    exact ⟨_,(P.graph_at Q hg x i _).mpr ⟨hx,rfl⟩,hy⟩

/-- Exact whole-graph equality follows from agreement on the entire
    labelled domain. -/
theorem agree_all (P : LabelAxis m base a I) {g h d : A}
    (hg : MapOn m g a d) (hh : MapOn m h a d)
    (eq : ∀ x i, m 2 x base → ∀ y,
      Graph2 m g (P.label x i) y ↔ Graph2 m h (P.label x i) y) :
    ∀ x y, Graph2 m g x y ↔ Graph2 m h x y := by
  intro x y
  constructor
  · intro he
    obtain ⟨z,i,hz,rfl⟩ := (P.cover x).mp (graph_endpoints hg he).1
    exact (eq z i hz y).mp he
  · intro he
    obtain ⟨z,i,hz,rfl⟩ := (P.cover x).mp (graph_endpoints hh he).1
    exact (eq z i hz y).mpr he
end LabelAxis

namespace IndexedFunctor
variable {c : CatFields A} {I J I' J' : Type}
variable {P : IndexedCategory m c I J} {Q : IndexedCategory m c I' J'}
variable {fo : I → I'} {fa : J → J'}

/-- Equal restrictions along a represented face force agreement on both
    graph fields at every label in its image. -/
theorem agree_on_image (F : IndexedFunctor P Q fo fa) {w v r : A} {d e k : FunFields A}
    (hw : FunRecord m w d) (hv : FunRecord m v e) (hr : FunRecord m r k)
    (hwr : Restrict m F.code w r) (hvr : Restrict m F.code v r) :
    (∀ x i, m 2 x c.objects → ∀ y,
      Graph2 m d.objMap (Q.objects.label x (fo i)) y ↔
      Graph2 m e.objMap (Q.objects.label x (fo i)) y) ∧
    (∀ x i, m 2 x c.arrows → ∀ y,
      Graph2 m d.arrMap (Q.arrows.label x (fa i)) y ↔
      Graph2 m e.arrMap (Q.arrows.label x (fa i)) y) := by
  obtain ⟨_,_,_,ho,ha⟩ := comp_fields F.record hw hr hwr
  obtain ⟨_,_,_,ho',ha'⟩ := comp_fields F.record hv hr hvr
  exact ⟨fun x i hx y => (P.objects.restriction_at Q.objects F.objects ho x i hx y).symm.trans
      (P.objects.restriction_at Q.objects F.objects ho' x i hx y),
    fun x i hx y => (P.arrows.restriction_at Q.arrows F.arrows ha x i hx y).symm.trans
      (P.arrows.restriction_at Q.arrows F.arrows ha' x i hx y)⟩
end IndexedFunctor

open CylinderIndex

def long02 : IntervalArrow 2 := edge 0 2 (by decide)
def short01 : IntervalArrow 2 := edge 0 1 (by decide)
def short12 : IntervalArrow 2 := edge 1 2 (by decide)

theorem vertex_cover_two : ∀ i : IntervalVertex 2,
    (∃ j, e01 j = i) ∨ (∃ j, e12 j = i) := by decide

theorem arrow_cover_two : ∀ i : IntervalArrow 2,
    (∃ j, mapEdge e01 e01_mono j = i) ∨ (∃ j, mapEdge e12 e12_mono j = i) ∨ i = long02 := by decide

theorem short01_in_face : ∃ i, mapEdge e01 e01_mono i = short01 := by decide
theorem short12_in_face : ∃ i, mapEdge e12 e12_mono i = short12 := by decide

theorem long_composite : IntervalComposite short12 short01 long02 := ⟨rfl,rfl,rfl⟩

/-- Align the functor's category records before using its composition law. -/
theorem preserves_given_comp {p q : A} {d : FunFields A} {c e : CatFields A}
    (hd : FunLaws m d) (hp : d.dom = p) (hq : d.cod = q)
    (hc : CatRecord m p c) (he : CatRecord m q e) {g f h u v w : A}
    (hcomp : Graph3 m c.comp g f h) (hg : Graph2 m d.arrMap g u)
    (hf : Graph2 m d.arrMap f v) (hh : Graph2 m d.arrMap h w) : Graph3 m e.comp u v w := by
  obtain ⟨c',e',hc',_,he',_,_,_,_,_,_,hpres⟩ := hd
  have eq := catRecord_unique hc (hp ▸ hc'); subst c'
  have eq := catRecord_unique he (hq ▸ he'); subst e'
  exact hpres g f h u v w hcomp hg hf hh

/-- Two functional graphs that share a value at one argument agree at that
    argument on all possible outputs. -/
theorem agree_at_common_value {g h a b x y : A} (hg : MapOn m g a b) (hh : MapOn m h a b)
    (hgxy : Graph2 m g x y) (hhxy : Graph2 m h x y) (z : A) :
    Graph2 m g x z ↔ Graph2 m h x z := by
  constructor
  · intro hz; exact (graph_functional hg hgxy hz) ▸ hhxy
  · intro hz; exact (graph_functional hh hhxy hz) ▸ hgxy

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

set_option maxHeartbeats 4000000 in
/-- If two represented two-simplex fillers have the same consecutive edge
    restrictions, they are the same internal functor code. The only edge
    not in those restrictions is 0→2; its value is forced by functoriality. -/
theorem two_filler_unique (ext2 : Ext m 2)
    (S : ConcreteCylinderSystem m ext1 sep finite hc hl) {b w v f g : A}
    (hb : Category2 m b) (hw : Between m S.two.code b w) (hv : Between m S.two.code b v)
    (hw01 : Restrict m S.edge01.code w f) (hv01 : Restrict m S.edge01.code v f)
    (hw12 : Restrict m S.edge12.code w g) (hv12 : Restrict m S.edge12.code v g) : w = v := by
  have hf := restrict_between S.edge01.between hw hw01
  have hg := restrict_between S.edge12.between hw hw12
  obtain ⟨df,hdf,_,_,_⟩ := hf
  obtain ⟨dg,hdg,_,_,_⟩ := hg
  obtain ⟨d,hd,hdl,hdd,hdc⟩ := hw
  obtain ⟨e,he,hel,hed,hec⟩ := hv
  obtain ⟨t,ht,htl⟩ := hb
  obtain ⟨doMap,daMap⟩ := IndexedFunctor.maps hdl hdd hdc S.two.record ht
  obtain ⟨eoMap,eaMap⟩ := IndexedFunctor.maps hel hed hec S.two.record ht
  obtain ⟨o01,a01⟩ := S.edge01.agree_on_image hd he hdf hw01 hv01
  obtain ⟨o12,a12⟩ := S.edge12.agree_on_image hd he hdg hw12 hv12
  let P := S.two.chart ext1 finite
  have oagree (x : A) (i : IntervalVertex 2) (hx : m 2 x c.objects) (y : A) :
      Graph2 m d.objMap (P.objects.label x i) y ↔ Graph2 m e.objMap (P.objects.label x i) y := by
    rcases vertex_cover_two i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact o01 x j hx y
    · exact o12 x j hx y
  have longAgree (x : A) (hx : m 2 x c.arrows) (y : A) :
      Graph2 m d.arrMap (P.arrows.label x long02) y ↔ Graph2 m e.arrMap (P.arrows.label x long02) y := by
    obtain ⟨src,_,ident,_,_,_,_,_,rightUnit,_⟩ := hl
    obtain ⟨z,⟨hz,hsrc⟩,_⟩ := src.2 x hx
    obtain ⟨i,⟨hi,hident⟩,_⟩ := ident.2 z hz
    let first := P.arrows.label i short01
    let second := P.arrows.label x short12
    let long := P.arrows.label x long02
    have hcmp : Graph3 m S.two.fields.comp second first long := by
      exact (S.two.presentation.comp_pair finite _ _ _ _ _ _).mpr
        ⟨rightUnit x z i hsrc hident,
          (S.two.intervalPresentation.comp_spec S.two.edgeInj finite _ _ _).mpr long_composite⟩
    have hfirst := (P.arrows.mem_label i short01).mpr hi
    have hsecond := (P.arrows.mem_label x short12).mpr hx
    have hlong := (P.arrows.mem_label x long02).mpr hx
    obtain ⟨i',⟨_,hdi⟩,_⟩ := daMap.2 first hfirst
    obtain ⟨x',⟨_,hdx⟩,_⟩ := daMap.2 second hsecond
    obtain ⟨r,⟨_,hdr⟩,_⟩ := daMap.2 long hlong
    obtain ⟨s,⟨_,hes⟩,_⟩ := eaMap.2 long hlong
    obtain ⟨j,hj⟩ := short01_in_face
    obtain ⟨k,hk⟩ := short12_in_face
    have hei : Graph2 m e.arrMap first i' := by
      have ha := (a01 i j hi i').mp (show Graph2 m d.arrMap
        (P.arrows.label i (mapEdge e01 e01_mono j)) i' by simpa [hj,first] using hdi)
      simpa [hj,first] using ha
    have hex : Graph2 m e.arrMap second x' := by
      have ha := (a12 x k hx x').mp (show Graph2 m d.arrMap
        (P.arrows.label x (mapEdge e12 e12_mono k)) x' by simpa [hk,second] using hdx)
      simpa [hk,second] using ha
    have h1 := preserves_given_comp hdl hdd hdc S.two.record ht hcmp hdx hdi hdr
    have h2 := preserves_given_comp hel hed hec S.two.record ht hcmp hex hei hes
    have eq := category_comp_functional htl h1 h2
    exact agree_at_common_value daMap eaMap hdr (eq.symm ▸ hes) y
  have aagree (x : A) (i : IntervalArrow 2) (hx : m 2 x c.arrows) (y : A) :
      Graph2 m d.arrMap (P.arrows.label x i) y ↔ Graph2 m e.arrMap (P.arrows.label x i) y := by
    rcases arrow_cover_two i with ⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl
    · exact a01 x j hx y
    · exact a12 x j hx y
    · exact longAgree x hx y
  exact functor_ext ext1 ext2 hd he hdl hel (hdd.trans hed.symm) (hdc.trans hec.symm)
    (P.objects.agree_all doMap eoMap oagree) (P.arrows.agree_all daMap eaMap aagree)

/-- Exact uniqueness clause in Fillers.pair, without asserting existence. -/
theorem pair_filler_at_most_one (ext2 : Ext m 2)
    (S : ConcreteCylinderSystem m ext1 sep finite hc hl) {b f g w v : A}
    (hb : Category2 m b)
    (hw : Between m (S.geometry ext2).two b w ∧ Restrict m (S.geometry ext2).e01 w f ∧
      Restrict m (S.geometry ext2).e12 w g)
    (hv : Between m (S.geometry ext2).two b v ∧ Restrict m (S.geometry ext2).e01 v f ∧
      Restrict m (S.geometry ext2).e12 v g) : w = v :=
  S.two_filler_unique ext2 hb hw.1 hv.1 hw.2.1 hv.2.1 hw.2.2 hv.2.2
end ConcreteCylinderSystem
end MLEST.CompositionArithmetic.InternalCat
