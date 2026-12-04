import MLEST.InternalProductCategories
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

/-! Concrete finite interval categories. All six fields are finite images of
explicit labels. The graph coding uses fixed-container comprehension only. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u v w
variable {A : Type u} {m : Membership A}

/-- A finite diagonal supplies a fresh label, even without global separation. -/
theorem fresh_finite_label (finite : FirstFiniteSets m) (l : List A) :
    ∃ a : A, a ∉ l := by
  classical
  obtain ⟨a,ha⟩ := finite (l.filter (fun x => decide (¬ m 1 x x)))
  refine ⟨a,?_⟩
  intro h
  have hd : m 1 a a ↔ ¬ m 1 a a := by
    simpa [h] using ha a
  exact (fun hn => hn (hd.mpr hn)) (fun hm => hd.mp hm hm)

/-- As many distinct labels as any standard finite ordinal requires. -/
theorem exists_fin_labels (finite : FirstFiniteSets m) (n : Nat) :
    ∃ f : Fin n → A, Function.Injective f := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,fun x => Fin.elim0 x⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨a,ha⟩ := fresh_finite_label finite (List.ofFn f)
    refine ⟨Fin.cases a f,?_⟩
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro h
        have e : a = f j := by simpa using h
        exact False.elim (ha (by rw [e]; simp))
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        have e : f i = a := by simpa using h
        exact False.elim (ha (by rw [← e]; simp))
      · intro h
        have e : f i = f j := by simpa using h
        exact congrArg Fin.succ (hf e)

/-- A finite image is represented by an explicit finite equality query. -/
theorem finite_image_rep {I : Type v} [Fintype I] (sep : FixedContainerComp m) (f : I → A) :
    ∃ a, Rep m 2 a (fun x => ∃ i, f i = x) := by
  classical
  obtain ⟨a,ha⟩ := second_finite_rep sep (Finset.univ.toList.map f)
  refine ⟨a,fun x => (ha x).trans ?_⟩
  simp

/-- Exact finite graph of a function between injectively labelled carriers. -/
theorem finite_map {I : Type v} {J : Type w} [Fintype I]
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (f : I → J) (l : I → A) (r : J → A) (hl : Function.Injective l)
    {d c : A} (hd : Rep m 2 d (fun x => ∃ i, l i = x))
    (hc : Rep m 2 c (fun y => ∃ j, r j = y)) :
    ∃ g, MapOn m g d c ∧ ∀ x y, Graph2 m g x y ↔ ∃ i, l i = x ∧ r (f i) = y := by
  obtain ⟨g,hg⟩ := finite_image_rep sep (fun i => pairLabel finite (l i) (r (f i)))
  have hspec (x y : A) : Graph2 m g x y ↔ ∃ i, l i = x ∧ r (f i) = y := by
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨i,hi⟩ := (hg p).mp hm
      have hpair := pairLabel_spec finite (l i) (r (f i))
      rw [hi] at hpair
      obtain ⟨hx,hy⟩ := pair_coordinates hpair hp
      exact ⟨i,hx,hy⟩
    · rintro ⟨i,rfl,rfl⟩
      exact ⟨_,pairLabel_spec finite _ _,(hg _).mpr ⟨i,rfl⟩⟩
  refine ⟨g,⟨?_,?_⟩,hspec⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := (hg p).mp hp
    exact ⟨_,_,pairLabel_spec finite _ _,(hd _).mpr ⟨i,rfl⟩,(hc _).mpr ⟨f i,rfl⟩⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (hd x).mp hx
    refine ⟨r (f i),⟨(hc _).mpr ⟨f i,rfl⟩,(hspec _ _).mpr ⟨i,rfl,rfl⟩⟩,?_⟩
    intro y hy
    obtain ⟨j,hj,hy'⟩ := (hspec _ _).mp hy.2
    have e := hl hj
    subst j
    exact hy'.symm

abbrev IntervalVertex (n : Nat) := Fin (n+1)
abbrev IntervalArrow (n : Nat) := {p : IntervalVertex n × IntervalVertex n // p.1 ≤ p.2}
abbrev IntervalChain (n : Nat) := {p : IntervalVertex n × IntervalVertex n × IntervalVertex n //
  p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2}

def edge {n : Nat} (i j : IntervalVertex n) (h : i ≤ j) : IntervalArrow n := ⟨(i,j),h⟩
def edgeSource {n : Nat} (p : IntervalArrow n) := p.val.1
def edgeTarget {n : Nat} (p : IntervalArrow n) := p.val.2
def edgeIdent {n : Nat} (i : IntervalVertex n) : IntervalArrow n := edge i i le_rfl

def chainFirst {n : Nat} (q : IntervalChain n) : IntervalArrow n := edge q.val.1 q.val.2.1 q.property.1
def chainSecond {n : Nat} (q : IntervalChain n) : IntervalArrow n := edge q.val.2.1 q.val.2.2 q.property.2
def chainLong {n : Nat} (q : IntervalChain n) : IntervalArrow n := edge q.val.1 q.val.2.2 (le_trans q.property.1 q.property.2)

theorem edge_eq {n : Nat} {p q : IntervalArrow n}
    (hs : edgeSource p = edgeSource q) (ht : edgeTarget p = edgeTarget q) : p = q := by
  apply Subtype.ext
  exact Prod.ext hs ht

/-- Composable interval arrows determine precisely one long arrow. -/
def IntervalComposite {n : Nat} (g f h : IntervalArrow n) : Prop :=
  edgeTarget f = edgeSource g ∧ edgeSource h = edgeSource f ∧ edgeTarget h = edgeTarget g

theorem interval_composite_chain {n : Nat} (g f h : IntervalArrow n) :
    IntervalComposite g f h ↔ ∃ q : IntervalChain n, chainSecond q = g ∧ chainFirst q = f ∧ chainLong q = h := by
  constructor
  · rintro ⟨hfg,hs,ht⟩
    let q : IntervalChain n := ⟨(edgeSource f,edgeTarget f,edgeTarget g),
      f.property, hfg.symm ▸ g.property⟩
    exact ⟨q,edge_eq hfg rfl,edge_eq rfl rfl,edge_eq hs.symm ht.symm⟩
  · rintro ⟨q,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

/-- The actual six graph-field specifications for a finite interval. -/
structure IntervalPresentation (m : Membership A) (n : Nat) (l : IntervalVertex n → A)
    (r : IntervalArrow n → A) (d : CatFields A) : Prop where
  objects : Rep m 2 d.objects (fun x => ∃ i, l i = x)
  arrows : Rep m 2 d.arrows (fun x => ∃ p, r p = x)
  sourceMap : MapOn m d.source d.arrows d.objects
  targetMap : MapOn m d.target d.arrows d.objects
  identMap : MapOn m d.ident d.objects d.arrows
  source : ∀ x y, Graph2 m d.source x y ↔ ∃ p, r p = x ∧ l (edgeSource p) = y
  target : ∀ x y, Graph2 m d.target x y ↔ ∃ p, r p = x ∧ l (edgeTarget p) = y
  ident : ∀ x y, Graph2 m d.ident x y ↔ ∃ i, l i = x ∧ r (edgeIdent i) = y
  comp : Rep m 2 d.comp (fun z => ∃ q : IntervalChain n,
    Triple1 m (r (chainSecond q)) (r (chainFirst q)) (r (chainLong q)) z)

namespace IntervalPresentation
variable {n : Nat} {l : IntervalVertex n → A} {r : IntervalArrow n → A} {d : CatFields A}
variable (P : IntervalPresentation m n l r d) (hl : Function.Injective l) (hr : Function.Injective r)
variable (finite : FirstFiniteSets m)

include P hr in
theorem src_spec (p : IntervalArrow n) (x : A) : Graph2 m d.source (r p) x ↔ l (edgeSource p) = x := by
  rw [P.source]
  constructor
  · rintro ⟨q,hq,hx⟩; have e := hr hq; subst q; exact hx
  · intro h; exact ⟨p,rfl,h⟩

include P hr in
theorem tgt_spec (p : IntervalArrow n) (x : A) : Graph2 m d.target (r p) x ↔ l (edgeTarget p) = x := by
  rw [P.target]
  constructor
  · rintro ⟨q,hq,hx⟩; have e := hr hq; subst q; exact hx
  · intro h; exact ⟨p,rfl,h⟩

include P hl in
theorem id_spec (i : IntervalVertex n) (x : A) : Graph2 m d.ident (l i) x ↔ r (edgeIdent i) = x := by
  rw [P.ident]
  constructor
  · rintro ⟨j,hj,hx⟩; have e := hl hj; subst j; exact hx
  · intro h; exact ⟨i,rfl,h⟩

include P in
theorem decode_comp {g f h : A} (hc : Graph3 m d.comp g f h) :
    ∃ q : IntervalChain n, g = r (chainSecond q) ∧ f = r (chainFirst q) ∧ h = r (chainLong q) := by
  obtain ⟨z,hz,hm⟩ := hc
  obtain ⟨q,hq⟩ := (P.comp z).mp hm
  obtain ⟨hg,hf,hh⟩ := triple_coordinates hz hq
  exact ⟨q,hg,hf,hh⟩

include P hr finite in
theorem comp_spec (g f h : IntervalArrow n) :
    Graph3 m d.comp (r g) (r f) (r h) ↔ IntervalComposite g f h := by
  constructor
  · intro hc
    obtain ⟨q,hg,hf,hh⟩ := P.decode_comp hc
    exact (interval_composite_chain g f h).mpr ⟨q,hr hg.symm,hr hf.symm,hr hh.symm⟩
  · intro hc
    obtain ⟨q,rfl,rfl,rfl⟩ := (interval_composite_chain g f h).mp hc
    obtain ⟨z,hz⟩ := exists_triple finite (r (chainSecond q)) (r (chainFirst q)) (r (chainLong q))
    exact ⟨z,hz,(P.comp z).mpr ⟨q,hz⟩⟩

include P hl hr in
theorem composable_spec (g f : IntervalArrow n) :
    Composable m d (r g) (r f) ↔ edgeTarget f = edgeSource g := by
  constructor
  · rintro ⟨_,_,x,ht,hs⟩
    exact hl (((P.tgt_spec hr f x).mp ht).trans ((P.src_spec hr g x).mp hs).symm)
  · intro e
    exact ⟨(P.arrows _).mpr ⟨g,rfl⟩,(P.arrows _).mpr ⟨f,rfl⟩,l (edgeTarget f),
      (P.tgt_spec hr f _).mpr rfl,(P.src_spec hr g _).mpr (congrArg l e.symm)⟩

include P hl hr finite in
theorem laws : CatLaws m d := by
  refine ⟨P.sourceMap,P.targetMap,P.identMap,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨q,hq⟩ := (P.comp z).mp hz
    exact ⟨_,_,_,hq,(P.composable_spec hl hr _ _).mpr rfl,(P.arrows _).mpr ⟨chainLong q,rfl⟩⟩
  · intro g f hgf
    obtain ⟨g',rfl⟩ := (P.arrows g).mp hgf.1
    obtain ⟨f',rfl⟩ := (P.arrows f).mp hgf.2.1
    have e := (P.composable_spec hl hr g' f').mp hgf
    have hfg : edgeSource f' ≤ edgeTarget g' := by
      apply le_trans f'.property
      change edgeTarget f' ≤ edgeTarget g'
      rw [e]
      exact g'.property
    let h : IntervalArrow n := edge (edgeSource f') (edgeTarget g') hfg
    refine ⟨r h,⟨(P.arrows _).mpr ⟨h,rfl⟩,(P.comp_spec hr finite _ _ _).mpr ⟨e,rfl,rfl⟩⟩,?_⟩
    intro k hk
    obtain ⟨k',rfl⟩ := (P.arrows k).mp hk.1
    obtain ⟨_,hs,ht⟩ := (P.comp_spec hr finite _ _ _).mp hk.2
    exact congrArg r (edge_eq hs ht)
  · intro g f h x hc
    obtain ⟨q,rfl,rfl,rfl⟩ := P.decode_comp hc
    constructor
    · exact (P.src_spec hr (chainLong q) x).trans (P.src_spec hr (chainFirst q) x).symm
    · exact (P.tgt_spec hr (chainLong q) x).trans (P.tgt_spec hr (chainSecond q) x).symm
  · intro x i hi
    obtain ⟨j,hj,hk⟩ := (P.ident x i).mp hi
    subst x; subst i
    exact ⟨(P.src_spec hr _ _).mpr rfl,(P.tgt_spec hr _ _).mpr rfl⟩
  · intro f x i hf hi
    obtain ⟨p,hp,hx⟩ := (P.target f x).mp hf
    subst f; subst x
    have h := (P.id_spec hl (edgeTarget p) i).mp hi
    subst i
    exact (P.comp_spec hr finite _ _ _).mpr ⟨rfl,rfl,rfl⟩
  · intro f x i hf hi
    obtain ⟨p,hp,hx⟩ := (P.source f x).mp hf
    subst f; subst x
    have h := (P.id_spec hl (edgeSource p) i).mp hi
    subst i
    exact (P.comp_spec hr finite _ _ _).mpr ⟨rfl,rfl,rfl⟩
  · intro k g f u v w z h1 h2 h3 h4
    obtain ⟨q,rfl,rfl,rfl⟩ := P.decode_comp h1
    obtain ⟨q',rfl,hg,rfl⟩ := P.decode_comp h2
    obtain ⟨q'',hk,hu,rfl⟩ := P.decode_comp h3
    obtain ⟨q''',hv,hf,rfl⟩ := P.decode_comp h4
    have e2 := hr hk
    have e3 := hr hu
    have e4 := hr hv
    have e5 := hr hf
    apply congrArg r
    apply edge_eq
    · change edgeSource (chainFirst q'') = edgeSource (chainFirst q''')
      have h₃ := congrArg edgeSource e3
      have h₅ := congrArg edgeSource e5
      exact h₃.symm.trans h₅
    · have h₂ := congrArg edgeTarget e2
      have h₄ := congrArg edgeTarget e4
      change edgeTarget (chainSecond q'') = edgeTarget (chainSecond q''')
      exact h₂.symm.trans h₄

end IntervalPresentation

/-- Build the exact interval records using finite images of vertices, edges,
and three-element chains, rather than any assumed finite-category axiom. -/
theorem interval_category_fields (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (n : Nat) (l : IntervalVertex n → A) (hl : Function.Injective l) :
    ∃ (d : CatFields A) (r : IntervalArrow n → A), Function.Injective r ∧
      IntervalPresentation m n l r d ∧ CatLaws m d := by
  classical
  let r : IntervalArrow n → A := fun p => pairLabel finite (l (edgeSource p)) (l (edgeTarget p))
  have hr : Function.Injective r := by
    intro p q h
    obtain ⟨hs,ht⟩ := pairLabel_inj finite h
    exact edge_eq (hl hs) (hl ht)
  obtain ⟨ob,hob⟩ := finite_image_rep sep l
  obtain ⟨ar,har⟩ := finite_image_rep sep r
  obtain ⟨s,hs,hss⟩ := finite_map sep finite edgeSource r l hr har hob
  obtain ⟨t,ht,htt⟩ := finite_map sep finite edgeTarget r l hr har hob
  obtain ⟨i,hi,hii⟩ := finite_map sep finite edgeIdent l r hl hob har
  let tc : IntervalChain n → A := fun q => pairLabel finite (r (chainSecond q))
    (pairLabel finite (r (chainFirst q)) (r (chainLong q)))
  have tcSpec (q : IntervalChain n) : Triple1 m (r (chainSecond q)) (r (chainFirst q)) (r (chainLong q)) (tc q) :=
    ⟨_,pairLabel_spec finite _ _,pairLabel_spec finite _ _⟩
  obtain ⟨cmp,hcmp⟩ := finite_image_rep sep tc
  let d : CatFields A := ⟨ob,ar,s,t,i,cmp⟩
  have P : IntervalPresentation m n l r d := by
    refine ⟨hob,har,hs,ht,hi,hss,htt,hii,?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨q,rfl⟩ := (hcmp z).mp hz
      exact ⟨q,tcSpec q⟩
    · rintro ⟨q,hq⟩
      exact (hcmp z).mpr ⟨q,by
        obtain ⟨p,hp,hp'⟩ := hq
        have e := pair_code_unique ext1 hp (pairLabel_spec finite _ _)
        subst p
        exact (pair_code_unique ext1 hp' (pairLabel_spec finite _ _)).symm⟩
  exact ⟨d,r,hr,P,P.laws hl hr finite⟩

end MLEST.CompositionArithmetic.InternalCat
