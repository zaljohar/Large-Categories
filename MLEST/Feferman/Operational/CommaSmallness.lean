import MLEST.Feferman.Operational.FefermanCandidate

/-! Represented dependent unions and small comma indices. The bound on
fiberwise injection grades is explicit. Nothing here claims an implication
from unbounded individual finite-grade witnesses to a uniform bound. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

-- A represented embedding of the square of the chosen size reservoir.
-- Only its restriction to the square is used.
def ReservoirSquare (m : Membership A) (t : Nat) (R : A) (p : Nat) (P : A) : Prop :=
  (∀ a b, m t a R → m t b R → ∃! w, m t w R ∧ Ter m p P a b w) ∧
  (∀ a b a' b' w, m t a R → m t b R → m t a' R → m t b' R →
    m t w R → Ter m p P a b w → Ter m p P a' b' w → a=a' ∧ b=b')

def FiberInjection (m : Membership A) (j : Nat) (J x : A)
    (k : Nat) (f : A) (t : Nat) (R : A) : Prop :=
  (∀ z, m k z f → ∃ y v, Pair1 m y v z ∧ Bin m j J x y ∧ m t v R) ∧
  (∀ y, Bin m j J x y → ∃! v, Bin m k f y v) ∧
  (∀ y y' v, Bin m k f y v → Bin m k f y' v → y=y')

theorem index_injection_read {i t k : Nat} {I R f x y : A}
    (H : IndexInjection m i I t R k f) (h : Bin m k f x y) : m i x I ∧ m t y R := by
  obtain ⟨z,hz,hm⟩ := h
  obtain ⟨x',y',hz',hx,hy⟩ := H.1 z hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hz hz'
  exact ⟨hx,hy⟩

theorem fiber_injection_read {j k t : Nat} {J x f R y v : A}
    (H : FiberInjection m j J x k f t R) (h : Bin m k f y v) : Bin m j J x y ∧ m t v R := by
  obtain ⟨z,hz,hm⟩ := h
  obtain ⟨y',v',hz',hy,hv⟩ := H.1 z hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hz hz'
  exact ⟨hy,hv⟩

-- The choice relation quantifies over *codes at k*, not over arbitrary
-- functions. Its exact finite-language definition lives at max(i,j,k,t)+1.
theorem select_fiber_injections (U : GraphModel m) {i j k t : Nat}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (ht : 2 ≤ t)
    {I J R : A} (H : ∀ x, m i x I → ∃ f, FiberInjection m j J x k f t R) :
    ∃ q, (∀ x f, Bin m (max (max i j) (max k t)+1) q x f →
      m i x I ∧ FiberInjection m j J x k f t R) ∧
      (∀ x, m i x I → ∃! f, Bin m (max (max i j) (max k t)+1) q x f) := by
  let n := max (max i j) (max k t)+1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have E : ∃ z, ExactBin m n z (fun x f => m i x I ∧ FiberInjection m j J x k f t R) := by
    dsimp [n]
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨z,E⟩ := E
  obtain ⟨q,sub,total⟩ := U.rc n hn z
  refine ⟨q,?_,?_⟩
  · rintro x f ⟨w,hw,hm⟩
    exact (bin_read U.finite E x f).mp ⟨w,hw,(sub w hm).1⟩
  · intro x hx
    obtain ⟨f,hf⟩ := H x hx
    exact total x ⟨f,(bin_read U.finite E x f).mpr ⟨hx,hf⟩⟩

-- Pairwise coding of the injection into R. Notice that J is a collection
-- of first-membership pair labels, not a union of the fiber-code labels.
def DependentEmbeddingRel (m : Membership A) (j n l k p t : Nat)
    (J q e P R : A) (z w : A) : Prop :=
  m j z J ∧ ∃ x y f a b, Pair1 m x y z ∧ Bin m n q x f ∧
    Bin m l e x a ∧ Bin m k f y b ∧ m t w R ∧ Ter m p P a b w

set_option maxHeartbeats 32000000 in
theorem small_dependent_pairs (U : GraphModel m) {i j k t p : Nat}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 2 ≤ p)
    {I J R P : A} (SI : IndexSmall m i I t R) (Sq : ReservoirSquare m t R p P)
    (Jtyped : ∀ z, m j z J → ∃ x y, Pair1 m x y z ∧ m i x I)
    (Fib : ∀ x, m i x I → ∃ f, FiberInjection m j J x k f t R) : IndexSmall m j J t R := by
  obtain ⟨l,e,hl,E⟩ := SI
  obtain ⟨q,Q,QT⟩ := select_fiber_injections U hi hj hk ht Fib
  let n := max (max i j) (max k t)+1
  let g := max (max (max j n) (max l k)) (max p t)+1
  have hg : 2 ≤ g := by dsimp [g]; omega
  have H : ∃ h, ExactBin m g h (DependentEmbeddingRel m j n l k p t J q e P R) := by
    dsimp [g]
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨h,H⟩ := H
  have read := bin_read U.finite H
  refine ⟨g,h,hg,?_,?_,?_⟩
  · intro z hz
    obtain ⟨v,w,hp',hv,x,y,f,a,b,hxy,hq,he,hf,hw,hs⟩ := (H z).mp hz
    exact ⟨v,w,hp',hv,hw⟩
  · intro z hz
    obtain ⟨x,y,hxy,hx⟩ := Jtyped z hz
    obtain ⟨f,hf,hfu⟩ := QT x hx
    obtain ⟨a,ha,hau⟩ := E.2.1 x hx
    have FI := (Q x f hf).2
    obtain ⟨b,hb,hbu⟩ := FI.2.1 y ⟨z,hxy,hz⟩
    have haR := (index_injection_read E ha).2
    have hbR := (fiber_injection_read FI hb).2
    obtain ⟨w,hw,hwu⟩ := Sq.1 a b haR hbR
    refine ⟨w,(read z w).mpr ⟨hz,x,y,f,a,b,hxy,hf,ha,hb,hw.1,hw.2⟩,?_⟩
    intro w' hw'
    obtain ⟨_,x',y',f',a',b',hxy',hf',ha',hb',hw'R,hs'⟩ := (read z w').mp hw'
    obtain ⟨rfl,rfl⟩ := pair_coordinates hxy' hxy
    have ef := hfu f' hf'
    subst f'
    have ea := hau a' ha'
    subst a'
    have eb := hbu b' hb'
    subst b'
    exact hwu w' ⟨hw'R,hs'⟩
  · intro z z' w hw hw'
    obtain ⟨_,x,y,f,a,b,hxy,hq,he,hf,hwR,hs⟩ := (read z w).mp hw
    obtain ⟨_,x',y',f',a',b',hxy',hq',he',hf',_,hs'⟩ := (read z' w).mp hw'
    have FI := (Q x f hq).2
    have FI' := (Q x' f' hq').2
    obtain ⟨ea,eb⟩ := Sq.2 a b a' b' w (index_injection_read E he).2
      (fiber_injection_read FI hf).2 (index_injection_read E he').2
      (fiber_injection_read FI' hf').2 hwR hs hs'
    subst a'; subst b'
    have ex := E.2.2 x x' a he he'
    subst x'
    obtain ⟨f0,_,fu⟩ := QT x (Q x f hq).1
    have ef := (fu f hq).trans (fu f' hq').symm
    subst f'
    have ey := FI.2.2 y y' b hf hf'
    subst y'
    exact pair_code_unique U.core.ext1 hxy hxy'

-- Local smallness with a common *witness grade* on hom injections. This
-- is deliberately stronger than LocallyIndexSmall (which has an external
-- existential grade per hom). The actual injections are selected above.
def HomInjectionAt (m : Membership A) (B : CatFields A) (a b : A)
    (k : Nat) (f : A) (t : Nat) (R : A) : Prop :=
  (∀ z, m k z f → ∃ u v, Pair1 m u v z ∧ Hom m B a b u ∧ m t v R) ∧
  (∀ u, Hom m B a b u → ∃! v, Bin m k f u v) ∧
  (∀ u u' v, Bin m k f u v → Bin m k f u' v → u=u')

def UniformHomSmall (m : Membership A) (B : CatFields A) (k t : Nat) (R : A) : Prop :=
  ∀ a b, Ob m B a → Ob m B b → ∃ f, HomInjectionAt m B a b k f t R

theorem restrict_hom_fiber (U : GraphModel m) {B : CatFields A} {j k t : Nat}
    (hj : 2 ≤ j) (hk : 2 ≤ k) {J x a b f R : A}
    (H : HomInjectionAt m B a b k f t R) (sub : ∀ u, Bin m j J x u → Hom m B a b u) :
    ∃ g, FiberInjection m j J x (max j k+1) g t R := by
  have E : ∃ g, ExactBin m (max j k+1) g (fun u v => Bin m j J x u ∧ Bin m k f u v) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨g,E⟩ := E
  have read := bin_read U.finite E
  refine ⟨g,?_,?_,?_⟩
  · intro z hz
    obtain ⟨u,v,hp,hu,hv⟩ := (E z).mp hz
    obtain ⟨w,hw,hm⟩ := hv
    obtain ⟨u',v',hw',_,hvR⟩ := H.1 w hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hw hw'
    exact ⟨u,v,hp,hu,hvR⟩
  · intro u hu
    obtain ⟨v,hv,hvu⟩ := H.2.1 u (sub u hu)
    exact ⟨v,(read u v).mpr ⟨hu,hv⟩,fun v' hv' => hvu v' ((read u v').mp hv').2⟩
  · intro u u' v hu hu'
    exact H.2.2 u u' v ((read u v).mp hu).2 ((read u' v).mp hu').2

-- Object labels (a,u) and arrow labels (f,u'), where u' is the arrow
-- from the target of K(f) to b. The source u is forced to be u' K(f).
def CommaArrowIndex (m : Membership A) (D B : CatFields A) (K : FunFields A)
    (b f u' : A) : Prop :=
  m 2 f D.arrows ∧ ∃ a a' kf u, Hom m D a a' f ∧ Graph2 m K.arrMap f kf ∧
    CommaIndex m D B K b a' u' ∧ CommaIndex m D B K b a u ∧ Co m B u' kf u

theorem comma_object_indices (U : GraphModel m) {D B : CatFields A} {K : FunFields A} (b : A) :
    ∃ J, ExactBin m 3 J (CommaIndex m D B K b) := by
  apply graph_comprehend U.core (by decide)
  fo_def

theorem comma_arrow_indices (U : GraphModel m) {D B : CatFields A} {K : FunFields A} (b : A) :
    ∃ J, ExactBin m 3 J (CommaArrowIndex m D B K b) := by
  apply graph_comprehend U.core (by decide)
  fo_def

set_option maxHeartbeats 32000000 in
theorem small_comma_objects (U : GraphModel m) {D B : CatFields A} {K : FunFields A}
    (HK : FunOn m D B K) {k t p : Nat} (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 2 ≤ p)
    {R P b : A} (hb : Ob m B b) (DS : IndexSmall m 2 D.objects t R)
    (BS : UniformHomSmall m B k t R) (Sq : ReservoirSquare m t R p P) :
    ∃ J, ExactBin m 3 J (CommaIndex m D B K b) ∧ IndexSmall m 3 J t R := by
  obtain ⟨J,Jrep⟩ := comma_object_indices U (D := D) (B := B) (K := K) b
  have read := bin_read U.finite Jrep
  refine ⟨J,Jrep,?_⟩
  apply small_dependent_pairs U (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)
    (show 2 ≤ max 3 k+1 by omega) ht hp DS Sq
  · intro z hz
    obtain ⟨a,u,hp',ha,_⟩ := (Jrep z).mp hz
    exact ⟨a,u,hp',ha⟩
  · intro a ha
    obtain ⟨ka,hka,_⟩ := HK.objects.2 a ha
    obtain ⟨f,H⟩ := BS ka b hka.1 hb
    apply restrict_hom_fiber U (by decide : 2 ≤ 3) hk H
    intro u hu
    obtain ⟨_,ka',hk',hh⟩ := (read a u).mp hu
    have eq := graph_functional HK.objects hk' hka.2
    exact eq ▸ hh

set_option maxHeartbeats 32000000 in
theorem small_comma_arrows (U : GraphModel m) {D B : CatFields A} {K : FunFields A}
    (LD : CatLaws m D) (HK : FunOn m D B K) {k t p : Nat} (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 2 ≤ p)
    {R P b : A} (hb : Ob m B b) (DS : IndexSmall m 2 D.arrows t R)
    (BS : UniformHomSmall m B k t R) (Sq : ReservoirSquare m t R p P) :
    ∃ J, ExactBin m 3 J (CommaArrowIndex m D B K b) ∧ IndexSmall m 3 J t R := by
  obtain ⟨J,Jrep⟩ := comma_arrow_indices U (D := D) (B := B) (K := K) b
  have read := bin_read U.finite Jrep
  refine ⟨J,Jrep,?_⟩
  apply small_dependent_pairs U (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)
    (show 2 ≤ max 3 k+1 by omega) ht hp DS Sq
  · intro z hz
    obtain ⟨f,u,hp',hf,_⟩ := (Jrep z).mp hz
    exact ⟨f,u,hp',hf⟩
  · intro f hf
    obtain ⟨a',ha',_⟩ := LD.2.1.2 f hf
    obtain ⟨ka,hka,_⟩ := HK.objects.2 a' ha'.1
    obtain ⟨g,H⟩ := BS ka b hka.1 hb
    apply restrict_hom_fiber U (by decide : 2 ≤ 3) hk H
    intro u hu
    obtain ⟨_,a,d,kf,v,had,_,hd,_,_⟩ := (read f u).mp hu
    have eq := graph_functional LD.2.1 had.2 ha'.2
    subst d
    obtain ⟨_,ka',hk',hh⟩ := hd
    have eq' := graph_functional HK.objects hk' hka.2
    exact eq' ▸ hh

-- Every arrow label (f,u') determines a unique source leg; the pair
-- encoding has not identified distinct comma arrows with equal targets.
theorem comma_source_unique {D B : CatFields A} {K : FunFields A}
    (LB : CatLaws m B) (HK : FunOn m D B K) {f k k' u u' v : A}
    (h : Graph2 m K.arrMap f k) (h' : Graph2 m K.arrMap f k')
    (c : Co m B v k u) (c' : Co m B v k' u') : u=u' := by
  have eq := graph_functional HK.arrows h h'
  subst k'
  exact co_unique LB c c'

end MLEST.Feferman.Operational
