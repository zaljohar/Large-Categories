import MLEST.Feferman.Operational.Comparison

/-! Arbitrary finite-grade H and alpha on fixed second-level input
categories. The induced pointwise cocone is constructed by same-grade
fixed-container comprehension; no bound on genuine colimit grades is used. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

def MapGrade (m : Membership A) (t : Nat) (g d c : A) : Prop :=
  (∀ p, m t p g → ∃ x y, Pair1 m x y p ∧ m 2 x d ∧ m 2 y c) ∧
  ∀ x, m 2 x d → ∃! y, m 2 y c ∧ Bin m t g x y

theorem grade_endpoints {t : Nat} {g d c x y : A} (H : MapGrade m t g d c)
    (h : Bin m t g x y) : m 2 x d ∧ m 2 y c := by
  obtain ⟨p,hp,hm⟩ := h
  obtain ⟨x',y',hp',hx,hy⟩ := H.1 p hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
  exact ⟨hx,hy⟩

theorem grade_functional {t : Nat} {g d c x y z : A} (H : MapGrade m t g d c)
    (hy : Bin m t g x y) (hz : Bin m t g x z) : y=z := by
  obtain ⟨w,_,hu⟩ := H.2 x (grade_endpoints H hy).1
  exact (hu y ⟨(grade_endpoints H hy).2,hy⟩).trans (hu z ⟨(grade_endpoints H hz).2,hz⟩).symm

structure FunGrade (m : Membership A) (B C : CatFields A) (t : Nat) (o h : A) : Prop where
  objects : MapGrade m t o B.objects C.objects
  arrows : MapGrade m t h B.arrows C.arrows
  source : ∀ f f' x x', Bin m t h f f' → Bin m t o x x' →
    Graph2 m B.source f x → Graph2 m C.source f' x'
  target : ∀ f f' x x', Bin m t h f f' → Bin m t o x x' →
    Graph2 m B.target f x → Graph2 m C.target f' x'
  ident : ∀ x x' i i', Bin m t o x x' → Id m B x i → Bin m t h i i' → Id m C x' i'
  comp : ∀ g f k g' f' k', Co m B g f k → Bin m t h g g' → Bin m t h f f' →
    Bin m t h k k' → Co m C g' f' k'

-- Graph for α : F => H K, with K and F read in the original grade.
def AlongTyped (m : Membership A) (C : CatFields A) (K F : FunFields A) (t : Nat) (o a v : A) : Prop :=
  ∃ ka fa d, Graph2 m K.objMap a ka ∧ Graph2 m F.objMap a fa ∧
    Bin m t o ka d ∧ Hom m C fa d v

structure AlongNat (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (t : Nat) (o h alpha : A) : Prop where
  exactGraph : ∀ p, m t p alpha → ∃ a v, Pair1 m a v p ∧ Ob m S a ∧ AlongTyped m C K F t o a v
  total : ∀ a, Ob m S a → ∃! v, Bin m t alpha a v
  natural : ∀ a a' f kf ff hf v v' x y, Hom m S a a' f →
    Graph2 m K.arrMap f kf → Graph2 m F.arrMap f ff → Bin m t h kf hf →
    Bin m t alpha a v → Bin m t alpha a' v' → Co m C v' ff x → Co m C hf v y → x=y

theorem along_typed {t : Nat} {o h alpha a v : A}
    (H : AlongNat m S B C K F t o h alpha) (hv : Bin m t alpha a v) :
    Ob m S a ∧ AlongTyped m C K F t o a v := by
  obtain ⟨p,hp,hm⟩ := hv
  obtain ⟨a',v',hp',ha,ht⟩ := H.exactGraph p hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
  exact ⟨ha,ht⟩

def Induced (m : Membership A) (S B C : CatFields A) (K : FunFields A)
    (t : Nat) (h alpha b a u l : A) : Prop :=
  CommaIndex m S B K b a u ∧ ∃ v w, Bin m t alpha a v ∧ Bin m t h u w ∧ Co m C w v l

theorem induced_cocone (finite : FirstFiniteSets m) {r t : Nat} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (htr : t ≤ r) (sep : FixedCompAt m r) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) {o h alpha b c : A}
    (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (hb : Bin m t o b c) :
    ∃ g, ExactTer m r g (Induced m S B C K t h alpha b) ∧ CoconeAt m S B C K F r b c g := by
  have he : ∃ g, ExactTer m r g (Induced m S B C K t h alpha b) := by
    apply fixed_comprehend sep
    fo_fixed
  obtain ⟨g,hg⟩ := he
  have read := ter_read finite hg
  have legHom : ∀ a u v w, CommaIndex m S B K b a u → Bin m t alpha a v → Bin m t h u w →
      ∃ fa d, Graph2 m F.objMap a fa ∧ Hom m C fa d v ∧ Hom m C d c w := by
    intro a u v w hi hv hw
    obtain ⟨ha,ka,hka,hu⟩ := hi
    obtain ⟨_,ka',fa,d,hka',hfa,hd,hv'⟩ := along_typed N hv
    have e := graph_functional HK.objects hka' hka
    subst ka'
    exact ⟨fa,d,hfa,hv',H.source u w ka d hw hd hu.1,H.target u w b c hw hb hu.2⟩
  refine ⟨g,hg,(grade_endpoints H.objects hb).2,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,u,l,hp',hi,v,w,hv,hw,hco⟩ := (hg p).mp hp
    obtain ⟨fa,d,hfa,hv',hw'⟩ := legHom a u v w hi hv hw
    exact ⟨a,u,l,hp',hi,fa,hfa,co_hom LC hv' hw' hco⟩
  · intro a u hi
    have hi' := hi
    obtain ⟨ha,ka,hka,hu⟩ := hi'
    obtain ⟨v,hv,hvu⟩ := N.total a ha
    obtain ⟨w,hw,_⟩ := H.arrows.2 u (graph_endpoints LB.1 hu.1).1
    obtain ⟨fa,d,hfa,hv',hw'⟩ := legHom a u v w hi hv hw.2
    obtain ⟨l,hco,_⟩ := co_exists LC hv' hw'
    refine ⟨l,(read a u l).mpr ⟨hi,v,w,hv,hw.2,hco⟩,?_⟩
    intro l' hl'
    obtain ⟨_,v',w',hv',hw',hco'⟩ := (read a u l').mp hl'
    have ev := hvu v' hv'
    have ew := grade_functional H.arrows hw' hw.2
    subst v'
    subst w'
    exact co_unique LC hco' hco
  · intro a a' f kf ff u u' l l' hf hk hff hco hl hl'
    obtain ⟨hi,v,w,hv,hw,hwl⟩ := (read a u l).mp hl
    obtain ⟨hi',v',w',hv',hw',hw'l'⟩ := (read a' u' l').mp hl'
    obtain ⟨ha,ka,hka,hu⟩ := hi
    obtain ⟨ha',ka',hka',hu'⟩ := hi'
    have hkh : Hom m B ka ka' kf := ⟨HK.source f kf a ka hk hka hf.1,
      HK.target f kf a' ka' hk hka' hf.2⟩
    obtain ⟨j,hj,_⟩ := H.arrows.2 kf (graph_endpoints LB.1 hkh.1).1
    have hjcomp := H.comp u' kf u w' j w hco hw' hj.2 hw
    obtain ⟨_,ka0,fa,d,hka0,hfa,hd,hvH⟩ := along_typed N hv
    obtain ⟨_,ka1,fa',d',hka1,hfa',hd',hv'H⟩ := along_typed N hv'
    have e0 := graph_functional HK.objects hka0 hka
    have e1 := graph_functional HK.objects hka1 hka'
    subst ka0
    subst ka1
    have hffH : Hom m C fa fa' ff := ⟨HF.source f ff a fa hff hfa hf.1,
      HF.target f ff a' fa' hff hfa' hf.2⟩
    have hjH : Hom m C d d' j := ⟨H.source kf j ka d hj.2 hd hkh.1,
      H.target kf j ka' d' hj.2 hd' hkh.2⟩
    have hw'H : Hom m C d' c w' := ⟨H.source u' w' ka' d' hw' hd' hu'.1,
      H.target u' w' b c hw' hb hu'.2⟩
    obtain ⟨x,hx,hxH⟩ := co_exists LC hffH hv'H
    obtain ⟨y,hy,_⟩ := co_exists LC hvH hjH
    have eq := N.natural a a' f kf ff j v v' x y hf hk hff hj.2 hv hv' hx hy
    subst y
    obtain ⟨z,hz,_⟩ := co_exists LC hxH hw'H
    have eqz : z=l := co_assoc LC hy hjcomp hz hwl
    subst z
    obtain ⟨z',hz',_⟩ := co_exists LC hffH (co_hom LC hv'H hw'H hw'l')
    have e : l=z' := co_assoc LC hx hw'l' hz hz'
    exact e.symm ▸ hz'

-- General-grade pointwise mediating graph. All variable containers have
-- grade below the output grade.
def MediatorAt (m : Membership A) (C : CatFields A) (r t : Nat)
    (q o h alpha b v : A) : Prop :=
  ∃ c g d, Selected m r q b c g ∧ Bin m t o b d ∧ Hom m C c d v ∧
    ∀ a u l ah uh k, Ter m r g a u l → Bin m t alpha a ah → Bin m t h u uh →
      Co m C uh ah k → Co m C v l k

theorem mediator_at_graph (T : GraphCore m) {r t : Nat} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (C : CatFields A) (q o h alpha : A) :
    ∃ e, ExactBin m (max (r+1) t+1) e (MediatorAt m C r t q o h alpha) := by
  apply graph_comprehend T (by omega)
  fo_def

theorem mediator_total (finite : FirstFiniteSets m) {r t : Nat} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (htr : t ≤ r) (sep : FixedCompAt m r) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) {q o h alpha b : A}
    (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (Q : ValidSelection m S B C K F r q) (hb : Ob m B b) :
    ∃! v, MediatorAt m C r t q o h alpha b v := by
  obtain ⟨c,g,hcg⟩ := Q.2.1 b hb
  obtain ⟨d,hd,_⟩ := H.objects.2 b hb
  have hc := (Q.1 b c g hcg).2
  obtain ⟨k,hk,hkc⟩ := induced_cocone finite hr ht htr sep LB LC HK HF H N hd.2
  obtain ⟨v,hv,hu⟩ := hc.2 d k hkc
  have read := ter_read finite hk
  refine ⟨v,⟨c,g,d,hcg,hd.2,hv.1,?_⟩,?_⟩
  · intro a u l ah uh z hl hah huh hz
    exact hv.2 a u l z hl ((read a u z).mpr ⟨(leg_info hc.1 hl).1,ah,uh,hah,huh,hz⟩)
  · rintro w ⟨c',g',d',hcg',hd',hwt,hfac⟩
    obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hcg' hcg
    have eq := grade_functional H.objects hd' hd.2
    subst d'
    apply hu
    refine ⟨hwt,?_⟩
    intro a u l l' hl hl'
    obtain ⟨_,ah,uh,hah,huh,hz⟩ := (read a u l').mp hl'
    exact hfac a u l ah uh l' hl hah huh hz

end MLEST.Feferman.Operational
