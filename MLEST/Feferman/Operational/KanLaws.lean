import MLEST.Feferman.Operational.CoconeReindex

/-! Functor and unit laws on the concrete graph readouts. Original
category codes are read at level two; their new functor maps and unit
are represented at r+2 by lan_graphs. This is not an all-grade code. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A} {r : Nat}

structure FunOn (m : Membership A) (S B : CatFields A) (K : FunFields A) : Prop where
  objects : MapOn m K.objMap S.objects B.objects
  arrows : MapOn m K.arrMap S.arrows B.arrows
  source : ∀ f f' x x', Graph2 m K.arrMap f f' → Graph2 m K.objMap x x' →
      Graph2 m S.source f x → Graph2 m B.source f' x'
  target : ∀ f f' x x', Graph2 m K.arrMap f f' → Graph2 m K.objMap x x' →
      Graph2 m S.target f x → Graph2 m B.target f' x'
  ident : ∀ x x' i i', Graph2 m K.objMap x x' → Graph2 m S.ident x i →
      Graph2 m K.arrMap i i' → Graph2 m B.ident x' i'
  comp : ∀ g f h g' f' h', Graph3 m S.comp g f h →
      Graph2 m K.arrMap g g' → Graph2 m K.arrMap f f' →
      Graph2 m K.arrMap h h' → Graph3 m B.comp g' f' h'

theorem funOn_of_laws (hc : CatRecord m K.dom S) (hd : CatRecord m K.cod B)
    (H : FunLaws m K) : FunOn m S B K := by
  obtain ⟨S',B',hc',_,hd',_,ho,ha,hs,ht,hi,hcomp⟩ := H
  have es := catRecord_unique hc hc'
  have eb := catRecord_unique hd hd'
  subst S'
  subst B'
  exact ⟨ho,ha,hs,ht,hi,hcomp⟩

theorem lan_arrow_components (LB : CatLaws m B) {q b b' c g d h v w : A}
    (Q : ValidSelection m S B C K F r q) (hv : Hom m B b b' v)
    (hc : Selected m r q b c g) (hd : Selected m r q b' d h)
    (hw : LanArrow m B C r q v w) :
    Hom m C c d w ∧ ∀ a u u' l l', Co m B v u u' → Ter m r g a u l →
      Ter m r h a u' l' → Co m C w l l' := by
  obtain ⟨x,y,c',g',d',h',hv',hc',hd',hwt,hfac⟩ := hw
  obtain ⟨hx,hy⟩ := hom_ends LB hv' hv
  subst x
  subst y
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hc' hc
  obtain ⟨rfl,rfl⟩ := Q.2.2 b' d' h' d h hd' hd
  exact ⟨hwt,hfac⟩

theorem lan_ident (LB : CatLaws m B) (LC : CatLaws m C)
    {q b c g i j : A} (Q : ValidSelection m S B C K F r q)
    (hc : Selected m r q b c g) (hi : Id m B b i) (hj : Id m C c j) :
    LanArrow m B C r q i j := by
  have hg := (Q.1 b c g hc).2.1
  refine ⟨b,b,c,g,c,g,ident_hom LB hi,hc,hc,ident_hom LC hj,?_⟩
  intro a u u' l l' hco hl hl'
  obtain ⟨_,ka,_,hu⟩ := (leg_info hg hl).1
  have eq := co_unique LB hco (co_leftId LB hu hi)
  subst u'
  have eq' := leg_unique hg hl hl'
  subst l'
  obtain ⟨fa,_,hlh⟩ := (leg_info hg hl).2
  exact co_leftId LC hlh hj

theorem lan_comp (LB : CatLaws m B) (LC : CatLaws m C)
    {q b b' b'' c g d h e k v v' vv w w' ww : A}
    (Q : ValidSelection m S B C K F r q)
    (hc : Selected m r q b c g) (hd : Selected m r q b' d h) (he : Selected m r q b'' e k)
    (hv : Hom m B b b' v) (hv' : Hom m B b' b'' v') (hvv : Co m B v' v vv)
    (hw : LanArrow m B C r q v w) (hw' : LanArrow m B C r q v' w') (hww : Co m C w' w ww) :
    LanArrow m B C r q vv ww := by
  have hgc := (Q.1 b c g hc).2.1
  have hgd := (Q.1 b' d h hd).2.1
  have hwc := lan_arrow_components LB Q hv hc hd hw
  have hwc' := lan_arrow_components LB Q hv' hd he hw'
  have hwt := co_hom LC hwc.1 hwc'.1 hww
  refine ⟨b,b'',c,g,e,k,co_hom LB hv hv' hvv,hc,he,hwt,?_⟩
  intro a u u'' l l'' hco hl hl''
  obtain ⟨ha,ka,hka,hu⟩ := (leg_info hgc hl).1
  obtain ⟨u',huco,hu'⟩ := co_exists LB hu hv
  obtain ⟨z,hz,_⟩ := co_exists LB hu' hv'
  have eq : z=u'' := co_assoc LB huco hvv hz hco
  subst z
  obtain ⟨l',hl',_⟩ := hgd.2.2.1 a u' ⟨ha,ka,hka,hu'⟩
  have hfirst := hwc.2 a u u' l l' huco hl hl'
  have hsecond := hwc'.2 a u' u'' l' l'' hz hl' hl''
  obtain ⟨fa,_,hll⟩ := (leg_info hgc hl).2
  obtain ⟨z',hz',_⟩ := co_exists LC hll hwt
  have ee : l''=z' := co_assoc LC hfirst hww hsecond hz'
  exact ee.symm ▸ hz'

theorem unit_value (LB : CatLaws m B) (HK : FunOn m S B K)
    {q a b c g i v : A} (Q : ValidSelection m S B C K F r q)
    (ha : Graph2 m K.objMap a b) (hc : Selected m r q b c g) (hi : Id m B b i)
    (hv : LanUnit m B K r q a v) : Ter m r g a i v := by
  obtain ⟨b',c',g',i',ha',hc',hi',hv'⟩ := hv
  have eb : b'=b := graph_functional HK.objects ha' ha
  subst b'
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hc' hc
  have ei := ident_unique LB hi' hi
  subst i'
  exact hv'

theorem lan_unit_total (LB : CatLaws m B) (HK : FunOn m S B K)
    {q a : A} (Q : ValidSelection m S B C K F r q) (ha : Ob m S a) :
    ∃! v, LanUnit m B K r q a v := by
  obtain ⟨b,hb,_⟩ := HK.objects.2 a ha
  obtain ⟨c,g,hcg⟩ := Q.2.1 b hb.1
  have hg := (Q.1 b c g hcg).2.1
  obtain ⟨i,hi,hii⟩ := ident_exists LB hb.1
  obtain ⟨v,hv,hu⟩ := hg.2.2.1 a i ⟨ha,b,hb.2,hii⟩
  exact ⟨v,⟨b,c,g,i,hb.2,hcg,hi,hv⟩,fun v' hv' => hu v' (unit_value LB HK Q hb.2 hcg hi hv')⟩

-- Naturality of the unit, expressed without choosing a graph of functions
-- from the metatheory. The equation compares two actual composite labels.
theorem lan_unit_natural (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q a a' f kf ff v v' w x y : A} (Q : ValidSelection m S B C K F r q)
    (hf : Hom m S a a' f) (hk : Graph2 m K.arrMap f kf) (hff : Graph2 m F.arrMap f ff)
    (hv : LanUnit m B K r q a v) (hv' : LanUnit m B K r q a' v')
    (hw : LanArrow m B C r q kf w)
    (hx : Co m C v' ff x) (hy : Co m C w v y) : x=y := by
  obtain ⟨b,c,g,i,hka,hcg,hi,hleg⟩ := hv
  obtain ⟨b',d,h,j,hka',hdh,hj,hleg'⟩ := hv'
  have hkh : Hom m B b b' kf := ⟨HK.source f kf a b hk hka hf.1,
    HK.target f kf a' b' hk hka' hf.2⟩
  have hgc := (Q.1 b c g hcg).2.1
  have hgd := (Q.1 b' d h hdh).2.1
  have ha := (leg_info hgc hleg).1.1
  obtain ⟨l,hl,_⟩ := hgd.2.2.1 a kf ⟨ha,b,hka,hkh⟩
  have h₁ := hgd.2.2.2 a a' f kf ff kf j l v' hf hk hff (co_leftId LB hkh hj) hl hleg'
  have h₂ := (lan_arrow_components LB Q hkh hcg hdh hw).2 a i kf v l (co_rightId LB hkh hi) hleg hl
  exact (co_unique LC hx h₁).trans (co_unique LC hy h₂).symm

end MLEST.Feferman.Operational
