import MLEST.Feferman.Operational.InducedCocone

/-! Factorization over actual membership-coded colimits. The mediator
is not a decoded Lean function assumed to be representable. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

theorem mediator_components {r t : Nat} {q o h alpha b c g d v : A}
    (H : FunGrade m B C t o h) (Q : ValidSelection m S B C K F r q)
    (hc : Selected m r q b c g) (hd : Bin m t o b d)
    (hv : MediatorAt m C r t q o h alpha b v) :
    Hom m C c d v ∧ ∀ a u l ah uh k, Ter m r g a u l → Bin m t alpha a ah →
      Bin m t h u uh → Co m C uh ah k → Co m C v l k := by
  obtain ⟨c',g',d',hc',hd',hv',hf⟩ := hv
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hc' hc
  have e := grade_functional H.objects hd' hd
  subst d'
  exact ⟨hv',hf⟩

-- The unit generates every leg of the pointwise colimit by a represented
-- arrow of the Kan functor, with no external choice of its components.
theorem lan_unit_generates (LB : CatLaws m B) (HK : FunOn m S B K)
    {r : Nat} {q b c g a ka u l v w : A} (Q : ValidSelection m S B C K F r q)
    (hc : Selected m r q b c g) (hka : Graph2 m K.objMap a ka)
    (hu : Hom m B ka b u) (hl : Ter m r g a u l)
    (hv : LanUnit m B K r q a v) (hw : LanArrow m B C r q u w) : Co m C w v l := by
  obtain ⟨ka',c',g',i,hka',hc',hi,hv'⟩ := hv
  have e := graph_functional HK.objects hka' hka
  subst ka'
  exact (lan_arrow_components LB Q hu hc' hc hw).2 a i u v l (co_rightId LB hu hi) hv' hl

-- Equation beta(K a) eta(a) = alpha(a) on the actual arrow labels.
theorem mediator_unit (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) {r t : Nat} {q o h alpha a b c g d v e z : A}
    (H : FunGrade m B C t o h) (Q : ValidSelection m S B C K F r q)
    (hka : Graph2 m K.objMap a b) (hc : Selected m r q b c g)
    (hd : Bin m t o b d) (hv : MediatorAt m C r t q o h alpha b v)
    (he : LanUnit m B K r q a e) (hz : Bin m t alpha a z)
    (N : AlongNat m S B C K F t o h alpha) : Co m C v e z := by
  obtain ⟨b',c',g',i,hka',hc',hi,he'⟩ := he
  have eq := graph_functional HK.objects hka' hka
  subst b'
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hc' hc
  have hi' := ident_hom LB hi
  obtain ⟨j,hj,_⟩ := H.arrows.2 i (graph_endpoints LB.1 hi'.1).1
  have hj' := H.ident b d i j hd hi hj.2
  obtain ⟨_,ka,fa,d',hka'',_,hd',hzh⟩ := along_typed N hz
  have ek := graph_functional HK.objects hka'' hka
  subst ka
  have ed := grade_functional H.objects hd' hd
  subst d'
  exact (mediator_components H Q hc hd hv).2 a i e z j z he' hz hj.2 (co_leftId LC hzh hj')

-- Naturality, using a concrete reindexed cocone and the grade-r universal
-- property; all intermediate cocones are represented by FCC at grade r.
theorem mediator_natural (finite : FirstFiniteSets m) {r t : Nat} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (htr : t ≤ r) (sep : FixedCompAt m r) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q o h alpha b b' u a j v v' x y : A}
    (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (Q : ValidSelection m S B C K F r q) (hu : Hom m B b b' u)
    (ha : LanArrow m B C r q u a) (hj : Bin m t h u j)
    (hv : MediatorAt m C r t q o h alpha b v)
    (hv' : MediatorAt m C r t q o h alpha b' v')
    (hx : Co m C v' a x) (hy : Co m C j v y) : x=y := by
  obtain ⟨c,g,d,hcg,hd,hv,hfac⟩ := hv
  obtain ⟨c',g',d',hcg',hd',hv',hfac'⟩ := hv'
  have hL := lan_arrow_components LB Q hu hcg hcg' ha
  have hg := (Q.1 b c g hcg).2
  have hg' := (Q.1 b' c' g' hcg').2.1
  have hjh : Hom m C d d' j := ⟨H.source u j b d hj hd hu.1,H.target u j b' d' hj hd' hu.2⟩
  obtain ⟨k,hk,hkc⟩ := induced_cocone finite hr ht htr sep LB LC HK HF H N hd'
  obtain ⟨p,hp,hpc⟩ := reindex_cocone finite hr sep LB hu hkc
  have read := ter_read finite hp
  have readk := ter_read finite hk
  obtain ⟨w,_,huniq⟩ := hg.2 d' p hpc
  have hxH := co_hom LC hL.1 hv' hx
  have hyH := co_hom LC hv hjh hy
  have hX : CoconeFactor m C r r c g d' p x := by
    refine ⟨hxH,?_⟩
    intro obj z l l' hl hl'
    obtain ⟨hi,z',hz',hk'⟩ := (read obj z l').mp hl'
    obtain ⟨ha,ka,hka,hz⟩ := hi
    have hzH := co_hom LB hz hu hz'
    obtain ⟨l0,hl0,_⟩ := hg'.2.2.1 obj z' ⟨ha,ka,hka,hzH⟩
    obtain ⟨_,av,uv,hav,huv,hco⟩ := (readk obj z' l').mp hk'
    have h1 := hL.2 obj z z' l l0 hz' hl hl0
    have h2 := hfac' obj z' l0 av uv l' hl0 hav huv hco
    obtain ⟨fa,_,hleg⟩ := (leg_info hg.1 hl).2
    obtain ⟨out,ho,_⟩ := co_exists LC hleg hxH
    have eq : l'=out := co_assoc LC h1 hx h2 ho
    exact eq.symm ▸ ho
  have hY : CoconeFactor m C r r c g d' p y := by
    refine ⟨hyH,?_⟩
    intro obj z l l' hl hl'
    obtain ⟨hi,z',hz',hk'⟩ := (read obj z l').mp hl'
    obtain ⟨ha,ka,hka,hz⟩ := hi
    obtain ⟨_,av,uv',hav,huv',hco⟩ := (readk obj z' l').mp hk'
    obtain ⟨uv,huv,_⟩ := H.arrows.2 z (graph_endpoints LB.1 hz.1).1
    have hcomp := H.comp u z z' j uv uv' hz' hj huv.2 huv'
    obtain ⟨_,ka',fa,d0,hka',hfa,hd0,havH⟩ := along_typed N hav
    have eq := graph_functional HK.objects hka' hka
    subst ka'
    have huvH : Hom m C d0 d uv := ⟨H.source z uv ka d0 huv.2 hd0 hz.1,H.target z uv b d huv.2 hd hz.2⟩
    obtain ⟨mid,hmid,hmidH⟩ := co_exists LC havH huvH
    have h1 := hfac obj z l av uv mid hl hav huv.2 hmid
    obtain ⟨out,hout,_⟩ := co_exists LC hmidH hjh
    have eq' : out=l' := co_assoc LC hmid hcomp hout hco
    subst out
    obtain ⟨fa',_,hleg⟩ := (leg_info hg.1 hl).2
    obtain ⟨out,ho,_⟩ := co_exists LC hleg hyH
    have e : l'=out := co_assoc LC h1 hy hout ho
    exact e.symm ▸ ho
  exact (huniq x hX).trans (huniq y hY).symm

-- Postcomposition by a comparison maps a mediator to the raised mediator.
-- This supplies the componentwise equation used in eventual uniqueness.
theorem mediator_compare (LC : CatLaws m C) {r s t : Nat}
    {qr qs o h alpha b v w z : A}
    (H : FunGrade m B C t o h)
    (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (hv : Comparison m C s r qs qr b v)
    (hw : MediatorAt m C r t qr o h alpha b w) (hz : Co m C w v z) :
    MediatorAt m C s t qs o h alpha b z := by
  obtain ⟨c,g,d,k,hcg,hdk,hv⟩ := hv
  obtain ⟨d',k',e,hdk',he,hw,hfac⟩ := hw
  obtain ⟨ed,ek⟩ := R.2.2 b d' k' d k hdk' hdk
  subst d'
  subst k'
  have hg := (Q.1 b c g hcg).2.1
  have hk := (R.1 b d k hdk).2.1
  have hzH := co_hom LC hv.1 hw hz
  refine ⟨c,g,e,hcg,he,hzH,?_⟩
  intro a u l av uv l' hl hav huv hco
  obtain ⟨mid,hm,_⟩ := hk.2.2.1 a u (leg_info hg hl).1
  have h1 := hv.2 a u l mid hl hm
  have h2 := hfac a u mid av uv l' hm hav huv hco
  obtain ⟨fa,_,hlH⟩ := (leg_info hg hl).2
  obtain ⟨out,ho,_⟩ := co_exists LC hlH hzH
  have eq : l'=out := co_assoc LC h1 hz h2 ho
  exact eq.symm ▸ ho

end MLEST.Feferman.Operational
