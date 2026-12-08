import MLEST.Feferman.Operational.GlobalKan

/-! Exact stage functor laws and represented natural comparison maps.
The stage graphs are read at their actual grades, not assumed to be
second-level functor codes. All equalities of transition values are on
original arrow labels. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

theorem lan_obj_typed {r : Nat} {q b c : A}
    (Q : ValidSelection m S B C K F r q) (h : LanObj m r q b c) :
    Ob m B b ∧ Ob m C c := by
  obtain ⟨g,hg⟩ := h
  exact ⟨(Q.1 b c g hg).1,(Q.1 b c g hg).2.1.1⟩

theorem lan_arrow_typed (LB : CatLaws m B) (LC : CatLaws m C)
    {r : Nat} {q v w : A} (h : LanArrow m B C r q v w) :
    m 2 v B.arrows ∧ m 2 w C.arrows := by
  obtain ⟨b,b',c,g,d,k,hv,_,_,hw,_⟩ := h
  exact ⟨(graph_endpoints LB.1 hv.1).1,(graph_endpoints LC.1 hw.1).1⟩

-- Unlike totality alone, this establishes exact MapGrade and all four
-- functor preservation laws for the represented graph fields.
theorem represented_lan_functor (U : GraphModel m) {r : Nat} (hr : 2 ≤ r)
    (LB : CatLaws m B) (LC : CatLaws m C) {q o f : A}
    (Q : ValidSelection m S B C K F r q)
    (O : ExactBin m (r+2) o (LanObj m r q))
    (E : ExactBin m (r+2) f (LanArrow m B C r q)) :
    FunGrade m B C (r+2) o f := by
  have ro := bin_read U.finite O
  have rf := bin_read U.finite E
  constructor
  · constructor
    · intro p hp
      obtain ⟨b,c,hp',hc⟩ := (O p).mp hp
      exact ⟨b,c,hp',(lan_obj_typed Q hc).1,(lan_obj_typed Q hc).2⟩
    · intro b hb
      obtain ⟨c,hc,hu⟩ := lan_obj_total Q hb
      exact ⟨c,⟨(lan_obj_typed Q hc).2,(ro b c).mpr hc⟩,
        fun d hd => hu d ((ro b d).mp hd.2)⟩
  · constructor
    · intro p hp
      obtain ⟨v,w,hp',hw⟩ := (E p).mp hp
      exact ⟨v,w,hp',(lan_arrow_typed LB LC hw).1,(lan_arrow_typed LB LC hw).2⟩
    · intro v hv
      obtain ⟨b,hb,_⟩ := LB.1.2 v hv
      obtain ⟨b',hb',_⟩ := LB.2.1.2 v hv
      obtain ⟨w,hw,hu⟩ := lan_arrow_total U.finite hr (U.fcc r hr) LB Q ⟨hb.2,hb'.2⟩
      exact ⟨w,⟨(lan_arrow_typed LB LC hw).2,(rf v w).mpr hw⟩,
        fun z hz => hu z ((rf v z).mp hz.2)⟩
  · intro v w b c hv hc hs
    obtain ⟨x,y,d,g,e,h,hxy,hd,he,hde,_⟩ := (rf v w).mp hv
    have eq := graph_functional LB.1 hxy.1 hs
    subst x
    have eq := lan_obj_unique Q ⟨g,hd⟩ ((ro b c).mp hc)
    subst d
    exact hde.1
  · intro v w b c hv hc ht
    obtain ⟨x,y,d,g,e,h,hxy,hd,he,hde,_⟩ := (rf v w).mp hv
    have eq := graph_functional LB.2.1 hxy.2 ht
    subst y
    have eq := lan_obj_unique Q ⟨h,he⟩ ((ro b c).mp hc)
    subst e
    exact hde.2
  · intro b c i j hc hi hj
    obtain ⟨g,hg⟩ := (ro b c).mp hc
    obtain ⟨j',hj',_⟩ := ident_exists LC (Q.1 b c g hg).2.1.1
    have eq := (lan_arrow_total U.finite hr (U.fcc r hr) LB Q (ident_hom LB hi)).unique
      ((rf i j).mp hj) (lan_ident LB LC Q hg hi hj')
    exact eq.symm ▸ hj'
  · intro v' v vv w' w ww hco hv' hv hvv
    obtain ⟨x,y,c,g,d,h,hvH,hc,hd,hwH,_⟩ := (rf v w).mp hv
    obtain ⟨y',z,d',h',e,k,hv'H,hd',he,hw'H,_⟩ := (rf v' w').mp hv'
    obtain ⟨_,_,b,hb,hb'⟩ := (co_exact LB hco).1
    have eq := graph_functional LB.2.1 hvH.2 hb
    have eq' := graph_functional LB.1 hv'H.1 hb'
    have mid : y'=y := eq'.trans eq.symm
    clear eq eq'
    subst y'
    obtain ⟨rfl,rfl⟩ := Q.2.2 y d' h' d h hd' hd
    obtain ⟨out,hout,_⟩ := co_exists LC hwH hw'H
    have ho := lan_comp LB LC Q hc hd he hvH hv'H hco ((rf v w).mp hv) ((rf v' w').mp hv') hout
    have eq := (lan_arrow_total U.finite hr (U.fcc r hr) LB Q (co_hom LB hvH hv'H hco)).unique
      ((rf vv ww).mp hvv) ho
    exact eq.symm ▸ hout

-- A comparison is a genuine represented natural transformation into the
-- lower stage functor. No assumptions about its graph except exactness.
theorem comparison_stage_nat (U : GraphModel m) {r s : Nat}
    (hr : 2 ≤ r) (hrs : r ≤ s) (LB : CatLaws m B) (LC : CatLaws m C)
    {qr qs o f beta : A}
    (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (O : ExactBin m (r+2) o (LanObj m r qr))
    (E : ExactBin m (r+2) f (LanArrow m B C r qr))
    (D : ExactBin m (s+2) beta (Comparison m C s r qs qr)) :
    StageNat m B C s (r+2) (s+2) qs o f beta := by
  have ro := bin_read U.finite O
  have rf := bin_read U.finite E
  have rd := bin_read U.finite D
  constructor
  · intro p hp
    obtain ⟨b,v,hp',c,g,d,h,hcg,hdh,hv⟩ := (D p).mp hp
    exact ⟨b,v,hp',(Q.1 b c g hcg).1,c,d,⟨g,hcg⟩,(ro b d).mpr ⟨h,hdh⟩,hv.1⟩
  · intro b hb
    obtain ⟨v,hv,hu⟩ := comparison_total U.core hr hrs Q R hb
    exact ⟨v,(rd b v).mpr hv,fun w hw => hu w ((rd b w).mp hw)⟩
  · intro b b' u a a' v v' x y hu ha ha' hv hv' hx hy
    exact comparison_natural U.core U.finite LB LC hr hrs (U.fcc s (by omega)) Q R hu ha
      ((rf u a').mp ha') ((rd b v).mp hv) ((rd b' v').mp hv') hx hy

-- Package the comparison with actual exact graph, not a semantic function.
theorem represented_transition (U : GraphModel m) {r s : Nat}
    (hr : 2 ≤ r) (hrs : r ≤ s) (LB : CatLaws m B) (LC : CatLaws m C)
    {qr qs o f : A} (Q : ValidSelection m S B C K F s qs)
    (R : ValidSelection m S B C K F r qr)
    (O : ExactBin m (r+2) o (LanObj m r qr))
    (E : ExactBin m (r+2) f (LanArrow m B C r qr)) :
    ∃ beta, ExactBin m (s+2) beta (Comparison m C s r qs qr) ∧
      StageNat m B C s (r+2) (s+2) qs o f beta := by
  obtain ⟨beta,D⟩ := comparison_graph U.core hr hrs C qs qr
  exact ⟨beta,D,comparison_stage_nat U hr hrs LB LC Q R O E D⟩

-- Identity and composition, stated directly for graph codes. Exactness
-- and uniqueness imply extensional equality even across unequal grades.
theorem transition_ident_value (finite : FirstFiniteSets m) (LC : CatLaws m C)
    {r : Nat} {q e b c i : A} (Q : ValidSelection m S B C K F r q)
    (D : ExactBin m (r+2) e (Comparison m C r r q q))
    (hc : LanObj m r q b c) (hi : Id m C c i) : Bin m (r+2) e b i := by
  obtain ⟨g,hg⟩ := hc
  exact (bin_read finite D b i).mpr (comparison_id LC Q hg hi)

theorem transition_comp_value (finite : FirstFiniteSets m) (LC : CatLaws m C)
    {r s t : Nat} {qr qs qt e f g b v w z : A}
    (Q : ValidSelection m S B C K F t qt) (R : ValidSelection m S B C K F s qs)
    (P : ValidSelection m S B C K F r qr)
    (D : ExactBin m (t+2) e (Comparison m C t s qt qs))
    (E : ExactBin m (s+2) f (Comparison m C s r qs qr))
    (G : ExactBin m (t+2) g (Comparison m C t r qt qr))
    (hv : Bin m (t+2) e b v) (hw : Bin m (s+2) f b w) (hz : Co m C w v z) :
    Bin m (t+2) g b z :=
  (bin_read finite G b z).mpr (comparison_comp LC Q R P
    ((bin_read finite D b v).mp hv) ((bin_read finite E b w).mp hw) hz)

-- The represented unit satisfies the actual natural-transformation
-- interface at the same grade as the two functor graphs.
theorem represented_lan_unit (U : GraphModel m) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) {r : Nat} {q o f e : A}
    (Q : ValidSelection m S B C K F r q)
    (O : ExactBin m (r+2) o (LanObj m r q))
    (E : ExactBin m (r+2) f (LanArrow m B C r q))
    (N : ExactBin m (r+2) e (LanUnit m B K r q)) :
    AlongNat m S B C K F (r+2) o f e := by
  have ro := bin_read U.finite O
  have rf := bin_read U.finite E
  have rn := bin_read U.finite N
  constructor
  · intro p hp
    obtain ⟨a,v,hp',hv⟩ := (N p).mp hp
    obtain ⟨b,c,fa,ha,hka,hc,hfa,hh⟩ := unit_typed HK Q hv
    exact ⟨a,v,hp',ha,b,fa,c,hka,hfa,(ro b c).mpr hc,hh⟩
  · intro a ha
    obtain ⟨v,hv,hu⟩ := lan_unit_total LB HK Q ha
    exact ⟨v,(rn a v).mpr hv,fun w hw => hu w ((rn a w).mp hw)⟩
  · intro a a' v kv fv hv e e' x y hHom hK hF hL hη hη' hx hy
    exact lan_unit_natural LB LC HK HF Q hHom hK hF
      ((rn a e).mp hη) ((rn a' e').mp hη') ((rf kv hv).mp hL) hx hy

-- Every chosen stage supplies exact represented functor fields and unit.
theorem represented_lan_stage (U : GraphModel m) {r : Nat} (hr : 2 ≤ r)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q : A} (Q : ValidSelection m S B C K F r q) :
    ∃ o f e, ExactBin m (r+2) o (LanObj m r q) ∧
      ExactBin m (r+2) f (LanArrow m B C r q) ∧
      ExactBin m (r+2) e (LanUnit m B K r q) ∧
      FunGrade m B C (r+2) o f ∧ AlongNat m S B C K F (r+2) o f e := by
  obtain ⟨⟨o,O⟩,⟨f,E⟩,⟨e,N⟩⟩ := lan_graphs U.core hr B C K q
  exact ⟨o,f,e,O,E,N,represented_lan_functor U hr LB LC Q O E,
    represented_lan_unit U LB LC HK HF Q O E N⟩

-- Coherence with the units, in terms of the represented graphs.
theorem transition_unit_value (finite : FirstFiniteSets m) (LB : CatLaws m B)
    (HK : FunOn m S B K) {r s : Nat} {qr qs er es d a b v w z : A}
    (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (D : ExactBin m (s+2) d (Comparison m C s r qs qr))
    (E : ExactBin m (r+2) er (LanUnit m B K r qr))
    (G : ExactBin m (s+2) es (LanUnit m B K s qs))
    (hk : Graph2 m K.objMap a b) (hv : Bin m (s+2) es a v)
    (hw : Bin m (r+2) er a w) (hz : Bin m (s+2) d b z) : Co m C z v w :=
  comparison_unit LB HK Q R hk ((bin_read finite G a v).mp hv)
    ((bin_read finite E a w).mp hw) ((bin_read finite D b z).mp hz)

-- Precomposition with a comparison preserves represented naturality.
-- In particular, the eventual-equality quotient is now equipped with
-- actual transition maps on represented stage transformations.
theorem raised_factor_stage_nat (U : GraphModel m) {r s t k : Nat}
    (hr : 2 ≤ r) (hrs : r ≤ s) (LB : CatLaws m B) (LC : CatLaws m C)
    {qr qs o h beta gamma : A} (Q : ValidSelection m S B C K F s qs)
    (R : ValidSelection m S B C K F r qr) (H : FunGrade m B C t o h)
    (M : StageNat m B C r t k qr o h beta)
    (G : ExactBin m (max (s+1) k+1) gamma (RaisedFactor m C s r k qs qr beta)) :
    StageNat m B C s t (max (s+1) k+1) qs o h gamma := by
  have read := bin_read U.finite G
  have typed {b z : A} (hz : RaisedFactor m C s r k qs qr beta b z) :
      Ob m B b ∧ StageTyped m C s t qs o b z := by
    obtain ⟨v,w,⟨c,g,d,j,hcg,hdj,hv⟩,hw,hz⟩ := hz
    obtain ⟨hb,d',e,hd',he,hwH⟩ := stage_typed M hw
    have eq := lan_obj_unique R hd' ⟨j,hdj⟩
    subst d'
    exact ⟨hb,c,e,⟨g,hcg⟩,he,co_hom LC hv.1 hwH hz⟩
  constructor
  · intro p hp
    obtain ⟨b,z,hp',hz⟩ := (G p).mp hp
    exact ⟨b,z,hp',(typed hz).1,(typed hz).2⟩
  · intro b hb
    obtain ⟨v,hv,hvu⟩ := comparison_total U.core hr hrs Q R hb
    obtain ⟨w,hw,hwu⟩ := M.total b hb
    obtain ⟨c,g,d,j,hcg,hdj,hvH⟩ := hv
    obtain ⟨_,d',e,hd',he,hwH⟩ := stage_typed M hw
    have eq := lan_obj_unique R hd' ⟨j,hdj⟩
    subst d'
    obtain ⟨z,hz,_⟩ := co_exists LC hvH.1 hwH
    refine ⟨z,(read b z).mpr ⟨v,w,⟨c,g,d,j,hcg,hdj,hvH⟩,hw,hz⟩,?_⟩
    intro z' hz'
    obtain ⟨v',w',hv',hw',hc⟩ := (read b z').mp hz'
    have ev := hvu v' hv'; subst v'
    have ew := hwu w' hw'; subst w'
    exact co_unique LC hc hz
  · intro b b' u a j z z' x y hu ha hj hz hz' hx hy
    obtain ⟨v,w,hv,hw,hzw⟩ := (read b z).mp hz
    obtain ⟨v',w',hv',hw',hzw'⟩ := (read b' z').mp hz'
    obtain ⟨c,g,d,p,hcg,hdp,hvH⟩ := hv
    obtain ⟨c',g',d',p',hcg',hdp',hv'H⟩ := hv'
    obtain ⟨_,e,f,he,hf,hwH⟩ := stage_typed M hw
    obtain ⟨_,e',f',he',hf',hw'H⟩ := stage_typed M hw'
    have ed := lan_obj_unique R he ⟨p,hdp⟩; subst e
    have ed' := lan_obj_unique R he' ⟨p',hdp'⟩; subst e'
    have haH := (lan_arrow_components LB Q hu hcg hcg' ha).1
    obtain ⟨a0,ha0,_⟩ := lan_arrow_total U.finite hr (U.fcc r hr) LB R hu
    have ha0H := (lan_arrow_components LB R hu hdp hdp' ha0).1
    have hjH : Hom m C f f' j := ⟨H.source u j b f hj hf hu.1,H.target u j b' f' hj hf' hu.2⟩
    obtain ⟨l,hl,hlH⟩ := co_exists LC haH hv'H.1
    obtain ⟨l',hl',_⟩ := co_exists LC hvH.1 ha0H
    have eql := comparison_natural U.core U.finite LB LC hr hrs (U.fcc s (by omega)) Q R hu ha ha0
      ⟨c,g,d,p,hcg,hdp,hvH⟩ ⟨c',g',d',p',hcg',hdp',hv'H⟩ hl hl'
    subst l'
    obtain ⟨a1,ha1,ha1H⟩ := co_exists LC ha0H hw'H
    obtain ⟨a2,ha2,_⟩ := co_exists LC hwH hjH
    have eqa := M.natural b b' u a0 j w w' a1 a2 hu ha0 hj hw hw' ha1 ha2
    subst a2
    obtain ⟨mid,hm,_⟩ := co_exists LC hlH hw'H
    obtain ⟨out,ho,_⟩ := co_exists LC hvH.1 ha1H
    have eqx := co_assoc LC hl hzw' hm hx
    have eqm := co_assoc LC hl' ha1 hm ho
    have eqy := co_assoc LC hzw ha2 hy ho
    exact eqx.symm.trans (eqm.trans eqy.symm)

-- A raised stage transformation has an exact code and belongs to the
-- target stage, regardless of the grade of its original graph.
theorem represented_raise_stage (U : GraphModel m) {r s t k : Nat}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hk : 2 ≤ k) (LB : CatLaws m B) (LC : CatLaws m C)
    {qr qs o h beta : A} (Q : ValidSelection m S B C K F s qs)
    (R : ValidSelection m S B C K F r qr) (H : FunGrade m B C t o h)
    (M : StageNat m B C r t k qr o h beta) :
    ∃ gamma, ExactBin m (max (s+1) k+1) gamma (RaisedFactor m C s r k qs qr beta) ∧
      StageNat m B C s t (max (s+1) k+1) qs o h gamma := by
  obtain ⟨gamma,G⟩ := raised_factor_graph U.core hr hrs hk C qs qr beta
  exact ⟨gamma,G,raised_factor_stage_nat U hr hrs LB LC Q R H M G⟩

end MLEST.Feferman.Operational
