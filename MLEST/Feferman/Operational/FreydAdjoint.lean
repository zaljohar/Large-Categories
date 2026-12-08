import MLEST.Feferman.Operational.FreydExistence
import MLEST.Feferman.Operational.NaturalReadouts

/-! Represented left-adjoint assembly, including exact functor laws and
unit naturality. The grade-four graphs are on the original carrier. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D B : CatFields A} {G : FunFields A}

theorem adj_sel_typed {q b a e : A} (Q : ValidAdjSelection m D B G q)
    (h : AdjSelected m q b a e) : Ob m B b ∧ UnderAt m D B G b a e := by
  obtain ⟨hb,ha,ga,hga,he,_⟩ := Q.1 b a e h
  exact ⟨hb,ha,ga,hga,he⟩

theorem adj_arrow_data (LB : CatLaws m B) {q b b' a a' e e' v f : A}
    (Q : ValidAdjSelection m D B G q) (hv : Hom m B b b' v)
    (he : AdjSelected m q b a e) (he' : AdjSelected m q b' a' e')
    (hf : AdjArrow m D B G q v f) : Hom m D a a' f ∧
      ∃ gf u, Graph2 m G.arrMap f gf ∧ Co m B e' v u ∧ Co m B gf e u := by
  obtain ⟨x,y,c,c',j,j',u,hv',hj,hj',huc,hf, gf,hgf,hco⟩ := hf
  obtain ⟨hx,hy⟩ := hom_ends LB hv' hv
  subst x
  subst y
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c j a e hj he
  obtain ⟨rfl,rfl⟩ := Q.2.2 b' c' j' a' e' hj' he'
  exact ⟨hf,gf,u,hgf,huc,hco⟩

theorem adj_ident_value (LD : CatLaws m D) (LB : CatLaws m B) (HG : FunOn m D B G)
    {q b a e i j : A} (Q : ValidAdjSelection m D B G q)
    (he : AdjSelected m q b a e) (hi : Id m B b i) (hj : Id m D a j) :
    AdjArrow m D B G q i j := by
  have H := (adj_sel_typed Q he).2
  have hid := under_id LD LB HG H hj
  obtain ⟨_,ga,_,hh⟩ := H
  exact ⟨b,b,a,a,e,e,e,ident_hom LB hi,he,he,co_rightId LB hh hi,hid⟩

theorem adj_comp_value (LD : CatLaws m D) (LB : CatLaws m B) (HG : FunOn m D B G)
    {q b b' b'' a a' a'' e e' e'' v v' vv f f' ff : A}
    (Q : ValidAdjSelection m D B G q)
    (he : AdjSelected m q b a e) (he' : AdjSelected m q b' a' e')
    (he'' : AdjSelected m q b'' a'' e'')
    (hv : Hom m B b b' v) (hv' : Hom m B b' b'' v') (hvv : Co m B v' v vv)
    (hf : AdjArrow m D B G q v f) (hf' : AdjArrow m D B G q v' f')
    (hff : Co m D f' f ff) : AdjArrow m D B G q vv ff := by
  obtain ⟨hfh,gf,u,hgf,hu,hu'⟩ := adj_arrow_data LB Q hv he he' hf
  obtain ⟨hfh',gf',u',hgf',hu'',hu'''⟩ := adj_arrow_data LB Q hv' he' he'' hf'
  obtain ⟨_,ga,hga,hh⟩ := (adj_sel_typed Q he).2
  obtain ⟨_,ga',hga',hh'⟩ := (adj_sel_typed Q he').2
  obtain ⟨_,ga'',hga'',hh''⟩ := (adj_sel_typed Q he'').2
  have hffh := co_hom LD hfh hfh' hff
  obtain ⟨gff,hgff⟩ := mapped_exists LD HG hffh
  have hc := HG.comp f' f ff gf' gf gff hff hgf' hgf hgff
  have Hgf' := mapped_hom HG hga' hga'' hfh' hgf'
  obtain ⟨x,hx,hxh⟩ := co_exists LB (co_hom LB hv hh' hu) Hgf'
  obtain ⟨y,hy,_⟩ := co_exists LB hv (co_hom LB hv' hh'' hu'')
  have exy := co_assoc LB hu hu''' hx hy
  subst y
  obtain ⟨z,hz,_⟩ := co_exists LB (co_hom LB hv hv' hvv) hh''
  have exz := co_assoc LB hvv hu'' hz hy
  subst z
  obtain ⟨w,hw,_⟩ := co_exists LB hh (mapped_hom HG hga hga'' hffh hgff)
  have exw := co_assoc LB hu' hc hx hw
  subst w
  exact ⟨b,b'',a,a'',e,e'',x,co_hom LB hv hv' hvv,he,he'',hz,hffh,gff,hgff,hw⟩

-- A chosen adjoint's object and arrow graph satisfy all functor laws.
theorem adj_functor_laws (U : GraphModel m) (LD : CatLaws m D) (LB : CatLaws m B)
    (HG : FunOn m D B G) {q o f : A} (Q : ValidAdjSelection m D B G q)
    (O : ExactBin m 4 o (AdjObj m q)) (F : ExactBin m 4 f (AdjArrow m D B G q)) :
    FunGrade m B D 4 o f := by
  have ro := bin_read U.finite O
  have rf := bin_read U.finite F
  have OT : ∀ b a, AdjObj m q b a → Ob m B b ∧ Ob m D a := by
    rintro b a ⟨e,he⟩
    exact ⟨(adj_sel_typed Q he).1,(adj_sel_typed Q he).2.1⟩
  have AT : ∀ v w, AdjArrow m D B G q v w → m 2 v B.arrows ∧ m 2 w D.arrows := by
    rintro v w ⟨b,b',a,a',e,e',u,hv,_,_,_,hf⟩
    exact ⟨(graph_endpoints LB.1 hv.1).1,(graph_endpoints LD.1 hf.1.1).1⟩
  constructor
  · constructor
    · intro p hp
      obtain ⟨b,a,hp',ha⟩ := (O p).mp hp
      exact ⟨b,a,hp',(OT b a ha).1,(OT b a ha).2⟩
    · intro b hb
      obtain ⟨a,ha,hu⟩ := adj_obj_total Q hb
      exact ⟨a,⟨(OT b a ha).2,(ro b a).mpr ha⟩,fun d hd => hu d ((ro b d).mp hd.2)⟩
  · constructor
    · intro p hp
      obtain ⟨v,w,hp',hw⟩ := (F p).mp hp
      exact ⟨v,w,hp',(AT v w hw).1,(AT v w hw).2⟩
    · intro v hv
      obtain ⟨b,hb,_⟩ := LB.1.2 v hv
      obtain ⟨b',hb',_⟩ := LB.2.1.2 v hv
      obtain ⟨w,hw,hu⟩ := adj_arrow_total LB Q ⟨hb.2,hb'.2⟩
      exact ⟨w,⟨(AT v w hw).2,(rf v w).mpr hw⟩,fun z hz => hu z ((rf v z).mp hz.2)⟩
  · intro v w b a hv ha hs
    obtain ⟨b',d,c,c',e,e',u,hv',hc,hc',_,hw⟩ := (rf v w).mp hv
    have eq := graph_functional LB.1 hv'.1 hs
    subst b'
    obtain ⟨j,hj⟩ := (ro b a).mp ha
    have eq := (Q.2.2 b c e a j hc hj).1
    subst c
    exact hw.1.1
  · intro v w b a hv ha ht
    obtain ⟨d,b',c,c',e,e',u,hv',hc,hc',_,hw⟩ := (rf v w).mp hv
    have eq := graph_functional LB.2.1 hv'.2 ht
    subst b'
    obtain ⟨j,hj⟩ := (ro b a).mp ha
    have eq := (Q.2.2 b c' e' a j hc' hj).1
    subst c'
    exact hw.1.2
  · intro b a i j ha hi hj
    obtain ⟨e,he⟩ := (ro b a).mp ha
    obtain ⟨j',hj',_⟩ := ident_exists LD (adj_sel_typed Q he).2.1
    have eq := (adj_arrow_total LB Q (ident_hom LB hi)).unique
      ((rf i j).mp hj) (adj_ident_value LD LB HG Q he hi hj')
    exact eq.symm ▸ hj'
  · intro v' v vv w' w ww hco hv' hv hvv
    obtain ⟨x,y,a,a',e,e',u,hxy,he,he',_,hw⟩ := (rf v w).mp hv
    obtain ⟨y',z,c,a'',j,e'',u',hyz,hj,he'',_,hw'⟩ := (rf v' w').mp hv'
    obtain ⟨_,_,b,hb,hb'⟩ := (co_exact LB hco).1
    have e1 := graph_functional LB.2.1 hxy.2 hb
    have e2 := graph_functional LB.1 hyz.1 hb'
    have eq : y'=y := e2.trans e1.symm
    clear e1 e2
    subst y'
    obtain ⟨rfl,rfl⟩ := Q.2.2 y c j a' e' hj he'
    obtain ⟨out,hout,_⟩ := co_exists LD hw.1 hw'.1
    have h := adj_comp_value LD LB HG Q he he' he'' hxy hyz hco ((rf v w).mp hv) ((rf v' w').mp hv') hout
    have eq := (adj_arrow_total LB Q (co_hom LB hxy hyz hco)).unique ((rf vv ww).mp hvv) h
    exact eq.symm ▸ hout

-- Exact component graph and the usual unit equation, including typing
-- relative to the represented adjoint's object graph.
structure AdjUnitLaw (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (o f e : A) : Prop where
  typed : ∀ p, m 4 p e → ∃ b u a ga, Pair1 m b u p ∧ Ob m B b ∧
    Bin m 4 o b a ∧ Graph2 m G.objMap a ga ∧ Hom m B b ga u
  total : ∀ b, Ob m B b → ∃! u, Bin m 4 e b u
  natural : ∀ b b' v w gw u u' x y, Hom m B b b' v → Bin m 4 f v w →
    Graph2 m G.arrMap w gw → Bin m 4 e b u → Bin m 4 e b' u' →
    Co m B u' v x → Co m B gw u y → x=y

theorem adj_unit_laws (U : GraphModel m) (LB : CatLaws m B) (HG : FunOn m D B G)
    {q o f e : A} (Q : ValidAdjSelection m D B G q)
    (O : ExactBin m 4 o (AdjObj m q)) (F : ExactBin m 4 f (AdjArrow m D B G q))
    (E : ExactBin m 4 e (AdjUnit m q)) : AdjUnitLaw m D B G o f e := by
  constructor
  · intro p hp
    obtain ⟨b,u,hp',a,ha⟩ := (E p).mp hp
    obtain ⟨hb,_,ga,hga,hh⟩ := adj_sel_typed Q ha
    exact ⟨b,u,a,ga,hp',hb,(bin_read U.finite O b a).mpr ⟨u,ha⟩,hga,hh⟩
  · intro b hb
    obtain ⟨u,hu,hu'⟩ := adj_unit_total Q hb
    exact ⟨u,(bin_read U.finite E b u).mpr hu,fun v hv => hu' v ((bin_read U.finite E b v).mp hv)⟩
  · intro b b' v w gw u u' x y hv hw hgw hu hu' hx hy
    obtain ⟨a,ha⟩ := (bin_read U.finite E b u).mp hu
    obtain ⟨a',ha'⟩ := (bin_read U.finite E b' u').mp hu'
    obtain ⟨_,gw',z,hgw',hz,hz'⟩ := adj_arrow_data LB Q hv ha ha' ((bin_read U.finite F v w).mp hw)
    have eq := graph_functional HG.arrows hgw' hgw
    subst gw'
    exact (co_unique LB hx hz).trans (co_unique LB hy hz').symm

-- Full represented graph of the hom correspondence, with b and a' as
-- its parameters. The code is one graph for all b,a', not a separate
-- metatheoretic choice of bijections.
def AdjHomRel (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (q b a' f u : A) : Prop :=
  ∃ a e, AdjSelected m q b a e ∧ UniversalFactor m D B G a a' e u f

theorem adj_hom_graph (U : GraphModel m) (q : A) :
    ∃ h, ExactQuad m 4 h (AdjHomRel m D B G q) := by
  apply graph_comprehend U.core (by decide)
  fo_def

theorem adj_hom_forward (LD : CatLaws m D) (LB : CatLaws m B) (HG : FunOn m D B G)
    {q b a e a' ga' f : A} (Q : ValidAdjSelection m D B G q)
    (he : AdjSelected m q b a e) (ha' : Graph2 m G.objMap a' ga') (hf : Hom m D a a' f) :
    ∃! u, Hom m B b ga' u ∧ AdjHomRel m D B G q b a' f u := by
  obtain ⟨_,_,ga,hga,hh⟩ := adj_sel_typed Q he
  obtain ⟨gf,hgf⟩ := mapped_exists LD HG hf
  obtain ⟨u,hu,huh⟩ := co_exists LB hh (mapped_hom HG hga ha' hf hgf)
  refine ⟨u,⟨huh,a,e,he,hf,gf,hgf,hu⟩,?_⟩
  rintro u' ⟨_,c,j,hj,_,gf',hgf',hu'⟩
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c j a e hj he
  have eq := graph_functional HG.arrows hgf' hgf
  subst gf'
  exact co_unique LB hu' hu

theorem adj_hom_backward {q b a e a' ga' u : A}
    (Q : ValidAdjSelection m D B G q) (he : AdjSelected m q b a e)
    (ha' : Graph2 m G.objMap a' ga') (hu : Hom m B b ga' u) :
    ∃! f, Hom m D a a' f ∧ AdjHomRel m D B G q b a' f u := by
  obtain ⟨f,hf,huniq⟩ := adj_hom_bijection Q he ha' u hu
  refine ⟨f,⟨hf.1,a,e,he,hf⟩,?_⟩
  rintro w ⟨_,c,j,hj,hw⟩
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c j a e hj he
  exact huniq w hw

-- Naturality in the target of the D-hom, stated on the exact graph relation.
theorem adj_hom_post (LD : CatLaws m D) (LB : CatLaws m B) (HG : FunOn m D B G)
    {q b a a' c e f g h u gg v : A} (Q : ValidAdjSelection m D B G q)
    (he : AdjSelected m q b a e) (hf : AdjHomRel m D B G q b a' f u)
    (hgh : Hom m D a' c g) (hg : Graph2 m G.arrMap g gg)
    (hh : Co m D g f h) (hv : Co m B gg u v) : AdjHomRel m D B G q b c h v := by
  obtain ⟨a₀,e₀,he₀,hfh,gf,hgf,hu⟩ := hf
  obtain ⟨ea,ee⟩ := Q.2.2 b a₀ e₀ a e he₀ he
  subst a₀
  subst e₀
  have hhh := co_hom LD hfh hgh hh
  obtain ⟨gh,hgh'⟩ := mapped_exists LD HG hhh
  have H := HG.comp g f h gg gf gh hh hg hgf hgh'
  obtain ⟨_,hu',x,hx,hfx⟩ := (co_exact LB hu).1
  obtain ⟨w,hw,_⟩ := LB.2.2.2.2.1 gh e ⟨(co_exact LB H).2,hu',x,hx,
    (LB.2.2.2.2.2.1 gg gf gh x H).1.mpr hfx⟩
  have eq := co_assoc LB hu H hv hw.2
  exact ⟨a,e,he,hhh,gh,hgh',eq.symm ▸ hw.2⟩

-- Naturality in b: precomposition by the adjoint's value of v equals
-- precomposition of the corresponding B-arrow by v.
theorem adj_hom_pre (LD : CatLaws m D) (LB : CatLaws m B) (HG : FunOn m D B G)
    {q b b' a a' c e e' v w f h u u' : A} (Q : ValidAdjSelection m D B G q)
    (hv : Hom m B b b' v) (he : AdjSelected m q b a e) (he' : AdjSelected m q b' a' e')
    (hw : AdjArrow m D B G q v w) (hf : AdjHomRel m D B G q b' c f u)
    (hh : Co m D f w h) (hu' : Co m B u v u') : AdjHomRel m D B G q b c h u' := by
  obtain ⟨hwh,gw,j,hgw,hj,hj'⟩ := adj_arrow_data LB Q hv he he' hw
  obtain ⟨a₀,e₀,he₀,hfh,gf,hgf,hu⟩ := hf
  obtain ⟨ea,ee⟩ := Q.2.2 b' a₀ e₀ a' e' he₀ he'
  subst a₀
  subst e₀
  have hhh := co_hom LD hwh hfh hh
  obtain ⟨gh,hgh⟩ := mapped_exists LD HG hhh
  have H := HG.comp f w h gf gw gh hh hgf hgw hgh
  obtain ⟨_,heM,x,hx,hgx⟩ := (co_exact LB hj').1
  obtain ⟨z,hz,_⟩ := LB.2.2.2.2.1 gh e ⟨(co_exact LB H).2,heM,x,hx,
    (LB.2.2.2.2.2.1 gf gw gh x H).1.mpr hgx⟩
  have ⟨_,_,mid,hm,hm'⟩ := (co_exact LB hu).1
  have hsource : Graph2 m B.source gf mid := hm'
  have ht : Graph2 m B.target j mid := (LB.2.2.2.2.2.1 e' v j mid hj).2.mpr hm
  obtain ⟨y,hy,_⟩ := LB.2.2.2.2.1 gf j ⟨(co_exact LB hu).1.1,(co_exact LB hj).2,mid,ht,hsource⟩
  have e1 := co_assoc LB hj hu hy.2 hu'
  have e2 := co_assoc LB hj' H hy.2 hz.2
  exact ⟨a,e,he,hhh,gh,hgh,(e2.symm.trans e1) ▸ hz.2⟩

-- All genuine assumptions are collected in FreydLimits. In particular
-- no universal-arrow existence hypothesis appears in this endpoint.
theorem represented_freyd (U : GraphModel m) (LD : CatLaws m D) (LB : CatLaws m B)
    (HG : FunOn m D B G) (L : FreydLimits m D B G) :
    ∃ q o f e h, ValidAdjSelection m D B G q ∧ ExactBin m 4 o (AdjObj m q) ∧
      ExactBin m 4 f (AdjArrow m D B G q) ∧ ExactBin m 4 e (AdjUnit m q) ∧
      FunGrade m B D 4 o f ∧ AdjUnitLaw m D B G o f e ∧ ExactQuad m 4 h (AdjHomRel m D B G q) := by
  obtain ⟨q,Q⟩ := select_universal_arrows U (freyd_universal_arrows U LD LB HG L)
  obtain ⟨⟨o,O⟩,⟨f,F⟩,⟨e,E⟩⟩ := adj_graphs U D B G q
  obtain ⟨h,H⟩ := adj_hom_graph (D := D) (B := B) (G := G) U q
  exact ⟨q,o,f,e,h,Q,O,F,E,adj_functor_laws U LD LB HG Q O F,adj_unit_laws U LB HG Q O F E,H⟩

end MLEST.Feferman.Operational
