import MLEST.Feferman.Operational.GradeCategory

/-! The final step of Freyd's argument uses a finite first-order predicate
for universal arrows. This module implements represented selection and
construction of the left adjoint's graphs. It does not assume that the
intermediate products and equalizers have a common representation grade.
Existence of the universal arrows from represented solution families is
still a separate obligation. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D B : CatFields A} {G : FunFields A}

def UniversalFactor (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (a a' e u f : A) : Prop :=
  Hom m D a a' f ∧ ∃ gf, Graph2 m G.arrMap f gf ∧ Co m B gf e u

def UniversalAt (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (b a e : A) : Prop :=
  Ob m B b ∧ Ob m D a ∧ ∃ ga, Graph2 m G.objMap a ga ∧ Hom m B b ga e ∧
    ∀ a' ga' u, Graph2 m G.objMap a' ga' → Hom m B b ga' u →
      ∃! f, UniversalFactor m D B G a a' e u f

def AdjSelected (m : Membership A) (q b a e : A) : Prop :=
  ∃ p, Pair1 m a e p ∧ Bin m 3 q b p

def ValidAdjSelection (m : Membership A) (D B : CatFields A) (G : FunFields A) (q : A) : Prop :=
  (∀ b a e, AdjSelected m q b a e → UniversalAt m D B G b a e) ∧
  (∀ b, Ob m B b → ∃ a e, AdjSelected m q b a e) ∧
  (∀ b a e a' e', AdjSelected m q b a e → AdjSelected m q b a' e' → a=a' ∧ e=e')

theorem select_universal_arrows (U : GraphModel m)
    (hex : ∀ b, Ob m B b → ∃ a e, UniversalAt m D B G b a e) :
    ∃ q, ValidAdjSelection m D B G q := by
  let R : A → A → Prop := fun b p => ∃ a e, Pair1 m a e p ∧ UniversalAt m D B G b a e
  have hR : ∃ c, ExactBin m 3 c R := by
    apply graph_comprehend U.core (by decide)
    unfold R
    fo_def
  obtain ⟨c,hc⟩ := hR
  obtain ⟨q,hsub,htotal⟩ := U.rc 3 (by decide) c
  have hr : ∀ b p, Bin m 3 q b p → R b p := by
    intro b p hb
    obtain ⟨z,hz,hm⟩ := hb
    exact (bin_read U.finite hc b p).mp ⟨z,hz,(hsub z hm).1⟩
  refine ⟨q,?_,?_,?_⟩
  · rintro b a e ⟨p,hp,hq⟩
    obtain ⟨a',e',hp',h⟩ := hr b p hq
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
    exact h
  · intro b hb
    obtain ⟨a,e,h⟩ := hex b hb
    obtain ⟨p,hp⟩ := exists_pair U.finite a e
    obtain ⟨p',hp',_⟩ := htotal b ⟨p,(bin_read U.finite hc b p).mpr ⟨a,e,hp,h⟩⟩
    obtain ⟨a',e',hp'',_⟩ := hr b p' hp'
    exact ⟨a',e',p',hp'',hp'⟩
  · rintro b a e a' e' ⟨p,hp,hq⟩ ⟨p',hp',hq'⟩
    have hd : ∃ p, Bin m 3 c b p := ⟨p,(bin_read U.finite hc b p).mpr (hr b p hq)⟩
    obtain ⟨w,_,hu⟩ := htotal b hd
    have eq : p=p' := (hu p hq).trans (hu p' hq').symm
    subst p'
    exact pair_coordinates hp hp'

def AdjObj (m : Membership A) (q b a : A) : Prop := ∃ e, AdjSelected m q b a e
def AdjUnit (m : Membership A) (q b e : A) : Prop := ∃ a, AdjSelected m q b a e

def AdjArrow (m : Membership A) (D B : CatFields A) (G : FunFields A) (q v f : A) : Prop :=
  ∃ b b' a a' e e' u, Hom m B b b' v ∧ AdjSelected m q b a e ∧
    AdjSelected m q b' a' e' ∧ Co m B e' v u ∧ UniversalFactor m D B G a a' e u f

theorem adj_graphs (U : GraphModel m) (D B : CatFields A) (G : FunFields A) (q : A) :
    (∃ o, ExactBin m 4 o (AdjObj m q)) ∧
    (∃ h, ExactBin m 4 h (AdjArrow m D B G q)) ∧
    (∃ e, ExactBin m 4 e (AdjUnit m q)) := by
  constructor
  · apply graph_comprehend U.core (by decide); fo_def
  constructor
  · apply graph_comprehend U.core (by decide); fo_def
  · apply graph_comprehend U.core (by decide); fo_def

theorem adj_obj_total {q b : A} (Q : ValidAdjSelection m D B G q) (hb : Ob m B b) :
    ∃! a, AdjObj m q b a := by
  obtain ⟨a,e,h⟩ := Q.2.1 b hb
  exact ⟨a,⟨e,h⟩,fun a' h' => by obtain ⟨e',he'⟩ := h'; exact (Q.2.2 b a' e' a e he' h).1⟩

theorem adj_unit_total {q b : A} (Q : ValidAdjSelection m D B G q) (hb : Ob m B b) :
    ∃! e, AdjUnit m q b e := by
  obtain ⟨a,e,h⟩ := Q.2.1 b hb
  exact ⟨e,⟨a,h⟩,fun e' h' => by obtain ⟨a',ha'⟩ := h'; exact (Q.2.2 b a' e' a e ha' h).2⟩

theorem adj_arrow_total (LB : CatLaws m B) {q b b' v : A}
    (Q : ValidAdjSelection m D B G q) (hv : Hom m B b b' v) :
    ∃! f, AdjArrow m D B G q v f := by
  obtain ⟨hb,hb'⟩ := hom_objs LB hv
  obtain ⟨a,e,he⟩ := Q.2.1 b hb
  obtain ⟨a',e',he'⟩ := Q.2.1 b' hb'
  obtain ⟨_,_,ga,hga,heh,hu⟩ := Q.1 b a e he
  obtain ⟨_,_,ga',hga',he'h,_⟩ := Q.1 b' a' e' he'
  obtain ⟨u,huc,huh⟩ := co_exists LB hv he'h
  obtain ⟨f,hf,huniq⟩ := hu a' ga' u hga' huh
  refine ⟨f,⟨b,b',a,a',e,e',u,hv,he,he',huc,hf⟩,?_⟩
  rintro w ⟨x,y,c,c',j,j',z,hv',hj,hj',hzc,hw⟩
  obtain ⟨hx,hy⟩ := hom_ends LB hv' hv
  subst x
  subst y
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c j a e hj he
  obtain ⟨rfl,rfl⟩ := Q.2.2 b' c' j' a' e' hj' he'
  have eq := co_unique LB hzc huc; subst z
  exact huniq w hw

-- The actual universal-arrow hom correspondence is bijective, independently
-- of the grades of any preceding Freyd construction.
theorem adj_hom_bijection {q b a e a' ga' : A}
    (Q : ValidAdjSelection m D B G q) (h : AdjSelected m q b a e)
    (ha' : Graph2 m G.objMap a' ga') :
    ∀ u, Hom m B b ga' u → ∃! f, UniversalFactor m D B G a a' e u f :=
  fun u hu => by
    obtain ⟨_,_,_,_,_,H⟩ := Q.1 b a e h
    exact H a' ga' u ha' hu

/-- This endpoint closes represented graph selection from already existing
universal arrows. It does not assert the Freyd solution-family theorem. -/
theorem represented_adjoint_graphs (U : GraphModel m) (LB : CatLaws m B)
    (hex : ∀ b, Ob m B b → ∃ a e, UniversalAt m D B G b a e) :
    ∃ q o f e, ValidAdjSelection m D B G q ∧ ExactBin m 4 o (AdjObj m q) ∧
      ExactBin m 4 f (AdjArrow m D B G q) ∧ ExactBin m 4 e (AdjUnit m q) ∧
      (∀ b, Ob m B b → ∃! a, AdjObj m q b a) ∧
      (∀ b, Ob m B b → ∃! v, AdjUnit m q b v) ∧
      (∀ b b' v, Hom m B b b' v → ∃! w, AdjArrow m D B G q v w) := by
  obtain ⟨q,Q⟩ := select_universal_arrows U hex
  obtain ⟨⟨o,ho⟩,⟨f,hf⟩,⟨e,he⟩⟩ := adj_graphs U D B G q
  exact ⟨q,o,f,e,Q,ho,hf,he,fun _ hb => adj_obj_total Q hb,fun _ hb => adj_unit_total Q hb,
    fun _ _ _ hv => adj_arrow_total LB Q hv⟩

end MLEST.Feferman.Operational
