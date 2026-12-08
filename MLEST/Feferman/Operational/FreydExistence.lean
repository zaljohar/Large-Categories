import MLEST.Feferman.Operational.FreydCodes

/-! The solution-family step of Freyd on actual category fields. All
families used below have exact finite membership representations. The
limit hypotheses are stated only for the three kinds of diagram needed
in Freyd's proof, with preservation by G explicitly included. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D B : CatFields A} {G : FunFields A}

def UnderAt (m : Membership A) (D B : CatFields A) (G : FunFields A) (b a u : A) : Prop :=
  Ob m D a ∧ ∃ ga, Graph2 m G.objMap a ga ∧ Hom m B b ga u

theorem mapped_hom (HG : FunOn m D B G) {a c ga gc f gf : A}
    (ha : Graph2 m G.objMap a ga) (hc : Graph2 m G.objMap c gc)
    (hf : Hom m D a c f) (hg : Graph2 m G.arrMap f gf) : Hom m B ga gc gf :=
  ⟨HG.source f gf a ga hg ha hf.1, HG.target f gf c gc hg hc hf.2⟩

theorem mapped_exists (LD : CatLaws m D) (HG : FunOn m D B G) {a c f : A}
    (hf : Hom m D a c f) : ∃ gf, Graph2 m G.arrMap f gf := by
  obtain ⟨gf,hgf,_⟩ := HG.arrows.2 f (graph_endpoints LD.1 hf.1).1
  exact ⟨gf,hgf.2⟩

theorem under_id (LD : CatLaws m D) (LB : CatLaws m B) (HG : FunOn m D B G)
    {b a u i : A} (hu : UnderAt m D B G b a u) (hi : Id m D a i) :
    UniversalFactor m D B G a a u u i := by
  obtain ⟨_,ga,hga,hh⟩ := hu
  obtain ⟨gi,hgi⟩ := mapped_exists LD HG (ident_hom LD hi)
  exact ⟨ident_hom LD hi,gi,hgi,co_leftId LB hh (HG.ident a ga i gi hga hi hgi)⟩

theorem under_comp (LD : CatLaws m D) (LB : CatLaws m B) (HG : FunOn m D B G)
    {a c d u v w f g h : A} (hf : UniversalFactor m D B G a c u v f)
    (hg : UniversalFactor m D B G c d v w g) (hh : Co m D g f h) :
    UniversalFactor m D B G a d u w h := by
  obtain ⟨hfh,gf,hgf,hfu⟩ := hf
  obtain ⟨hgh,gg,hgg,hgv⟩ := hg
  have hhh := co_hom LD hfh hgh hh
  obtain ⟨gh,hgh'⟩ := mapped_exists LD HG hhh
  have H := HG.comp g f h gg gf gh hh hgg hgf hgh'
  obtain ⟨_,hu,x,hux,hgfx⟩ := (co_exact LB hfu).1
  have hcomp : Composable m B gh u := ⟨(co_exact LB H).2,hu,x,hux,
    (LB.2.2.2.2.2.1 gg gf gh x H).1.mpr hgfx⟩
  obtain ⟨out,hout,_⟩ := LB.2.2.2.2.1 gh u hcomp
  have eq := co_assoc LB hfu H hgv hout.2
  exact ⟨hhh,gh,hgh',eq.symm ▸ hout.2⟩

-- No requirement that all solution families use one common grade.
def SolutionAt (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (r : Nat) (b s : A) : Prop :=
  (∀ z, m r z s → ∃ a u, Pair1 m a u z ∧ UnderAt m D B G b a u) ∧
  (∀ a u, UnderAt m D B G b a u → ∃ c v f, Bin m r s c v ∧
    UniversalFactor m D B G c a v u f)

theorem solution_typed {r : Nat} {b s a u : A} (S : SolutionAt m D B G r b s)
    (h : Bin m r s a u) : UnderAt m D B G b a u := by
  obtain ⟨z,hz,hm⟩ := h
  obtain ⟨c,v,hp,ht⟩ := S.1 z hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hz hp
  exact ht

-- The product diagram is indexed by the pair labels (a,u) in s.
-- The component graph is ternary on the original carrier.
def FamilyCone (m : Membership A) (D : CatFields A) (r t : Nat) (s p l : A) : Prop :=
  Ob m D p ∧
  (∀ z, m t z l → ∃ a u f, Triple1 m a u f z ∧ Bin m r s a u ∧ Hom m D p a f) ∧
  (∀ a u, Bin m r s a u → ∃! f, Ter m t l a u f)

def ProductOf (m : Membership A) (D : CatFields A) (r t : Nat) (s p l : A) : Prop :=
  FamilyCone m D r t s p l ∧
  ∀ k x h, 2 ≤ k → FamilyCone m D r k s x h → ∃! f,
    Hom m D x p f ∧ ∀ a u i j, Ter m t l a u i → Ter m k h a u j → Co m D i f j

def ImageFamilyCone (m : Membership A) (B : CatFields A) (G : FunFields A)
    (r k : Nat) (s x h : A) : Prop :=
  Ob m B x ∧
  (∀ z, m k z h → ∃ a u v ga, Triple1 m a u v z ∧ Bin m r s a u ∧
    Graph2 m G.objMap a ga ∧ Hom m B x ga v) ∧
  (∀ a u, Bin m r s a u → ∃! v, Ter m k h a u v)

def PreservesProductOf (m : Membership A) (B : CatFields A) (G : FunFields A)
    (r t : Nat) (s p l : A) : Prop :=
  ∀ gp, Graph2 m G.objMap p gp → ∀ k x h, 2 ≤ k → ImageFamilyCone m B G r k s x h →
    ∃! v, Hom m B x gp v ∧ ∀ a u f gf j, Ter m t l a u f → Graph2 m G.arrMap f gf →
      Ter m k h a u j → Co m B gf v j

def UnderWeakInitial (m : Membership A) (D B : CatFields A) (G : FunFields A) (b p v : A) : Prop :=
  UnderAt m D B G b p v ∧ ∀ a u, UnderAt m D B G b a u →
    ∃ f, UniversalFactor m D B G p a v u f

theorem solution_product_weak_initial (U : GraphModel m) (LD : CatLaws m D) (LB : CatLaws m B)
    (HG : FunOn m D B G) {r t : Nat} (hr : 2 ≤ r) {b s p l : A}
    (hb : Ob m B b) (S : SolutionAt m D B G r b s) (P : ProductOf m D r t s p l)
    (HP : PreservesProductOf m B G r t s p l) : ∃ v, UnderWeakInitial m D B G b p v := by
  have H : ∃ h, ExactTer m (r+1) h (fun a u v => Bin m r s a u ∧ v=u) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨h,H⟩ := H
  have C : ImageFamilyCone m B G r (r+1) s b h := by
    refine ⟨hb,?_,?_⟩
    · intro z hz
      obtain ⟨a,u,v,hp,hs,hvu⟩ := (H z).mp hz
      subst v
      obtain ⟨_,ga,hga,hh⟩ := solution_typed S hs
      exact ⟨a,u,u,ga,hp,hs,hga,hh⟩
    · intro a u hs
      have R := ter_read U.finite H a u
      exact ⟨u,(R u).mpr ⟨hs,rfl⟩,fun v hv => ((R v).mp hv).2⟩
  obtain ⟨gp,hgp,_⟩ := HG.objects.2 p P.1.1
  obtain ⟨v,hv,_⟩ := HP gp hgp.2 (r+1) b h (by omega) C
  refine ⟨v,⟨P.1.1,gp,hgp.2,hv.1⟩,?_⟩
  intro a u hu
  obtain ⟨c,j,f,hcj,hf⟩ := S.2 a u hu
  obtain ⟨i,hi,_⟩ := P.1.2.2 c j hcj
  obtain ⟨z,hz,hm⟩ := hi
  obtain ⟨c',j',i',hz',_,hih⟩ := P.1.2.1 z hm
  obtain ⟨ec,ej,ei⟩ := triple_coordinates hz hz'
  subst c'; subst j'; subst i'
  obtain ⟨gi,hgi⟩ := mapped_exists LD HG hih
  have hu' : Ter m (r+1) h c j j := (ter_read U.finite H c j j).mpr ⟨hcj,rfl⟩
  have hfac : UniversalFactor m D B G p c v j i := ⟨hih,gi,hgi,hv.2 c j i gi j ⟨z,hz,hm⟩ hgi hu'⟩
  obtain ⟨k,hk,_⟩ := co_exists LD hih hf.1
  exact ⟨k,under_comp LD LB HG hfac hf hk⟩

-- Joint equalizer of all comma endomorphisms against the identity.
def EndomorphismFamily (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (p v : A) (r : Nat) (s : A) : Prop :=
  Rep m r s (fun f => UniversalFactor m D B G p p v v f)

theorem endomorphism_family (U : GraphModel m) (p v : A) :
    ∃ s, EndomorphismFamily m D B G p v 3 s := by
  unfold EndomorphismFamily
  apply graph_comprehend U.core (by decide)
  fo_def

def JointEqualizer (m : Membership A) (D : CatFields A) (r : Nat) (s p z e : A) : Prop :=
  Hom m D z p e ∧ (∀ h, m r h s → Co m D h e e) ∧
  ∀ x l, Hom m D x p l → (∀ h, m r h s → Co m D h l l) →
    ∃! f, Hom m D x z f ∧ Co m D e f l

def ImageJointEqualizer (m : Membership A) (B : CatFields A) (G : FunFields A)
    (r : Nat) (s p z e : A) : Prop :=
  ∀ gp gz ge, Graph2 m G.objMap p gp → Graph2 m G.objMap z gz → Graph2 m G.arrMap e ge →
    ∀ x l, Hom m B x gp l → (∀ h gh, m r h s → Graph2 m G.arrMap h gh → Co m B gh l l) →
    ∃! f, Hom m B x gz f ∧ Co m B ge f l

theorem joint_monic (LD : CatLaws m D) {r : Nat} {s p z e x f g l : A}
    (E : JointEqualizer m D r s p z e) (hf : Hom m D x z f) (hg : Hom m D x z g)
    (hl : Co m D e f l) (hl' : Co m D e g l) : f=g := by
  have H : ∀ h, m r h s → Co m D h l l := by
    intro h hh
    obtain ⟨_,_,mid,hm,hh'⟩ := (co_exact LD (E.2.1 h hh)).1
    have eq := graph_functional LD.2.1 hm E.1.2
    subst mid
    have hH : Hom m D p p h :=
      ⟨hh', (LD.2.2.2.2.2.1 h e e p (E.2.1 h hh)).2.mp E.1.2⟩
    obtain ⟨v,hv,_⟩ := co_exists LD (co_hom LD hf E.1 hl) hH
    have eq := co_assoc LD hl (E.2.1 h hh) hv hl
    exact eq ▸ hv
  obtain ⟨_,_,hu⟩ := E.2.2 x l (co_hom LD hf E.1 hl) H
  exact (hu f ⟨hf,hl⟩).trans (hu g ⟨hg,hl'⟩).symm

-- For the final weak-initial step, binary equalizers need only their
-- existence and the preserved lifting property for the comma vertex.
def ParallelEqualizer (m : Membership A) (D : CatFields A) (a c f g q k : A) : Prop :=
  Hom m D q a k ∧ (∃ w, Co m D f k w ∧ Co m D g k w) ∧
  ∀ x l, Hom m D x a l → (∃ w, Co m D f l w ∧ Co m D g l w) →
    ∃! v, Hom m D x q v ∧ Co m D k v l

def ImageParallelEqualizer (m : Membership A) (B : CatFields A) (G : FunFields A)
    (a c f g q k : A) : Prop :=
  ∀ ga gc gq gf gg gk, Graph2 m G.objMap a ga → Graph2 m G.objMap c gc →
    Graph2 m G.objMap q gq → Graph2 m G.arrMap f gf → Graph2 m G.arrMap g gg →
    Graph2 m G.arrMap k gk → ∀ x l, Hom m B x ga l →
    (∃ w, Co m B gf l w ∧ Co m B gg l w) → ∃! v, Hom m B x gq v ∧ Co m B gk v l

def PreservedParallelEqualizers (m : Membership A) (D B : CatFields A) (G : FunFields A) : Prop :=
  ∀ a c f g, Hom m D a c f → Hom m D a c g → ∃ q k,
    ParallelEqualizer m D a c f g q k ∧ ImageParallelEqualizer m B G a c f g q k


theorem joint_lift (LD : CatLaws m D) (HG : FunOn m D B G)
    {r : Nat} {s b p v z e : A} (W : UnderWeakInitial m D B G b p v)
    (S : EndomorphismFamily m D B G p v r s) (E : JointEqualizer m D r s p z e)
    (P : ImageJointEqualizer m B G r s p z e) : ∃ j,
      UnderAt m D B G b z j ∧ UniversalFactor m D B G z p j v e := by
  obtain ⟨_,gp,hgp,hv⟩ := W.1
  obtain ⟨gz,hgz,_⟩ := HG.objects.2 z (hom_objs LD E.1).1
  obtain ⟨ge,hge⟩ := mapped_exists LD HG E.1
  have H : ∀ h gh, m r h s → Graph2 m G.arrMap h gh → Co m B gh v v := by
    intro h gh hs hh
    obtain ⟨_,gh',hh',hc⟩ := (S h).mp hs
    have eq := graph_functional HG.arrows hh' hh
    exact eq ▸ hc
  obtain ⟨j,hj,_⟩ := P gp gz ge hgp hgz.2 hge b v hv H
  exact ⟨j,⟨(hom_objs LD E.1).1,gz,hgz.2,hj.1⟩,⟨E.1,ge,hge,hj.2⟩⟩

-- The following proof takes place on the original arrow labels. In
-- particular no choice of a metatheoretic graph is used as a code.
theorem joint_weak_initial_initial (LD : CatLaws m D) (LB : CatLaws m B)
    (HG : FunOn m D B G) {r : Nat} {s b p v z e j : A}
    (W : UnderWeakInitial m D B G b p v) (S : EndomorphismFamily m D B G p v r s)
    (E : JointEqualizer m D r s p z e) (J : UnderAt m D B G b z j)
    (he : UniversalFactor m D B G z p j v e)
    (PE : PreservedParallelEqualizers m D B G) : UniversalAt m D B G b z j := by
  obtain ⟨r',hr⟩ := W.2 z j J
  obtain ⟨i,hi,hih⟩ := ident_exists LD J.1
  obtain ⟨re,hre,hreh⟩ := co_exists LD he.1 hr.1
  obtain ⟨er,her,herh⟩ := co_exists LD hr.1 he.1
  have herU := under_comp LD LB HG hr he her
  have hfix := E.2.1 er ((S er).mpr herU)
  obtain ⟨out,hout,_⟩ := co_exists LD hreh he.1
  have hEq := co_assoc LD hre her hout hfix
  have hrei : re=i := joint_monic LD E hreh hih (hEq ▸ hout) (co_rightId LD he.1 hi)
  subst re
  have hend : ∀ f, UniversalFactor m D B G z z j j f → f=i := by
    intro f hf
    obtain ⟨fr,hfr,hfrh⟩ := co_exists LD hr.1 hf.1
    obtain ⟨efr,hefr,hefrh⟩ := co_exists LD hfrh he.1
    have hU := under_comp LD LB HG (under_comp LD LB HG hr hf hfr) he hefr
    have hE := E.2.1 efr ((S efr).mpr hU)
    obtain ⟨fre,hfre,hfreh⟩ := co_exists LD he.1 hfrh
    have eq := co_assoc LD hre hfr (co_rightId LD hf.1 hi) hfre
    subst fre
    obtain ⟨ef,hef,_⟩ := co_exists LD hf.1 he.1
    have eq := co_assoc LD hfre hefr hef hE
    exact joint_monic LD E hf.1 hih (eq ▸ hef) (co_rightId LD he.1 hi)
  obtain ⟨hz,gz,hgz,hj⟩ := J
  refine ⟨(hom_objs LB hj).1,hz,gz,hgz,hj,?_⟩
  intro a ga u hga hu
  have Aunder : UnderAt m D B G b a u := ⟨(graph_endpoints HG.objects hga).1,ga,hga,hu⟩
  obtain ⟨f,hf⟩ := W.2 a u Aunder
  obtain ⟨ef,hef,_⟩ := co_exists LD he.1 hf.1
  have hF := under_comp LD LB HG he hf hef
  refine ⟨ef,hF,?_⟩
  intro g hg
  obtain ⟨q,k,E',P'⟩ := PE z a g ef hg.1 hF.1
  obtain ⟨gq,hgq,_⟩ := HG.objects.2 q (hom_objs LD E'.1).1
  obtain ⟨gk,hgk⟩ := mapped_exists LD HG E'.1
  have hgh := hg.1
  have hFh := hF.1
  obtain ⟨_,gg,hgg,hgu⟩ := hg
  obtain ⟨_,gf,hgf,hfu⟩ := hF
  obtain ⟨jq,hjq,_⟩ := P' gz ga gq gg gf gk hgz hga hgq.2 hgg hgf hgk b j hj ⟨u,hgu,hfu⟩
  have hQ : UnderAt m D B G b q jq := ⟨(hom_objs LD E'.1).1,gq,hgq.2,hjq.1⟩
  have hK : UniversalFactor m D B G q z jq j k := ⟨E'.1,gk,hgk,hjq.2⟩
  obtain ⟨w,hw⟩ := W.2 q jq hQ
  obtain ⟨t,ht,hth⟩ := co_exists LD he.1 hw.1
  obtain ⟨kt,hkt,_⟩ := co_exists LD hth E'.1
  have eq := hend kt (under_comp LD LB HG (under_comp LD LB HG he hw ht) hK hkt)
  subst kt
  obtain ⟨a',hgk',hfk'⟩ := E'.2.1
  have hA : Hom m D q a a' := co_hom LD E'.1 hgh hgk'
  obtain ⟨x,hx,_⟩ := co_exists LD hth hA
  have e1 := co_assoc LD hkt hgk' (co_rightId LD hgh hi) hx
  have e2 := co_assoc LD hkt hfk' (co_rightId LD hFh hi) hx
  exact e1.trans e2.symm

-- Explicit restricted completeness/continuity: a product of the
-- solution family, a joint equalizer of the represented comma
-- endomorphisms, and binary equalizers, all preserved by G.
-- These are genuine limit hypotheses, not assumed universal arrows.
def FreydLimits (m : Membership A) (D B : CatFields A) (G : FunFields A) : Prop :=
  (∀ b, Ob m B b → ∃ r s, 2 ≤ r ∧ SolutionAt m D B G r b s ∧
    ∃ t p l, 2 ≤ t ∧ ProductOf m D r t s p l ∧ PreservesProductOf m B G r t s p l) ∧
  (∀ b p v s, UnderWeakInitial m D B G b p v → EndomorphismFamily m D B G p v 3 s →
    ∃ z e, JointEqualizer m D 3 s p z e ∧ ImageJointEqualizer m B G 3 s p z e) ∧
  PreservedParallelEqualizers m D B G

theorem freyd_universal_arrows (U : GraphModel m) (LD : CatLaws m D) (LB : CatLaws m B)
    (HG : FunOn m D B G) (L : FreydLimits m D B G) :
    ∀ b, Ob m B b → ∃ a e, UniversalAt m D B G b a e := by
  intro b hb
  obtain ⟨r,s,hr,S,t,p,l,_,P,HP⟩ := L.1 b hb
  obtain ⟨v,W⟩ := solution_product_weak_initial U LD LB HG hr hb S P HP
  obtain ⟨es,ES⟩ := endomorphism_family (D := D) (B := B) (G := G) U p v
  obtain ⟨z,e,E,HE⟩ := L.2.1 b p v es W ES
  obtain ⟨j,J,he⟩ := joint_lift LD HG W ES E HE
  exact ⟨z,j,joint_weak_initial_initial LD LB HG W ES E J he L.2.2⟩

end MLEST.Feferman.Operational
