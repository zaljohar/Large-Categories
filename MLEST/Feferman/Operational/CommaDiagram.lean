import MLEST.Feferman.Operational.SmallCommaKan

/-! Construct the actual comma category (K ↓ b) at grade two, using the
same pair labels as the existing grade-three smallness proofs. All new
comprehension instances below read named containers only. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D B C : CatFields A} {K F : FunFields A} {b : A}

def CommaObject (m : Membership A) (D B : CatFields A) (K : FunFields A) (b x : A) : Prop :=
  ∃ a u, Pair1 m a u x ∧ CommaIndex m D B K b a u

def CommaMorphism (m : Membership A) (D B : CatFields A) (K : FunFields A) (b x y p : A) : Prop :=
  ∃ a a' u u' f kf, Pair1 m a u x ∧ Pair1 m a' u' y ∧ Pair1 m f u' p ∧
    CommaIndex m D B K b a u ∧ CommaIndex m D B K b a' u' ∧
    Hom m D a a' f ∧ Graph2 m K.arrMap f kf ∧ Co m B u' kf u

def CommaAr (m : Membership A) (D B : CatFields A) (K : FunFields A) (b p : A) : Prop :=
  ∃ x y, CommaMorphism m D B K b x y p

def CommaSrc (m : Membership A) (D B : CatFields A) (K : FunFields A) (b p x : A) : Prop :=
  ∃ y, CommaMorphism m D B K b x y p

def CommaTgt (m : Membership A) (D B : CatFields A) (K : FunFields A) (b p y : A) : Prop :=
  ∃ x, CommaMorphism m D B K b x y p

def CommaId (m : Membership A) (D B : CatFields A) (K : FunFields A) (b x p : A) : Prop :=
  ∃ a u i, Pair1 m a u x ∧ Pair1 m i u p ∧ CommaIndex m D B K b a u ∧ Id m D a i

def CommaCo (m : Membership A) (D B : CatFields A) (K : FunFields A) (b q p t : A) : Prop :=
  ∃ x y z f g h v w, CommaMorphism m D B K b x y p ∧ CommaMorphism m D B K b y z q ∧
    Pair1 m f v p ∧ Pair1 m g w q ∧ Pair1 m h w t ∧ Co m D g f h

theorem comma_mor_objects {x y p : A} (H : CommaMorphism m D B K b x y p) :
    CommaObject m D B K b x ∧ CommaObject m D B K b y := by
  obtain ⟨a,a',u,u',f,kf,px,py,_,ha,ha',_,_,_⟩ := H
  exact ⟨⟨a,u,px,ha⟩,⟨a',u',py,ha'⟩⟩

theorem comma_mor_ends (U : GraphModel m) (LD : CatLaws m D) (LB : CatLaws m B)
    (HK : FunOn m D B K) {x y x' y' p : A}
    (H : CommaMorphism m D B K b x y p) (H' : CommaMorphism m D B K b x' y' p) :
    x=x' ∧ y=y' := by
  obtain ⟨a,c,u,v,f,k,px,py,pp,_,_,hf,hk,hc⟩ := H
  obtain ⟨a',c',u',v',f',k',px',py',pp',_,_,hf',hk',hc'⟩ := H'
  obtain ⟨ef,ev⟩ := pair_coordinates pp pp'
  subst f'; subst v'
  obtain ⟨ea,ec⟩ := hom_ends LD hf hf'
  subst a'; subst c'
  have ek := graph_functional HK.arrows hk hk'
  subst k'
  have eu := co_unique LB hc hc'
  subst u'
  exact ⟨pair_code_unique U.core.ext1 px px',pair_code_unique U.core.ext1 py py'⟩

theorem comma_ar_iff (U : GraphModel m) (LD : CatLaws m D) (p : A) :
    CommaAr m D B K b p ↔ ∃ f v, Pair1 m f v p ∧ CommaArrowIndex m D B K b f v := by
  constructor
  · rintro ⟨x,y,a,a',u,v,f,k,_,_,pp,ha,ha',hf,hk,hc⟩
    exact ⟨f,v,pp,(graph_endpoints LD.1 hf.1).1,a,a',k,u,hf,hk,ha',ha,hc⟩
  · rintro ⟨f,v,pp,_,a,a',k,u,hf,hk,ha',ha,hc⟩
    obtain ⟨x,px⟩ := exists_pair U.finite a u
    obtain ⟨y,py⟩ := exists_pair U.finite a' v
    exact ⟨x,y,a,a',u,v,f,k,px,py,pp,ha,ha',hf,hk,hc⟩

theorem comma_id_mor (LD : CatLaws m D) (LB : CatLaws m B) (HK : FunOn m D B K)
    {x p : A} (H : CommaId m D B K b x p) : CommaMorphism m D B K b x x p := by
  obtain ⟨a,u,i,px,pp,ha,hi⟩ := H
  have ha0 := ha
  obtain ⟨_,ka,hka,hu⟩ := ha
  have hi' := ident_hom LD hi
  obtain ⟨ki,hki,_⟩ := HK.arrows.2 i (graph_endpoints LD.1 hi'.1).1
  exact ⟨a,a,u,u,i,ki,px,px,pp,ha0,ha0,hi',hki.2,co_rightId LB hu (HK.ident a ka i ki hka hi hki.2)⟩

theorem comma_id_exists (U : GraphModel m) (LD : CatLaws m D) {x : A}
    (hx : CommaObject m D B K b x) : ∃ p, CommaId m D B K b x p := by
  obtain ⟨a,u,px,ha⟩ := hx
  obtain ⟨i,hi,_⟩ := ident_exists LD ha.1
  obtain ⟨p,pp⟩ := exists_pair U.finite i u
  exact ⟨p,a,u,i,px,pp,ha,hi⟩

theorem comma_id_unique (U : GraphModel m) (LD : CatLaws m D) {x p q : A}
    (H : CommaId m D B K b x p) (G : CommaId m D B K b x q) : p=q := by
  obtain ⟨a,u,i,px,pp,_,hi⟩ := H
  obtain ⟨a',u',i',px',pq,_,hi'⟩ := G
  obtain ⟨ea,eu⟩ := pair_coordinates px px'
  subst a'; subst u'
  have ei := ident_unique LD hi hi'
  subst i'
  exact pair_code_unique U.core.ext1 pp pq

-- The label (f,target leg) determines the source; composition uses the
-- composite in D and the target leg of the second arrow.
theorem comma_mor_comp (LD : CatLaws m D) (LB : CatLaws m B) (HK : FunOn m D B K)
    {x y z p q t f g h v w : A}
    (H : CommaMorphism m D B K b x y p) (G : CommaMorphism m D B K b y z q)
    (pf : Pair1 m f v p) (pg : Pair1 m g w q) (ph : Pair1 m h w t) (hc : Co m D g f h) :
    CommaMorphism m D B K b x z t := by
  obtain ⟨a,d,u,v',f',kf,px,py,pp,ha,hd,hf,hkf,hco⟩ := H
  obtain ⟨d',e,v'',w',g',kg,py',pz,pq,hd',he,hg,hkg,hco'⟩ := G
  obtain ⟨ef,ev⟩ := pair_coordinates pp pf
  subst f'; subst v'
  obtain ⟨eg,ew⟩ := pair_coordinates pq pg
  subst g'; subst w'
  obtain ⟨ed,ev'⟩ := pair_coordinates py py'
  subst d'; subst v''
  have hh := co_hom LD hf hg hc
  obtain ⟨kh,hkh,_⟩ := HK.arrows.2 h (graph_endpoints LD.1 hh.1).1
  have ha0 := ha
  have he0 := he
  obtain ⟨_,ka,hka,hu⟩ := ha
  obtain ⟨_,ke,hke,hw⟩ := he
  have hkhom : Hom m B ka ke kh := ⟨HK.source h kh a ka hkh.2 hka hh.1,
    HK.target h kh e ke hkh.2 hke hh.2⟩
  obtain ⟨u0,hu0,_⟩ := co_exists LB hkhom hw
  have eu := co_assoc LB (HK.comp g f h kg kf kh hc hkg hkf hkh.2) hco' hu0 hco
  exact ⟨a,e,u,w,h,kh,px,pz,ph,ha0,he0,hh,hkh.2,eu ▸ hu0⟩

theorem comma_co_mors (LD : CatLaws m D) (LB : CatLaws m B) (HK : FunOn m D B K)
    {p q t : A} (H : CommaCo m D B K b q p t) :
    ∃ x y z, CommaMorphism m D B K b x y p ∧ CommaMorphism m D B K b y z q ∧
      CommaMorphism m D B K b x z t := by
  obtain ⟨x,y,z,f,g,h,v,w,F,G,pf,pg,ph,hc⟩ := H
  exact ⟨x,y,z,F,G,comma_mor_comp LD LB HK F G pf pg ph hc⟩

theorem comma_co_exists (U : GraphModel m) (LD : CatLaws m D)
    {x y z p q : A} (H : CommaMorphism m D B K b x y p) (G : CommaMorphism m D B K b y z q) :
    ∃ t, CommaCo m D B K b q p t := by
  have H0 := H
  have G0 := G
  obtain ⟨a,d,u,v,f,k,px,py,pp,_,_,hf,_,_⟩ := H
  obtain ⟨d',e,v',w,g,l,py',pz,pq,_,_,hg,_,_⟩ := G
  obtain ⟨ed,ev⟩ := pair_coordinates py py'
  subst d'; subst v'
  obtain ⟨h,hc,_⟩ := co_exists LD hf hg
  obtain ⟨t,pt⟩ := exists_pair U.finite h w
  exact ⟨t,x,y,z,f,g,h,v,w,H0,G0,pp,pq,pt,hc⟩

theorem comma_co_unique (U : GraphModel m) (LD : CatLaws m D) {p q t t' : A}
    (H : CommaCo m D B K b q p t) (H' : CommaCo m D B K b q p t') : t=t' := by
  obtain ⟨_,_,_,f,g,h,v,w,_,_,pf,pg,ph,hc⟩ := H
  obtain ⟨_,_,_,f',g',h',v',w',_,_,pf',pg',ph',hc'⟩ := H'
  obtain ⟨ef,ev⟩ := pair_coordinates pf pf'
  subst f'; subst v'
  obtain ⟨eg,ew⟩ := pair_coordinates pg pg'
  subst g'; subst w'
  have eh := co_unique LD hc hc'
  subst h'
  exact pair_code_unique U.core.ext1 ph ph'

theorem comma_co_left_unit (LD : CatLaws m D) (LB : CatLaws m B) (HK : FunOn m D B K)
    {x y p q : A} (H : CommaMorphism m D B K b x y p) (I : CommaId m D B K b y q) :
    CommaCo m D B K b q p p := by
  have H0 := H
  have I0 := I
  obtain ⟨a,d,u,v,f,k,_,py,pp,_,_,hf,_,_⟩ := H
  obtain ⟨d',v',i,py',pq,_,hi⟩ := I
  obtain ⟨ed,ev⟩ := pair_coordinates py py'
  subst d'; subst v'
  exact ⟨x,y,y,f,i,f,v,v,H0,comma_id_mor LD LB HK I0,pp,pq,pp,co_leftId LD hf hi⟩

theorem comma_co_right_unit (LD : CatLaws m D) (LB : CatLaws m B) (HK : FunOn m D B K)
    {x y p q : A} (H : CommaMorphism m D B K b x y p) (I : CommaId m D B K b x q) :
    CommaCo m D B K b p q p := by
  have H0 := H
  have I0 := I
  obtain ⟨a,d,u,v,f,k,px,_,pp,_,_,hf,_,_⟩ := H
  obtain ⟨a',u',i,px',pq,_,hi⟩ := I
  obtain ⟨ea,eu⟩ := pair_coordinates px px'
  subst a'; subst u'
  exact ⟨x,x,y,i,f,f,u,v,comma_id_mor LD LB HK I0,H0,pq,pp,pp,co_rightId LD hf hi⟩

theorem comma_co_assoc (U : GraphModel m) (LD : CatLaws m D) {k g f u v w z : A}
    (H1 : CommaCo m D B K b g f u) (H2 : CommaCo m D B K b k g v)
    (H3 : CommaCo m D B K b k u w) (H4 : CommaCo m D B K b v f z) : w=z := by
  obtain ⟨_,_,_,f1,g1,u1,a1,a2,_,_,pf,pg,pu,h1⟩ := H1
  obtain ⟨_,_,_,g2,k2,v2,b1,b2,_,_,pg',pk,pv,h2⟩ := H2
  obtain ⟨e1,e2⟩ := pair_coordinates pg pg'
  subst g2; subst b1
  obtain ⟨_,_,_,u3,k3,w3,c1,c2,_,_,pu',pk',pw,h3⟩ := H3
  obtain ⟨e1,e2⟩ := pair_coordinates pu pu'
  subst u3; subst c1
  obtain ⟨e1,e2⟩ := pair_coordinates pk pk'
  subst k3; subst c2
  obtain ⟨_,_,_,f4,v4,z4,d1,d2,_,_,pf',pv',pz,h4⟩ := H4
  obtain ⟨e1,e2⟩ := pair_coordinates pf pf'
  subst f4; subst d1
  obtain ⟨e1,e2⟩ := pair_coordinates pv pv'
  subst v4; subst d2
  have e := co_assoc LD h1 h2 h3 h4
  subst z4
  exact pair_code_unique U.core.ext1 pw pz

-- Six exact fields: no unrestricted quantification over grade-two codes
-- is used in their definitions.
set_option maxHeartbeats 32000000 in
theorem comma_fields (U : GraphModel m) (D B : CatFields A) (K : FunFields A) (b : A) :
    ∃ J : CatFields A, Rep m 2 J.objects (CommaObject m D B K b) ∧
      Rep m 2 J.arrows (CommaAr m D B K b) ∧ ExactBin m 2 J.source (CommaSrc m D B K b) ∧
      ExactBin m 2 J.target (CommaTgt m D B K b) ∧ ExactBin m 2 J.ident (CommaId m D B K b) ∧
      ExactTer m 2 J.comp (CommaCo m D B K b) := by
  have ho : ∃ x, Rep m 2 x (CommaObject m D B K b) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have ha : ∃ x, Rep m 2 x (CommaAr m D B K b) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have hs : ∃ x, ExactBin m 2 x (CommaSrc m D B K b) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have ht : ∃ x, ExactBin m 2 x (CommaTgt m D B K b) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have hi : ∃ x, ExactBin m 2 x (CommaId m D B K b) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have hc : ∃ x, ExactTer m 2 x (CommaCo m D B K b) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  obtain ⟨o,O⟩ := ho; obtain ⟨a,A'⟩ := ha
  obtain ⟨s,S⟩ := hs; obtain ⟨t,T⟩ := ht
  obtain ⟨i,I⟩ := hi; obtain ⟨c,H⟩ := hc
  exact ⟨⟨o,a,s,t,i,c⟩,O,A',S,T,I,H⟩

-- Package the laws and exact readouts needed by the diagram bridge.
theorem comma_category (U : GraphModel m) (LD : CatLaws m D) (LB : CatLaws m B)
    (HK : FunOn m D B K) (b : A) :
    ∃ j J, CatRecord m j J ∧ CatLaws m J ∧ Rep m 2 J.objects (CommaObject m D B K b) ∧
      Rep m 2 J.arrows (CommaAr m D B K b) ∧
      (∀ x y p, Hom m J x y p ↔ CommaMorphism m D B K b x y p) ∧
      (∀ x p, Id m J x p ↔ CommaId m D B K b x p) ∧
      (∀ q p t, Co m J q p t ↔ CommaCo m D B K b q p t) := by
  obtain ⟨J,O,A',S,T,I,H⟩ := comma_fields U D B K b
  have sr (p x : A) : Graph2 m J.source p x ↔ CommaSrc m D B K b p x := bin_read U.finite S p x
  have tr (p y : A) : Graph2 m J.target p y ↔ CommaTgt m D B K b p y := bin_read U.finite T p y
  have ir (x p : A) : Id m J x p ↔ CommaId m D B K b x p := bin_read U.finite I x p
  have cr (q p t : A) : Co m J q p t ↔ CommaCo m D B K b q p t := ter_read U.finite H q p t
  have HR (x y p : A) : Hom m J x y p ↔ CommaMorphism m D B K b x y p := by
    constructor
    · intro h
      obtain ⟨y',h1⟩ := (sr p x).mp h.1
      obtain ⟨x',h2⟩ := (tr p y).mp h.2
      have e := (comma_mor_ends U LD LB HK h1 h2).2
      exact e ▸ h1
    · intro h; exact ⟨(sr p x).mpr ⟨y,h⟩,(tr p y).mpr ⟨x,h⟩⟩
  have laws : CatLaws m J := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · constructor
      · intro z hz
        obtain ⟨p,x,hp,y,h⟩ := (S z).mp hz
        exact ⟨p,x,hp,(A' p).mpr ⟨x,y,h⟩,(O x).mpr (comma_mor_objects h).1⟩
      · intro p hp
        obtain ⟨x,y,h⟩ := (A' p).mp hp
        refine ⟨x,⟨(O x).mpr (comma_mor_objects h).1,(sr p x).mpr ⟨y,h⟩⟩,?_⟩
        intro x' hx'
        obtain ⟨y',h'⟩ := (sr p x').mp hx'.2
        exact (comma_mor_ends U LD LB HK h' h).1
    · constructor
      · intro z hz
        obtain ⟨p,y,hp,x,h⟩ := (T z).mp hz
        exact ⟨p,y,hp,(A' p).mpr ⟨x,y,h⟩,(O y).mpr (comma_mor_objects h).2⟩
      · intro p hp
        obtain ⟨x,y,h⟩ := (A' p).mp hp
        refine ⟨y,⟨(O y).mpr (comma_mor_objects h).2,(tr p y).mpr ⟨x,h⟩⟩,?_⟩
        intro y' hy'
        obtain ⟨x',h'⟩ := (tr p y').mp hy'.2
        exact (comma_mor_ends U LD LB HK h' h).2
    · constructor
      · intro z hz
        obtain ⟨x,p,hp,h⟩ := (I z).mp hz
        have M := comma_id_mor LD LB HK h
        exact ⟨x,p,hp,(O x).mpr (comma_mor_objects M).1,(A' p).mpr ⟨x,x,M⟩⟩
      · intro x hx
        obtain ⟨p,hp⟩ := comma_id_exists U LD ((O x).mp hx)
        have M := comma_id_mor LD LB HK hp
        exact ⟨p,⟨(A' p).mpr ⟨x,x,M⟩,(ir x p).mpr hp⟩,
          fun q hq => comma_id_unique U LD ((ir x q).mp hq.2) hp⟩
    · intro v hv
      obtain ⟨q,p,t,hp,h⟩ := (H v).mp hv
      obtain ⟨x,y,z,h1,h2,h3⟩ := comma_co_mors LD LB HK h
      exact ⟨q,p,t,hp,⟨(A' q).mpr ⟨y,z,h2⟩,(A' p).mpr ⟨x,y,h1⟩,
        y,(tr p y).mpr ⟨x,h1⟩,(sr q y).mpr ⟨z,h2⟩⟩,(A' t).mpr ⟨x,z,h3⟩⟩
    · rintro q p ⟨_,_,y,ht,hs⟩
      obtain ⟨x,h1⟩ := (tr p y).mp ht
      obtain ⟨z,h2⟩ := (sr q y).mp hs
      obtain ⟨t,h⟩ := comma_co_exists U LD h1 h2
      obtain ⟨x',y',z',_,_,h3⟩ := comma_co_mors LD LB HK h
      exact ⟨t,⟨(A' t).mpr ⟨x',z',h3⟩,(cr q p t).mpr h⟩,
        fun t' ht' => comma_co_unique U LD ((cr q p t').mp ht'.2) h⟩
    · intro q p t a h
      obtain ⟨x,y,z,h1,h2,h3⟩ := comma_co_mors LD LB HK ((cr q p t).mp h)
      constructor
      · rw [sr t a,sr p a]
        constructor
        · rintro ⟨z',M⟩
          have e := (comma_mor_ends U LD LB HK M h3).1
          exact ⟨y,e.symm ▸ h1⟩
        · rintro ⟨y',M⟩
          have e := (comma_mor_ends U LD LB HK M h1).1
          exact ⟨z,e.symm ▸ h3⟩
      · rw [tr t a,tr q a]
        constructor
        · rintro ⟨x',M⟩
          have e := (comma_mor_ends U LD LB HK M h3).2
          exact ⟨y,e.symm ▸ h2⟩
        · rintro ⟨y',M⟩
          have e := (comma_mor_ends U LD LB HK M h2).2
          exact ⟨x,e.symm ▸ h3⟩
    · intro x p h
      exact (HR x x p).mpr (comma_id_mor LD LB HK ((ir x p).mp h))
    · intro p y q ht hi
      obtain ⟨x,M⟩ := (tr p y).mp ht
      exact (cr q p p).mpr (comma_co_left_unit LD LB HK M ((ir y q).mp hi))
    · intro p x q hs hi
      obtain ⟨y,M⟩ := (sr p x).mp hs
      exact (cr p q p).mpr (comma_co_right_unit LD LB HK M ((ir x q).mp hi))
    · intro k g f u v w z h1 h2 h3 h4
      exact comma_co_assoc U LD ((cr g f u).mp h1) ((cr k g v).mp h2)
        ((cr k u w).mp h3) ((cr v f z).mp h4)
  obtain ⟨j,hj⟩ := catRecord_exists U.finite J
  exact ⟨j,J,hj,laws,O,A',HR,ir,cr⟩

end MLEST.Feferman.Operational
