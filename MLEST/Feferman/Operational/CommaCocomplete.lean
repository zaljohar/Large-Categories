import MLEST.Feferman.Operational.CommaDiagram

/-! General represented small-diagram cocompleteness, and its bridge to
comma diagrams. No common grade for unrestricted colimits is asserted. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D B C J : CatFields A} {K F P : FunFields A} {b : A}

def CommaDiagramObj (m : Membership A) (D B : CatFields A) (K F : FunFields A) (b x y : A) : Prop :=
  ∃ a u, Pair1 m a u x ∧ CommaIndex m D B K b a u ∧ Graph2 m F.objMap a y

def CommaDiagramArr (m : Membership A) (D B : CatFields A) (K F : FunFields A) (b p v : A) : Prop :=
  ∃ f u, Pair1 m f u p ∧ CommaArrowIndex m D B K b f u ∧ Graph2 m F.arrMap f v

-- Semantic readouts with proof of actual exact graphs are sufficient to
-- establish MapOn; this lemma does not postulate representation.
theorem map_of_exact_relation (U : GraphModel m) {g d c : A} {Q : A → A → Prop}
    (E : ExactBin m 2 g Q) (typed : ∀ x y, Q x y → m 2 x d ∧ m 2 y c)
    (total : ∀ x, m 2 x d → ∃! y, Q x y) : MapOn m g d c := by
  constructor
  · intro p hp
    obtain ⟨x,y,hp',h⟩ := (E p).mp hp
    exact ⟨x,y,hp',typed x y h⟩
  · intro x hx
    obtain ⟨y,hy,hu⟩ := total x hx
    exact ⟨y,⟨(typed x y hy).2,(bin_read U.finite E x y).mpr hy⟩,
      fun y' hy' => hu y' ((bin_read U.finite E x y').mp hy'.2)⟩

set_option maxHeartbeats 32000000 in
theorem comma_projection (U : GraphModel m) (LD : CatLaws m D) (LC : CatLaws m C)
    (LJ : CatLaws m J) (HF : FunOn m D C F)
    (O : Rep m 2 J.objects (CommaObject m D B K b))
    (M : Rep m 2 J.arrows (CommaAr m D B K b))
    (HR : ∀ x y p, Hom m J x y p ↔ CommaMorphism m D B K b x y p)
    (IR : ∀ x p, Id m J x p ↔ CommaId m D B K b x p)
    (CR : ∀ q p t, Co m J q p t ↔ CommaCo m D B K b q p t) :
    ∃ a P, FunRecord m a P ∧ CatRecord m P.dom J ∧ CatRecord m P.cod C ∧ FunOn m J C P ∧
      (∀ x y, Graph2 m P.objMap x y ↔ CommaDiagramObj m D B K F b x y) ∧
      (∀ p v, Graph2 m P.arrMap p v ↔ CommaDiagramArr m D B K F b p v) := by
  have ho : ∃ o, ExactBin m 2 o (CommaDiagramObj m D B K F b) := by
    apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have hf : ∃ f, ExactBin m 2 f (CommaDiagramArr m D B K F b) := by
    apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  obtain ⟨o,ho⟩ := ho
  obtain ⟨f,hf⟩ := hf
  obtain ⟨j,hj⟩ := catRecord_exists U.finite J
  obtain ⟨c,hc⟩ := catRecord_exists U.finite C
  let Q : FunFields A := ⟨j,c,o,f⟩
  have OR (x y : A) : Graph2 m Q.objMap x y ↔ CommaDiagramObj m D B K F b x y := bin_read U.finite ho x y
  have AR (x y : A) : Graph2 m Q.arrMap x y ↔ CommaDiagramArr m D B K F b x y := bin_read U.finite hf x y
  have MO : MapOn m Q.objMap J.objects C.objects := by
    apply map_of_exact_relation U ho
    · rintro x y ⟨a,u,px,ha,hfa⟩
      exact ⟨(O x).mpr ⟨a,u,px,ha⟩,(graph_endpoints HF.objects hfa).2⟩
    · intro x hx
      obtain ⟨a,u,px,ha⟩ := (O x).mp hx
      obtain ⟨y,hy,_⟩ := HF.objects.2 a ha.1
      refine ⟨y,⟨a,u,px,ha,hy.2⟩,?_⟩
      rintro y' ⟨a',u',px',_,hy'⟩
      obtain ⟨ea,eu⟩ := pair_coordinates px px'
      subst a'; subst u'
      exact graph_functional HF.objects hy' hy.2
  have MA : MapOn m Q.arrMap J.arrows C.arrows := by
    apply map_of_exact_relation U hf
    · rintro p v ⟨g,u,pp,hg,hfg⟩
      exact ⟨(M p).mpr ((comma_ar_iff U LD p).mpr ⟨g,u,pp,hg⟩),(graph_endpoints HF.arrows hfg).2⟩
    · intro p hp
      obtain ⟨g,u,pp,hg⟩ := (comma_ar_iff U LD p).mp ((M p).mp hp)
      obtain ⟨v,hv,_⟩ := HF.arrows.2 g hg.1
      refine ⟨v,⟨g,u,pp,hg,hv.2⟩,?_⟩
      rintro v' ⟨g',u',pp',_,hv'⟩
      obtain ⟨eg,eu⟩ := pair_coordinates pp pp'
      subst g'; subst u'
      exact graph_functional HF.arrows hv' hv.2
  have functorLaws : FunOn m J C Q := by
    refine ⟨MO,MA,?_,?_,?_,?_⟩
    · intro p v x y hp hx hs
      obtain ⟨z,hz,_⟩ := LJ.2.1.2 p (graph_endpoints LJ.1 hs).1
      obtain ⟨a,a',u,u',g,k,px,_,pp,_,_,hg,_,_⟩ := (HR x z p).mp ⟨hs,hz.2⟩
      obtain ⟨a0,u0,px0,_,ha⟩ := (OR x y).mp hx
      obtain ⟨g0,u1,pp0,_,hv⟩ := (AR p v).mp hp
      obtain ⟨ea,eu⟩ := pair_coordinates px px0
      subst a0; subst u0
      obtain ⟨eg,eu⟩ := pair_coordinates pp pp0
      subst g0; subst u1
      exact HF.source g v a y hv ha hg.1
    · intro p v x y hp hx ht
      obtain ⟨z,hz,_⟩ := LJ.1.2 p (graph_endpoints LJ.2.1 ht).1
      obtain ⟨a,a',u,u',g,k,_,px,pp,_,_,hg,_,_⟩ := (HR z x p).mp ⟨hz.2,ht⟩
      obtain ⟨a0,u0,px0,_,ha⟩ := (OR x y).mp hx
      obtain ⟨g0,u1,pp0,_,hv⟩ := (AR p v).mp hp
      obtain ⟨ea,eu⟩ := pair_coordinates px px0
      subst a0; subst u0
      obtain ⟨eg,eu⟩ := pair_coordinates pp pp0
      subst g0; subst u1
      exact HF.target g v a' y hv ha hg.2
    · intro x y p v hx hi hp
      obtain ⟨a,u,i,px,pp,_,hi'⟩ := (IR x p).mp hi
      obtain ⟨a0,u0,px0,_,ha⟩ := (OR x y).mp hx
      obtain ⟨i0,u1,pp0,_,hv⟩ := (AR p v).mp hp
      obtain ⟨ea,eu⟩ := pair_coordinates px px0
      subst a0; subst u0
      obtain ⟨ei,eu⟩ := pair_coordinates pp pp0
      subst i0; subst u1
      exact HF.ident a y i v ha hi' hv
    · intro q p t q' p' t' h hpq hpp hpt
      obtain ⟨_,_,_,f0,g0,h0,u,v,_,_,pf,pg,ph,hc'⟩ := (CR q p t).mp h
      obtain ⟨f1,u1,pf',_,hf'⟩ := (AR p p').mp hpp
      obtain ⟨g1,v1,pg',_,hg'⟩ := (AR q q').mp hpq
      obtain ⟨h1,v2,ph',_,hh'⟩ := (AR t t').mp hpt
      obtain ⟨ef,eu⟩ := pair_coordinates pf pf'
      subst f1; subst u1
      obtain ⟨eg,ev⟩ := pair_coordinates pg pg'
      subst g1; subst v1
      obtain ⟨eh,ev⟩ := pair_coordinates ph ph'
      subst h1; subst v2
      exact HF.comp g0 f0 h0 q' p' t' hc' hg' hf' hh'
  obtain ⟨a,ha⟩ := funRecord_exists U.finite Q
  exact ⟨a,Q,ha,hj,hc,functorLaws,OR,AR⟩

-- Ordinary represented cocones on ANY grade-two diagram J → C.
-- Cocone component graphs range over grade r; J and C are named codes.
def DiagramCoconeAt (m : Membership A) (J C : CatFields A) (P : FunFields A)
    (r : Nat) (c g : A) : Prop :=
  Ob m C c ∧
  (∀ z, m r z g → ∃ x v, Pair1 m x v z ∧ Ob m J x ∧ LegTyped m C P x c v) ∧
  (∀ x, Ob m J x → ∃! v, Bin m r g x v) ∧
  (∀ x y p f v w, Hom m J x y p → Graph2 m P.arrMap p f → Bin m r g x v → Bin m r g y w → Co m C w f v)

def DiagramFactor (m : Membership A) (C : CatFields A) (r : Nat) (c g d h v : A) : Prop :=
  Hom m C c d v ∧ ∀ x l l', Bin m r g x l → Bin m r h x l' → Co m C v l l'

def DiagramColimitAt (m : Membership A) (J C : CatFields A) (P : FunFields A)
    (r : Nat) (c g : A) : Prop :=
  DiagramCoconeAt m J C P r c g ∧
    ∀ d h, DiagramCoconeAt m J C P r d h → ∃! v, DiagramFactor m C r c g d h v

-- Readout interface proved by comma_category and comma_projection, not
-- an additional axiom. All four fields refer to actual membership codes.
structure CommaDiagramReadout (m : Membership A) (D B C J : CatFields A) (K F P : FunFields A) (b : A) : Prop where
  objects : Rep m 2 J.objects (CommaObject m D B K b)
  homs : ∀ x y p, Hom m J x y p ↔ CommaMorphism m D B K b x y p
  objMap : ∀ x y, Graph2 m P.objMap x y ↔ CommaDiagramObj m D B K F b x y
  arrMap : ∀ p v, Graph2 m P.arrMap p v ↔ CommaDiagramArr m D B K F b p v

theorem comma_leg_type (R : CommaDiagramReadout m D B C J K F P b)
    {x a u c v : A} (px : Pair1 m a u x) (ha : CommaIndex m D B K b a u) :
    LegTyped m C P x c v ↔ LegTyped m C F a c v := by
  constructor
  · rintro ⟨y,hy,hv⟩
    obtain ⟨a',u',px',_,hf⟩ := (R.objMap x y).mp hy
    obtain ⟨ea,eu⟩ := pair_coordinates px px'
    subst a'; subst u'
    exact ⟨y,hf,hv⟩
  · rintro ⟨y,hy,hv⟩
    exact ⟨y,(R.objMap x y).mpr ⟨a,u,px,ha,hy⟩,hv⟩

-- Both translations preserve the component values for each object pair.
def CommaLegCorrespondence (m : Membership A) (r : Nat) (g h : A) : Prop :=
  ∀ a u x v, Pair1 m a u x → (Ter m r g a u v ↔ Bin m r h x v)

theorem flatten_comma_legs (U : GraphModel m) {r : Nat} (hr : 2 ≤ r) (h : A) :
    ∃ g, ExactTer m r g (fun a u v => ∃ x, Pair1 m a u x ∧ Bin m r h x v) ∧
      CommaLegCorrespondence m r g h := by
  have E : ∃ g, ExactTer m r g (fun a u v => ∃ x, Pair1 m a u x ∧ Bin m r h x v) := by
    apply fixed_comprehend (U.fcc r hr); fo_fixed
  obtain ⟨g,E⟩ := E
  refine ⟨g,E,?_⟩
  intro a u x v px
  rw [ter_read U.finite E a u v]
  constructor
  · rintro ⟨y,py,hy⟩
    exact pair_code_unique U.core.ext1 py px ▸ hy
  · intro h; exact ⟨x,px,h⟩

theorem unflatten_comma_legs (U : GraphModel m) {r : Nat} (hr : 2 ≤ r) (g : A) :
    ∃ h, ExactBin m r h (fun x v => ∃ a u, Pair1 m a u x ∧ Ter m r g a u v) ∧
      CommaLegCorrespondence m r g h := by
  have E : ∃ h, ExactBin m r h (fun x v => ∃ a u, Pair1 m a u x ∧ Ter m r g a u v) := by
    apply fixed_comprehend (U.fcc r hr); fo_fixed
  obtain ⟨h,E⟩ := E
  refine ⟨h,E,?_⟩
  intro a u x v px
  rw [bin_read U.finite E x v]
  constructor
  · intro h; exact ⟨a,u,px,h⟩
  · rintro ⟨a',u',px',h⟩
    obtain ⟨ea,eu⟩ := pair_coordinates px px'
    subst a'; subst u'; exact h

-- Reindexing the component graph does not change the apex or any leg.
theorem flatten_diagram_cocone (U : GraphModel m) (LD : CatLaws m D)
    (R : CommaDiagramReadout m D B C J K F P b) {r : Nat} (hr : 2 ≤ r)
    {c h : A} (H : DiagramCoconeAt m J C P r c h) :
    ∃ g, CoconeAt m D B C K F r b c g ∧ CommaLegCorrespondence m r g h := by
  obtain ⟨g,E,E'⟩ := flatten_comma_legs U hr h
  refine ⟨g,⟨H.1,?_,?_,?_⟩,E'⟩
  · intro z hz
    obtain ⟨a,u,v,pz,x,px,hx⟩ := (E z).mp hz
    obtain ⟨w,pw,hw⟩ := hx
    obtain ⟨x',v',pw',hobj,hleg⟩ := H.2.1 w hw
    obtain ⟨ex,ev⟩ := pair_coordinates pw pw'
    subst x'; subst v'
    obtain ⟨a',u',px',ha⟩ := (R.objects x).mp hobj
    obtain ⟨ea,eu⟩ := pair_coordinates px px'
    subst a'; subst u'
    exact ⟨a,u,v,pz,ha,(comma_leg_type R px ha).mp hleg⟩
  · intro a u ha
    obtain ⟨x,px⟩ := exists_pair U.finite a u
    obtain ⟨v,hv,hu⟩ := H.2.2.1 x ((R.objects x).mpr ⟨a,u,px,ha⟩)
    exact ⟨v,(E' a u x v px).mpr hv,fun v' hv' => hu v' ((E' a u x v' px).mp hv')⟩
  · intro a a' f kf ff u u' v v' hf hk hff hc hv hv'
    -- Read the index typing from the exact flattened graph and H's typing.
    obtain ⟨x,px⟩ := exists_pair U.finite a u
    obtain ⟨y,py⟩ := exists_pair U.finite a' u'
    have hx := (E' a u x v px).mp hv
    have hy := (E' a' u' y v' py).mp hv'
    have idx (x0 a0 u0 v0 : A) (p0 : Pair1 m a0 u0 x0) (hv0 : Bin m r h x0 v0) :
        CommaIndex m D B K b a0 u0 := by
      obtain ⟨z,pz,hz⟩ := hv0
      obtain ⟨x1,v1,pz',hobj,_⟩ := H.2.1 z hz
      obtain ⟨ex,ev⟩ := pair_coordinates pz pz'
      subst x1; subst v1
      obtain ⟨a1,u1,p1,ha1⟩ := (R.objects x0).mp hobj
      obtain ⟨ea,eu⟩ := pair_coordinates p0 p1
      subst a1; subst u1; exact ha1
    have ha := idx x a u v px hx
    have ha' := idx y a' u' v' py hy
    obtain ⟨p,pp⟩ := exists_pair U.finite f u'
    have hm := (R.homs x y p).mpr ⟨a,a',u,u',f,kf,px,py,pp,ha,ha',hf,hk,hc⟩
    have hfi := (R.arrMap p ff).mpr ⟨f,u',pp,⟨(graph_endpoints LD.1 hf.1).1,a,a',kf,u,hf,hk,ha',ha,hc⟩,hff⟩
    exact H.2.2.2 x y p ff v v' hm hfi hx hy

theorem unflatten_diagram_cocone (U : GraphModel m)
    (R : CommaDiagramReadout m D B C J K F P b) {r : Nat} (hr : 2 ≤ r)
    {c g : A} (G : CoconeAt m D B C K F r b c g) :
    ∃ h, DiagramCoconeAt m J C P r c h ∧ CommaLegCorrespondence m r g h := by
  obtain ⟨h,E,E'⟩ := unflatten_comma_legs U hr g
  refine ⟨h,⟨G.1,?_,?_,?_⟩,E'⟩
  · intro z hz
    obtain ⟨x,v,pz,a,u,px,hv⟩ := (E z).mp hz
    obtain ⟨ha,hleg⟩ := leg_info G hv
    exact ⟨x,v,pz,(R.objects x).mpr ⟨a,u,px,ha⟩,(comma_leg_type R px ha).mpr hleg⟩
  · intro x hx
    obtain ⟨a,u,px,ha⟩ := (R.objects x).mp hx
    obtain ⟨v,hv,hu⟩ := G.2.2.1 a u ha
    exact ⟨v,(E' a u x v px).mp hv,fun v' hv' => hu v' ((E' a u x v' px).mpr hv')⟩
  · intro x y p ff v w hp hf hv hw
    obtain ⟨a,a',u,u',f,kf,px,py,pp,_,_,hfa,hkf,hc⟩ := (R.homs x y p).mp hp
    obtain ⟨f',u0,pp',_,hff⟩ := (R.arrMap p ff).mp hf
    obtain ⟨ef,eu⟩ := pair_coordinates pp pp'
    subst f'; subst u0
    exact G.2.2.2 a a' f kf ff u u' v w hfa hkf hff hc
      ((E' a u x v px).mpr hv) ((E' a' u' y w py).mpr hw)

-- Exact agreement of the factor predicates. A diagram leg is guaranteed
-- to have a pair-labelled object as its source, by diagram cocone typing.
theorem comma_factor_iff (U : GraphModel m) (R : CommaDiagramReadout m D B C J K F P b)
    {r : Nat} {c d g g' h h' v : A} (H : DiagramCoconeAt m J C P r c h)
    (E : CommaLegCorrespondence m r g h) (E' : CommaLegCorrespondence m r g' h') :
    CoconeFactor m C r r c g d g' v ↔ DiagramFactor m C r c h d h' v := by
  constructor
  · intro V
    refine ⟨V.1,?_⟩
    intro x l l' hl hl'
    obtain ⟨z,pz,hz⟩ := hl
    obtain ⟨x0,l0,pz',hx,_⟩ := H.2.1 z hz
    obtain ⟨ex,el⟩ := pair_coordinates pz pz'
    subst x0; subst l0
    obtain ⟨a,u,px,_⟩ := (R.objects x).mp hx
    exact V.2 a u l l' ((E a u x l px).mpr ⟨z,pz,hz⟩) ((E' a u x l' px).mpr hl')
  · intro V
    refine ⟨V.1,?_⟩
    intro a u l l' hl hl'
    obtain ⟨x,px⟩ := exists_pair U.finite a u
    exact V.2 x l l' ((E a u x l px).mp hl) ((E' a u x l' px).mp hl')

theorem diagram_colimit_to_comma (U : GraphModel m) (LD : CatLaws m D)
    (R : CommaDiagramReadout m D B C J K F P b) {r : Nat} (hr : 2 ≤ r)
    {c h : A} (H : DiagramColimitAt m J C P r c h) :
    ∃ g, ColimitAt m D B C K F r b c g := by
  obtain ⟨g,G,E⟩ := flatten_diagram_cocone U LD R hr H.1
  refine ⟨g,G,?_⟩
  intro d g' G'
  obtain ⟨h',H',E'⟩ := unflatten_diagram_cocone U R hr G'
  obtain ⟨v,hv,hu⟩ := H.2 d h' H'
  exact ⟨v,(comma_factor_iff U R H.1 E E').mpr hv,
    fun v' hv' => hu v' ((comma_factor_iff U R H.1 E E').mp hv')⟩

theorem comma_colimit_to_diagram (U : GraphModel m) (LD : CatLaws m D)
    (R : CommaDiagramReadout m D B C J K F P b) {r : Nat} (hr : 2 ≤ r)
    {c g : A} (G : ColimitAt m D B C K F r b c g) :
    ∃ h, DiagramColimitAt m J C P r c h := by
  obtain ⟨h,H,E⟩ := unflatten_diagram_cocone U R hr G.1
  refine ⟨h,H,?_⟩
  intro d h' H'
  obtain ⟨g',G',E'⟩ := flatten_diagram_cocone U LD R hr H'
  obtain ⟨v,hv,hu⟩ := G.2 d g' G'
  exact ⟨v,(comma_factor_iff U R H E E').mp hv,
    fun v' hv' => hu v' ((comma_factor_iff U R H E E').mpr hv')⟩

-- A general small-diagram hypothesis, independent of K, B and comma
-- categories. Diagram categories and diagram maps are at grade two;
-- comparison cocones are at every grade in the specified tail.
def SmallDiagramCocomplete (m : Membership A) (C : CatFields A) (t : Nat) (R : A) (base : Nat) : Prop :=
  ∀ (J : CatFields A) (P : FunFields A), CatLaws m J → FunOn m J C P →
    IndexSmall m 2 J.objects t R → IndexSmall m 2 J.arrows t R →
    ∀ r, base ≤ r → ∃ c h, DiagramColimitAt m J C P r c h

theorem small_diagram_to_small_comma (U : GraphModel m) (LC : CatLaws m C)
    {t base : Nat} {R : A} (hb : 2 ≤ base) (CC : SmallDiagramCocomplete m C t R base) :
    SmallCommaCocomplete m C t R base := by
  intro D B K F LD LB HK HF b hbb O M OR MR OS MS r hr
  obtain ⟨j,J,hj,LJ,JO,JM,HR,IR,CR⟩ := comma_category U LD LB HK b
  obtain ⟨a,P,ha,hdom,hcod,HP,OP,AP⟩ := comma_projection U LD LC LJ HF JO JM HR IR CR
  have oSmall : IndexSmall m 2 J.objects t R :=
    small_restrict U (by decide) OS (fun x hx => (OR x).mpr ((JO x).mp hx))
  have aSmall : IndexSmall m 2 J.arrows t R :=
    small_restrict U (by decide) MS (fun x hx => (MR x).mpr ((comma_ar_iff U LD x).mp ((JM x).mp hx)))
  obtain ⟨c,h,H⟩ := CC J P LJ HP oSmall aSmall r hr
  obtain ⟨g,G⟩ := diagram_colimit_to_comma U LD ⟨JO,HR,OP,AP⟩ (by omega : 2 ≤ r) H
  exact ⟨c,g,G⟩

-- The previous global directed Kan theorem can now be invoked using
-- the general small-diagram condition, not a separate comma axiom.
theorem small_diagram_colimit_tail (U : GraphModel m) {K F : FunFields A}
    (LD : CatLaws m D) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m D B K) (HF : FunOn m D C F)
    {k t p base : Nat} (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 2 ≤ p) (hbase : 2 ≤ base)
    {R SqCode : A} (DO : IndexSmall m 2 D.objects t R) (DA : IndexSmall m 2 D.arrows t R)
    (BS : UniformHomSmall m B k t R) (Sq : ReservoirSquare m t R p SqCode)
    (CC : SmallDiagramCocomplete m C t R base) :
    ∀ r, base ≤ r → ∀ b, Ob m B b → ∃ c g, ColimitAt m D B C K F r b c g :=
  small_comma_colimit_tail U LD LB HK HF hk ht hp DO DA BS Sq
    (small_diagram_to_small_comma U LC hbase CC)

-- General small-diagram completeness is the dual condition: general
-- cocompleteness in the represented opposite category.
theorem small_diagram_right_colimit_tail (U : GraphModel m) {K F : FunFields A}
    {cs cb cc : A} (hs : OppGraph m D cs) (hB : OppGraph m B cb) (hc : OppGraph m C cc)
    (LD : CatLaws m D) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m D B K) (HF : FunOn m D C F)
    {k t p base : Nat} (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 2 ≤ p) (hbase : 2 ≤ base)
    {R SqCode : A} (DO : IndexSmall m 2 D.objects t R) (DA : IndexSmall m 2 D.arrows t R)
    (BS : UniformHomSmall m B k t R) (Sq : ReservoirSquare m t R p SqCode)
    (CC : SmallDiagramCocomplete m (OppFields C cc) t R base) :
    ∀ r, base ≤ r → ∀ b, Ob m B b → ∃ c g, RightColimitAt m D B C K F cs cb cc r b c g :=
  small_comma_right_colimit_tail U hs hB hc LD LB HK HF hk ht hp DO DA BS Sq
    (small_diagram_to_small_comma U (opposite_laws U.finite LC hc) hbase CC)

-- An additive model checkpoint. The existing kernel-checked candidate
-- is kept as a field, not replaced by a weaker endpoint.
def HasSmallDiagramCommaBridge (m : Membership A) : Prop :=
  ∀ (C : CatFields A) (t : Nat) (R : A) (base : Nat), CatLaws m C → 2 ≤ base →
    SmallDiagramCocomplete m C t R base → SmallCommaCocomplete m C t R base

theorem has_small_diagram_comma_bridge (U : GraphModel m) : HasSmallDiagramCommaBridge m := by
  intro C t R base LC hb CC
  exact small_diagram_to_small_comma U LC hb CC

structure FefermanDiagramCandidate (m : Membership A) : Prop where
  previous : FefermanSizedCandidate m
  generalSmallDiagrams : ∀ n : Nat, HasSmallDiagramCommaBridge (gradeView m n)

theorem feferman_diagram_candidate_model_exists :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanDiagramCandidate m := by
  obtain ⟨A,hA,m,H⟩ := feferman_sized_candidate_model_exists
  letI : Nonempty A := hA
  exact ⟨A,hA,m,H,fun n => has_small_diagram_comma_bridge
    (grade_view_model (of_unlimited H.previous.unlimited) n)⟩

end MLEST.Feferman.Operational
