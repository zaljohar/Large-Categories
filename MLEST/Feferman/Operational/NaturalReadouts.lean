import MLEST.Feferman.Operational.DirectedKan

/-! Relational natural transformations with exact finite membership graphs.
The semantic calculus below never asserts representation of an arbitrary
external predicate. Every application of comprehension uses known graph
codes as parameters. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {D B C : CatFields A}

structure ReadMaps (m : Membership A) (B C : CatFields A) (o f : BinaryRel A) : Prop where
  objectTyped : ∀ b c, o b c → Ob m B b ∧ Ob m C c
  objectTotal : ∀ b, Ob m B b → ∃! c, o b c
  arrowTotal : ∀ b b' u, Hom m B b b' u → ∃ v, f u v
  arrowTyped : ∀ b b' u c c' v, Hom m B b b' u → o b c → o b' c' → f u v → Hom m C c c' v

 theorem read_maps_grade (LB : CatLaws m B) {t : Nat} {o f : A}
    (H : FunGrade m B C t o f) : ReadMaps m B C (Bin m t o) (Bin m t f) := by
  constructor
  · exact fun b c h => grade_endpoints H.objects h
  · intro b hb
    obtain ⟨c,hc,hu⟩ := H.objects.2 b hb
    exact ⟨c,hc.2,fun d hd => hu d ⟨(grade_endpoints H.objects hd).2,hd⟩⟩
  · intro b b' u hu
    obtain ⟨v,hv,_⟩ := H.arrows.2 u (graph_endpoints LB.1 hu.1).1
    exact ⟨v,hv.2⟩
  · intro b b' u c c' v hu hc hc' hv
    exact ⟨H.source u v b c hv hc hu.1,H.target u v b' c' hv hc' hu.2⟩

 theorem fun_on_grade {F : FunFields A} (H : FunOn m B C F) :
    FunGrade m B C 2 F.objMap F.arrMap :=
  ⟨H.objects,H.arrows,H.source,H.target,H.ident,H.comp⟩

def JoinRead (P Q : BinaryRel A) : BinaryRel A := fun a c => ∃ b, P a b ∧ Q b c

 theorem read_maps_join {o f p g : BinaryRel A}
    (LD : CatLaws m D) (M : ReadMaps m D B o f) (N : ReadMaps m B C p g) :
    ReadMaps m D C (JoinRead o p) (JoinRead f g) := by
  constructor
  · rintro a c ⟨b,hab,hbc⟩
    exact ⟨(M.objectTyped a b hab).1,(N.objectTyped b c hbc).2⟩
  · intro a ha
    obtain ⟨b,hb,hu⟩ := M.objectTotal a ha
    obtain ⟨c,hc,ht⟩ := N.objectTotal b (M.objectTyped a b hb).2
    refine ⟨c,⟨b,hb,hc⟩,?_⟩
    rintro c' ⟨b',hb',hc'⟩
    have e := hu b' hb'; subst b'
    exact ht c' hc'
  · intro a a' u hu
    obtain ⟨v,hv⟩ := M.arrowTotal a a' u hu
    obtain ⟨b,hb,_⟩ := M.objectTotal a (hom_objs LD hu).1
    obtain ⟨b',hb',_⟩ := M.objectTotal a' (hom_objs LD hu).2
    obtain ⟨w,hw⟩ := N.arrowTotal b b' v (M.arrowTyped a a' u b b' v hu hb hb' hv)
    exact ⟨w,v,hv,hw⟩
  · intro a a' u c c' v hu hc hc' hv
    obtain ⟨b,hb,hbc⟩ := hc
    obtain ⟨b',hb',hbc'⟩ := hc'
    obtain ⟨w,hw,hw'⟩ := hv
    exact N.arrowTyped b b' w c c' v (M.arrowTyped a a' u b b' w hu hb hb' hw) hbc hbc' hw'

structure NatRead (m : Membership A) (B C : CatFields A)
    (o f p g N : BinaryRel A) : Prop where
  typed : ∀ b v, N b v → Ob m B b ∧ ∃ c d, o b c ∧ p b d ∧ Hom m C c d v
  total : ∀ b, Ob m B b → ∃! v, N b v
  natural : ∀ b b' u fv gv v v' x y, Hom m B b b' u → f u fv → g u gv →
    N b v → N b' v' → Co m C v' fv x → Co m C gv v y → x=y

-- Actual finite membership graph, including the exclusion of junk members.
def FiniteBinary (m : Membership A) (P : BinaryRel A) : Prop :=
  ∃ k g, 2 ≤ k ∧ ExactBin m k g P

def VerticalRead (m : Membership A) (C : CatFields A) (P Q : BinaryRel A) : BinaryRel A :=
  fun b z => ∃ v w, P b v ∧ Q b w ∧ Co m C w v z

def WhiskerRead (O : BinaryRel A) (P : BinaryRel A) : BinaryRel A := JoinRead O P

 theorem vertical_finite (U : GraphModel m) {P Q : BinaryRel A}
    (HP : FiniteBinary m P) (HQ : FiniteBinary m Q) : FiniteBinary m (VerticalRead m C P Q) := by
  obtain ⟨k,g,hk,G⟩ := HP
  obtain ⟨l,h,hl,H⟩ := HQ
  have E : ∃ e, ExactBin m (max k l+1) e (VerticalRead m C (Bin m k g) (Bin m l h)) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨e,E⟩ := E
  refine ⟨max k l+1,e,by omega,?_⟩
  intro z
  simpa only [ExactBin,VerticalRead,bin_read U.finite G,bin_read U.finite H] using E z

 theorem whisker_finite (U : GraphModel m) {O P : BinaryRel A}
    (HO : FiniteBinary m O) (HP : FiniteBinary m P) : FiniteBinary m (WhiskerRead O P) := by
  obtain ⟨k,g,hk,G⟩ := HO
  obtain ⟨l,h,hl,H⟩ := HP
  have E : ∃ e, ExactBin m (max k l+1) e (WhiskerRead (Bin m k g) (Bin m l h)) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨e,E⟩ := E
  refine ⟨max k l+1,e,by omega,?_⟩
  intro z
  simpa only [ExactBin,WhiskerRead,JoinRead,bin_read U.finite G,bin_read U.finite H] using E z

 theorem exact_of_binary_read (ext : Ext m 1) {k : Nat} {g : A} {P : BinaryRel A}
    (E : ∀ b v, Bin m k g b v ↔ P b v)
    (J : ∀ z, m k z g → ∃ b v, Pair1 m b v z) : ExactBin m k g P := by
  intro z
  constructor
  · intro hz
    obtain ⟨b,v,hp⟩ := J z hz
    exact ⟨b,v,hp,(E b v).mp ⟨z,hp,hz⟩⟩
  · rintro ⟨b,v,hp,hv⟩
    obtain ⟨w,hw,hm⟩ := (E b v).mpr hv
    have eq := pair_code_unique ext hw hp
    exact eq ▸ hm

 theorem vertical_natural (LC : CatLaws m C)
    {o f p g e h P Q : BinaryRel A}
    (M₀ : ReadMaps m B C o f) (M₁ : ReadMaps m B C p g) (M₂ : ReadMaps m B C e h)
    (N : NatRead m B C o f p g P) (T : NatRead m B C p g e h Q) :
    NatRead m B C o f e h (VerticalRead m C P Q) := by
  have align {b v w : A} (hv : P b v) (hw : Q b w) :
      ∃ a d c, Ob m B b ∧ o b a ∧ p b d ∧ e b c ∧ Hom m C a d v ∧ Hom m C d c w := by
    obtain ⟨hb,a,d,ha,hd,hv'⟩ := N.typed b v hv
    obtain ⟨_,d',c,hd',hc,hw'⟩ := T.typed b w hw
    obtain ⟨x,_,hu⟩ := M₁.objectTotal b hb
    have eq := (hu d' hd').trans (hu d hd).symm
    subst d'
    exact ⟨a,d,c,hb,ha,hd,hc,hv',hw'⟩
  constructor
  · rintro b z ⟨v,w,hv,hw,hz⟩
    obtain ⟨a,d,c,hb,ha,hd,hc,hv',hw'⟩ := align hv hw
    exact ⟨hb,a,c,ha,hc,co_hom LC hv' hw' hz⟩
  · intro b hb
    obtain ⟨v,hv,hu⟩ := N.total b hb
    obtain ⟨w,hw,hwU⟩ := T.total b hb
    obtain ⟨a,d,c,_,_,_,_,hv',hw'⟩ := align hv hw
    obtain ⟨z,hz,_⟩ := co_exists LC hv' hw'
    refine ⟨z,⟨v,w,hv,hw,hz⟩,?_⟩
    rintro z' ⟨v',w',hv',hw',hz'⟩
    have ev := hu v' hv'; subst v'
    have ew := hwU w' hw'; subst w'
    exact co_unique LC hz' hz
  · intro b b' u fv hv z z' x y hu hf hh hZ hZ' hx hy
    obtain ⟨v,w,hv₁,hw,hz⟩ := hZ
    obtain ⟨v',w',hv₁',hw',hz'⟩ := hZ'
    obtain ⟨a,d,c,_,ha,hd,hc,hvH,hwH⟩ := align hv₁ hw
    obtain ⟨a',d',c',_,ha',hd',hc',hvH',hwH'⟩ := align hv₁' hw'
    obtain ⟨gv,hg⟩ := M₁.arrowTotal b b' u hu
    have hfH := M₀.arrowTyped b b' u a a' fv hu ha ha' hf
    have hgH := M₁.arrowTyped b b' u d d' gv hu hd hd' hg
    have hhH := M₂.arrowTyped b b' u c c' hv hu hc hc' hh
    obtain ⟨j,hj,hjH⟩ := co_exists LC hfH hvH'
    obtain ⟨j',hj',_⟩ := co_exists LC hvH hgH
    have eq := N.natural b b' u fv gv v v' j j' hu hf hg hv₁ hv₁' hj hj'
    subst j'
    obtain ⟨l,hl,hlH⟩ := co_exists LC hgH hwH'
    obtain ⟨l',hl',_⟩ := co_exists LC hwH hhH
    have eq := T.natural b b' u gv hv w w' l l' hu hg hh hw hw' hl hl'
    subst l'
    obtain ⟨out,ho,_⟩ := co_exists LC hjH hwH'
    obtain ⟨out',ho',_⟩ := co_exists LC hvH hlH
    exact (co_assoc LC hj hz' ho hx).symm.trans
      ((co_assoc LC hj' hl ho ho').trans (co_assoc LC hz hl' hy ho').symm)

 theorem whisker_natural (LD : CatLaws m D) {ko kf o f p g P : BinaryRel A}
    (K : ReadMaps m D B ko kf)
    (kf_unique : ∀ u v w, kf u v → kf u w → v=w)
    (N : NatRead m B C o f p g P) :
    NatRead m D C (JoinRead ko o) (JoinRead kf f) (JoinRead ko p) (JoinRead kf g)
      (WhiskerRead ko P) := by
  constructor
  · rintro a v ⟨b,hb,hv⟩
    obtain ⟨_,x,y,hx,hy,hh⟩ := N.typed b v hv
    exact ⟨(K.objectTyped a b hb).1,x,y,⟨b,hb,hx⟩,⟨b,hb,hy⟩,hh⟩
  · intro a ha
    obtain ⟨b,hb,hu⟩ := K.objectTotal a ha
    obtain ⟨v,hv,hvu⟩ := N.total b (K.objectTyped a b hb).2
    refine ⟨v,⟨b,hb,hv⟩,?_⟩
    rintro v' ⟨b',hb',hv'⟩
    have eq := hu b' hb'; subst b'
    exact hvu v' hv'
  · intro a a' u fv gv v v' x y hu hf hg hv hv' hx hy
    obtain ⟨b,hb,hv⟩ := hv
    obtain ⟨b',hb',hv'⟩ := hv'
    obtain ⟨ku,hku,hf⟩ := hf
    obtain ⟨ku',hku',hg⟩ := hg
    have eq := kf_unique u ku' ku hku' hku
    subst ku'
    exact N.natural b b' ku fv gv v v' x y (K.arrowTyped a a' u b b' ku hu hb hb' hku)
      hf hg hv hv' hx hy

-- Associativity on extensional graph values. Alignment is supplied by the
-- object maps of the represented functors (or by exact selected cocones).
theorem vertical_assoc (LC : CatLaws m C) {P Q R : BinaryRel A}
    (align : ∀ b v w u, P b v → Q b w → R b u →
      ∃ a c d e, Hom m C a c v ∧ Hom m C c d w ∧ Hom m C d e u) :
    VerticalRead m C (VerticalRead m C P Q) R =
      VerticalRead m C P (VerticalRead m C Q R) := by
  funext b z
  apply propext
  constructor
  · rintro ⟨x,u,⟨v,w,hv,hw,hx⟩,hu,hz⟩
    obtain ⟨a,c,d,e,hvH,hwH,huH⟩ := align b v w u hv hw hu
    obtain ⟨y,hy,hyH⟩ := co_exists LC hwH huH
    obtain ⟨out,ho,_⟩ := co_exists LC hvH hyH
    have eq := co_assoc LC hx hy hz ho
    exact ⟨v,y,hv,⟨w,u,hw,hu,hy⟩,eq.symm ▸ ho⟩
  · rintro ⟨v,y,hv,⟨w,u,hw,hu,hy⟩,hz⟩
    obtain ⟨a,c,d,e,hvH,hwH,huH⟩ := align b v w u hv hw hu
    obtain ⟨x,hx,hxH⟩ := co_exists LC hvH hwH
    obtain ⟨out,ho,_⟩ := co_exists LC hxH huH
    have eq := co_assoc LC hx hy ho hz
    exact ⟨x,u,⟨v,w,hv,hw,hx⟩,hu,eq ▸ ho⟩

theorem vertical_assoc_nat (LC : CatLaws m C) {o f p g e h j k P Q R : BinaryRel A}
    (M₁ : ReadMaps m B C p g) (M₂ : ReadMaps m B C e h)
    (N : NatRead m B C o f p g P) (T : NatRead m B C p g e h Q)
    (V : NatRead m B C e h j k R) :
    VerticalRead m C (VerticalRead m C P Q) R = VerticalRead m C P (VerticalRead m C Q R) := by
  apply vertical_assoc LC
  intro b v w u hv hw hu
  obtain ⟨hb,a,c,_,hc,hv'⟩ := N.typed b v hv
  obtain ⟨_,c',d,hc',hd,hw'⟩ := T.typed b w hw
  obtain ⟨_,d',e,hd',_,hu'⟩ := V.typed b u hu
  obtain ⟨x,_,hx⟩ := M₁.objectTotal b hb
  obtain ⟨y,_,hy⟩ := M₂.objectTotal b hb
  have eq := (hx c' hc').trans (hx c hc).symm; subst c'
  have eq := (hy d' hd').trans (hy d hd).symm; subst d'
  exact ⟨a,c,d,e,hv',hw',hu'⟩

theorem whisker_vertical (O P Q : BinaryRel A)
    (Ounique : ∀ a b c, O a b → O a c → b=c) :
    WhiskerRead O (VerticalRead m C P Q) =
      VerticalRead m C (WhiskerRead O P) (WhiskerRead O Q) := by
  funext a z
  apply propext
  constructor
  · rintro ⟨b,hb,v,w,hv,hw,hz⟩
    exact ⟨v,w,⟨b,hb,hv⟩,⟨b,hb,hw⟩,hz⟩
  · rintro ⟨v,w,⟨b,hb,hv⟩,⟨c,hc,hw⟩,hz⟩
    have eq := Ounique a c b hc hb; subst c
    exact ⟨b,hb,v,w,hv,hw,hz⟩

end MLEST.Feferman.Operational
