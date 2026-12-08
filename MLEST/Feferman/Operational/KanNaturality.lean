import MLEST.Feferman.Operational.NaturalReadouts

/-! Naturality of the graded Kan readout. The two bridges below convert
between the original exact coded transformations and extensional readouts
with finite-code witnesses. In particular composition is represented, not
merely an external operation on decoded maps. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F F' : FunFields A}

 theorem stage_readout_iff (U : GraphModel m) {r t : Nat} {q o h : A} {P : BinaryRel A} :
    StageRep m B C r t q o h P ↔
      FiniteBinary m P ∧ NatRead m B C (LanObj m r q) (LanArrow m B C r q)
        (Bin m t o) (Bin m t h) P := by
  constructor
  · rintro ⟨k,beta,hk,N,E⟩
    refine ⟨⟨k,beta,hk,exact_of_binary_read U.core.ext1 E ?_⟩,⟨?_,?_,?_⟩⟩
    · intro p hp
      obtain ⟨b,v,hp',_,_⟩ := N.exactGraph p hp
      exact ⟨b,v,hp'⟩
    · intro b v hv
      exact stage_typed N ((E b v).mpr hv)
    · intro b hb
      obtain ⟨v,hv,hu⟩ := N.total b hb
      exact ⟨v,(E b v).mp hv,fun w hw => hu w ((E b w).mpr hw)⟩
    · intro b b' u fv gv v v' x y hu hf hg hv hv' hx hy
      exact N.natural b b' u fv gv v v' x y hu hf hg ((E b v).mpr hv) ((E b' v').mpr hv') hx hy
  · rintro ⟨⟨k,beta,hk,G⟩,N⟩
    have read := bin_read U.finite G
    refine ⟨k,beta,hk,⟨?_,?_,?_⟩,read⟩
    · intro p hp
      obtain ⟨b,v,hp',hv⟩ := (G p).mp hp
      exact ⟨b,v,hp',N.typed b v hv⟩
    · intro b hb
      obtain ⟨v,hv,hu⟩ := N.total b hb
      exact ⟨v,(read b v).mpr hv,fun w hw => hu w ((read b w).mp hw)⟩
    · intro b b' u fv gv v v' x y hu hf hg hv hv' hx hy
      exact N.natural b b' u fv gv v v' x y hu hf hg ((read b v).mp hv) ((read b' v').mp hv') hx hy

 theorem along_readout_iff (U : GraphModel m) {t : Nat} (ht : 2 ≤ t) {o h : A} {P : BinaryRel A} :
    RepresentedAlong m S B C K F t o h P ↔
      FiniteBinary m P ∧ NatRead m S C (Graph2 m F.objMap) (Graph2 m F.arrMap)
        (JoinRead (Graph2 m K.objMap) (Bin m t o))
        (JoinRead (Graph2 m K.arrMap) (Bin m t h)) P := by
  constructor
  · rintro ⟨n,o',h',a,hn,htn,E,D,N,R⟩
    refine ⟨⟨n,a,hn,exact_of_binary_read U.core.ext1 R ?_⟩,⟨?_,?_,?_⟩⟩
    · intro p hp
      obtain ⟨b,v,hp',_,_⟩ := N.exactGraph p hp
      exact ⟨b,v,hp'⟩
    · intro b v hv
      obtain ⟨hb,ka,fa,d,hk,hf,hd,hh⟩ := along_typed N ((R b v).mpr hv)
      exact ⟨hb,fa,d,hf,⟨ka,hk,(bin_transfer E ka d).mpr hd⟩,hh⟩
    · intro b hb
      obtain ⟨v,hv,hu⟩ := N.total b hb
      exact ⟨v,(R b v).mp hv,fun w hw => hu w ((R b w).mpr hw)⟩
    · intro b b' u fv gv v v' x y hu hf hg hv hv' hx hy
      obtain ⟨ku,hku,hgv⟩ := hg
      exact N.natural b b' u ku fv gv v v' x y hu hku hf ((bin_transfer D ku gv).mp hgv)
        ((R b v).mpr hv) ((R b' v').mpr hv') hx hy
  · rintro ⟨⟨k,a,hk,G⟩,N⟩
    let n := max t k
    have htn : t ≤ n := le_max_left _ _
    have hkn : k ≤ n := le_max_right _ _
    obtain ⟨o',E⟩ := raise_binary U.core ht htn o
    obtain ⟨h',D⟩ := raise_binary U.core ht htn h
    obtain ⟨a',Z⟩ := raise_binary U.core hk hkn a
    have G' : ExactBin m n a' P := fun p => (Z p).symm.trans (G p)
    have R := bin_read U.finite G'
    refine ⟨n,o',h',a',by omega,htn,E,D,⟨?_,?_,?_⟩,R⟩
    · intro p hp
      obtain ⟨b,v,hp',hv⟩ := (G' p).mp hp
      obtain ⟨hb,fa,d,hf,⟨ka,hk',hd⟩,hh⟩ := N.typed b v hv
      exact ⟨b,v,hp',hb,ka,fa,d,hk',hf,(bin_transfer E ka d).mp hd,hh⟩
    · intro b hb
      obtain ⟨v,hv,hu⟩ := N.total b hb
      exact ⟨v,(R b v).mpr hv,fun w hw => hu w ((R b w).mp hw)⟩
    · intro b b' u ku fv gv v v' x y hu hk' hf hg hv hv' hx hy
      exact N.natural b b' u fv gv v v' x y hu hf ⟨ku,hk',(bin_transfer D ku gv).mpr hg⟩
        ((R b v).mp hv) ((R b' v').mp hv') hx hy

 theorem lan_read_maps (U : GraphModel m) {r : Nat} (hr : 2 ≤ r)
    (LB : CatLaws m B) (LC : CatLaws m C) {q : A}
    (Q : ValidSelection m S B C K F r q) :
    ReadMaps m B C (LanObj m r q) (LanArrow m B C r q) := by
  obtain ⟨⟨o,O⟩,⟨h,H⟩,_⟩ := lan_graphs U.core hr B C K q
  have M := read_maps_grade LB (represented_lan_functor U hr LB LC Q O H)
  have eo : Bin m (r+2) o = LanObj m r q := by
    funext b v; exact propext (bin_read U.finite O b v)
  have eh : Bin m (r+2) h = LanArrow m B C r q := by
    funext b v; exact propext (bin_read U.finite H b v)
  rwa [eo,eh] at M

 theorem finite_graph2_map (U : GraphModel m) {g d c : A} (M : MapOn m g d c) :
    FiniteBinary m (Graph2 m g) := by
  refine ⟨2,g,le_rfl,exact_of_binary_read U.core.ext1 (fun _ _ => Iff.rfl) ?_⟩
  intro p hp
  obtain ⟨x,y,hp',_,_⟩ := M.1 p hp
  exact ⟨x,y,hp'⟩

-- Postcomposition at every stage is an operation on genuinely represented
-- transformations, for arbitrary finite grades of both target functors.
theorem postcompose_stage (U : GraphModel m) {r t t' : Nat} (hr : 2 ≤ r)
    (LB : CatLaws m B) (LC : CatLaws m C) {q o h o' h' : A}
    (Q : ValidSelection m S B C K F r q)
    (H : FunGrade m B C t o h) (H' : FunGrade m B C t' o' h')
    {P T : BinaryRel A} (M : StageRep m B C r t q o h P)
    (Tfin : FiniteBinary m T)
    (TN : NatRead m B C (Bin m t o) (Bin m t h) (Bin m t' o') (Bin m t' h') T) :
    StageRep m B C r t' q o' h' (VerticalRead m C P T) := by
  obtain ⟨MP,MN⟩ := (stage_readout_iff U).mp M
  apply (stage_readout_iff U).mpr
  exact ⟨vertical_finite U MP Tfin,vertical_natural LC (lan_read_maps U hr LB LC Q)
    (read_maps_grade LB H) (read_maps_grade LB H') MN TN⟩

-- Corresponding operation on transformations F => HK.
theorem postcompose_along (U : GraphModel m) {t t' : Nat} (ht : 2 ≤ t) (ht' : 2 ≤ t')
    (LS : CatLaws m S) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) {o h o' h' : A}
    (H : FunGrade m B C t o h) (H' : FunGrade m B C t' o' h')
    {P T : BinaryRel A} (M : RepresentedAlong m S B C K F t o h P)
    (Tfin : FiniteBinary m T)
    (TN : NatRead m B C (Bin m t o) (Bin m t h) (Bin m t' o') (Bin m t' h') T) :
    RepresentedAlong m S B C K F t' o' h' (VerticalRead m C P (WhiskerRead (Graph2 m K.objMap) T)) := by
  obtain ⟨MP,MN⟩ := (along_readout_iff U ht).mp M
  have KM := read_maps_grade LS (fun_on_grade HK)
  have WM := whisker_natural LS KM (fun u v w hv hw => graph_functional HK.arrows hv hw) TN
  apply (along_readout_iff U ht').mpr
  exact ⟨vertical_finite U MP (whisker_finite U (finite_graph2_map U HK.objects) Tfin),
    vertical_natural LC (read_maps_grade LS (fun_on_grade HF))
      (read_maps_join LS KM (read_maps_grade LB H)) (read_maps_join LS KM (read_maps_grade LB H')) MN WM⟩

-- Contravariance in the source diagram: the represented composite
-- F --T--> F' --P--> HK is again a represented transformation.
theorem precompose_along (U : GraphModel m) {t : Nat} (ht : 2 ≤ t)
    (LS : CatLaws m S) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) (HF' : FunOn m S C F')
    {o h : A} (H : FunGrade m B C t o h) {P T : BinaryRel A}
    (M : RepresentedAlong m S B C K F' t o h P)
    (Tfin : FiniteBinary m T)
    (TN : NatRead m S C (Graph2 m F.objMap) (Graph2 m F.arrMap)
      (Graph2 m F'.objMap) (Graph2 m F'.arrMap) T) :
    RepresentedAlong m S B C K F t o h (VerticalRead m C T P) := by
  obtain ⟨MP,MN⟩ := (along_readout_iff U ht).mp M
  apply (along_readout_iff U ht).mpr
  exact ⟨vertical_finite U Tfin MP,
    vertical_natural LC (read_maps_grade LS (fun_on_grade HF))
      (read_maps_grade LS (fun_on_grade HF'))
      (read_maps_join LS (read_maps_grade LS (fun_on_grade HK)) (read_maps_grade LB H)) TN MN⟩

 theorem read_postcompose_eq (LC : CatLaws m C) (HK : FunOn m S B K) {r t t' : Nat}
    {q o h o' h' : A} (Q : ValidSelection m S B C K F r q)
    (H : FunGrade m B C t o h) {P T : BinaryRel A}
    (M : StageRep m B C r t q o h P)
    (TN : NatRead m B C (Bin m t o) (Bin m t h) (Bin m t' o') (Bin m t' h') T) :
    ReadRel m B C K r q (VerticalRead m C P T) =
      VerticalRead m C (ReadRel m B C K r q P) (WhiskerRead (Graph2 m K.objMap) T) := by
  have read_eq (X : BinaryRel A) : ReadRel m B C K r q X =
      VerticalRead m C (LanUnit m B K r q) (WhiskerRead (Graph2 m K.objMap) X) := by
    funext a z
    apply propext
    constructor
    · rintro ⟨b,e,v,hb,he,hv,hz⟩; exact ⟨e,v,he,⟨b,hb,hv⟩,hz⟩
    · rintro ⟨e,v,he,⟨b,hb,hv⟩,hz⟩; exact ⟨b,e,v,hb,he,hv,hz⟩
  rw [read_eq,read_eq,whisker_vertical (m := m) (C := C) (Graph2 m K.objMap) P T (fun a b c hb hc => graph_functional HK.objects hb hc)]
  symm
  apply vertical_assoc LC
  intro a e v w he hv hw
  obtain ⟨b,c,fa,_,hb,hc,_,heH⟩ := unit_typed HK Q he
  obtain ⟨b',hb',hv⟩ := hv
  obtain ⟨b'',hb'',hw⟩ := hw
  have eq := graph_functional HK.objects hb' hb; subst b'
  have eq := graph_functional HK.objects hb'' hb; subst b''
  obtain ⟨_,c',d,hc',hd,hvH⟩ := stage_rep_typed M hv
  obtain ⟨_,d',e',hd',_,hwH⟩ := TN.typed b w hw
  have eq := lan_obj_unique Q hc' hc; subst c'
  have eq := grade_functional H.objects hd' hd; subst d'
  exact ⟨fa,c,d,e',heH,hvH,hwH⟩

 theorem raise_postcompose_eq (LC : CatLaws m C) {r s t t' : Nat}
    {qr qs o h o' h' : A} (Q : ValidSelection m S B C K F r qr)
    (H : FunGrade m B C t o h) {P T : BinaryRel A}
    (M : StageRep m B C r t qr o h P)
    (TN : NatRead m B C (Bin m t o) (Bin m t h) (Bin m t' o') (Bin m t' h') T) :
    RaiseRel m C s r qs qr (VerticalRead m C P T) =
      VerticalRead m C (RaiseRel m C s r qs qr P) T := by
  change VerticalRead m C (Comparison m C s r qs qr) (VerticalRead m C P T) = _
  symm
  apply vertical_assoc LC
  intro b v w u hv hw hu
  obtain ⟨a,c,_,hc,hvH⟩ := comparison_typed hv
  obtain ⟨_,c',d,hc',hd,hwH⟩ := stage_rep_typed M hw
  obtain ⟨_,d',e,hd',_,huH⟩ := TN.typed b u hu
  have eq := lan_obj_unique Q hc' hc; subst c'
  have eq := grade_functional H.objects hd' hd; subst d'
  exact ⟨a,c,d,e,hvH,hwH,huH⟩

end MLEST.Feferman.Operational
