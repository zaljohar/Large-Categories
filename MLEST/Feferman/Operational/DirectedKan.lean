import MLEST.Feferman.Operational.TransitionClosure
import MLEST.Feferman.GradedLimit

/-! The direct system on extensional readouts of actual finite-grade graphs.
The stage index is external. Each stage element carries a finite-code witness.
The starting grade may be any finite base ≥ 2: no early colimits required. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

abbrev BinaryRel (A : Type) := A → A → Prop

def StageRep (m : Membership A) (B C : CatFields A) (r t : Nat)
    (q o h : A) (P : BinaryRel A) : Prop :=
  ∃ k beta, 2 ≤ k ∧ StageNat m B C r t k q o h beta ∧
    ∀ b v, Bin m k beta b v ↔ P b v

abbrev StageValue (m : Membership A) (B C : CatFields A) (r t : Nat) (q o h : A) :=
  {P : BinaryRel A // StageRep m B C r t q o h P}

def RaiseRel (m : Membership A) (C : CatFields A) (s r : Nat)
    (qs qr : A) (P : BinaryRel A) : BinaryRel A :=
  fun b z => ∃ v w, Comparison m C s r qs qr b v ∧ P b w ∧ Co m C w v z

def ReadRel (m : Membership A) (B C : CatFields A) (K : FunFields A)
    (r : Nat) (q : A) (P : BinaryRel A) : BinaryRel A :=
  fun a z => ∃ b e v, Graph2 m K.objMap a b ∧ LanUnit m B K r q a e ∧ P b v ∧ Co m C v e z

theorem stage_rep_typed {r t : Nat} {q o h : A} {P : BinaryRel A}
    (M : StageRep m B C r t q o h P) {b v : A} (hv : P b v) :
    Ob m B b ∧ StageTyped m C r t q o b v := by
  obtain ⟨k,beta,_,N,E⟩ := M
  exact stage_typed N ((E b v).mpr hv)

theorem stage_rep_total {r t : Nat} {q o h : A} {P : BinaryRel A}
    (M : StageRep m B C r t q o h P) {b : A} (hb : Ob m B b) : ∃! v, P b v := by
  obtain ⟨k,beta,_,N,E⟩ := M
  obtain ⟨v,hv,hu⟩ := N.total b hb
  exact ⟨v,(E b v).mp hv,fun w hw => hu w ((E b w).mpr hw)⟩

theorem comparison_typed {s r : Nat} {qs qr b v : A}
    (hv : Comparison m C s r qs qr b v) :
    ∃ c d, LanObj m s qs b c ∧ LanObj m r qr b d ∧ Hom m C c d v := by
  obtain ⟨c,g,d,h,hc,hd,hv⟩ := hv
  exact ⟨c,d,⟨g,hc⟩,⟨h,hd⟩,hv.1⟩

theorem raise_rel_rep (U : GraphModel m) {r s t : Nat}
    (hr : 2 ≤ r) (hrs : r ≤ s) (LB : CatLaws m B) (LC : CatLaws m C)
    {qr qs o h : A} (Q : ValidSelection m S B C K F s qs)
    (R : ValidSelection m S B C K F r qr) (H : FunGrade m B C t o h)
    {P : BinaryRel A} (M : StageRep m B C r t qr o h P) :
    StageRep m B C s t qs o h (RaiseRel m C s r qs qr P) := by
  obtain ⟨k,beta,hk,N,E⟩ := M
  obtain ⟨gamma,G,N'⟩ := represented_raise_stage U hr hrs hk LB LC Q R H N
  refine ⟨max (s+1) k+1,gamma,by omega,N',?_⟩
  intro b z
  rw [bin_read U.finite G b z]
  unfold RaisedFactor RaiseRel
  simp only [E]

-- At every stage the comparison with itself is the identity on readouts.
theorem raise_rel_id (U : GraphModel m) (LC : CatLaws m C) {r t : Nat} (hr : 2 ≤ r)
    {q o h : A} (Q : ValidSelection m S B C K F r q) {P : BinaryRel A}
    (M : StageRep m B C r t q o h P) : RaiseRel m C r r q q P = P := by
  funext b z
  apply propext
  constructor
  · rintro ⟨v,w,hv,hw,hz⟩
    obtain ⟨hb,c,d,⟨g,hcg⟩,_,hwh⟩ := stage_rep_typed M hw
    obtain ⟨i,hi,_⟩ := ident_exists LC (hom_objs LC hwh).1
    have eq := (comparison_total U.core hr (le_refl r) Q Q hb).unique hv (comparison_id LC Q hcg hi)
    subst v
    have ez := co_unique LC hz (co_rightId LC hwh hi)
    exact ez.symm ▸ hw
  · intro hz
    obtain ⟨_,c,d,⟨g,hcg⟩,_,hh⟩ := stage_rep_typed M hz
    obtain ⟨i,hi,_⟩ := ident_exists LC (hom_objs LC hh).1
    exact ⟨i,z,comparison_id LC Q hcg hi,hz,co_rightId LC hh hi⟩

-- Exact associativity of precomposition at the level of graph values.
theorem raise_rel_comp (U : GraphModel m) (LC : CatLaws m C)
    {r s j t : Nat} (hr : 2 ≤ r) (hrs : r ≤ s) (hsj : s ≤ j)
    {qr qs qj o h : A} (Q : ValidSelection m S B C K F j qj)
    (R : ValidSelection m S B C K F s qs) (T : ValidSelection m S B C K F r qr)
    {P : BinaryRel A} (M : StageRep m B C r t qr o h P) :
    RaiseRel m C j s qj qs (RaiseRel m C s r qs qr P) = RaiseRel m C j r qj qr P := by
  funext b z
  apply propext
  have align {v w u : A} (hv : Comparison m C j s qj qs b v)
      (hw : Comparison m C s r qs qr b w) (hu : P b u) :
      ∃ a d e f, Hom m C a d v ∧ Hom m C d e w ∧ Hom m C e f u := by
    obtain ⟨a,d,_,hd,hv'⟩ := comparison_typed hv
    obtain ⟨d',e,hd',he,hw'⟩ := comparison_typed hw
    obtain ⟨e',f,he',_,hu'⟩ := (stage_rep_typed M hu).2
    have eq := lan_obj_unique R hd' hd; subst d'
    have eq := lan_obj_unique T he' he; subst e'
    exact ⟨a,d,e,f,hv',hw',hu'⟩
  constructor
  · rintro ⟨v,x,hv,⟨w,u,hw,hu,hx⟩,hz⟩
    obtain ⟨a,d,e,f,hv',hw',hu'⟩ := align hv hw hu
    obtain ⟨y,hy,hy'⟩ := co_exists LC hv' hw'
    obtain ⟨out,ho,_⟩ := co_exists LC hy' hu'
    have eq := co_assoc LC hy hx ho hz
    exact ⟨y,u,comparison_comp LC Q R T hv hw hy,hu,eq ▸ ho⟩
  · rintro ⟨y,u,hy,hu,hz⟩
    have hb := (stage_rep_typed M hu).1
    obtain ⟨v,hv,_⟩ := comparison_total U.core (by omega : 2 ≤ s) hsj Q R hb
    obtain ⟨w,hw,_⟩ := comparison_total U.core hr hrs R T hb
    obtain ⟨a,d,e,f,hv',hw',hu'⟩ := align hv hw hu
    obtain ⟨y',hy',_⟩ := co_exists LC hv' hw'
    have eq := (comparison_total U.core hr (hrs.trans hsj) Q T hb).unique
      (comparison_comp LC Q R T hv hw hy') hy
    subst y'
    obtain ⟨x,hx,hx'⟩ := co_exists LC hw' hu'
    obtain ⟨out,ho,_⟩ := co_exists LC hv' hx'
    have eq := co_assoc LC hy' hx hz ho
    exact ⟨v,x,hv,⟨w,u,hw,hu,hx⟩,eq.symm ▸ ho⟩

-- Readout of a stage element is a genuinely represented transformation.
theorem read_rel_rep (U : GraphModel m) {r t : Nat} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q o h : A} (H : FunGrade m B C t o h) (Q : ValidSelection m S B C K F r q)
    {P : BinaryRel A} (M : StageRep m B C r t q o h P) :
    RepresentedAlong m S B C K F t o h (ReadRel m B C K r q P) := by
  obtain ⟨k,beta,hk,N,E⟩ := M
  let n := max t (max (r+1) k+1)
  obtain ⟨o',h',a,eo,eh,_,Na,ha⟩ := represented_unit_read U hr ht hk
    (n := n) (by dsimp [n]; omega) (by dsimp [n]; omega) LB LC HK HF H Q N
  refine ⟨n,o',h',a,by dsimp [n]; omega,by dsimp [n]; omega,eo,eh,Na,?_⟩
  intro b v
  rw [bin_read U.finite ha b v]
  unfold UnitRead ReadRel
  simp only [E]

-- Every represented transformation factors at any sufficiently high
-- stage in the tail, using its actual graph grade as the bound.
theorem tail_factor (U : GraphModel m) {base t : Nat} (hb : 2 ≤ base) (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, base ≤ r → ValidSelection m S B C K F r (q r))
    {P : BinaryRel A} (HP : RepresentedAlong m S B C K F t o h P) :
    ∃ r, base ≤ r ∧ ∃ V : StageValue m B C r t (q r) o h,
      ReadRel m B C K r (q r) V.1 = P := by
  obtain ⟨n,o',h',a,hn,htn,E,D,N,ha⟩ := HP
  let r := max base n
  have hbr : base ≤ r := by dsimp [r]; omega
  have hnr : n ≤ r := by dsimp [r]; omega
  have H' := fun_grade_transfer E D H
  obtain ⟨beta,_,M,Ueq⟩ := represented_factorization U (by omega : 2 ≤ r) hn hnr
    LB LC HK HF H' N (Q r hbr)
  let V : StageValue m B C r t (q r) o h := ⟨Bin m (r+2) beta,
    r+2,beta,by omega,stage_target_transfer (fun z => (E z).symm) (fun z => (D z).symm) M,
    fun _ _ => Iff.rfl⟩
  refine ⟨r,hbr,V,?_⟩
  funext b v
  exact propext ((unit_read_eq_of_factors LC HK LB (Q r hbr) M N Ueq b v).trans (ha b v))

-- The unit readout is unchanged by every transition.
theorem read_rel_raise (U : GraphModel m) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) {r s t : Nat} (hr : 2 ≤ r) (hrs : r ≤ s)
    {qr qs o h : A} (Q : ValidSelection m S B C K F s qs)
    (R : ValidSelection m S B C K F r qr) {P : BinaryRel A}
    (M : StageRep m B C r t qr o h P) :
    ReadRel m B C K s qs (RaiseRel m C s r qs qr P) = ReadRel m B C K r qr P := by
  funext a z
  apply propext
  have align {b e v w : A} (hk : Graph2 m K.objMap a b)
      (he : LanUnit m B K s qs a e) (hv : Comparison m C s r qs qr b v)
      (hw : P b w) : ∃ fa c d f, Hom m C fa c e ∧ Hom m C c d v ∧ Hom m C d f w := by
    obtain ⟨b',c,fa,_,hk',hc,_,he'⟩ := unit_typed HK Q he
    have eq := graph_functional HK.objects hk' hk; subst b'
    obtain ⟨c',d,hc',hd,hv'⟩ := comparison_typed hv
    obtain ⟨d',f,hd',_,hw'⟩ := (stage_rep_typed M hw).2
    have eq := lan_obj_unique Q hc' hc; subst c'
    have eq := lan_obj_unique R hd' hd; subst d'
    exact ⟨fa,c,d,f,he',hv',hw'⟩
  constructor
  · rintro ⟨b,e,x,hk,he,⟨v,w,hv,hw,hx⟩,hz⟩
    obtain ⟨er,her,_⟩ := lan_unit_total LB HK R (graph_endpoints HK.objects hk).1
    have hve := comparison_unit LB HK Q R hk he her hv
    obtain ⟨fa,c,d,f,he',hv',hw'⟩ := align hk he hv hw
    obtain ⟨out,ho,_⟩ := co_exists LC (co_hom LC he' hv' hve) hw'
    have eq := co_assoc LC hve hx ho hz
    exact ⟨b,er,w,hk,her,hw,eq ▸ ho⟩
  · rintro ⟨b,er,w,hk,her,hw,hz⟩
    obtain ⟨e,he,_⟩ := lan_unit_total LB HK Q (graph_endpoints HK.objects hk).1
    obtain ⟨v,hv,_⟩ := comparison_total U.core hr hrs Q R (graph_endpoints HK.objects hk).2
    have hve := comparison_unit LB HK Q R hk he her hv
    obtain ⟨fa,c,d,f,he',hv',hw'⟩ := align hk he hv hw
    obtain ⟨x,hx,hx'⟩ := co_exists LC hv' hw'
    obtain ⟨out,ho,_⟩ := co_exists LC he' hx'
    have eq := co_assoc LC hve hx hz ho
    exact ⟨b,e,x,hk,he,⟨v,w,hv,hw,hx⟩,eq.symm ▸ ho⟩

-- Recover the original cocone equation for arbitrary stage codes
-- from equality of their unit readout with a represented alpha.
theorem unit_factors_of_read (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) {r t k : Nat} {q o h alpha beta : A}
    (Q : ValidSelection m S B C K F r q) (M : StageNat m B C r t k q o h beta)
    (N : AlongNat m S B C K F t o h alpha)
    (E : ∀ a z, UnitRead m B C K r k q beta a z ↔ Bin m t alpha a z) :
    UnitFactors m B C K r t k q alpha beta := by
  intro a b e v z hk he hv hz
  obtain ⟨w,hw,_⟩ := unit_read_total LB LC HK Q M (graph_endpoints HK.objects hk).1
  have eq := (N.total a (graph_endpoints HK.objects hk).1).unique ((E a w).mp hw) hz
  subst w
  obtain ⟨b',e',v',hk',he',hv',hc⟩ := hw
  have eb := graph_functional HK.objects hk' hk; subst b'
  have ee := (lan_unit_total LB HK Q (graph_endpoints HK.objects hk).1).unique he' he
  subst e'
  have ev := (M.total b (graph_endpoints HK.objects hk).2).unique hv' hv
  subst v'
  exact hc

-- A common stage need only be above the two stage indices and the
-- represented unit readout's graph grade. No assumption of colimits below it.
theorem read_rel_eventual (U : GraphModel m) {r s t : Nat}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {qr qs o h : A} (H : FunGrade m B C t o h)
    (R : ValidSelection m S B C K F r qr) (T : ValidSelection m S B C K F s qs)
    {P P' : BinaryRel A} (M : StageRep m B C r t qr o h P)
    (M' : StageRep m B C s t qs o h P')
    (E : ReadRel m B C K r qr P = ReadRel m B C K s qs P') :
    ∃ n, r ≤ n ∧ s ≤ n ∧ ∀ j, n ≤ j → ∀ qj,
      ValidSelection m S B C K F j qj →
      RaiseRel m C j r qj qr P = RaiseRel m C j s qj qs P' := by
  obtain ⟨u,o',h',a,hu,htu,eo,eh,N,ha⟩ := read_rel_rep U hr ht LB LC HK HF H R M
  obtain ⟨k,beta,hk,D,ep⟩ := M
  obtain ⟨l,gamma,hl,D',ep'⟩ := M'
  have H' := fun_grade_transfer eo eh H
  have B₁ := stage_target_transfer eo eh D
  have B₂ := stage_target_transfer eo eh D'
  have read₁ (b v : A) : UnitRead m B C K r k qr beta b v ↔ Bin m u a b v := by
    exact (show UnitRead m B C K r k qr beta b v ↔ ReadRel m B C K r qr P b v by
      unfold UnitRead ReadRel; simp only [ep]).trans (ha b v).symm
  have read₂ (b v : A) : UnitRead m B C K s l qs gamma b v ↔ Bin m u a b v := by
    calc
      UnitRead m B C K s l qs gamma b v ↔ ReadRel m B C K s qs P' b v := by
        unfold UnitRead ReadRel; simp only [ep']
      _ ↔ Bin m u a b v := by rw [← E]; exact (ha b v).symm
  have E₁ := unit_factors_of_read LB LC HK R B₁ N read₁
  have E₂ := unit_factors_of_read LB LC HK T B₂ N read₂
  refine ⟨max (max r s) u,by omega,by omega,?_⟩
  intro j hj qj Q
  have er := represented_eventual_unique U hr hs hu (by omega : r ≤ j)
    (by omega : s ≤ j) (by omega : u ≤ j) LB LC HK HF H' N R T Q B₁ E₁ B₂ E₂
  funext b v
  apply propext
  simpa only [RaisedFactor,RaiseRel,ep,ep'] using er b v

-- The actual system, indexed by the tail base + i. Each element of X i
-- has a finite graph code, but equality is equality of its graph values.
-- This is not an internal code for the infinite sequence of memberships.
def directed_kan_system (U : GraphModel m) {base t : Nat} (hb : 2 ≤ base) (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, base ≤ r → ValidSelection m S B C K F r (q r)) :
    MLESTFeferman.GradedSystem
      (fun i => StageValue m B C (base+i) t (q (base+i)) o h)
      {P : BinaryRel A // RepresentedAlong m S B C K F t o h P} where
  raise i j hij x := ⟨RaiseRel m C (base+j) (base+i) (q (base+j)) (q (base+i)) x.1,
    raise_rel_rep U (r := base+i) (s := base+j) (by omega) (by omega) LB LC (Q _ (by omega)) (Q _ (by omega)) H x.2⟩
  raise_id i x := Subtype.ext (raise_rel_id U LC (r := base+i) (by omega) (Q _ (by omega)) x.2)
  raise_comp i j k hij hjk x := Subtype.ext (raise_rel_comp U LC (r := base+i) (s := base+j) (j := base+k) (by omega) (by omega) (by omega)
    (Q _ (by omega)) (Q _ (by omega)) (Q _ (by omega)) x.2)
  read i x := ⟨ReadRel m B C K (base+i) (q (base+i)) x.1,
    read_rel_rep U (r := base+i) (by omega) ht LB LC HK HF H (Q _ (by omega)) x.2⟩
  read_raise i j hij x := Subtype.ext (read_rel_raise U LB LC HK (r := base+i) (s := base+j) (by omega) (by omega)
    (Q _ (by omega)) (Q _ (by omega)) x.2)
  factor y := by
    obtain ⟨n,o',h',a,hn,htn,E,D,N,ha⟩ := y.2
    have H' := fun_grade_transfer E D H
    obtain ⟨beta,_,M,Ueq⟩ := represented_factorization U (by omega : 2 ≤ base+n) hn
      (by omega : n ≤ base+n) LB LC HK HF H' N (Q (base+n) (by omega))
    let V : StageValue m B C (base+n) t (q (base+n)) o h :=
      ⟨Bin m (base+n+2) beta,base+n+2,beta,by omega,
        stage_target_transfer (fun z => (E z).symm) (fun z => (D z).symm) M,fun _ _ => Iff.rfl⟩
    refine ⟨n,V,Subtype.ext ?_⟩
    funext b v
    exact propext ((unit_read_eq_of_factors LC HK LB (Q (base+n) (by omega)) M N Ueq b v).trans (ha b v))
  eventual_unique i j x y e := by
    obtain ⟨n,_,_,en⟩ := read_rel_eventual U (by omega : 2 ≤ base+i) (by omega : 2 ≤ base+j) ht
      LB LC HK HF H (Q _ (by omega)) (Q _ (by omega)) x.2 y.2 (congrArg Subtype.val e)
    let k := max (max i j) n
    refine ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,Subtype.ext ?_⟩
    exact en (base+k) (by dsimp [k]; omega) (q (base+k)) (Q _ (by omega))

-- Selection on just the tail, and actual represented stage and transition
-- graphs; no colimit at a lower grade is assumed.
theorem select_kan_tail [Nonempty A] (U : GraphModel m) {base : Nat} (hb : 2 ≤ base)
    (E : ∀ r, base ≤ r → ∀ b, Ob m B b → ∃ c g, ColimitAt m S B C K F r b c g) :
    ∃ q : Nat → A, ∀ r, base ≤ r → ValidSelection m S B C K F r (q r) := by
  classical
  have H (r : Nat) (hr : base ≤ r) := exists_valid_selection U.core U.finite
    (by omega : 2 ≤ r) (U.rc (r+1) (by omega)) (E r hr)
  let q : Nat → A := fun r => if hr : base ≤ r then Classical.choose (H r hr) else Classical.choice inferInstance
  exact ⟨q,fun r hr => by simpa only [q,dif_pos hr] using Classical.choose_spec (H r hr)⟩

-- The precise direct limit, with a specified transition map and its laws,
-- rather than only a quotient by an externally given equivalence.
theorem represented_tail_kan (U : GraphModel m) {base t : Nat} (hb : 2 ≤ base) (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, base ≤ r → ValidSelection m S B C K F r (q r)) :
    Function.Bijective (directed_kan_system U hb ht LB LC HK HF H Q).desc := by
  let D := directed_kan_system U hb ht LB LC HK HF H Q
  exact ⟨fun _ _ e => D.desc_injective _ _ e,D.desc_surjective⟩

end MLEST.Feferman.Operational
