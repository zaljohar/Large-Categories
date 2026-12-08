import MLEST.Feferman.Operational.RepresentedKan

/-! Concrete reverse map and eventual equivalence on membership-coded
stage transformations. The quotient in this file is external; no internal
collection of all finite grades is asserted. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

def UnitRead (m : Membership A) (B C : CatFields A) (K : FunFields A)
    (r k : Nat) (q beta a z : A) : Prop :=
  ∃ b e v, Graph2 m K.objMap a b ∧ LanUnit m B K r q a e ∧
    Bin m k beta b v ∧ Co m C v e z

theorem unit_read_graph (T : GraphCore m) {r k : Nat} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (B C : CatFields A) (K : FunFields A) (q beta : A) :
    ∃ g, ExactBin m (max (r+1) k+1) g (UnitRead m B C K r k q beta) := by
  apply graph_comprehend T (by omega)
  fo_def

-- Transfer the fixed target functor to a higher graph grade.
theorem bin_transfer {r s : Nat} {g h : A} (E : ∀ z, m r z g ↔ m s z h)
    (a b : A) : Bin m r g a b ↔ Bin m s h a b := by
  unfold Bin
  exact exists_congr (fun z => and_congr Iff.rfl (E z))

theorem raise_binary (T : GraphCore m) {r s : Nat} (hr : 2 ≤ r) (hrs : r ≤ s) (g : A) :
    ∃ h, ∀ z, m r z g ↔ m s z h := by
  by_cases he : r=s
  · subst s; exact ⟨g,fun _ => Iff.rfl⟩
  · obtain ⟨h,hh⟩ := ExistsUnique.exists (graph_raise_exists T (by omega : 1 ≤ r) (by omega : r < s) g)
    exact ⟨h,fun z => (hh z).symm⟩

theorem fun_grade_transfer {r s : Nat} {o h o' h' : A}
    (E : ∀ z, m r z o ↔ m s z o') (D : ∀ z, m r z h ↔ m s z h')
    (H : FunGrade m B C r o h) : FunGrade m B C s o' h' := by
  constructor
  · simpa only [MapGrade, ← E, ← bin_transfer E] using H.objects
  · simpa only [MapGrade, ← D, ← bin_transfer D] using H.arrows
  · simpa only [← bin_transfer E, ← bin_transfer D] using H.source
  · simpa only [← bin_transfer E, ← bin_transfer D] using H.target
  · simpa only [← bin_transfer E, ← bin_transfer D] using H.ident
  · simpa only [← bin_transfer D] using H.comp

theorem stage_target_transfer {r t u k : Nat} {q o h o' h' beta : A}
    (E : ∀ z, m t z o ↔ m u z o') (D : ∀ z, m t z h ↔ m u z h')
    (M : StageNat m B C r t k q o h beta) : StageNat m B C r u k q o' h' beta := by
  constructor
  · simpa only [StageTyped, ← bin_transfer E] using M.exactGraph
  · exact M.total
  · simpa only [← bin_transfer D] using M.natural

-- The unit is typed, with its source at F(a), and has a unique target.
theorem unit_typed (HK : FunOn m S B K) {r : Nat} {q a e : A}
    (Q : ValidSelection m S B C K F r q) (he : LanUnit m B K r q a e) :
    ∃ b c fa, Ob m S a ∧ Graph2 m K.objMap a b ∧ LanObj m r q b c ∧
      Graph2 m F.objMap a fa ∧ Hom m C fa c e := by
  obtain ⟨b,c,g,i,hka,hcg,hi,hl⟩ := he
  obtain ⟨fa,hfa,hh⟩ := (leg_info (Q.1 b c g hcg).2.1 hl).2
  exact ⟨b,c,fa,(graph_endpoints HK.objects hka).1,hka,⟨g,hcg⟩,hfa,hh⟩

theorem lan_obj_unique {r : Nat} {q b c d : A}
    (Q : ValidSelection m S B C K F r q) (hc : LanObj m r q b c) (hd : LanObj m r q b d) : c=d := by
  obtain ⟨g,hg⟩ := hc; obtain ⟨h,hh⟩ := hd
  exact (Q.2.2 b c g d h hg hh).1

theorem read_typed (LC : CatLaws m C) (HK : FunOn m S B K) {r t k : Nat}
    {q o h beta a z : A} (Q : ValidSelection m S B C K F r q)
    (M : StageNat m B C r t k q o h beta)
    (hz : UnitRead m B C K r k q beta a z) : Ob m S a ∧ AlongTyped m C K F t o a z := by
  obtain ⟨b,e,v,hka,he,hv,hz⟩ := hz
  obtain ⟨b',c,fa,ha,hka',hc,hfa,heh⟩ := unit_typed HK Q he
  have eb := graph_functional HK.objects hka' hka
  subst b'
  obtain ⟨_,c',d,hc',hd,hvh⟩ := stage_typed M hv
  have ec := lan_obj_unique Q hc' hc
  subst c'
  exact ⟨ha,b,fa,d,hka,hfa,hd,co_hom LC heh hvh hz⟩

theorem unit_read_total (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K)
    {r t k : Nat} {q o h beta : A} (Q : ValidSelection m S B C K F r q)
    (M : StageNat m B C r t k q o h beta) {a : A} (ha : Ob m S a) :
    ∃! z, UnitRead m B C K r k q beta a z := by
  obtain ⟨b,hb,_⟩ := HK.objects.2 a ha
  obtain ⟨e,he,heu⟩ := lan_unit_total LB HK Q ha
  obtain ⟨v,hv,hvu⟩ := M.total b hb.1
  obtain ⟨b',c,fa,_,hka',hc,hfa,heh⟩ := unit_typed HK Q he
  have eb := graph_functional HK.objects hka' hb.2
  subst b'
  obtain ⟨_,c',d,hc',hd,hvh⟩ := stage_typed M hv
  have ec := lan_obj_unique Q hc' hc
  subst c'
  obtain ⟨z,hz,_⟩ := co_exists LC heh hvh
  refine ⟨z,⟨b,e,v,hb.2,he,hv,hz⟩,?_⟩
  rintro z' ⟨b',e',v',hb',he',hv',hz'⟩
  have eq := graph_functional HK.objects hb' hb.2
  subst b'
  have eq := heu e' he'; subst e'
  have eq := hvu v' hv'; subst v'
  exact co_unique LC hz' hz

-- Natural transformation obtained by composing beta K with eta.
theorem unit_read_natural (U : GraphModel m) {r t k : Nat} (hr : 2 ≤ r)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q o h beta : A} (H : FunGrade m B C t o h) (Q : ValidSelection m S B C K F r q)
    (M : StageNat m B C r t k q o h beta)
    {a a' f kf ff hf z z' x y : A} (hf0 : Hom m S a a' f)
    (hkf : Graph2 m K.arrMap f kf) (hff : Graph2 m F.arrMap f ff) (hhf : Bin m t h kf hf)
    (hz : UnitRead m B C K r k q beta a z) (hz' : UnitRead m B C K r k q beta a' z')
    (hx : Co m C z' ff x) (hy : Co m C hf z y) : x=y := by
  obtain ⟨b,e,v,hka,he,hv,hze⟩ := hz
  obtain ⟨b',e',v',hka',he',hv',hze'⟩ := hz'
  have hku : Hom m B b b' kf := ⟨HK.source f kf a b hkf hka hf0.1,HK.target f kf a' b' hkf hka' hf0.2⟩
  obtain ⟨w,hw,_⟩ := lan_arrow_total U.finite hr (U.fcc r hr) LB Q hku
  obtain ⟨b0,c,fa,_,hb0,hc,hfa,heh⟩ := unit_typed HK Q he
  have eb := graph_functional HK.objects hb0 hka; subst b0
  obtain ⟨b1,c',fa',_,hb1,hc',hfa',he'h⟩ := unit_typed HK Q he'
  have eb := graph_functional HK.objects hb1 hka'; subst b1
  obtain ⟨_,d,dH,hd,hdH,hvh⟩ := stage_typed M hv
  have ec := lan_obj_unique Q hd hc; subst d
  obtain ⟨_,d',dH',hd',hdH',hv'h⟩ := stage_typed M hv'
  have ec := lan_obj_unique Q hd' hc'; subst d'
  obtain ⟨g,hg⟩ := hc; obtain ⟨g',hg'⟩ := hc'
  have hwh := (lan_arrow_components LB Q hku hg hg' hw).1
  have hfh : Hom m C fa fa' ff := ⟨HF.source f ff a fa hff hfa hf0.1,HF.target f ff a' fa' hff hfa' hf0.2⟩
  have hhfh : Hom m C dH dH' hf := ⟨H.source kf hf b dH hhf hdH hku.1,H.target kf hf b' dH' hhf hdH' hku.2⟩
  obtain ⟨j,hj,hjh⟩ := co_exists LC hfh he'h
  obtain ⟨l,hl,_⟩ := co_exists LC heh hwh
  have ej := lan_unit_natural LB LC HK HF Q hf0 hkf hff he he' hw hj hl
  subst l
  obtain ⟨p,hp,hph⟩ := co_exists LC hwh hv'h
  obtain ⟨p',hp',_⟩ := co_exists LC hvh hhfh
  have ep := M.natural b b' kf w hf v v' p p' hku hw hhf hv hv' hp hp'
  subst p'
  obtain ⟨out,hout,_⟩ := co_exists LC hjh hv'h
  obtain ⟨out',hout',_⟩ := co_exists LC heh hph
  have ex := co_assoc LC hj hze' hout hx
  have em := co_assoc LC hl hp hout hout'
  have ey := co_assoc LC hze hp' hy hout'
  exact ex.symm.trans (em.trans ey.symm)

-- Represent the reverse map at a finite grade, simultaneously raising H.
theorem represented_unit_read (U : GraphModel m) {r t k n : Nat}
    (hr : 2 ≤ r) (ht : 2 ≤ t) (hk : 2 ≤ k) (htn : t ≤ n)
    (hn : max (r+1) k < n)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q o h beta : A} (H : FunGrade m B C t o h) (Q : ValidSelection m S B C K F r q)
    (M : StageNat m B C r t k q o h beta) :
    ∃ o' h' alpha, (∀ z, m t z o ↔ m n z o') ∧ (∀ z, m t z h ↔ m n z h') ∧
      FunGrade m B C n o' h' ∧ AlongNat m S B C K F n o' h' alpha ∧
      ExactBin m n alpha (UnitRead m B C K r k q beta) := by
  obtain ⟨o',E⟩ := raise_binary U.core ht htn o
  obtain ⟨h',D⟩ := raise_binary U.core ht htn h
  have he : ∃ alpha, ExactBin m n alpha (UnitRead m B C K r k q beta) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨alpha,ha⟩ := he
  have read := bin_read U.finite ha
  refine ⟨o',h',alpha,E,D,fun_grade_transfer E D H,⟨?_,?_,?_⟩,ha⟩
  · intro p hp
    obtain ⟨a,z,hp',hz⟩ := (ha p).mp hp
    have Ht := read_typed LC HK Q M hz
    exact ⟨a,z,hp',Ht.1,by simpa only [AlongTyped, ← bin_transfer E] using Ht.2⟩
  · intro a ha'
    obtain ⟨z,hz,hu⟩ := unit_read_total LB LC HK Q M ha'
    exact ⟨z,(read a z).mpr hz,fun w hw => hu w ((read a w).mp hw)⟩
  · intro a a' f kf ff hf z z' x y hf0 hkf hff hhf hz hz' hx hy
    exact unit_read_natural U hr LB LC HK HF H Q M hf0 hkf hff ((bin_transfer D _ _).mpr hhf)
      ((read a z).mp hz) ((read a' z').mp hz') hx hy

-- Equality of the unit readouts is the correct external equivalence on
-- stage codes; equality of labels at different membership levels is not.
theorem unit_read_eq_of_factors {r t k : Nat} {q o h alpha beta : A}
    (LC : CatLaws m C) (HK : FunOn m S B K) (LB : CatLaws m B)
    (Q : ValidSelection m S B C K F r q) (M : StageNat m B C r t k q o h beta)
    (N : AlongNat m S B C K F t o h alpha) (E : UnitFactors m B C K r t k q alpha beta) :
    ∀ a z, UnitRead m B C K r k q beta a z ↔ Bin m t alpha a z := by
  intro a z
  constructor
  · rintro ⟨b,e,v,hka,he,hv,hz⟩
    obtain ⟨w,hw,_⟩ := N.total a (graph_endpoints HK.objects hka).1
    have eq := co_unique LC (E a b e v w hka he hv hw) hz
    exact eq ▸ hw
  · intro hz
    have ha := (along_typed N hz).1
    obtain ⟨w,hw,_⟩ := unit_read_total LB LC HK Q M ha
    obtain ⟨b,e,v,hka,he,hv,hco⟩ := hw
    exact ⟨b,e,v,hka,he,hv,E a b e v z hka he hv hz⟩

end MLEST.Feferman.Operational

namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

-- A represented transformation at any finite graph grade. H has fixed
-- structural maps at grade t, while beta can have a different grade.
structure KanStageCode (m : Membership A) (B C : CatFields A)
    (q : Nat → A) (t : Nat) (o h : A) where
  grade : Nat
  validGrade : 2 ≤ grade
  graphGrade : Nat
  validGraphGrade : 2 ≤ graphGrade
  code : A
  natural : StageNat m B C grade t graphGrade (q grade) o h code

-- The target is a semantic readout with an ACTUAL code at a finite grade.
-- Equality of the readout identifies different codes of the same map.
def RepresentedAlong (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (t : Nat) (o h : A) (P : A → A → Prop) : Prop :=
  ∃ n o' h' alpha, 2 ≤ n ∧ t ≤ n ∧
    (∀ z, m t z o ↔ m n z o') ∧ (∀ z, m t z h ↔ m n z h') ∧
    AlongNat m S B C K F n o' h' alpha ∧ ∀ a v, Bin m n alpha a v ↔ P a v

def KanStageCode.read {q : Nat → A} {t : Nat} {o h : A}
    (p : KanStageCode m B C q t o h) : A → A → Prop :=
  UnitRead m B C K p.grade p.graphGrade (q p.grade) p.code

theorem stage_read_represented (U : GraphModel m) {t : Nat} (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, 2 ≤ r → ValidSelection m S B C K F r (q r))
    (p : KanStageCode m B C q t o h) :
    RepresentedAlong m S B C K F t o h (p.read (K := K)) := by
  let n := max t (max (p.grade+1) p.graphGrade+1)
  obtain ⟨o',h',a,E,D,_,N,ha⟩ := represented_unit_read U p.validGrade ht p.validGraphGrade
    (n := n) (by dsimp [n]; omega) (by dsimp [n]; omega) LB LC HK HF H
    (Q p.grade p.validGrade) p.natural
  exact ⟨n,o',h',a,by dsimp [n]; omega,by dsimp [n]; omega,E,D,N,bin_read U.finite ha⟩

theorem every_read_has_stage (U : GraphModel m) {t : Nat} (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, 2 ≤ r → ValidSelection m S B C K F r (q r))
    {P : A → A → Prop} (HP : RepresentedAlong m S B C K F t o h P) :
    ∃ p : KanStageCode m B C q t o h, p.read (K := K) = P := by
  obtain ⟨n,o',h',a,hn,htn,E,D,N,ha⟩ := HP
  have H' := fun_grade_transfer E D H
  obtain ⟨beta,_,M,Ueq⟩ := represented_factorization U hn hn (le_refl n) LB LC HK HF H' N (Q n hn)
  let p : KanStageCode m B C q t o h := ⟨n,hn,n+2,by omega,beta,
    stage_target_transfer (fun z => (E z).symm) (fun z => (D z).symm) M⟩
  refine ⟨p,?_⟩
  funext a' v
  exact propext ((unit_read_eq_of_factors LC HK LB (Q n hn) M N Ueq a' v).trans (ha a' v))

-- The transition preserves the readout. Its equation at K(a) follows
-- from the comparison's cocone equation evaluated at the identity.
theorem comparison_unit (LB : CatLaws m B) (HK : FunOn m S B K)
    {r s : Nat} {qr qs a b e e' v : A}
    (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (hka : Graph2 m K.objMap a b) (he : LanUnit m B K s qs a e)
    (he' : LanUnit m B K r qr a e') (hv : Comparison m C s r qs qr b v) :
    Co m C v e e' := by
  obtain ⟨c,g,d,h,hcg,hdh,hv'⟩ := hv
  obtain ⟨i,hi,_⟩ := ident_exists LB (graph_endpoints HK.objects hka).2
  exact hv'.2 a i e e' (unit_value LB HK Q hka hcg hi he) (unit_value LB HK R hka hdh hi he')

-- Exact agreement at a common higher stage is equivalent to equality
-- of represented unit composites. The forward implication below needs
-- no hypothesis that either of the original stages admitted alpha.
theorem read_eq_implies_eventual (U : GraphModel m) {t : Nat} (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, 2 ≤ r → ValidSelection m S B C K F r (q r))
    (p p' : KanStageCode m B C q t o h)
    (eq : p.read (K := K) = p'.read (K := K)) :
    ∃ n, p.grade ≤ n ∧ p'.grade ≤ n ∧
      ∀ b z, RaisedFactor m C n p.grade p.graphGrade (q n) (q p.grade) p.code b z ↔
        RaisedFactor m C n p'.grade p'.graphGrade (q n) (q p'.grade) p'.code b z := by
  obtain ⟨u,o',h',a,hu,htu,E,D,N,ha⟩ := stage_read_represented U ht LB LC HK HF H Q p
  have H' := fun_grade_transfer E D H
  have M := stage_target_transfer E D p.natural
  have M' := stage_target_transfer E D p'.natural
  have E1 : UnitFactors m B C K p.grade u p.graphGrade (q p.grade) a p.code := by
    intro x b e v z hka he hv hz
    obtain ⟨w,hw,_⟩ := unit_read_total LB LC HK (Q p.grade p.validGrade) M (graph_endpoints HK.objects hka).1
    have ew := (ha x w).mpr hw
    have ez := (N.total x (graph_endpoints HK.objects hka).1).unique ew hz
    subst w
    obtain ⟨b',e',v',hka',he',hv',hc⟩ := hw
    have eb := graph_functional HK.objects hka' hka; subst b'
    have ee := (lan_unit_total LB HK (Q p.grade p.validGrade) (graph_endpoints HK.objects hka).1).unique he' he
    subst e'
    have ev := (M.total b (graph_endpoints HK.objects hka).2).unique hv' hv
    subst v'
    exact hc
  have E2 : UnitFactors m B C K p'.grade u p'.graphGrade (q p'.grade) a p'.code := by
    intro x b e v z hka he hv hz
    obtain ⟨w,hw,_⟩ := unit_read_total LB LC HK (Q p'.grade p'.validGrade) M' (graph_endpoints HK.objects hka).1
    have ew := (ha x w).mpr (by rw [eq]; exact hw)
    have ez := (N.total x (graph_endpoints HK.objects hka).1).unique ew hz
    subst w
    obtain ⟨b',e',v',hka',he',hv',hc⟩ := hw
    have eb := graph_functional HK.objects hka' hka; subst b'
    have ee := (lan_unit_total LB HK (Q p'.grade p'.validGrade) (graph_endpoints HK.objects hka).1).unique he' he
    subst e'
    have ev := (M'.total b (graph_endpoints HK.objects hka).2).unique hv' hv
    subst v'
    exact hc
  let n := max (max p.grade p'.grade) u
  have hp : p.grade ≤ n := by dsimp [n]; omega
  have hp' : p'.grade ≤ n := by dsimp [n]; omega
  have hun : u ≤ n := by dsimp [n]; omega
  exact ⟨n,hp,hp',represented_eventual_unique U p.validGrade p'.validGrade hu hp hp' hun
    LB LC HK HF H' N (Q p.grade p.validGrade) (Q p'.grade p'.validGrade) (Q n (by omega)) M E1 M' E2⟩

-- The converse uses only the unit-comparison equation and actual
-- compositions, so it does not assume the desired direct-limit theorem.
theorem eventual_implies_read_eq (U : GraphModel m)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K)
    {t : Nat} {o h : A} {q : Nat → A}
    (Q : ∀ r, 2 ≤ r → ValidSelection m S B C K F r (q r))
    (p p' : KanStageCode m B C q t o h)
    {n : Nat} (hp : p.grade ≤ n) (hp' : p'.grade ≤ n)
    (E : ∀ b z, RaisedFactor m C n p.grade p.graphGrade (q n) (q p.grade) p.code b z ↔
        RaisedFactor m C n p'.grade p'.graphGrade (q n) (q p'.grade) p'.code b z) :
    p.read (K := K) = p'.read (K := K) := by
  have hn : 2 ≤ n := by have := p.validGrade; omega
  have liftRead (x : KanStageCode m B C q t o h) (hxn : x.grade ≤ n) (a z : A) :
      x.read (K := K) a z ↔ ∃ b e w, Graph2 m K.objMap a b ∧ LanUnit m B K n (q n) a e ∧
        RaisedFactor m C n x.grade x.graphGrade (q n) (q x.grade) x.code b w ∧ Co m C w e z := by
    constructor
    · rintro ⟨b,e,v,hka,he,hv,hz⟩
      obtain ⟨en,hen,_⟩ := lan_unit_total LB HK (Q n hn) (graph_endpoints HK.objects hka).1
      obtain ⟨w,hw,_⟩ := comparison_total U.core x.validGrade hxn (Q n hn) (Q x.grade x.validGrade)
        (graph_endpoints HK.objects hka).2
      have hwe := comparison_unit LB HK (Q n hn) (Q x.grade x.validGrade) hka hen he hw
      obtain ⟨c,g,d,k,hcg,hdh,hwh⟩ := hw
      obtain ⟨_,d',dH,hd',_,hvh⟩ := stage_typed x.natural hv
      have ed := lan_obj_unique (Q x.grade x.validGrade) hd' ⟨k,hdh⟩; subst d'
      obtain ⟨out,hout,houtH⟩ := co_exists LC hwh.1 hvh
      have hww : Comparison m C n x.grade (q n) (q x.grade) b w := ⟨c,g,d,k,hcg,hdh,hwh⟩
      obtain ⟨b',c',fa,_,hka',hc',_,henH⟩ := unit_typed HK (Q n hn) hen
      have eb := graph_functional HK.objects hka' hka; subst b'
      have ec := lan_obj_unique (Q n hn) hc' ⟨g,hcg⟩; subst c'
      obtain ⟨y,hy,_⟩ := co_exists LC henH houtH
      have ez := co_assoc LC hwe hout hz hy
      exact ⟨b,en,out,hka,hen,⟨w,v,hww,hv,hout⟩,ez.symm ▸ hy⟩
    · rintro ⟨b,e,w,hka,he,⟨v,u,hv,hu,hwu⟩,hz⟩
      obtain ⟨er,her,_⟩ := lan_unit_total LB HK (Q x.grade x.validGrade) (graph_endpoints HK.objects hka).1
      have heq := comparison_unit LB HK (Q n hn) (Q x.grade x.validGrade) hka he her hv
      obtain ⟨b',c,fa,_,hka',hc,_,herH⟩ := unit_typed HK (Q x.grade x.validGrade) her
      have eb := graph_functional HK.objects hka' hka; subst b'
      obtain ⟨_,c',d,hc',_,huH⟩ := stage_typed x.natural hu
      have ec := lan_obj_unique (Q x.grade x.validGrade) hc' hc; subst c'
      obtain ⟨out,hout,_⟩ := co_exists LC herH huH
      have ez := co_assoc LC heq hwu hout hz
      exact ⟨b,er,u,hka,her,hu,ez ▸ hout⟩
  funext a z
  apply propext
  rw [liftRead p hp, liftRead p' hp']
  constructor
  · rintro ⟨b,e,w,hka,he,hw,hz⟩; exact ⟨b,e,w,hka,he,(E b w).mp hw,hz⟩
  · rintro ⟨b,e,w,hka,he,hw,hz⟩; exact ⟨b,e,w,hka,he,(E b w).mpr hw,hz⟩

-- Direct limit as eventual equality of the represented stage maps.
-- First define the relation via its concrete common-stage criterion.
def StageEventual {q : Nat → A} {t : Nat} {o h : A}
    (p p' : KanStageCode m B C q t o h) : Prop :=
  ∃ n, p.grade ≤ n ∧ p'.grade ≤ n ∧
    ∀ b z, RaisedFactor m C n p.grade p.graphGrade (q n) (q p.grade) p.code b z ↔
      RaisedFactor m C n p'.grade p'.graphGrade (q n) (q p'.grade) p'.code b z

theorem stage_eventual_iff (U : GraphModel m) {t : Nat} (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, 2 ≤ r → ValidSelection m S B C K F r (q r))
    (p p' : KanStageCode m B C q t o h) :
    StageEventual p p' ↔ p.read (K := K) = p'.read (K := K) := by
  constructor
  · rintro ⟨n,hp,hp',E⟩; exact eventual_implies_read_eq U LB LC HK Q p p' hp hp' E
  · exact read_eq_implies_eventual U ht LB LC HK HF H Q p p'

/-- Concrete membership-code global correspondence, with the usual
pointwise grade-relative colimit hypothesis and a represented H. The
quotient and the all-grade index are metatheoretic, not object codes. -/
theorem represented_global_kan (U : GraphModel m) {t : Nat} (ht : 2 ≤ t)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, 2 ≤ r → ValidSelection m S B C K F r (q r)) :
    ∃ (E : Setoid (KanStageCode m B C q t o h)),
      (∀ p p', E.r p p' ↔ StageEventual p p') ∧
      ∃ f : Quotient E → {P : A → A → Prop // RepresentedAlong m S B C K F t o h P},
        Function.Bijective f ∧ ∀ p, (f (Quotient.mk E p)).1 = p.read (K := K) := by
  let X := KanStageCode m B C q t o h
  let Y := {P : A → A → Prop // RepresentedAlong m S B C K F t o h P}
  let read : X → Y := fun p => ⟨p.read (K := K),stage_read_represented U ht LB LC HK HF H Q p⟩
  let E : Setoid X := ⟨(fun p p' => read p = read p'),
    ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩⟩
  have hE : ∀ p p', E.r p p' ↔ StageEventual p p' := by
    intro p p'
    change read p = read p' ↔ StageEventual p p'
    rw [stage_eventual_iff U ht LB LC HK HF H Q]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  let f : Quotient E → Y := Quotient.lift read (fun _ _ he => he)
  refine ⟨E,hE,f,⟨?_,?_⟩,fun _ => rfl⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p p' he
    exact Quotient.sound he
  · intro y
    obtain ⟨p,hp⟩ := every_read_has_stage U ht LB LC HK HF H Q y.2
    exact ⟨Quotient.mk E p,Subtype.ext hp⟩

end MLEST.Feferman.Operational
