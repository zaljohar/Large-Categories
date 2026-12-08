import MLEST.Feferman.Operational.MediatorLaws
import MLEST.Feferman.Operational.Stage

/-! The represented factorization statement does not treat a Lean
function chosen externally as an internal natural transformation. It
quantifies over exact finite membership graphs. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

def StageTyped (m : Membership A) (C : CatFields A) (r t : Nat)
    (q o b v : A) : Prop := ∃ c d, LanObj m r q b c ∧ Bin m t o b d ∧ Hom m C c d v

structure StageNat (m : Membership A) (B C : CatFields A) (r t k : Nat)
    (q o h beta : A) : Prop where
  exactGraph : ∀ p, m k p beta → ∃ b v, Pair1 m b v p ∧ Ob m B b ∧ StageTyped m C r t q o b v
  total : ∀ b, Ob m B b → ∃! v, Bin m k beta b v
  natural : ∀ b b' u f j v v' x y, Hom m B b b' u → LanArrow m B C r q u f → Bin m t h u j →
    Bin m k beta b v → Bin m k beta b' v' → Co m C v' f x → Co m C j v y → x=y

def UnitFactors (m : Membership A) (B C : CatFields A) (K : FunFields A) (r t k : Nat)
    (q alpha beta : A) : Prop :=
  ∀ a b e v z, Graph2 m K.objMap a b → LanUnit m B K r q a e →
    Bin m k beta b v → Bin m t alpha a z → Co m C v e z

theorem stage_typed {r t k : Nat} {q o h beta b v : A} (N : StageNat m B C r t k q o h beta)
    (hv : Bin m k beta b v) : Ob m B b ∧ StageTyped m C r t q o b v := by
  obtain ⟨p,hp,hm⟩ := hv
  obtain ⟨b',v',hp',hb,ht⟩ := N.exactGraph p hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
  exact ⟨hb,ht⟩

-- Any represented natural transformation satisfying the unit equation
-- satisfies the full cocone equation, regardless of its own code grade.
theorem natural_factor_is_mediator (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) {r t k : Nat} {q o h alpha beta b v : A}
    (finite : FirstFiniteSets m) (hr : 2 ≤ r) (sep : FixedCompAt m r)
    (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (Q : ValidSelection m S B C K F r q) (M : StageNat m B C r t k q o h beta)
    (E : UnitFactors m B C K r t k q alpha beta) (hv : Bin m k beta b v) :
    MediatorAt m C r t q o h alpha b v := by
  obtain ⟨hb,c,d,⟨g,hcg⟩,hd,hvh⟩ := stage_typed M hv
  have hg := (Q.1 b c g hcg).2.1
  refine ⟨c,g,d,hcg,hd,hvh,?_⟩
  intro a u l av uv z hl hav huv hco
  obtain ⟨ha,ka,hka,hu⟩ := (leg_info hg hl).1
  obtain ⟨_,ka',fa,d0,hka',hfa,hd0,havh⟩ := along_typed N hav
  have eq := graph_functional HK.objects hka' hka
  subst ka'
  have hkaOb := (graph_endpoints HK.objects hka).2
  obtain ⟨w,hw,_⟩ := lan_arrow_total finite hr sep LB Q hu
  obtain ⟨e,he,_⟩ := lan_unit_total LB HK Q ha
  obtain ⟨v0,hv0,_⟩ := M.total ka hkaOb
  obtain ⟨_,c0,d1,⟨g0,hcg0⟩,hd1,hv0h⟩ := stage_typed M hv0
  have eq0 := grade_functional H.objects hd1 hd0
  subst d1
  have hwh := (lan_arrow_components LB Q hu hcg0 hcg hw).1
  obtain ⟨i,hi,hih⟩ := ident_exists LB hkaOb
  have heleg := unit_value LB HK Q hka hcg0 hi he
  obtain ⟨fa',hfa',heh⟩ := (leg_info (Q.1 ka c0 g0 hcg0).2.1 heleg).2
  have ef := graph_functional HF.objects hfa' hfa
  subst fa'
  have huvH : Hom m C d0 d uv := ⟨H.source u uv ka d0 huv hd0 hu.1,H.target u uv b d huv hd hu.2⟩
  obtain ⟨x,hx,hxh⟩ := co_exists LC hwh hvh
  obtain ⟨y,hy,_⟩ := co_exists LC hv0h huvH
  have e0 := M.natural ka b u w uv v0 v x y hu hw huv hv0 hv hx hy
  subst y
  have h1 := lan_unit_generates LB HK Q hcg hka hu hl he hw
  have h2 := E a ka e v0 av hka he hv0 hav
  obtain ⟨out,ho,_⟩ := co_exists LC heh hxh
  have e1 : z=out := co_assoc LC h2 hy hco ho
  have h3 : Co m C v l out := by
    obtain ⟨out',ho',_⟩ := co_exists LC (co_hom LC heh hwh h1) hvh
    have eq' := co_assoc LC h1 hx ho' ho
    exact eq' ▸ ho'
  exact e1.symm ▸ h3

end MLEST.Feferman.Operational

namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

theorem represented_factorization (U : GraphModel m) {r t : Nat}
    (hr : 2 ≤ r) (ht : 2 ≤ t) (htr : t ≤ r)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q o h alpha : A} (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (Q : ValidSelection m S B C K F r q) :
    ∃ beta, ExactBin m (r+2) beta (MediatorAt m C r t q o h alpha) ∧
      StageNat m B C r t (r+2) q o h beta ∧ UnitFactors m B C K r t (r+2) q alpha beta := by
  have T := U.core
  have finite := U.finite
  have sep := U.fcc r hr
  obtain ⟨beta,hbeta⟩ := mediator_at_graph T hr ht C q o h alpha
  have e : max (r+1) t+1 = r+2 := by omega
  rw [e] at hbeta
  have read := bin_read finite hbeta
  refine ⟨beta,hbeta,⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨b,v,hp',c,g,d,hcg,hd,hv,_⟩ := (hbeta p).mp hp
    exact ⟨b,v,hp',(Q.1 b c g hcg).1,c,d,⟨g,hcg⟩,hd,hv⟩
  · intro b hb
    obtain ⟨v,hv,hu⟩ := mediator_total finite hr ht htr sep LB LC HK HF H N Q hb
    exact ⟨v,(read b v).mpr hv,fun w hw => hu w ((read b w).mp hw)⟩
  · intro b b' u f j v v' x y hu hf hj hv hv' hx hy
    exact mediator_natural finite hr ht htr sep LB LC HK HF H N Q hu hf hj
      ((read b v).mp hv) ((read b' v').mp hv') hx hy
  · intro a b e v z hka he hv hz
    obtain ⟨c,g,hcg⟩ := Q.2.1 b (graph_endpoints HK.objects hka).2
    obtain ⟨d,hd,_⟩ := H.objects.2 b (graph_endpoints HK.objects hka).2
    exact mediator_unit LB LC HK H Q hka hcg hd.2 ((read b v).mp hv) he hz N

-- Extensional uniqueness among ALL finitely represented factorizations,
-- not just among canonical graphs constructed by this module.
theorem represented_factor_unique (U : GraphModel m) {r t k j : Nat}
    (hr : 2 ≤ r) (ht : 2 ≤ t) (htr : t ≤ r)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {q o h alpha beta gamma : A} (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (Q : ValidSelection m S B C K F r q)
    (M : StageNat m B C r t k q o h beta) (E : UnitFactors m B C K r t k q alpha beta)
    (M' : StageNat m B C r t j q o h gamma) (E' : UnitFactors m B C K r t j q alpha gamma) :
    ∀ b v, Bin m k beta b v ↔ Bin m j gamma b v := by
  have finite := U.finite
  have sep := U.fcc r hr
  have prove (b v : A) (hb : Ob m B b) (hv : MediatorAt m C r t q o h alpha b v) :
      ∀ w, MediatorAt m C r t q o h alpha b w → v=w := by
    obtain ⟨a,_,hu⟩ := mediator_total finite hr ht htr sep LB LC HK HF H N Q hb
    intro w hw
    exact (hu v hv).trans (hu w hw).symm
  intro b v
  constructor
  · intro hv
    have hb := (stage_typed M hv).1
    obtain ⟨w,hw,_⟩ := M'.total b hb
    have eq := prove b v hb (natural_factor_is_mediator LB LC HK HF finite hr sep H N Q M E hv) w
      (natural_factor_is_mediator LB LC HK HF finite hr sep H N Q M' E' hw)
    exact eq.symm ▸ hw
  · intro hv
    have hb := (stage_typed M' hv).1
    obtain ⟨w,hw,_⟩ := M.total b hb
    have eq := prove b v hb (natural_factor_is_mediator LB LC HK HF finite hr sep H N Q M' E' hv) w
      (natural_factor_is_mediator LB LC HK HF finite hr sep H N Q M E hw)
    exact eq.symm ▸ hw

end MLEST.Feferman.Operational

namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

-- A raised transformation is an exact finite graph of the composite
-- beta_r q_{s,r}. There is no predicate on arbitrary external functions
-- in the definition of this graph.
def RaisedFactor (m : Membership A) (C : CatFields A) (s r k : Nat)
    (qs qr beta b z : A) : Prop :=
  ∃ v w, Comparison m C s r qs qr b v ∧ Bin m k beta b w ∧ Co m C w v z

theorem raised_factor_graph (T : GraphCore m) {s r k : Nat} (hr : 2 ≤ r) (hrs : r ≤ s) (hk : 2 ≤ k)
    (C : CatFields A) (qs qr beta : A) :
    ∃ g, ExactBin m (max (s+1) k+1) g (RaisedFactor m C s r k qs qr beta) := by
  apply graph_comprehend T (by omega)
  fo_def

-- At every sufficiently high common grade, the original represented
-- factor and the canonical factor have identical arrow values.
theorem raised_factor_iff (U : GraphModel m) {r s t k : Nat}
    (hr : 2 ≤ r) (hrs : r ≤ s) (ht : 2 ≤ t) (hts : t ≤ s)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {qr qs o h alpha beta : A} (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (M : StageNat m B C r t k qr o h beta) (E : UnitFactors m B C K r t k qr alpha beta) :
    ∀ b z, RaisedFactor m C s r k qs qr beta b z ↔ MediatorAt m C s t qs o h alpha b z := by
  have T := U.core
  have finite := U.finite
  have sep := U.fcc r hr
  have hs : 2 ≤ s := by omega
  intro b z
  constructor
  · rintro ⟨v,w,hv,hw,hz⟩
    exact mediator_compare LC H Q R hv (natural_factor_is_mediator LB LC HK HF finite hr sep H N R M E hw) hz
  · intro hz
    obtain ⟨c,g,d,hcg,hd,hzh,hfac⟩ := hz
    have hb := (Q.1 b c g hcg).1
    obtain ⟨v,hv,_⟩ := comparison_total T hr hrs Q R hb
    obtain ⟨w,hw,_⟩ := M.total b hb
    obtain ⟨c',g',d',g'',hc',hd',hvfac⟩ := hv
    obtain ⟨ec,eg⟩ := Q.2.2 b c' g' c g hc' hcg
    subst c'
    subst g'
    have hwmed := natural_factor_is_mediator LB LC HK HF finite hr sep H N R M E hw
    obtain ⟨e,eg,d0,he,hdo,hwh,hf⟩ := hwmed
    obtain ⟨ee,eeg⟩ := R.2.2 b e eg d' g'' he hd'
    subst e
    subst eg
    obtain ⟨out,hout,_⟩ := co_exists LC hvfac.1 hwh
    have houtmed := mediator_compare LC H Q R ⟨c,g,d',g'',hcg,hd',hvfac⟩
      ⟨d',g'',d0,hd',hdo,hwh,hf⟩ hout
    obtain ⟨z0,_,hu⟩ := mediator_total finite hs ht hts (U.fcc s hs) LB LC HK HF H N Q hb
    have eq := (hu out houtmed).trans (hu z ⟨c,g,d,hcg,hd,hzh,hfac⟩).symm
    exact ⟨v,w,⟨c,g,d',g'',hcg,hd',hvfac⟩,hw,eq ▸ hout⟩

-- Eventual agreement of two arbitrary represented natural factorizations.
-- The common-grade comparison is represented by raised_factor_graph.
theorem represented_eventual_unique (U : GraphModel m) {r s t j k n : Nat}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (ht : 2 ≤ t) (hrn : r ≤ n) (hsn : s ≤ n) (htn : t ≤ n)
    (LB : CatLaws m B) (LC : CatLaws m C) (HK : FunOn m S B K) (HF : FunOn m S C F)
    {qr qs qn o h alpha beta gamma : A} (H : FunGrade m B C t o h) (N : AlongNat m S B C K F t o h alpha)
    (R : ValidSelection m S B C K F r qr) (S' : ValidSelection m S B C K F s qs)
    (Q : ValidSelection m S B C K F n qn)
    (M : StageNat m B C r t j qr o h beta) (E : UnitFactors m B C K r t j qr alpha beta)
    (M' : StageNat m B C s t k qs o h gamma) (E' : UnitFactors m B C K s t k qs alpha gamma) :
    ∀ b v, RaisedFactor m C n r j qn qr beta b v ↔ RaisedFactor m C n s k qn qs gamma b v := by
  intro b v
  exact (raised_factor_iff U hr hrn ht htn LB LC HK HF H N Q R M E b v).trans
    (raised_factor_iff U hs hsn ht htn LB LC HK HF H N Q S' M' E' b v).symm

end MLEST.Feferman.Operational
