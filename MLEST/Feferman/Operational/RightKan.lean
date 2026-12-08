import MLEST.Feferman.Operational.AllGrades

/-! Explicit reversal of represented natural transformations and counit
readouts. All graph labels and grades are retained under reversal. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

def CounitTyped (m : Membership A) (C : CatFields A) (K F : FunFields A)
    (t : Nat) (o a v : A) : Prop :=
  ∃ ka fa d, Graph2 m K.objMap a ka ∧ Graph2 m F.objMap a fa ∧
    Bin m t o ka d ∧ Hom m C d fa v

structure CounitNat (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (t : Nat) (o h alpha : A) : Prop where
  exactGraph : ∀ p, m t p alpha → ∃ a v, Pair1 m a v p ∧ Ob m S a ∧ CounitTyped m C K F t o a v
  total : ∀ a, Ob m S a → ∃! v, Bin m t alpha a v
  natural : ∀ a a' f kf ff hf v v' x y, Hom m S a a' f →
    Graph2 m K.arrMap f kf → Graph2 m F.arrMap f ff → Bin m t h kf hf →
    Bin m t alpha a v → Bin m t alpha a' v' → Co m C ff v x → Co m C v' hf y → x=y

theorem opposite_hom_iff {C : CatFields A} {c a b v : A} :
    Hom m (OppFields C c) a b v ↔ Hom m C b a v := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_comm

theorem counit_typed_iff {cc : A} {t : Nat} {o a v : A} :
    AlongTyped m (OppFields C cc) K F t o a v ↔ CounitTyped m C K F t o a v := by
  unfold AlongTyped CounitTyped
  simp only [opposite_hom_iff]

theorem counit_nat_iff (finite : FirstFiniteSets m) {cs cb cc : A}
    (hc : OppGraph m C cc) {t : Nat} {o h alpha : A} :
    AlongNat m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F t o h alpha ↔
      CounitNat m S B C K F t o h alpha := by
  constructor
  · intro N
    refine ⟨?_,N.total,?_⟩
    · intro p hp
      obtain ⟨a,v,hp',ha,hv⟩ := N.exactGraph p hp
      exact ⟨a,v,hp',ha,counit_typed_iff.mp hv⟩
    · intro a a' f kf ff hf v v' x y hf0 hk hF hh hv hv' hx hy
      exact (N.natural a' a f kf ff hf v' v x y (opposite_hom_iff.mpr hf0)
        hk hF hh hv' hv ((opposite_co finite hc v ff x).mpr hx)
        ((opposite_co finite hc hf v' y).mpr hy))
  · intro N
    refine ⟨?_,N.total,?_⟩
    · intro p hp
      obtain ⟨a,v,hp',ha,hv⟩ := N.exactGraph p hp
      exact ⟨a,v,hp',ha,counit_typed_iff.mpr hv⟩
    · intro a a' f kf ff hf v v' x y hf0 hk hF hh hv hv' hx hy
      exact N.natural a' a f kf ff hf v' v x y (opposite_hom_iff.mp hf0)
        hk hF hh hv' hv ((opposite_co finite hc v' ff x).mp hx)
        ((opposite_co finite hc hf v y).mp hy)

def RepresentedCounit (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (t : Nat) (o h : A) (P : A → A → Prop) : Prop :=
  ∃ n o' h' alpha, 2 ≤ n ∧ t ≤ n ∧
    (∀ z, m t z o ↔ m n z o') ∧ (∀ z, m t z h ↔ m n z h') ∧
    CounitNat m S B C K F n o' h' alpha ∧ ∀ a v, Bin m n alpha a v ↔ P a v

theorem represented_counit_iff (finite : FirstFiniteSets m) {cs cb cc : A}
    (hc : OppGraph m C cc) {t : Nat} {o h : A} {P : A → A → Prop} :
    RepresentedAlong m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F t o h P ↔
      RepresentedCounit m S B C K F t o h P := by
  constructor
  · rintro ⟨n,o',h',alpha,hn,ht,E,D,N,R⟩
    exact ⟨n,o',h',alpha,hn,ht,E,D,(counit_nat_iff finite hc).mp N,R⟩
  · rintro ⟨n,o',h',alpha,hn,ht,E,D,N,R⟩
    exact ⟨n,o',h',alpha,hn,ht,E,D,(counit_nat_iff finite hc).mpr N,R⟩

def CounitRead (m : Membership A) (B C : CatFields A) (K : FunFields A)
    (cb : A) (r k : Nat) (q beta a z : A) : Prop :=
  ∃ b e v, Graph2 m K.objMap a b ∧ LanUnit m (OppFields B cb) K r q a e ∧
    Bin m k beta b v ∧ Co m C e v z

theorem counit_read_iff (finite : FirstFiniteSets m) {cb cc : A}
    (hc : OppGraph m C cc) {r k : Nat} {q beta a z : A} :
    UnitRead m (OppFields B cb) (OppFields C cc) K r k q beta a z ↔
      CounitRead m B C K cb r k q beta a z := by
  unfold UnitRead CounitRead
  simp only [opposite_co finite hc]

/-- Global right correspondence, using represented opposite stage codes,
with the target and evaluation written in the original arrow direction. -/
theorem represented_global_right_kan (U : GraphModel m) {cs cb cc : A}
    (hs : OppGraph m S cs) (hb : OppGraph m B cb) (hc : OppGraph m C cc)
    {t : Nat} (ht : 2 ≤ t) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, 2 ≤ r → ValidSelection m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F r (q r)) :
    ∃ E : Setoid (KanStageCode m (OppFields B cb) (OppFields C cc) q t o h),
      (∀ p p', E.r p p' ↔ StageEventual p p') ∧
      ∃ f : Quotient E → {P : A → A → Prop // RepresentedCounit m S B C K F t o h P},
        Function.Bijective f ∧ ∀ p a z, (f (Quotient.mk E p)).1 a z ↔
          CounitRead m B C K cb p.grade p.graphGrade (q p.grade) p.code a z := by
  obtain ⟨E,hE,f,hf,he⟩ := represented_global_kan U ht
    (opposite_laws U.finite LB hb) (opposite_laws U.finite LC hc)
    (fun_on_op U.finite hs hb HK) (fun_on_op U.finite hs hc HF)
    (fun_grade_op U.finite hb hc H) Q
  let g := fun x : Quotient E =>
    (⟨(f x).1,(represented_counit_iff (cs := cs) (cb := cb) U.finite hc).mp (f x).2⟩ :
      {P : A → A → Prop // RepresentedCounit m S B C K F t o h P})
  refine ⟨E,hE,g,⟨?_,?_⟩,?_⟩
  · intro x y eq
    apply hf.1
    apply Subtype.ext
    exact congrArg (fun (u : {P : A → A → Prop // RepresentedCounit m S B C K F t o h P}) => u.val) eq
  · intro y
    obtain ⟨x,hx⟩ := hf.2 ⟨y.1,(represented_counit_iff (cs := cs) (cb := cb) U.finite hc).mpr y.2⟩
    refine ⟨x,Subtype.ext ?_⟩
    exact congrArg (fun u => u.val) hx
  · intro p a z
    change (f (Quotient.mk E p)).1 a z ↔ _
    rw [he p]
    exact counit_read_iff U.finite hc

end MLEST.Feferman.Operational
