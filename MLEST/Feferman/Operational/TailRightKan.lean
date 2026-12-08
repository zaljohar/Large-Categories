import MLEST.Feferman.Operational.DirectedKan
import MLEST.Feferman.Operational.RightKan

/-! Integrate the hourly right-Kan branch with the explicit tail system.
The opposite category fields and all component graphs are represented on
the original carrier; only the external indexing and direct limit are
metatheoretic. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

def RightReadRel (m : Membership A) (B C : CatFields A) (K : FunFields A)
    (cb : A) (r : Nat) (q : A) (P : BinaryRel A) : BinaryRel A :=
  fun a z => ∃ b e v, Graph2 m K.objMap a b ∧ LanUnit m (OppFields B cb) K r q a e ∧
    P b v ∧ Co m C e v z

def RightRaiseRel (m : Membership A) (C : CatFields A) (cc : A)
    (s r : Nat) (qs qr : A) (P : BinaryRel A) : BinaryRel A :=
  fun b z => ∃ v w, Comparison m (OppFields C cc) s r qs qr b v ∧ P b w ∧ Co m C v w z

theorem right_read_rel_eq (finite : FirstFiniteSets m) {cb cc : A}
    (hc : OppGraph m C cc) (r : Nat) (q : A) (P : BinaryRel A) :
    ReadRel m (OppFields B cb) (OppFields C cc) K r q P = RightReadRel m B C K cb r q P := by
  funext a z
  apply propext
  unfold ReadRel RightReadRel
  simp only [opposite_co finite hc]

theorem right_raise_rel_eq (finite : FirstFiniteSets m) {cc : A}
    (hc : OppGraph m C cc) (s r : Nat) (qs qr : A) (P : BinaryRel A) :
    RaiseRel m (OppFields C cc) s r qs qr P = RightRaiseRel m C cc s r qs qr P := by
  funext b z
  apply propext
  unfold RaiseRel RightRaiseRel
  simp only [opposite_co finite hc]

theorem fun_grade_of_op (finite : FirstFiniteSets m) {cb cc : A}
    (hB : OppGraph m B cb) (hC : OppGraph m C cc) {t : Nat} {o h : A}
    (H : FunGrade m (OppFields B cb) (OppFields C cc) t o h) : FunGrade m B C t o h := by
  refine ⟨H.objects,H.arrows,H.target,H.source,H.ident,?_⟩
  intro g f k g' f' k' hco hg hf hk
  exact (opposite_co finite hC f' g' k').mp (H.comp f g k f' g' k'
    ((opposite_co finite hB f g k).mpr hco) hf hg hk)

-- Component graphs retain their labels under reversal. The usual
-- right-Kan naturality equation is written in the original direction.
def RightStageTyped (m : Membership A) (C : CatFields A) (r t : Nat)
    (q o b v : A) : Prop := ∃ c d, LanObj m r q b c ∧ Bin m t o b d ∧ Hom m C d c v

structure RightStageNat (m : Membership A) (B C : CatFields A) (r t k : Nat)
    (q o h beta : A) (cb cc : A) : Prop where
  exactGraph : ∀ p, m k p beta → ∃ b v, Pair1 m b v p ∧ Ob m B b ∧ RightStageTyped m C r t q o b v
  total : ∀ b, Ob m B b → ∃! v, Bin m k beta b v
  natural : ∀ b b' u f j v v' x y, Hom m B b b' u → LanArrow m (OppFields B cb) (OppFields C cc) r q u f →
    Bin m t h u j → Bin m k beta b v → Bin m k beta b' v' → Co m C f v x → Co m C v' j y → x=y

theorem right_stage_nat_iff (finite : FirstFiniteSets m) {cb cc : A}
    (hc : OppGraph m C cc) {r t k : Nat} {q o h beta : A} :
    StageNat m (OppFields B cb) (OppFields C cc) r t k q o h beta ↔
      RightStageNat m B C r t k q o h beta cb cc := by
  have typed (b v : A) : StageTyped m (OppFields C cc) r t q o b v ↔ RightStageTyped m C r t q o b v := by
    unfold StageTyped RightStageTyped
    simp only [opposite_hom_iff]
  constructor
  · intro N
    refine ⟨?_,N.total,?_⟩
    · intro p hp
      obtain ⟨b,v,hp',hb,hv⟩ := N.exactGraph p hp
      exact ⟨b,v,hp',hb,(typed b v).mp hv⟩
    · intro b b' u f j v v' x y hu hf hj hv hv' hx hy
      exact N.natural b' b u f j v' v x y (opposite_hom_iff.mpr hu) hf hj hv' hv
        ((opposite_co finite hc v f x).mpr hx) ((opposite_co finite hc j v' y).mpr hy)
  · intro N
    refine ⟨?_,N.total,?_⟩
    · intro p hp
      obtain ⟨b,v,hp',hb,hv⟩ := N.exactGraph p hp
      exact ⟨b,v,hp',hb,(typed b v).mpr hv⟩
    · intro b b' u f j v v' x y hu hf hj hv hv' hx hy
      exact N.natural b' b u f j v' v x y (opposite_hom_iff.mp hu) hf hj hv' hv
        ((opposite_co finite hc v' f x).mp hx) ((opposite_co finite hc j v y).mp hy)

-- Same tail-directed system as the left result, with counit readout in
-- the original category and transition postcomposition in that direction.
theorem represented_tail_right_kan (U : GraphModel m) {cs cb cc : A}
    (hs : OppGraph m S cs) (hb : OppGraph m B cb) (hc : OppGraph m C cc)
    {base t : Nat} (hbase : 2 ≤ base) (ht : 2 ≤ t) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F)
    {o h : A} (H : FunGrade m B C t o h) {q : Nat → A}
    (Q : ∀ r, base ≤ r → ValidSelection m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F r (q r)) :
    ∃ E : MLESTFeferman.GradedSystem
        (fun i => StageValue m (OppFields B cb) (OppFields C cc) (base+i) t (q (base+i)) o h)
        {P : BinaryRel A // RepresentedCounit m S B C K F t o h P},
      (∀ i j hij x, (E.raise i j hij x).1 = RightRaiseRel m C cc (base+j) (base+i) (q (base+j)) (q (base+i)) x.1) ∧
      (∀ i x, (E.read i x).1 = RightReadRel m B C K cb (base+i) (q (base+i)) x.1) ∧ Function.Bijective E.desc := by
  let D := directed_kan_system U hbase ht (opposite_laws U.finite LB hb) (opposite_laws U.finite LC hc)
    (fun_on_op U.finite hs hb HK) (fun_on_op U.finite hs hc HF) (fun_grade_op U.finite hb hc H) Q
  have I {P : BinaryRel A} : RepresentedAlong m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F t o h P ↔
      RepresentedCounit m S B C K F t o h P := represented_counit_iff U.finite hc
  let underlyingAlong (x : {P : BinaryRel A //
      RepresentedAlong m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F t o h P}) := x.val
  let underlyingCounit (x : {P : BinaryRel A // RepresentedCounit m S B C K F t o h P}) := x.val
  let E : MLESTFeferman.GradedSystem
      (fun i => StageValue m (OppFields B cb) (OppFields C cc) (base+i) t (q (base+i)) o h)
      {P : BinaryRel A // RepresentedCounit m S B C K F t o h P} := {
    raise := D.raise
    raise_id := D.raise_id
    raise_comp := D.raise_comp
    read := fun i x => ⟨(D.read i x).1,I.mp (D.read i x).2⟩
    read_raise := fun i j hij x => Subtype.ext (congrArg underlyingAlong (D.read_raise i j hij x))
    factor := by
      intro y
      obtain ⟨i,x,hx⟩ := D.factor ⟨y.1,I.mpr y.2⟩
      exact ⟨i,x,Subtype.ext (congrArg underlyingAlong hx)⟩
    eventual_unique := by
      intro i j x y eq
      exact D.eventual_unique i j x y (Subtype.ext (congrArg underlyingCounit eq)) }
  refine ⟨E,?_,?_,⟨fun _ _ eq => E.desc_injective _ _ eq,E.desc_surjective⟩⟩
  · intro i j hij x
    exact right_raise_rel_eq U.finite hc _ _ _ _ _
  · intro i x
    exact right_read_rel_eq U.finite hc _ _ _

-- All stages are represented functors in the ORIGINAL direction and
-- their counits satisfy the explicit original-direction naturality law.
theorem represented_right_tail_stage (U : GraphModel m) {cs cb cc : A}
    (hs : OppGraph m S cs) (hb : OppGraph m B cb) (hc : OppGraph m C cc)
    {r : Nat} (hr : 2 ≤ r) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) {q : A}
    (Q : ValidSelection m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F r q) :
    ∃ o f e, ExactBin m (r+2) o (LanObj m r q) ∧
      ExactBin m (r+2) f (LanArrow m (OppFields B cb) (OppFields C cc) r q) ∧
      ExactBin m (r+2) e (LanUnit m (OppFields B cb) K r q) ∧
      FunGrade m B C (r+2) o f ∧ CounitNat m S B C K F (r+2) o f e := by
  obtain ⟨o,f,e,O,E,N,H,L⟩ := represented_lan_stage U hr
    (opposite_laws U.finite LB hb) (opposite_laws U.finite LC hc)
    (fun_on_op U.finite hs hb HK) (fun_on_op U.finite hs hc HF) Q
  exact ⟨o,f,e,O,E,N,fun_grade_of_op U.finite hb hc H,(counit_nat_iff U.finite hc).mp L⟩

end MLEST.Feferman.Operational
