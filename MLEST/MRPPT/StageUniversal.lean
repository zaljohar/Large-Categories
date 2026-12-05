import MLEST.MRPPT.NaturalityCompletion
import MLEST.MRPPT.FiniteLanguage

/-! Explicit evaluation, membership and slice projection on the actual stages.
All maps use finite comprehension on the original carrier. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {S : Frame A}

-- The exponential evaluator exists at every stage, not just the cofinal ones.
def exponentialEvaluation (S : Frame A) (F G : Presheaf S) (k : Nat) (hk : 2 ≤ k) :
    PHom (prodPresheaf S (exponentialStage S F G k hk) F) G :=
  ⟨ExpEval S.mem S.site F.data G.data k, exp_eval_law S.theory S.finite S.laws hk,
    map_of_rep S.theory S.finite (evaluate_rep (C := S.site) S.theory S.finite hk
      (idN_rep S.theory S.finite (exponentialStage S F G k hk).finiteRep))⟩

def powerStage (S : Frame A) (F : Presheaf S) (e : A) (k : Nat) (hk : 2 ≤ k) : Presheaf S :=
  relationStage S F (onePresheaf S e) k hk

def stageMembership (S : Frame A) (F : Presheaf S) (e : A) (k : Nat) (hk : 2 ≤ k) :
    PredicateOn S.mem S.site (prodPresheaf S (powerStage S F e k hk) F).data :=
  ⟨PowerMember S.mem S.site F.data e k, power_member_law S.theory S.finite S.laws F.data e hk,
    product_pred_rep S.theory S.finite (readSingleton_rep S.theory S.finite
      (evaluate_rep (C := S.site) S.theory S.finite hk
        (idN_rep S.theory S.finite (powerStage S F e k hk).finiteRep)) e)⟩

def dependentProjection (S : Frame A) {B F D : Presheaf S} (f : PHom F B) (g : PHom D F)
    (k : Nat) (hk : 2 ≤ k) : PHom (dependentStage S f g k hk) B := by
  let P := dependentStage S f g k hk
  let H := relationStage S F D k hk
  let incl : PHom P (prodPresheaf S B H) :=
    ⟨IdN P.data, forget_nat_target S.laws P.laws (prodPresheaf S B H).laws
      (dep_stable S.laws S.finite B.laws f.val g.val k) (idN_law S.laws P.laws),
      idN_rep S.theory S.finite P.finiteRep⟩
  exact composePHom S incl (prodFst S B H)

theorem dependentProjection_read (S : Frame A) {B F D : Presheaf S} (f : PHom F B) (g : PHom D F)
    (k : Nat) (hk : 2 ≤ k) :
    (dependentProjection S f g k hk).val = DepBase S.mem (IdN (dependentStage S f g k hk).data) := by
  funext c p b
  apply propext
  change (∃ r, ((dependentStage S f g k hk).data.fib c p ∧ r = p) ∧
    ∃ s, Pair1 S.mem b s r ∧ B.data.fib c b ∧ StageFib S.mem S.site F.data D.data k c s) ↔ _
  constructor
  · rintro ⟨r,⟨hp,er⟩,s,hp',_,_⟩
    subst r
    exact ⟨p,s,⟨hp,rfl⟩,hp'⟩
  · rintro ⟨r,s,⟨hp,er⟩,hr⟩
    subst r
    obtain ⟨b',s',hs,hb,ht⟩ := hp.1
    obtain ⟨eb,es⟩ := pair_coordinates hs hr
    subst b'
    subst s'
    exact ⟨p,⟨hp,rfl⟩,s,hr,hb,ht⟩

theorem dependentBase_comp (S : Frame A) {X B F D : Presheaf S} (f : PHom F B) (g : PHom D F)
    (k : Nat) (hk : 2 ≤ k) (t : PHom X (dependentStage S f g k hk)) :
    CompN t.val (dependentProjection S f g k hk).val = DepBase S.mem t.val := by
  rw [dependentProjection_read]
  funext c x b
  apply propext
  constructor
  · rintro ⟨p,hp,r,s,⟨_,er⟩,hs⟩
    subst r
    exact ⟨p,s,hp,hs⟩
  · rintro ⟨p,s,hp,hs⟩
    exact ⟨p,hp,p,s,⟨(t.property.1.typed c x p hp).2,rfl⟩,hs⟩

noncomputable def dependentEvaluation (S : Frame A) {B F D : Presheaf S} (f : PHom F B) (g : PHom D F)
    (k : Nat) (hk : 2 ≤ k) : OverHom (pullbackSnd S (dependentProjection S f g k hk) f) g := by
  let P := dependentStage S f g k hk
  let h := idN_law S.laws P.laws
  let R : RepresentedDepFamily S.mem S.site P.data F.data D.data
      (dependentProjection S f g k hk).val f.val g.val :=
    ⟨DepEval S.mem S.site k (IdN P.data),
      dep_evaluate_law S.theory S.finite S.laws P.laws B.laws hk h,
      dep_evaluate_guard S.laws B.laws f.property.1 h (dependentProjection_read S f g k hk).symm,
      dep_evaluate_rep (C := S.site) S.theory S.finite hk (idN_rep S.theory S.finite P.finiteRep)⟩
  exact depFamilySliceEquiv (dependentProjection S f g k hk) f g R

theorem dependentEvaluation_read (S : Frame A) {B F D : Presheaf S} (f : PHom F B) (g : PHom D F)
    (k : Nat) (hk : 2 ≤ k) :
    (dependentEvaluation S f g k hk).val.val =
      MapOf S.mem (DepEval S.mem S.site k (IdN (dependentStage S f g k hk).data)) := rfl

-- A true sieve contains the identity, and hence every arrow into its object.
theorem stage_truth_iff (T : Theory S.mem) (finite : FirstFiniteSets S.mem) (L : CatLaws S.mem S.site)
    (e : A) {n : Nat} (hn : 3 ≤ n) {c s : A}
    (hs : StageFib S.mem S.site (OneP S.mem S.site e) (OneP S.mem S.site e) (n+1) c s) :
    TruthMap S.mem S.site e (n+1) c e s ↔
      ∃ i, Id S.mem S.site c i ∧ Quad S.mem (n+2) s c i e e := by
  have hS := stage_section L finite hs
  have hc : Ob S.mem S.site c := (stage_law T finite L _ _ (by omega : 2 ≤ n+1)).typedFib c s hs
  have hOne := one_law L e
  have hT := truth_map_law T finite L e hn
  obtain ⟨t,ht,_⟩ := hT.total c e ⟨hc,rfl⟩
  have hread := quad_read_eq finite ht.2.2
  have full : ∀ z v a b, Quad S.mem (n+2) t z v a b ↔ Hom S.mem S.site z c v ∧ a=e ∧ b=e := by
    intro z v a b
    rw [hread]
    constructor
    · rintro ⟨hv,x,hx,hr⟩
      exact ⟨hv,hr.2.1.2,hr.2.2.2⟩
    · rintro ⟨hv,ea,eb⟩
      subst a
      subst b
      have hz := (hom_objs L hv).1
      exact ⟨hv,e,⟨⟨z,c,hv⟩,rfl,rfl⟩,⟨⟨hz,rfl⟩,⟨hz,rfl⟩,hz,rfl⟩⟩
  constructor
  · intro h
    have eq := nat_unique hT h ht
    subst s
    obtain ⟨i,hi,hi'⟩ := ident_exists L hc
    exact ⟨i,hi,(full c i e e).mpr ⟨hi',rfl,rfl⟩⟩
  · rintro ⟨i,hi,his⟩
    have equal : Quad S.mem (n+2) s = Quad S.mem (n+2) t := by
      funext z v a b
      apply propext
      constructor
      · intro h
        obtain ⟨hv,ha,hb⟩ := hS.typed z v a b h
        exact (full z v a b).mpr ⟨hv,ha.2,hb.2⟩
      · intro h
        obtain ⟨hv,ea,eb⟩ := (full z v a b).mp h
        subst a
        subst b
        exact hS.stable c z i v v e e e e hv (co_leftId L hv hi) his
          ⟨⟨z,c,hv⟩,rfl,rfl⟩ ⟨⟨z,c,hv⟩,rfl,rfl⟩
    have hs' := stage_exact hs
    rw [equal] at hs'
    have eq := quad_unique T (by omega) hs' (stage_exact ht.2.1)
    exact eq.symm ▸ ht

theorem truth_classifier_pullback (S : Frame A) (X : Presheaf S) (e : A) {n : Nat} (hn : 3 ≤ n)
    {q : NRel A} (hq : NatLaw S.mem S.site X.data (OmegaP S.mem S.site e (n+1)) q) :
    PullPred q (ImagePred (TruthMap S.mem S.site e (n+1))) =
      fun c x => ReadPred S.mem S.site (n+1) q e c x e := by
  funext c x
  apply propext
  constructor
  · rintro ⟨s,hqs,y,ht⟩
    have ey : y=e := ht.1.2
    subst y
    obtain ⟨i,hi,h⟩ := (stage_truth_iff S.theory S.finite S.laws e hn (hq.typed c x s hqs).2).mp ht
    exact ⟨s,i,hqs,hi,h⟩
  · rintro ⟨s,i,hqs,hi,h⟩
    exact ⟨s,hqs,e,(stage_truth_iff S.theory S.finite S.laws e hn (hq.typed c x s hqs).2).mpr ⟨i,hi,h⟩⟩

end MLEST.MRPPT
