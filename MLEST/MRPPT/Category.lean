import MLEST.MRPPT.Quotients
import Mathlib.CategoryTheory.Category.Basic

/-! The external category of all finite-membership represented presheaves.
Its objects are semantic readouts with exact finite representation witnesses.
The hom equality is equality of actions, not equality of particular codes. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

theorem idN_rep (T : Theory m) (finite : FirstFiniteSets m) {F : PData A}
    (hF : FinPRep m F) : FinNRep m (IdN F) := by
  obtain ⟨k,hk,hF'⟩ := hF
  obtain ⟨p,q,rfl⟩ := pread finite hF'
  refine ⟨k+1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (k+1) (fun z => ∃ c x y, Triple1 m c x y z ∧ IdN (readP m k p q) c x y)
    fo_def)

theorem compN_rep (T : Theory m) (finite : FirstFiniteSets m) {s t : NRel A}
    (hs : FinNRep m s) (ht : FinNRep m t) : FinNRep m (CompN s t) := by
  obtain ⟨k,hk,hs'⟩ := hs
  obtain ⟨l,hl,ht'⟩ := ht
  obtain ⟨p,rfl⟩ := nread finite hs'
  obtain ⟨q,rfl⟩ := nread finite ht'
  refine ⟨max k l+1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (max k l+1) (fun z => ∃ c x y, Triple1 m c x y z ∧ CompN (Ter m k p) (Ter m l q) c x y)
    fo_def)

theorem idN_comp {F G : PData A} {t : NRel A} (ht : NatLaw m C F G t) : CompN (IdN F) t=t := by
  funext c x y; apply propext
  constructor
  · rintro ⟨z,⟨_,rfl⟩,h⟩; exact h
  · intro h; exact ⟨x,⟨(ht.typed c x y h).1,rfl⟩,h⟩

theorem comp_idN {F G : PData A} {t : NRel A} (ht : NatLaw m C F G t) : CompN t (IdN G)=t := by
  funext c x y; apply propext
  constructor
  · rintro ⟨z,h,_,rfl⟩; exact h
  · intro h; exact ⟨y,h,(ht.typed c x y h).2,rfl⟩

structure Frame (A : Type) where
  mem : Membership A
  site : CatFields A
  theory : Theory mem
  finite : FirstFiniteSets mem
  laws : CatLaws mem site

structure Presheaf (S : Frame A) where
  data : PData A
  laws : PshLaw S.mem S.site data
  finiteRep : FinPRep S.mem data

def PHom {S : Frame A} (X Y : Presheaf S) :=
  {t : NRel A // NatLaw S.mem S.site X.data Y.data t ∧ FinNRep S.mem t}

noncomputable def presheafCategory (S : Frame A) : CategoryTheory.Category (Presheaf S) where
  Hom := PHom
  id X := ⟨IdN X.data,idN_law S.laws X.laws,idN_rep S.theory S.finite X.finiteRep⟩
  comp {X Y Z} s t := ⟨CompN s.val t.val,compN_law S.laws X.laws Y.laws Z.laws s.property.1 t.property.1,
    compN_rep S.theory S.finite s.property.2 t.property.2⟩
  id_comp := by
    intro X Y t; apply Subtype.ext; exact idN_comp t.property.1
  comp_id := by
    intro X Y t; apply Subtype.ext; exact comp_idN t.property.1
  assoc := by
    intro X Y Z W s t r; apply Subtype.ext; exact compN_assoc s.val t.val r.val

/-- The actual filtered hom-set. A pair consists of a finite stage and a
finitely represented map to that stage. -/
structure StageMap (m : Membership A) (C : CatFields A) (X F G : PData A) where
  k : Nat
  lower : 2≤k
  map : NRel A
  laws : NatLaw m C X (Stage m C F G k) map
  finiteRep : FinNRep m map

/-- Common-stage equality is the direct-limit relation. The theorem
common_stage_iff identifies it with equality of evaluated actions. -/
def StageEq {X F G : PData A} (q r : StageMap m C X F G) : Prop :=
  ∃ p, q.k≤p ∧ r.k≤p ∧
    CompN q.map (Transition m C F G q.k p)=CompN r.map (Transition m C F G r.k p)

theorem stageEq_iff (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) (q r : StageMap m C X F G) :
    StageEq q r ↔ Evaluate m C q.k q.map=Evaluate m C r.k r.map :=
  (common_stage_iff T finite L HX q.lower r.lower q.laws r.laws).symm

def stageSetoid (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) : Setoid (StageMap m C X F G) where
  r := StageEq
  iseqv := by
    constructor
    · intro q; exact (stageEq_iff T finite L HX q q).mpr rfl
    · intro q r h; exact (stageEq_iff T finite L HX r q).mpr ((stageEq_iff T finite L HX q r).mp h).symm
    · intro q r s h h'; exact (stageEq_iff T finite L HX q s).mpr
        (((stageEq_iff T finite L HX q r).mp h).trans ((stageEq_iff T finite L HX r s).mp h'))

abbrev StableFamily (m : Membership A) (C : CatFields A) (X F G : PData A) :=
  {R : R4 A // FamilyLaw m C X F G R ∧ FinRRep m R}

/-- The graded relation classifier is a genuine bijection, using the
actual common-stage quotient, rather than just a pointwise existence claim. -/
noncomputable def gradedFamilyEquiv (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X)
    (hX : FinPRep m X) (hF : FinPRep m F) (hG : FinPRep m G) :
    Quotient (stageSetoid T finite L (F := F) (G := G) HX) ≃ StableFamily m C X F G := by
  let ev : Quotient (stageSetoid T finite L (F := F) (G := G) HX) → StableFamily m C X F G :=
    Quotient.lift (fun q => ⟨Evaluate m C q.k q.map,
      evaluate_law T finite L HX q.lower q.laws,evaluate_rep T finite q.lower q.finiteRep⟩)
      (fun q r h => Subtype.ext ((stageEq_iff T finite L HX q r).mp h))
  apply Equiv.ofBijective ev
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro q r h
    apply Quotient.sound
    exact (stageEq_iff T finite L HX q r).mpr (congrArg Subtype.val h)
  · intro R
    obtain ⟨k,hk,q,hq,hqr,he,_⟩ := graded_classification T finite L HX hX hF hG R.property.1 R.property.2
    refine ⟨Quotient.mk _ ⟨k,hk,q,hq,hqr⟩,?_⟩
    exact Subtype.ext he

end MLEST.MRPPT
