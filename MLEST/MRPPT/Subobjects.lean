import MLEST.MRPPT.Images

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {S : Frame A}

def LiftAlong (s t : NRel A) : NRel A :=
  fun c x y => ∃ z, s c x z ∧ t c y z

theorem liftAlong_rep (T : Theory m) (finite : FirstFiniteSets m)
    {s t : NRel A} (hs : FinNRep m s) (ht : FinNRep m t) : FinNRep m (LiftAlong s t) := by
  obtain ⟨i, hi, hs⟩ := hs
  obtain ⟨j, hj, ht⟩ := ht
  obtain ⟨p, rfl⟩ := nread finite hs
  obtain ⟨q, rfl⟩ := nread finite ht
  have h : DefAt m (max i j + 1) (fun z => ∃ c x y, Triple1 m c x y z ∧
    LiftAlong (Ter m i p) (Ter m j q) c x y) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

theorem factor_through_mono {X Y F : Presheaf S} (s : PHom X F) (t : PHom Y F)
    (ht : LeftCancellable t) :
    PredLe (ImagePred s.val) (ImagePred t.val) ↔
      ∃ u : PHom X Y, CompN u.val t.val = s.val := by
  have ht' := (mono_iff_pointwise t).mp ht
  constructor
  · intro h
    let u : PHom X Y := ⟨LiftAlong s.val t.val, by
      constructor
      · rintro c x y ⟨z, hs, ht⟩
        exact ⟨(s.property.1.typed c x z hs).1, (t.property.1.typed c y z ht).1⟩
      · intro c x hx
        obtain ⟨z, hs, _⟩ := s.property.1.total c x hx
        obtain ⟨y, hy⟩ := h c z ⟨x, hs⟩
        refine ⟨y, ⟨z, hs, hy⟩, ?_⟩
        rintro y' ⟨z', hs', hy'⟩
        have hz := nat_unique s.property.1 hs' hs
        subst z'
        exact ht' c y' y z hy' hy
      · rintro c d v x x' y y' hv hx ⟨z, hs, hty⟩ hy
        obtain ⟨z', hz, _⟩ := F.laws.total c d v z hv (s.property.1.typed d x z hs).2
        exact ⟨z', s.property.1.natural c d v x x' z z' hv hx hs hz,
          t.property.1.natural c d v y y' z z' hv hy hty hz⟩,
      liftAlong_rep S.theory S.finite s.property.2 t.property.2⟩
    refine ⟨u, ?_⟩
    funext c x z
    apply propext
    constructor
    · rintro ⟨y, ⟨w, hs, hy⟩, hz⟩
      exact nat_unique t.property.1 hy hz ▸ hs
    · intro hs
      obtain ⟨y, hy⟩ := h c z ⟨x, hs⟩
      exact ⟨y, ⟨z, hs, hy⟩, hy⟩
  · rintro ⟨u, hu⟩ c z ⟨x, hs⟩
    have h : CompN u.val t.val c x z := hu.symm ▸ hs
    obtain ⟨y, _, hy⟩ := h
    exact ⟨y, hy⟩

structure SubMono (F : Presheaf S) where
  source : Presheaf S
  arrow : PHom source F
  mono : LeftCancellable arrow

def SubMonoEq {F : Presheaf S} (p q : SubMono F) : Prop :=
  (∃ u : PHom p.source q.source, CompN u.val q.arrow.val = p.arrow.val) ∧
    (∃ v : PHom q.source p.source, CompN v.val p.arrow.val = q.arrow.val)

theorem subMonoEq_iff {F : Presheaf S} (p q : SubMono F) :
    SubMonoEq p q ↔ ImagePred p.arrow.val = ImagePred q.arrow.val := by
  constructor
  · rintro ⟨h₁, h₂⟩
    funext c x
    exact propext ⟨(factor_through_mono p.arrow q.arrow q.mono).mpr h₁ c x,
      (factor_through_mono q.arrow p.arrow p.mono).mpr h₂ c x⟩
  · intro h
    exact ⟨(factor_through_mono p.arrow q.arrow q.mono).mp (fun c x hx => h ▸ hx),
      (factor_through_mono q.arrow p.arrow p.mono).mp (fun c x hx => h.symm ▸ hx)⟩

def subMonoSetoid (F : Presheaf S) : Setoid (SubMono F) where
  r := SubMonoEq
  iseqv := ⟨fun p => (subMonoEq_iff p p).mpr rfl,
    fun {p q} h => (subMonoEq_iff q p).mpr ((subMonoEq_iff p q).mp h).symm,
    fun {p q r} h h' => (subMonoEq_iff p r).mpr
      (((subMonoEq_iff p q).mp h).trans ((subMonoEq_iff q r).mp h'))⟩

def RepresentedSubobject (F : Presheaf S) := Quotient (subMonoSetoid F)

noncomputable def subobjectPredicateEquiv (F : Presheaf S) :
    RepresentedSubobject F ≃ PredicateOn S.mem S.site F.data := by
  let image : RepresentedSubobject F → PredicateOn S.mem S.site F.data :=
    Quotient.lift (fun p => imagePredicate p.arrow)
      (fun p q h => Subtype.ext ((subMonoEq_iff p q).mp h))
  apply Equiv.ofBijective image
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q h
    exact Quotient.sound ((subMonoEq_iff p q).mpr (congrArg Subtype.val h))
  · intro U
    let p : SubMono F := ⟨subPresheaf S F U, subInclusion S F U, (mono_iff_pointwise _).mpr (by
      rintro c x x' y ⟨_, h⟩ ⟨_, h'⟩
      exact h.symm.trans h')⟩
    refine ⟨Quotient.mk _ p, Subtype.ext ?_⟩
    funext c x
    apply propext
    change (∃ y, (F.data.fib c y ∧ U.val c y) ∧ x = y) ↔ U.val c x
    constructor
    · rintro ⟨y, ⟨_, hy⟩, he⟩
      subst y
      exact hy
    · intro hx
      exact ⟨x, ⟨U.property.1.typed c x hx, hx⟩, rfl⟩

noncomputable def gradedPowerSubobjectEquiv (S : Frame A) (X F : Presheaf S) (e : A) :
    Quotient (stageSetoid (F := F.data) (G := OneP S.mem S.site e)
      S.theory S.finite S.laws X.laws) ≃ RepresentedSubobject (prodPresheaf S X F) :=
  (gradedPowerPredicateEquiv S X F e).trans (subobjectPredicateEquiv (prodPresheaf S X F)).symm

def PredicateWithOne (R : Pred A) (e : A) : NRel A :=
  fun c x a => R c x ∧ a = e

theorem predicateWithOne_rep (T : Theory m) (finite : FirstFiniteSets m)
    {R : Pred A} (hR : FinPredRep m R) (e : A) : FinNRep m (PredicateWithOne R e) := by
  obtain ⟨k, hk, hR⟩ := hR
  obtain ⟨p, rfl⟩ := pred_read finite hR
  have h : DefAt m (k + 1) (fun z => ∃ c x a, Triple1 m c x a z ∧
    PredicateWithOne (Bin m k p) e c x a) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

theorem predicateAtOne_rep (T : Theory m) (finite : FirstFiniteSets m)
    {R : NRel A} (hR : FinNRep m R) (e : A) : FinPredRep m (fun c x => R c x e) := by
  obtain ⟨k, hk, hR⟩ := hR
  obtain ⟨p, rfl⟩ := nread finite hR
  have h : DefAt m (k + 1) (fun z => ∃ c x, Pair1 m c x z ∧ Ter m k p c x e) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

def predicateOneEquiv (X : Presheaf S) (e : A) :
    PredFamilies S.mem S.site X.data (OneP S.mem S.site e) ≃
      PredicateOn S.mem S.site X.data where
  toFun R := ⟨fun c x => R.val c x e,
    ⟨fun c x h => (R.property.1.1 c x e h).1,
      fun c d u x x' hu hx h => R.property.1.2 c d u x e x' e hu h hx ⟨⟨c, d, hu⟩, rfl, rfl⟩⟩,
    predicateAtOne_rep S.theory S.finite R.property.2 e⟩
  invFun R := ⟨PredicateWithOne R.val e, by
    constructor
    · rintro c x a ⟨hx, ha⟩
      have h := R.property.1.typed c x hx
      exact ⟨h, X.laws.typedFib c x h, ha⟩
    · rintro c d u x a x' a' hu ⟨hx, _⟩ hxx' haa'
      exact ⟨R.property.1.stable c d u x x' hu hxx' hx, haa'.2.2⟩,
    predicateWithOne_rep S.theory S.finite R.property.2 e⟩
  left_inv R := by
    apply Subtype.ext
    funext c x a
    apply propext
    change (R.val c x e ∧ a = e) ↔ R.val c x a
    constructor
    · rintro ⟨h, he⟩
      subst a
      exact h
    · intro h
      have he : a = e := (R.property.1.1 c x a h).2.2
      subst a
      exact ⟨h, rfl⟩
  right_inv R := by
    apply Subtype.ext
    funext c x
    exact propext ⟨And.left, fun h => ⟨h, rfl⟩⟩

noncomputable def gradedTruthSubobjectEquiv (S : Frame A) (X : Presheaf S) (e : A) :
    Quotient (stageSetoid (F := OneP S.mem S.site e) (G := OneP S.mem S.site e)
      S.theory S.finite S.laws X.laws) ≃ RepresentedSubobject X :=
  (gradedFamilyEquiv S.theory S.finite S.laws X.laws X.finiteRep
    ⟨3, by decide, one_rep S.theory e⟩ ⟨3, by decide, one_rep S.theory e⟩).trans
    ((singletonFamilyEquiv S.theory S.finite X.laws e).trans
      ((predicateOneEquiv X e).trans (subobjectPredicateEquiv X).symm))

end MLEST.MRPPT
