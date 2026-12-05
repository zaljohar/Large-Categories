import MLEST.MRPPT.FiniteProducts

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

theorem exp_transition_rep (T : Theory m) (finite : FirstFiniteSets m)
    {F G : PData A} {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hF : PRep m k F) (hG : PRep m k G) :
    NRep m (l + 2) (ExpTransition m C F G k l) := by
  obtain ⟨p, q, rfl⟩ := pread finite hF
  let F := readP m k p q
  obtain ⟨a, b, rfl⟩ := pread finite hG
  let G := readP m k a b
  let R : NRel A := fun c s t => ExpGood m C F k c s ∧
    StageFib m C F G k c s ∧ StageFib m C F G l c t ∧
    ∀ z v x y, Quad m (k + 1) s z v x y ↔ Quad m (l + 1) t z v x y
  have hR : ExpTransition m C F G k l = R := by
    funext c s t
    apply propext
    constructor
    · rintro ⟨hg, hs, ht, he⟩
      exact ⟨hg, hs, ht, fun z v x y => by rw [he]⟩
    · rintro ⟨hg, hs, ht, he⟩
      exact ⟨hg, hs, ht, funext fun z => funext fun v => funext fun x =>
        funext fun y => propext (he z v x y)⟩
  rw [hR]
  apply comprehend T (by omega)
  change DefAt m (l + 2) (fun p => ∃ c s t, Triple1 m c s t p ∧ R c s t)
  fo_def

theorem exp_transition_id (T : Theory m) {F G : PData A} {k : Nat} (hk : 2 ≤ k) :
    ExpTransition m C F G k k = IdN (ExpP m C F G k) := by
  funext c s t
  apply propext
  change (ExpGood m C F k c s ∧ Transition m C F G k k c s t) ↔
    (StageFib m C F G k c s ∧ ExpGood m C F k c s) ∧ t = s
  rw [transition_id T hk]
  exact ⟨fun ⟨h, hs, he⟩ => ⟨⟨hs, h⟩, he⟩, fun ⟨⟨hs, h⟩, he⟩ => ⟨h, hs, he⟩⟩

theorem exp_transition_comp (T : Theory m) (finite : FirstFiniteSets m)
    {F G : PData A} {k l p : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hlp : l ≤ p) :
    CompN (ExpTransition m C F G k l) (ExpTransition m C F G l p) =
      ExpTransition m C F G k p := by
  funext c s r
  apply propext
  constructor
  · rintro ⟨t, ⟨hg, hs, ht, he⟩, ⟨_, _, hr, he'⟩⟩
    exact ⟨hg, hs, hr, he.trans he'⟩
  · rintro ⟨hg, hs, hr, he⟩
    obtain ⟨t, ht, _⟩ := stage_raise T finite hk hkl hs
    have hg' : ExpGood m C F l c t := by
      unfold ExpGood
      rw [← ht.2.2]
      exact hg
    exact ⟨t, ⟨hg, ht⟩, hg', ht.2.1, hr, ht.2.2.symm.trans he⟩

theorem exp_transition_mono (T : Theory m) {F G : PData A} {k l : Nat}
    (hk : 2 ≤ k) {c s t r : A}
    (hs : ExpTransition m C F G k l c s r) (ht : ExpTransition m C F G k l c t r) : s = t :=
  transition_mono T hk hs.2 ht.2

theorem exponential_uncurry (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} {k : Nat} {q : NRel A}
    (hq : NatLaw m C X (ExpP m C F G k) q) :
    MapOf m (Evaluate m C k q) = UncurryN (ExpEval m C F G k) q m F := by
  funext c p b
  apply propext
  constructor
  · rintro ⟨x, a, hp, s, i, hs, hi, hr⟩
    have hsf := (hq.typed c x s hs).2
    have ha := ((stage_section L finite hsf.1).typed c i a b hr).2.1
    obtain ⟨t, ht⟩ := exists_pair finite s a
    exact ⟨t, ⟨x, a, s, a, hp, ht, hs, ha, rfl⟩,
      s, a, ht, s, i, ⟨hsf, rfl⟩, hi, hr⟩
  · rintro ⟨t, ⟨x, a, s, a', hp, ht, hs, _, ha⟩, s', a'', ht', r, i, ⟨_, he⟩, hi, hr⟩
    obtain ⟨h₁, h₂⟩ := pair_coordinates ht ht'
    subst s'
    subst a'
    subst a''
    subst r
    exact ⟨x, a, hp, s, i, hs, hi, hr⟩

theorem exp_eval_coherence (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F G : PData A} {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) :
    UncurryN (ExpEval m C F G l) (ExpTransition m C F G k l) m F = ExpEval m C F G k := by
  rw [← exponential_uncurry finite L (exp_transition_law T finite L hk hkl)]
  congr 1
  funext c s a b
  apply propext
  constructor
  · rintro ⟨t, i, ⟨hg, hs, ht, he⟩, hi, hq⟩
    exact ⟨s, i, ⟨⟨hs, hg⟩, rfl⟩, hi, by rw [he]; exact hq⟩
  · rintro ⟨r, i, ⟨⟨hs, hg⟩, he⟩, hi, hq⟩
    subst r
    obtain ⟨t, ht, _⟩ := stage_raise T finite hk hkl hs
    exact ⟨t, i, ⟨hg, ht⟩, hi, by rw [← ht.2.2]; exact hq⟩

structure ExpStageMap (m : Membership A) (C : CatFields A) (X F G : PData A) where
  k : Nat
  lower : 2 ≤ k
  map : NRel A
  laws : NatLaw m C X (ExpP m C F G k) map
  finiteRep : FinNRep m map

def ExpStageEq {X F G : PData A} (q r : ExpStageMap m C X F G) : Prop :=
  ∃ p, q.k ≤ p ∧ r.k ≤ p ∧
    CompN q.map (ExpTransition m C F G q.k p) = CompN r.map (ExpTransition m C F G r.k p)

theorem expStageEq_iff (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) (q r : ExpStageMap m C X F G) :
    ExpStageEq q r ↔ Evaluate m C q.k q.map = Evaluate m C r.k r.map :=
  (exp_common_stage T finite L HX q.lower r.lower q.laws r.laws).symm

def expStageSetoid (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) : Setoid (ExpStageMap m C X F G) where
  r := ExpStageEq
  iseqv := by
    refine ⟨fun q => (expStageEq_iff T finite L HX q q).mpr rfl, ?_, ?_⟩
    · intro q r h
      exact (expStageEq_iff T finite L HX r q).mpr ((expStageEq_iff T finite L HX q r).mp h).symm
    · intro q r s h h'
      exact (expStageEq_iff T finite L HX q s).mpr
        (((expStageEq_iff T finite L HX q r).mp h).trans ((expStageEq_iff T finite L HX r s).mp h'))

noncomputable def gradedExpEquiv (S : Frame A) (X F G : Presheaf S) :
    Quotient (expStageSetoid (F := F.data) (G := G.data) S.theory S.finite S.laws X.laws)
      ≃ PHom (prodPresheaf S X F) G := by
  let decode (q : ExpStageMap S.mem S.site X.data F.data G.data) :
      PHom (prodPresheaf S X F) G :=
    ⟨MapOf S.mem (Evaluate S.mem S.site q.k q.map),
      map_of_law S.theory S.laws
        (evaluate_law S.theory S.finite S.laws X.laws q.lower
          (forget_nat_target S.laws X.laws (stage_law S.theory S.finite S.laws _ _ q.lower)
            (exp_stable S.laws S.finite q.k) q.laws))
        (exp_evaluate_total S.laws X.laws q.laws),
      map_of_rep S.theory S.finite (evaluate_rep S.theory S.finite q.lower q.finiteRep)⟩
  let evaluate : Quotient (expStageSetoid S.theory S.finite S.laws X.laws) →
      PHom (prodPresheaf S X F) G := Quotient.lift decode (fun q r h => Subtype.ext
    (congrArg (MapOf S.mem) ((expStageEq_iff S.theory S.finite S.laws X.laws q r).mp h)))
  apply Equiv.ofBijective evaluate
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro q r h
    apply Quotient.sound
    apply (expStageEq_iff S.theory S.finite S.laws X.laws q r).mpr
    have he := congrArg (FamilyOf S.mem) (congrArg Subtype.val h)
    exact (family_map S.finite _).symm.trans (he.trans (family_map S.finite _))
  · intro h
    obtain ⟨k, hk, q, hq, hrep, he, _⟩ :=
      graded_exponential S.theory S.finite S.laws X.laws X.finiteRep F.finiteRep G.finiteRep
        h.property.1 h.property.2
    refine ⟨Quotient.mk _ ⟨k, hk, q, hq, hrep⟩, Subtype.ext ?_⟩
    change MapOf S.mem (Evaluate S.mem S.site k q) = h.val
    rw [he]
    exact map_family S.theory h.property.1

end MLEST.MRPPT
