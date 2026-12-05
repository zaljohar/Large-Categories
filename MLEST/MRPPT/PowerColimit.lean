import MLEST.MRPPT.PredicateLogic
import MLEST.MRPPT.FiniteProducts

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

def ProductPred (m : Membership A) (S : NRel A) : Pred A :=
  fun c p => ∃ x a, Pair1 m x a p ∧ S c x a

def AcrossProduct (m : Membership A) (S : Pred A) : NRel A :=
  fun c x a => ∃ p, Pair1 m x a p ∧ S c p

theorem product_pred_across (T : Theory m) {X F : PData A} {S : Pred A}
    (hS : PredLaw m C (ProdP m X F) S) :
    ProductPred m (AcrossProduct m S) = S := by
  funext c p
  apply propext
  constructor
  · rintro ⟨x, a, hp, q, hq, h⟩
    exact pair_code_unique T.ext1 hq hp ▸ h
  · intro h
    obtain ⟨x, a, hp, _, _⟩ := hS.typed c p h
    exact ⟨x, a, hp, p, hp, h⟩

theorem across_product_pred (finite : FirstFiniteSets m) (S : NRel A) :
    AcrossProduct m (ProductPred m S) = S := by
  funext c x a
  apply propext
  constructor
  · rintro ⟨p, hp, x', a', hp', h⟩
    obtain ⟨rfl, rfl⟩ := pair_coordinates hp' hp
    exact h
  · intro h
    obtain ⟨p, hp⟩ := exists_pair finite x a
    exact ⟨p, hp, x, a, hp, h⟩

theorem product_pred_law {X F : PData A} {S : NRel A}
    (hS : PredFamily m C X F S) : PredLaw m C (ProdP m X F) (ProductPred m S) := by
  constructor
  · rintro c p ⟨x, a, hp, h⟩
    exact ⟨x, a, hp, hS.1 c x a h⟩
  · rintro c d u p q hu ⟨x, a, y, b, hp, hq, hx, ha⟩ ⟨x', a', hp', h⟩
    obtain ⟨hx', ha'⟩ := pair_coordinates hp' hp
    subst x'
    subst a'
    exact ⟨y, b, hq, hS.2 c d u x a y b hu h hx ha⟩

theorem across_product_law (finite : FirstFiniteSets m) {X F : PData A} {S : Pred A}
    (hS : PredLaw m C (ProdP m X F) S) : PredFamily m C X F (AcrossProduct m S) := by
  constructor
  · rintro c x a ⟨p, hp, h⟩
    obtain ⟨x', a', hp', hx, ha⟩ := hS.typed c p h
    obtain ⟨rfl, rfl⟩ := pair_coordinates hp' hp
    exact ⟨hx, ha⟩
  · rintro c d u x a y b hu ⟨p, hp, h⟩ hx ha
    obtain ⟨q, hq⟩ := exists_pair finite y b
    exact ⟨q, hq, hS.stable c d u p q hu ⟨x, a, y, b, hp, hq, hx, ha⟩ h⟩

theorem product_pred_rep (T : Theory m) (finite : FirstFiniteSets m)
    {S : NRel A} (hS : FinNRep m S) : FinPredRep m (ProductPred m S) := by
  obtain ⟨k, hk, hS⟩ := hS
  obtain ⟨p, rfl⟩ := nread finite hS
  have h : DefAt m (k + 1) (fun z => ∃ c x, Pair1 m c x z ∧
      ProductPred m (Ter m k p) c x) := by fo_def
  exact ⟨k + 1, by omega, comprehend T (by omega) h⟩

theorem across_product_rep (T : Theory m) (finite : FirstFiniteSets m)
    {S : Pred A} (hS : FinPredRep m S) : FinNRep m (AcrossProduct m S) := by
  obtain ⟨k, hk, hS⟩ := hS
  obtain ⟨p, rfl⟩ := pred_read finite hS
  have h : DefAt m (k + 1) (fun z => ∃ c x a, Triple1 m c x a z ∧
      AcrossProduct m (Bin m k p) c x a) := by fo_def
  exact ⟨k + 1, by omega, comprehend T (by omega) h⟩

def PredicateOn (m : Membership A) (C : CatFields A) (F : PData A) :=
  {S : Pred A // PredLaw m C F S ∧ FinPredRep m S}

def PredFamilies (m : Membership A) (C : CatFields A) (X F : PData A) :=
  {S : NRel A // PredFamily m C X F S ∧ FinNRep m S}

def productPredEquiv (T : Theory m) (finite : FirstFiniteSets m) (X F : PData A) :
    PredFamilies m C X F ≃ PredicateOn m C (ProdP m X F) where
  toFun S := ⟨ProductPred m S.val, product_pred_law S.property.1,
    product_pred_rep T finite S.property.2⟩
  invFun S := ⟨AcrossProduct m S.val, across_product_law finite S.property.1,
    across_product_rep T finite S.property.2⟩
  left_inv S := Subtype.ext (across_product_pred finite S.val)
  right_inv S := Subtype.ext (product_pred_across T S.property.1)

theorem readSingleton_law {X F : PData A} {e : A} {R : R4 A}
    (hR : FamilyLaw m C X F (OneP m C e) R) : PredFamily m C X F (fun c x a => R c x a e) := by
  constructor
  · intro c x a h
    obtain ⟨hx, ha, _⟩ := hR.typed c x a e h
    exact ⟨hx, ha⟩
  · intro c d u x a x' a' hu h hx ha
    exact hR.stable c d u x a e x' a' e hu h hx ha ⟨⟨c, d, hu⟩, rfl, rfl⟩

theorem readSingleton_rep (T : Theory m) (finite : FirstFiniteSets m)
    {R : R4 A} (hR : FinRRep m R) (e : A) : FinNRep m (fun c x a => R c x a e) := by
  obtain ⟨k, hk, p, hp⟩ := hR
  rw [← quad_read_eq finite hp]
  have h : DefAt m (k + 1) (fun z => ∃ c x a, Triple1 m c x a z ∧ Quad m k p c x a e) := by
    fo_def
  exact ⟨k + 1, by omega, comprehend T (by omega) h⟩

def singletonFamilyEquiv (T : Theory m) (finite : FirstFiniteSets m)
    {X F : PData A} (HX : PshLaw m C X) (e : A) :
    StableFamily m C X F (OneP m C e) ≃ PredFamilies m C X F where
  toFun R := ⟨fun c x a => R.val c x a e, readSingleton_law R.property.1,
    readSingleton_rep T finite R.property.2 e⟩
  invFun S := ⟨PredAsRel S.val e, pred_family_law HX S.property.1 e,
    pred_family_rep T finite S.property.2 e⟩
  left_inv R := by
    apply Subtype.ext
    funext c x a b
    apply propext
    change (R.val c x a e ∧ b = e) ↔ R.val c x a b
    constructor
    · rintro ⟨hr, hb⟩
      subst b
      exact hr
    · intro hr
      have hb := (R.property.1.typed c x a b hr).2.2.2
      change b = e at hb
      subst b
      exact ⟨hr, rfl⟩
  right_inv S := by
    apply Subtype.ext
    funext c x a
    exact propext ⟨And.left, fun h => ⟨h, rfl⟩⟩

noncomputable def gradedPowerPredicateEquiv (S : Frame A) (X F : Presheaf S) (e : A) :
    Quotient (stageSetoid (F := F.data) (G := OneP S.mem S.site e)
      S.theory S.finite S.laws X.laws) ≃ PredicateOn S.mem S.site (ProdP S.mem X.data F.data) :=
  (gradedFamilyEquiv S.theory S.finite S.laws X.laws X.finiteRep F.finiteRep
    ⟨3, by decide, one_rep S.theory e⟩).trans
    ((singletonFamilyEquiv S.theory S.finite X.laws e).trans
      (productPredEquiv S.theory S.finite X.data F.data))

def PowerMember (m : Membership A) (C : CatFields A)
    (F : PData A) (e : A) (k : Nat) : Pred A :=
  ProductPred m (ReadPred m C k (IdN (PowerP m C F e k)) e)

theorem power_member_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    (F : PData A) (e : A) {k : Nat} (hk : 2 ≤ k) :
    PredLaw m C (ProdP m (PowerP m C F e k) F) (PowerMember m C F e k) := by
  have hP := stage_law T finite L F (OneP m C e) hk
  exact product_pred_law (readSingleton_law
    (evaluate_law T finite L hP hk (idN_law L hP)))

theorem power_member_rep (T : Theory m) (finite : FirstFiniteSets m)
    {F : PData A} (e : A) {k : Nat} (hk : 2 ≤ k) (hF : PRep m k F)
    (hOne : PRep m k (OneP m C e)) : FinPredRep m (PowerMember m C F e k) := by
  have hP := stage_rep (C := C) T finite hk hF hOne
  have hId := idN_rep T finite ⟨k + 2, by omega, hP⟩
  exact product_pred_rep T finite (readSingleton_rep T finite (evaluate_rep T finite hk hId) e)

theorem power_member_pullback (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F : PData A} {e : A} {k : Nat} {q : NRel A}
    (hq : NatLaw m C X (PowerP m C F e k) q) :
    PullPred (TensorN m q (IdN F)) (PowerMember m C F e k) =
      ProductPred m (ReadPred m C k q e) := by
  funext c p
  apply propext
  constructor
  · rintro ⟨p', ⟨x, a, s, a', hp, hp', hq', _, ha⟩, s', a'', hp'', t, i, ⟨_, ht⟩, hi, hr⟩
    obtain ⟨hs, haa⟩ := pair_coordinates hp'' hp'
    subst s'
    subst a''
    subst a'
    subst t
    exact ⟨x, a, hp, s, i, hq', hi, hr⟩
  · rintro ⟨x, a, hp, s, i, hq', hi, hr⟩
    have hs := (hq.typed c x s hq').2
    have ha := ((stage_section L finite hs).typed c i a e hr).2.1
    obtain ⟨p', hp'⟩ := exists_pair finite s a
    exact ⟨p', ⟨x, a, s, a, hp, hp', hq', ha, rfl⟩,
      s, a, hp', s, i, ⟨hs, rfl⟩, hi, hr⟩

def OmegaP (m : Membership A) (C : CatFields A) (e : A) (k : Nat) : PData A :=
  PowerP m C (OneP m C e) e k

def TrueFamily (m : Membership A) (C : CatFields A) (e : A) : R4 A :=
  fun c x a b => (OneP m C e).fib c x ∧ (OneP m C e).fib c a ∧ (OneP m C e).fib c b

theorem true_family_law (L : CatLaws m C) (e : A) :
    FamilyLaw m C (OneP m C e) (OneP m C e) (OneP m C e) (TrueFamily m C e) := by
  constructor
  · exact fun _ _ _ _ h => h
  · intro c d u x a b x' a' b' hu _ hx ha hb
    have hOne := one_law L e
    exact ⟨(act_output L hOne hu hx).2, (act_output L hOne hu ha).2,
      (act_output L hOne hu hb).2⟩

theorem true_family_rep (T : Theory m) (e : A) : ∃ r, ExactQuad m 3 r (TrueFamily m C e) := by
  have h : DefAt m 3 (fun z => ∃ c x a b, Quad1 m c x a b z ∧ TrueFamily m C e c x a b) := by
    fo_def
  exact comprehend T (by decide) h

def TruthMap (m : Membership A) (C : CatFields A) (e : A) (k : Nat) : NRel A :=
  Classify m C (OneP m C e) (OneP m C e) (OneP m C e) (TrueFamily m C e) k

theorem truth_map_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    (e : A) {n : Nat} (hn : 3 ≤ n) :
    NatLaw m C (OneP m C e) (OmegaP m C e (n + 1)) (TruthMap m C e (n + 1)) :=
  classify_law T finite L (one_law L e) (true_family_law L e) (by omega)
    (p_raise T (by decide : 2 ≤ 3) hn (one_rep T e))
    (r_raise T (by decide : 2 ≤ 3) hn (true_family_rep T e))

theorem truth_map_rep (T : Theory m) (finite : FirstFiniteSets m)
    (e : A) {n : Nat} (hn : 3 ≤ n) : NRep m (n + 3) (TruthMap m C e (n + 1)) := by
  have hOne := p_raise T (by decide : 2 ≤ 3) hn (one_rep (C := C) T e)
  exact classify_rep T finite (by omega) hOne hOne hOne
    (r_raise T (by decide : 2 ≤ 3) hn (true_family_rep T e))

theorem truth_map_coherence (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    (e : A) {n p : Nat} (hn : 3 ≤ n) (hnp : n ≤ p) :
    CompN (TruthMap m C e (n + 1))
      (Transition m C (OneP m C e) (OneP m C e) (n + 1) (p + 1)) =
      TruthMap m C e (p + 1) := by
  have hp : 3 ≤ p := hn.trans hnp
  have hq := truth_map_law T finite L e hn
  have hr := truth_map_law T finite L e hp
  have hOne := one_law L e
  have hn' : 2 ≤ n + 1 := by omega
  have hp' : 2 ≤ p + 1 := by omega
  have hnp' : n + 1 ≤ p + 1 := by omega
  have hN := stage_law T finite L (OneP m C e) (OneP m C e) hn'
  have hP := stage_law T finite L (OneP m C e) (OneP m C e) hp'
  have ht := transition_law (F := OneP m C e) (G := OneP m C e) T finite L hn' hnp'
  apply evaluation_determines T finite L hOne hp' (compN_law L hOne hN hP hq ht) hr
  rw [evaluate_transition T finite hn' hnp' hq]
  exact (evaluate_classify finite L hOne (true_family_law L e) hq).trans
    (evaluate_classify finite L hOne (true_family_law L e) hr).symm

end MLEST.MRPPT
