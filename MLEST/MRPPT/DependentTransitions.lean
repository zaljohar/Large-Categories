import MLEST.MRPPT.Dependent

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

def DepTransition (m : Membership A) (C : CatFields A) (B F D : PData A)
    (f g : NRel A) (k l : Nat) : NRel A :=
  fun c p q => (DepP m C B F D f g k).fib c p ∧ ∃ b s t,
    Pair1 m b s p ∧ Pair1 m b t q ∧ Transition m C F D k l c s t

theorem dep_transition_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {B F D : PData A} (HB : PshLaw m C B) {f g : NRel A}
    {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) :
    NatLaw m C (DepP m C B F D f g k) (DepP m C B F D f g l)
      (DepTransition m C B F D f g k l) := by
  constructor
  · rintro c p q ⟨hp, b, s, t, hps, hqt, hst⟩
    refine ⟨hp, ?_⟩
    obtain ⟨⟨b', s', hp', hb, _⟩, b'', s'', hp'', hg⟩ := hp
    obtain ⟨eb, es⟩ := pair_coordinates hp' hps
    subst b'
    subst s'
    obtain ⟨eb, es⟩ := pair_coordinates hp'' hps
    subst b''
    subst s''
    have hg' : DepGood m C B F f g l c b t := by
      unfold DepGood
      rw [← hst.2.2]
      exact hg
    exact ⟨⟨b, t, hqt, hb, hst.2.1⟩, b, t, hqt, hg'⟩
  · intro c p hp
    obtain ⟨b, s, hps, _, hs⟩ := hp.1
    obtain ⟨t, hst, _⟩ := stage_raise T finite hk hkl hs
    obtain ⟨q, hqt⟩ := exists_pair finite b t
    refine ⟨q, ⟨hp, b, s, t, hps, hqt, hst⟩, ?_⟩
    rintro q' ⟨_, b', s', t', hps', hqt', hst'⟩
    obtain ⟨eb, es⟩ := pair_coordinates hps' hps
    subst b'
    subst s'
    have et := nat_unique (transition_law T finite L hk hkl) hst' hst
    subst t'
    exact pair_code_unique T.ext1 hqt' hqt
  · rintro c d u p p' q q' hu hp ⟨_, b, s, t, hps, hqt, hst⟩ hq
    obtain ⟨bp, sp, b', s', hps', hpp', hb, hs⟩ := hp.1
    obtain ⟨bq, tq, b'', t', hqt', hqq', hb', ht⟩ := hq.1
    obtain ⟨ebp, esp⟩ := pair_coordinates hps' hps
    obtain ⟨ebq, etq⟩ := pair_coordinates hqt' hqt
    subst bp
    subst sp
    subst bq
    subst tq
    have hb'' := act_unique HB hb hb'
    subst b''
    have hs' := (transition_law T finite L hk hkl).natural c d u s s' t t' hu hs hst ht
    obtain ⟨a, z, hu', _, hgood⟩ := hp.2
    obtain ⟨ha, hz⟩ := hom_ends L hu' hu
    subst a
    subst z
    exact ⟨⟨⟨b', s', hpp', (act_output L HB hu hb).2, hs'.1⟩, hgood⟩, b', s', t', hpp', hqq', hs'⟩

theorem dep_transition_rep (T : Theory m) (finite : FirstFiniteSets m)
    {B F D : PData A} {f g : NRel A} {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hB : PRep m k B) (hF : PRep m k F) (hD : PRep m k D)
    (hf : NRep m k f) (hg : NRep m k g) :
    NRep m (l + 2) (DepTransition m C B F D f g k l) := by
  obtain ⟨bp, bq, rfl⟩ := pread finite hB
  obtain ⟨fp, fq, rfl⟩ := pread finite hF
  obtain ⟨dp, dq, rfl⟩ := pread finite hD
  obtain ⟨a, rfl⟩ := nread finite hf
  obtain ⟨b, rfl⟩ := nread finite hg
  let B := readP m k bp bq
  let F := readP m k fp fq
  let D := readP m k dp dq
  let f := Ter m k a
  let g := Ter m k b
  let R : NRel A := fun c p q => (DepP m C B F D f g k).fib c p ∧ ∃ v s t,
    Pair1 m v s p ∧ Pair1 m v t q ∧ StageFib m C F D k c s ∧ StageFib m C F D l c t ∧
    ∀ z u x y, Quad m (k + 1) s z u x y ↔ Quad m (l + 1) t z u x y
  have hR : DepTransition m C B F D f g k l = R := by
    funext c p q
    apply propext
    constructor
    · rintro ⟨hp, v, s, t, hps, hqt, hs, ht, he⟩
      exact ⟨hp, v, s, t, hps, hqt, hs, ht, fun z u x y => by rw [he]⟩
    · rintro ⟨hp, v, s, t, hps, hqt, hs, ht, he⟩
      exact ⟨hp, v, s, t, hps, hqt, hs, ht, funext fun z => funext fun u => funext fun x =>
        funext fun y => propext (he z u x y)⟩
  rw [hR]
  apply comprehend T (by omega)
  change DefAt m (l + 2) (fun p => ∃ c s t, Triple1 m c s t p ∧ R c s t)
  fo_def

theorem dep_transition_base (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HB : PshLaw m C B) {f g q : NRel A}
    {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hq : NatLaw m C X (DepP m C B F D f g k) q) :
    DepBase m (CompN q (DepTransition m C B F D f g k l)) = DepBase m q := by
  have ht := dep_transition_law (F := F) (D := D) (f := f) (g := g) T finite L HB hk hkl
  funext c x b
  apply propext
  constructor
  · rintro ⟨p', z, ⟨p, hqp, _, b', s, t, hps, hpt, _⟩, hpz⟩
    have eb := (pair_coordinates hpt hpz).1
    subst b'
    exact ⟨p, s, hqp, hps⟩
  · rintro ⟨p, s, hqp, hps⟩
    obtain ⟨p', hp', _⟩ := ht.total c p (hq.typed c x p hqp).2
    have htrans := hp'
    obtain ⟨_, b', s', t, hps', hpt, _⟩ := hp'
    have eb := (pair_coordinates hps' hps).1
    subst b'
    exact ⟨p', t, ⟨p, hqp, htrans⟩, hpt⟩

theorem dep_transition_eval (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HB : PshLaw m C B) {f g q : NRel A}
    {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
    (hq : NatLaw m C X (DepP m C B F D f g k) q) :
    DepEval m C l (CompN q (DepTransition m C B F D f g k l)) = DepEval m C k q := by
  have ht := dep_transition_law (F := F) (D := D) (f := f) (g := g) T finite L HB hk hkl
  funext c x a y
  apply propext
  constructor
  · rintro ⟨s', i, ⟨p', b, ⟨p, hqp, _, v, s, t, hps, hpt, _, _, he⟩, hp'⟩, hi, hr⟩
    have et := (pair_coordinates hpt hp').2
    subst t
    exact ⟨s, i, ⟨p, v, hqp, hps⟩, hi, by rw [he]; exact hr⟩
  · rintro ⟨s, i, ⟨p, v, hqp, hps⟩, hi, hr⟩
    obtain ⟨p', hp', _⟩ := ht.total c p (hq.typed c x p hqp).2
    have htrans := hp'
    obtain ⟨_, v', s', t, hps', hpt, _, _, he⟩ := hp'
    have es := (pair_coordinates hps' hps).2
    subst s'
    exact ⟨t, i, ⟨p', v', ⟨p, hqp, htrans⟩, hpt⟩, hi, by rw [← he]; exact hr⟩

theorem dependent_common_stage (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B)
    {f g q r : NRel A} {k l : Nat} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hq : NatLaw m C X (DepP m C B F D f g k) q)
    (hr : NatLaw m C X (DepP m C B F D f g l) r) :
    (DepBase m q = DepBase m r ∧ DepEval m C k q = DepEval m C l r) ↔
      ∃ p, k ≤ p ∧ l ≤ p ∧
        CompN q (DepTransition m C B F D f g k p) =
          CompN r (DepTransition m C B F D f g l p) := by
  constructor
  · rintro ⟨hb, he⟩
    let p := max k l
    have hkp : k ≤ p := Nat.le_max_left k l
    have hlp : l ≤ p := Nat.le_max_right k l
    have hp : 2 ≤ p := hk.trans hkp
    have hK := dep_law (F := F) (D := D) T finite L HB f g hk
    have hL := dep_law (F := F) (D := D) T finite L HB f g hl
    have hP := dep_law (F := F) (D := D) T finite L HB f g hp
    refine ⟨p, hkp, hlp, dep_unique T finite L HX HB hp
      (compN_law L HX hK hP hq (dep_transition_law T finite L HB hk hkp))
      (compN_law L HX hL hP hr (dep_transition_law T finite L HB hl hlp)) ?_ ?_⟩
    · rw [dep_transition_base T finite L HB hk hkp hq,
        dep_transition_base T finite L HB hl hlp hr]
      exact hb
    · rw [dep_transition_eval T finite L HB hk hkp hq,
        dep_transition_eval T finite L HB hl hlp hr]
      exact he
  · rintro ⟨p, hkp, hlp, he⟩
    constructor
    · rw [← dep_transition_base T finite L HB hk hkp hq, he,
        dep_transition_base T finite L HB hl hlp hr]
    · rw [← dep_transition_eval T finite L HB hk hkp hq, he,
        dep_transition_eval T finite L HB hl hlp hr]

theorem dep_transition_id (T : Theory m) {B F D : PData A} {f g : NRel A}
    {k : Nat} (hk : 2 ≤ k) :
    DepTransition m C B F D f g k k = IdN (DepP m C B F D f g k) := by
  funext c p q
  apply propext
  constructor
  · rintro ⟨hp, b, s, t, hps, hqt, hst⟩
    rw [transition_id T hk] at hst
    have he : t = s := hst.2
    subst t
    exact ⟨hp, pair_code_unique T.ext1 hqt hps⟩
  · rintro ⟨hp, he⟩
    subst q
    obtain ⟨b, s, hps, _, hs⟩ := hp.1
    exact ⟨hp, b, s, s, hps, hps, hs, hs, rfl⟩

theorem dep_transition_mono (T : Theory m) {B F D : PData A} {f g : NRel A}
    {k l : Nat} (hk : 2 ≤ k) {c p p' q : A}
    (h : DepTransition m C B F D f g k l c p q)
    (h' : DepTransition m C B F D f g k l c p' q) : p = p' := by
  obtain ⟨_, b, s, t, hp, hq, hst⟩ := h
  obtain ⟨_, b', s', t', hp', hq', hst'⟩ := h'
  obtain ⟨eb, et⟩ := pair_coordinates hq' hq
  subst b'
  subst t'
  have es := transition_mono T hk hst' hst
  subst s'
  exact pair_code_unique T.ext1 hp hp'

theorem dep_transition_comp (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {B F D : PData A} (HB : PshLaw m C B) {f g : NRel A}
    {k l j : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hlj : l ≤ j) :
    CompN (DepTransition m C B F D f g k l) (DepTransition m C B F D f g l j) =
      DepTransition m C B F D f g k j := by
  have hkl' := dep_transition_law (F := F) (D := D) (f := f) (g := g) T finite L HB hk hkl
  funext c p q
  apply propext
  constructor
  · rintro ⟨w, ⟨hp, b, s, t, hps, hwt, hs, ht, hst⟩,
      ⟨_, b', t', v, hwt', hqv, _, hv, htv⟩⟩
    obtain ⟨eb, et⟩ := pair_coordinates hwt' hwt
    subst b'
    subst t'
    exact ⟨hp, b, s, v, hps, hqv, hs, hv, hst.trans htv⟩
  · rintro ⟨hp, b, s, v, hps, hqv, hs, hv, hsv⟩
    obtain ⟨w, hw, _⟩ := hkl'.total c p hp
    have htrans := hw
    obtain ⟨_, b', s', t, hps', hwt, _, ht, hst⟩ := hw
    obtain ⟨eb, es⟩ := pair_coordinates hps' hps
    subst b'
    subst s'
    exact ⟨w, htrans, (hkl'.typed c p w htrans).2, b, t, v, hwt, hqv, ht, hv, hst.symm.trans hsv⟩

theorem dep_evaluate_guard (L : CatLaws m C)
    {X B F D : PData A} (HB : PshLaw m C B) {f g q t : NRel A} {k : Nat}
    (hf : NatLaw m C F B f) (ht : NatLaw m C X (DepP m C B F D f g k) t)
    (hbase : DepBase m t = q) : DepFamily q f g (DepEval m C k t) := by
  have decode (c x p b s : A) (htp : t c x p) (hp : Pair1 m b s p) :
      B.fib c b ∧ DepGood m C B F f g k c b s := by
    obtain ⟨⟨b', s', hp', hb, _⟩, b'', s'', hp'', hg⟩ := (ht.typed c x p htp).2
    obtain ⟨eb, es⟩ := pair_coordinates hp' hp
    subst b'
    subst s'
    obtain ⟨eb, es⟩ := pair_coordinates hp'' hp
    subst b''
    subst s''
    exact ⟨hb, hg⟩
  constructor
  · rintro c x a y ⟨s, i, ⟨p, b, htp, hp⟩, hi, hact⟩
    obtain ⟨hb, hg⟩ := decode c x p b s htp hp
    obtain ⟨⟨b', hb', hfb'⟩, hgy⟩ := hg.1 c i a y hact
    have eb := act_unique HB hb' (HB.ident c i b hi hb)
    subst b'
    exact ⟨⟨b, hbase ▸ ⟨p, s, htp, hp⟩, hfb'⟩, hgy⟩
  · intro c x a b hqx hfa
    have hq' : DepBase m t c x b := hbase.symm ▸ hqx
    obtain ⟨p, s, htp, hp⟩ := hq'
    obtain ⟨hb, hg⟩ := decode c x p b s htp hp
    obtain ⟨i, hi, hi'⟩ := ident_exists L (HB.typedFib c b hb)
    obtain ⟨y, hy, hyu⟩ := hg.2 c i a hi' (hf.typed c a b hfa).1
      ⟨b, HB.ident c i b hi hb, hfa⟩
    refine ⟨y, ⟨s, i, ⟨p, b, htp, hp⟩, hi, hy⟩, ?_⟩
    rintro y' ⟨s', i', ⟨p', b', htp', hp'⟩, hi'', hy'⟩
    have ep := nat_unique ht htp' htp
    subst p'
    have es := (pair_coordinates hp' hp).2
    subst s'
    have ei := ident_unique L hi'' hi
    subst i'
    exact hyu y' hy'

theorem dep_evaluate_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B)
    {f g t : NRel A} {k : Nat} (hk : 2 ≤ k)
    (ht : NatLaw m C X (DepP m C B F D f g k) t) :
    FamilyLaw m C X F D (DepEval m C k t) := by
  have HS := stage_law T finite L F D hk
  have HP := prod_law T finite L HB HS
  have ht' := forget_nat_target L HX HP (dep_stable L finite HB f g k) ht
  exact evaluate_law T finite L HX hk (second_law T finite L HB HS ht')

theorem dep_evaluate_rep (T : Theory m) (finite : FirstFiniteSets m)
    {k : Nat} (hk : 2 ≤ k) {t : NRel A} (ht : FinNRep m t) :
    FinRRep m (DepEval m C k t) := by
  apply evaluate_rep T finite hk
  obtain ⟨j, hj, ht⟩ := ht
  obtain ⟨p, rfl⟩ := nread finite ht
  have h : DefAt m (j + 1) (fun z => ∃ c x s, Triple1 m c x s z ∧
      SecondN m (Ter m j p) c x s) := by fo_def
  exact ⟨j + 1, by omega, comprehend T (by omega) h⟩

structure DepStageMap (m : Membership A) (C : CatFields A) (X B F D : PData A)
    (f g q : NRel A) where
  k : Nat
  lower : 2 ≤ k
  map : NRel A
  law : NatLaw m C X (DepP m C B F D f g k) map
  rep : FinNRep m map
  base : DepBase m map = q

def DepStageEq {X B F D : PData A} {f g q : NRel A}
    (s t : DepStageMap m C X B F D f g q) : Prop :=
  ∃ p, s.k ≤ p ∧ t.k ≤ p ∧
    CompN s.map (DepTransition m C B F D f g s.k p) =
      CompN t.map (DepTransition m C B F D f g t.k p)

theorem depStageEq_iff (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B) {f g q : NRel A}
    (s t : DepStageMap m C X B F D f g q) :
    DepStageEq s t ↔ DepEval m C s.k s.map = DepEval m C t.k t.map := by
  have he := dependent_common_stage T finite L HX HB s.lower t.lower s.law t.law
  exact ⟨fun h => (he.mpr h).2, fun h => he.mp ⟨s.base.trans t.base.symm, h⟩⟩

def depStageSetoid (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B) {f g q : NRel A} :
    Setoid (DepStageMap m C X B F D f g q) where
  r := DepStageEq
  iseqv := by
    refine ⟨fun s => (depStageEq_iff T finite L HX HB s s).mpr rfl, ?_, ?_⟩
    · intro s t h
      exact (depStageEq_iff T finite L HX HB t s).mpr ((depStageEq_iff T finite L HX HB s t).mp h).symm
    · intro s t u h h'
      exact (depStageEq_iff T finite L HX HB s u).mpr
        (((depStageEq_iff T finite L HX HB s t).mp h).trans
          ((depStageEq_iff T finite L HX HB t u).mp h'))

def RepresentedDepFamily (m : Membership A) (C : CatFields A) (X F D : PData A)
    (q f g : NRel A) :=
  {R : R4 A // FamilyLaw m C X F D R ∧ DepFamily q f g R ∧ FinRRep m R}

noncomputable def gradedDepFamilyEquiv (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B)
    (hX : FinPRep m X) (hF : FinPRep m F) (hD : FinPRep m D)
    {q f g : NRel A} (hq : NatLaw m C X B q) (hqr : FinNRep m q)
    (hf : NatLaw m C F B f) :
    Quotient (depStageSetoid T finite L HX HB (F := F) (D := D) (q := q) (f := f) (g := g))
      ≃ RepresentedDepFamily m C X F D q f g := by
  let decode : Quotient (depStageSetoid T finite L HX HB (F := F) (D := D)
      (q := q) (f := f) (g := g)) → RepresentedDepFamily m C X F D q f g :=
    Quotient.lift (fun s => ⟨DepEval m C s.k s.map,
      dep_evaluate_law T finite L HX HB s.lower s.law,
      dep_evaluate_guard L HB hf s.law s.base, dep_evaluate_rep T finite s.lower s.rep⟩)
      (fun s t h => Subtype.ext ((depStageEq_iff T finite L HX HB s t).mp h))
  apply Equiv.ofBijective decode
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro s t h
    exact Quotient.sound ((depStageEq_iff T finite L HX HB s t).mpr (congrArg Subtype.val h))
  · intro R
    obtain ⟨k, hk, t, ht, htr, hb, he⟩ := graded_dependent T finite L HX HB hX hF hD
      hq hqr R.property.1 R.property.2.1 R.property.2.2
    exact ⟨Quotient.mk _ ⟨k, hk, t, ht, htr, hb⟩, Subtype.ext he⟩

end MLEST.MRPPT
