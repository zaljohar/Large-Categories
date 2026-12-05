import MLEST.MRPPT.Category

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

def ToOne (F : PData A) (e : A) : NRel A :=
  fun c x y => F.fib c x ∧ y = e

theorem toOne_law (L : CatLaws m C) {F : PData A}
    (HF : PshLaw m C F) (e : A) : NatLaw m C F (OneP m C e) (ToOne F e) := by
  constructor
  · rintro c x y ⟨hx, rfl⟩
    exact ⟨hx, HF.typedFib c x hx, rfl⟩
  · intro c x hx
    exact ⟨e, ⟨hx, rfl⟩, fun _ hy => hy.2⟩
  · rintro c d u x x' y y' hu hx _ hy
    exact ⟨(act_output L HF hu hx).2, hy.2.2⟩

theorem toOne_rep (T : Theory m) (finite : FirstFiniteSets m) {F : PData A}
    (hF : FinPRep m F) (e : A) : FinNRep m (ToOne F e) := by
  obtain ⟨k, hk, hF⟩ := hF
  obtain ⟨p, q, rfl⟩ := pread finite hF
  have h : DefAt m (k + 1) (fun z => ∃ c x y,
      Triple1 m c x y z ∧ ToOne (readP m k p q) e c x y) := by fo_def
  exact ⟨k + 1, by omega, comprehend T (by omega) h⟩

def onePresheaf (S : Frame A) (e : A) : Presheaf S :=
  ⟨OneP S.mem S.site e, one_law S.laws e, ⟨3, by decide, one_rep S.theory e⟩⟩

theorem one_terminal (S : Frame A) (e : A) (X : Presheaf S) :
    ∃! f : PHom X (onePresheaf S e), True := by
  let t : PHom X (onePresheaf S e) :=
    ⟨ToOne X.data e, toOne_law S.laws X.laws e, toOne_rep S.theory S.finite X.finiteRep e⟩
  refine ⟨t, trivial, fun f _ => ?_⟩
  apply Subtype.ext
  change f.val = ToOne X.data e
  funext c x y
  apply propext
  constructor
  · intro h
    obtain ⟨hx, _, hy⟩ := f.property.1.typed c x y h
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    subst y
    obtain ⟨z, hz, _⟩ := f.property.1.total c x hx
    have hz' : z = e := (f.property.1.typed c x z hz).2.2
    exact hz' ▸ hz

def prodPresheaf (S : Frame A) (F G : Presheaf S) : Presheaf S :=
  ⟨ProdP S.mem F.data G.data, prod_law S.theory S.finite S.laws F.laws G.laws, by
    obtain ⟨i, hi, hF⟩ := F.finiteRep
    obtain ⟨j, hj, hG⟩ := G.finiteRep
    have hi' := p_raise S.theory hi (Nat.le_max_left i j) hF
    have hj' := p_raise S.theory hj (Nat.le_max_right i j) hG
    exact ⟨max i j + 1, by omega, prod_rep S.theory S.finite (by omega) hi' hj'⟩⟩

def FstN (m : Membership A) (F G : PData A) : NRel A :=
  fun c p x => ∃ y, Pair1 m x y p ∧ F.fib c x ∧ G.fib c y

def SndN (m : Membership A) (F G : PData A) : NRel A :=
  fun c p y => ∃ x, Pair1 m x y p ∧ F.fib c x ∧ G.fib c y

theorem fstN_law (L : CatLaws m C) {F G : PData A}
    (HF : PshLaw m C F) (HG : PshLaw m C G) :
    NatLaw m C (ProdP m F G) F (FstN m F G) := by
  constructor
  · rintro c p x ⟨y, hp, hx, hy⟩
    exact ⟨⟨x, y, hp, hx, hy⟩, hx⟩
  · rintro c p ⟨x, y, hp, hx, hy⟩
    exact ⟨x, ⟨y, hp, hx, hy⟩, fun z ⟨w, hw, _, _⟩ => (pair_coordinates hw hp).1⟩
  · rintro c d u p p' x x' hu ⟨a, b, a', b', hp, hp', ha, hb⟩ ⟨y, hxy, _, _⟩ hx
    obtain ⟨rfl, rfl⟩ := pair_coordinates hxy hp
    have he := act_unique HF ha hx
    subst x'
    exact ⟨b', hp', (act_output L HF hu ha).2, (act_output L HG hu hb).2⟩

theorem sndN_law (L : CatLaws m C) {F G : PData A}
    (HF : PshLaw m C F) (HG : PshLaw m C G) :
    NatLaw m C (ProdP m F G) G (SndN m F G) := by
  constructor
  · rintro c p y ⟨x, hp, hx, hy⟩
    exact ⟨⟨x, y, hp, hx, hy⟩, hy⟩
  · rintro c p ⟨x, y, hp, hx, hy⟩
    exact ⟨y, ⟨x, hp, hx, hy⟩, fun z ⟨w, hw, _, _⟩ => (pair_coordinates hw hp).2⟩
  · rintro c d u p p' y y' hu ⟨a, b, a', b', hp, hp', ha, hb⟩ ⟨x, hxy, _, _⟩ hy
    obtain ⟨rfl, rfl⟩ := pair_coordinates hxy hp
    have he := act_unique HG hb hy
    subst y'
    exact ⟨a', hp', (act_output L HF hu ha).2, (act_output L HG hu hb).2⟩

theorem projections_rep (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    (hF : FinPRep m F) (hG : FinPRep m G) :
    FinNRep m (FstN m F G) ∧ FinNRep m (SndN m F G) := by
  obtain ⟨i, hi, hF⟩ := hF
  obtain ⟨j, hj, hG⟩ := hG
  obtain ⟨p, q, rfl⟩ := pread finite hF
  obtain ⟨r, s, rfl⟩ := pread finite hG
  have h₁ : DefAt m (max i j + 1) (fun z => ∃ c x y,
      Triple1 m c x y z ∧ FstN m (readP m i p q) (readP m j r s) c x y) := by fo_def
  have h₂ : DefAt m (max i j + 1) (fun z => ∃ c x y,
      Triple1 m c x y z ∧ SndN m (readP m i p q) (readP m j r s) c x y) := by fo_def
  exact ⟨⟨_, by omega, comprehend T (by omega) h₁⟩,
    ⟨_, by omega, comprehend T (by omega) h₂⟩⟩

theorem product_universal (S : Frame A) {X F G : Presheaf S}
    (f : PHom X F) (g : PHom X G) :
    ∃! h : PHom X (prodPresheaf S F G),
      CompN h.val (FstN S.mem F.data G.data) = f.val ∧
      CompN h.val (SndN S.mem F.data G.data) = g.val := by
  let h : PHom X (prodPresheaf S F G) :=
    ⟨PairN S.mem f.val g.val, pairN_law S.theory S.finite S.laws f.property.1 g.property.1,
      pairN_rep S.theory S.finite f.property.2 g.property.2⟩
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · funext c a x
    apply propext
    constructor
    · rintro ⟨p, ⟨b, d, hb, hd, hp⟩, y, hp', _, _⟩
      exact (pair_coordinates hp hp').1 ▸ hb
    · intro hb
      obtain ⟨y, hy, _⟩ := g.property.1.total c a (f.property.1.typed c a x hb).1
      obtain ⟨p, hp⟩ := exists_pair S.finite x y
      exact ⟨p, ⟨x, y, hb, hy, hp⟩, y, hp,
        (f.property.1.typed c a x hb).2, (g.property.1.typed c a y hy).2⟩
  · funext c a y
    apply propext
    constructor
    · rintro ⟨p, ⟨b, d, hb, hd, hp⟩, x, hp', _, _⟩
      exact (pair_coordinates hp hp').2 ▸ hd
    · intro hy
      obtain ⟨x, hx, _⟩ := f.property.1.total c a (g.property.1.typed c a y hy).1
      obtain ⟨p, hp⟩ := exists_pair S.finite x y
      exact ⟨p, ⟨x, y, hx, hy, hp⟩, x, hp,
        (f.property.1.typed c a x hx).2, (g.property.1.typed c a y hy).2⟩
  · rintro t ⟨ht₁, ht₂⟩
    apply Subtype.ext
    funext c a p
    apply propext
    have agrees : ∀ q, t.val c a q → h.val c a q := by
      intro q hq
      obtain ⟨x, y, hxy, hx, hy⟩ := (t.property.1.typed c a q hq).2
      exact ⟨x, y, ht₁ ▸ ⟨q, hq, y, hxy, hx, hy⟩,
        ht₂ ▸ ⟨q, hq, x, hxy, hx, hy⟩, hxy⟩
    refine ⟨agrees p, fun hp => ?_⟩
    obtain ⟨q, hq, _⟩ := t.property.1.total c a (h.property.1.typed c a p hp).1
    exact (nat_unique h.property.1 (agrees q hq) hp) ▸ hq

end MLEST.MRPPT
