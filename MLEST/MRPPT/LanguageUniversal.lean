import MLEST.MRPPT.FiniteLanguage

/-! Universal properties in the fixed language itself. The witness graphs
are the canonical graphs, not arbitrary finitely represented witnesses. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {S : Frame A} {k : Nat}

def languageOne (S : Frame A) (hk : 3 ≤ k) (e : A) : LanguagePresheaf S k :=
  ⟨OneP S.mem S.site e, one_law S.laws e, pdef_one S.finite hk e⟩

def languageZero (S : Frame A) (hk : 3 ≤ k) : LanguagePresheaf S k :=
  ⟨ZeroP, zero_law, pdef_zero S.finite hk⟩

def languageProd (S : Frame A) (hk : 3 ≤ k) (F G : LanguagePresheaf S k) : LanguagePresheaf S k :=
  ⟨ProdP S.mem F.data G.data, prod_law S.theory S.finite S.laws F.laws G.laws,
    pdef_prod S.finite hk F.definable G.definable⟩

def languageSum (S : Frame A) (hk : 3 ≤ k) {a b : A} (hab : a ≠ b)
    (F G : LanguagePresheaf S k) : LanguagePresheaf S k :=
  ⟨SumP S.mem a b F.data G.data, sum_law S.theory S.finite hab F.laws G.laws,
    pdef_sum S.finite hk a b F.definable G.definable⟩

def languageCompose (hk : 3 ≤ k) {X Y Z : LanguagePresheaf S k}
    (f : LanguageHom X Y) (g : LanguageHom Y Z) : LanguageHom X Z :=
  ⟨CompN f.val g.val, compN_law S.laws X.laws Y.laws Z.laws f.property.1 g.property.1,
    ndef_comp S.finite hk f.property.2 g.property.2⟩

def languageFst (S : Frame A) (hk : 3 ≤ k) (F G : LanguagePresheaf S k) :
    LanguageHom (languageProd S hk F G) F :=
  ⟨FstN S.mem F.data G.data, fstN_law S.laws F.laws G.laws,
    ndef_fst S.finite hk F.definable G.definable⟩

def languageSnd (S : Frame A) (hk : 3 ≤ k) (F G : LanguagePresheaf S k) :
    LanguageHom (languageProd S hk F G) G :=
  ⟨SndN S.mem F.data G.data, sndN_law S.laws F.laws G.laws,
    ndef_snd S.finite hk F.definable G.definable⟩

def languageInl (S : Frame A) (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) (F G : LanguagePresheaf S k) :
    LanguageHom F (languageSum S hk hab F G) :=
  ⟨TagN S.mem a F.data, (sumInl S hab (forgetLanguage hk F) (forgetLanguage hk G)).property.1,
    ndef_tag S.finite hk a F.definable⟩

def languageInr (S : Frame A) (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) (F G : LanguagePresheaf S k) :
    LanguageHom G (languageSum S hk hab F G) :=
  ⟨TagN S.mem b G.data, (sumInr S hab (forgetLanguage hk F) (forgetLanguage hk G)).property.1,
    ndef_tag S.finite hk b G.definable⟩

def languageEqualizer (S : Frame A) (hk : 3 ≤ k) {F G : LanguagePresheaf S k}
    (f g : LanguageHom F G) : LanguagePresheaf S k :=
  ⟨SubP S.mem S.site F.data (AgreeAt f.val g.val),
    subP_law S.laws F.laws (agreeAt_law G.laws f.property.1 g.property.1).stable,
    pdef_sub S.finite hk F.definable (preddef_agree S.finite hk f.property.2 g.property.2)⟩

def languageEqIncl (S : Frame A) (hk : 3 ≤ k) {F G : LanguagePresheaf S k}
    (f g : LanguageHom F G) : LanguageHom (languageEqualizer S hk f g) F :=
  ⟨IdN (languageEqualizer S hk f g).data,
    (equalizerInclusion S (forgetLanguageMap hk f) (forgetLanguageMap hk g)).property.1,
    ndef_id S.finite hk (languageEqualizer S hk f g).definable⟩

-- All equations are literal relational equations. Forgetting a language
-- bound changes only proof fields, so uniqueness also transfers.
theorem languageHom_ext {X Y : LanguagePresheaf S k} {f g : LanguageHom X Y}
    (h : f.val = g.val) : f = g := Subtype.ext h

theorem languageForget_injective (hk : 3 ≤ k) {X Y : LanguagePresheaf S k}
    (f g : LanguageHom X Y) (h : forgetLanguageMap hk f = forgetLanguageMap hk g) : f = g :=
  Subtype.ext (congrArg (fun u : PHom (forgetLanguage hk X) (forgetLanguage hk Y) => u.val) h)

theorem language_terminal (S : Frame A) (hk : 3 ≤ k) (e : A) (X : LanguagePresheaf S k) :
    ∃! f : LanguageHom X (languageOne S hk e), True := by
  let t : LanguageHom X (languageOne S hk e) :=
    ⟨ToOne X.data e, toOne_law S.laws X.laws e, ndef_to_one S.finite hk e X.definable⟩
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


theorem language_initial (S : Frame A) (hk : 3 ≤ k) (X : LanguagePresheaf S k) :
    ∃! f : LanguageHom (languageZero S hk) X, True := by
  let f : LanguageHom (languageZero S hk) X :=
    ⟨fun _ _ _ => False, ⟨by intros; contradiction, by intros; contradiction, by intros; contradiction⟩,
      ndef_empty S.finite hk⟩
  refine ⟨f, trivial, fun g _ => Subtype.ext ?_⟩
  funext c x y
  exact propext ⟨fun h => (g.property.1.typed c x y h).1, False.elim⟩


theorem language_product_universal (S : Frame A) (hk : 3 ≤ k) {X F G : LanguagePresheaf S k}
    (f : LanguageHom X F) (g : LanguageHom X G) :
    ∃! h : LanguageHom X (languageProd S hk F G),
      CompN h.val (FstN S.mem F.data G.data) = f.val ∧
      CompN h.val (SndN S.mem F.data G.data) = g.val := by
  let h : LanguageHom X (languageProd S hk F G) :=
    ⟨PairN S.mem f.val g.val, pairN_law S.theory S.finite S.laws f.property.1 g.property.1,
      ndef_pair S.finite hk f.property.2 g.property.2⟩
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


theorem language_coproduct_universal (S : Frame A) (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) {F G H : LanguagePresheaf S k}
    (f : LanguageHom F H) (g : LanguageHom G H) :
    ∃! t : LanguageHom (languageSum S hk hab F G) H,
      CompN (languageInl S hk hab F G).val t.val = f.val ∧
        CompN (languageInr S hk hab F G).val t.val = g.val := by
  let t : LanguageHom (languageSum S hk hab F G) H :=
    ⟨SumMap S.mem a b f.val g.val, sum_map_law hab f.property.1 g.property.1,
      ndef_sum_map S.finite hk a b f.property.2 g.property.2⟩
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · funext c x z
    apply propext
    constructor
    · rintro ⟨p, ⟨hp, _⟩, ⟨x', hp', hx⟩ | ⟨y, hp', hy⟩⟩
      · exact (pair_coordinates hp' hp).2 ▸ hx
      · exact (hab (pair_coordinates hp hp').1).elim
    · intro h
      obtain ⟨p, hp⟩ := exists_pair S.finite a x
      exact ⟨p, ⟨hp, (f.property.1.typed c x z h).1⟩, Or.inl ⟨x, hp, h⟩⟩
  · funext c y z
    apply propext
    constructor
    · rintro ⟨p, ⟨hp, _⟩, ⟨x, hp', hx⟩ | ⟨y', hp', hy⟩⟩
      · exact (hab (pair_coordinates hp' hp).1).elim
      · exact (pair_coordinates hp' hp).2 ▸ hy
    · intro h
      obtain ⟨p, hp⟩ := exists_pair S.finite b y
      exact ⟨p, ⟨hp, (g.property.1.typed c y z h).1⟩, Or.inr ⟨y, hp, h⟩⟩
  · rintro u ⟨hu₁, hu₂⟩
    apply Subtype.ext
    funext c p z
    apply propext
    have forward (z : A) : u.val c p z → t.val c p z := by
      intro h
      rcases (u.property.1.typed c p z h).1 with ⟨x, hp, hx⟩ | ⟨y, hp, hy⟩
      · exact Or.inl ⟨x, hp, hu₁ ▸ ⟨p, ⟨hp, hx⟩, h⟩⟩
      · exact Or.inr ⟨y, hp, hu₂ ▸ ⟨p, ⟨hp, hy⟩, h⟩⟩
    refine ⟨forward z, fun h => ?_⟩
    obtain ⟨w, hw, _⟩ := u.property.1.total c p (t.property.1.typed c p z h).1
    exact nat_unique t.property.1 (forward w hw) h ▸ hw


theorem language_equalizer_universal (S : Frame A) (hk : 3 ≤ k) {X F G : LanguagePresheaf S k} (f g : LanguageHom F G)
    (h : LanguageHom X F) (he : CompN h.val f.val = CompN h.val g.val) :
    ∃! t : LanguageHom X (languageEqualizer S hk f g),
      CompN t.val (languageEqIncl S hk f g).val = h.val := by
  have hAgree : ∀ c x y, h.val c x y → AgreeAt f.val g.val c y := by
    intro c x y hxy
    obtain ⟨z, hfz, _⟩ := f.property.1.total c y (h.property.1.typed c x y hxy).2
    have hr : CompN h.val g.val c x z := by
      rw [← he]
      exact ⟨y, hxy, hfz⟩
    obtain ⟨y', hxy', hgz⟩ := hr
    have hyy' := nat_unique h.property.1 hxy' hxy
    subst y'
    exact ⟨z, hfz, hgz⟩
  let t : LanguageHom X (languageEqualizer S hk f g) :=
    ⟨h.val, restrict_nat_target S.laws h.property.1 hAgree, h.property.2⟩
  refine ⟨t, comp_idN t.property.1, fun r hr => Subtype.ext ?_⟩
  exact (comp_idN r.property.1).symm.trans hr


def languagePullback (S : Frame A) (hk : 3 ≤ k) {X Y Z : LanguagePresheaf S k}
    (f : LanguageHom X Z) (g : LanguageHom Y Z) : LanguagePresheaf S k :=
  languageEqualizer S hk (languageCompose hk (languageFst S hk X Y) f)
    (languageCompose hk (languageSnd S hk X Y) g)

def languagePBIncl (S : Frame A) (hk : 3 ≤ k) {X Y Z : LanguagePresheaf S k}
    (f : LanguageHom X Z) (g : LanguageHom Y Z) :
    LanguageHom (languagePullback S hk f g) (languageProd S hk X Y) :=
  languageEqIncl S hk (languageCompose hk (languageFst S hk X Y) f)
    (languageCompose hk (languageSnd S hk X Y) g)

def languagePBFst (S : Frame A) (hk : 3 ≤ k) {X Y Z : LanguagePresheaf S k}
    (f : LanguageHom X Z) (g : LanguageHom Y Z) : LanguageHom (languagePullback S hk f g) X :=
  languageCompose hk (languagePBIncl S hk f g) (languageFst S hk X Y)

def languagePBSnd (S : Frame A) (hk : 3 ≤ k) {X Y Z : LanguagePresheaf S k}
    (f : LanguageHom X Z) (g : LanguageHom Y Z) : LanguageHom (languagePullback S hk f g) Y :=
  languageCompose hk (languagePBIncl S hk f g) (languageSnd S hk X Y)

theorem language_pullback_universal (S : Frame A) (hk : 3 ≤ k) {V X Y Z : LanguagePresheaf S k}
    (f : LanguageHom X Z) (g : LanguageHom Y Z) (a : LanguageHom V X) (b : LanguageHom V Y)
    (h : CompN a.val f.val = CompN b.val g.val) :
    ∃! s : LanguageHom V (languagePullback S hk f g),
      CompN s.val (languagePBFst S hk f g).val = a.val ∧
      CompN s.val (languagePBSnd S hk f g).val = b.val := by
  obtain ⟨p, ⟨hpa, hpb⟩, hpu⟩ := language_product_universal S hk a b
  have hp : CompN p.val (languageCompose hk (languageFst S hk X Y) f).val =
      CompN p.val (languageCompose hk (languageSnd S hk X Y) g).val := by
    change CompN p.val (CompN (FstN S.mem X.data Y.data) f.val) =
      CompN p.val (CompN (SndN S.mem X.data Y.data) g.val)
    rw [← compN_assoc, ← compN_assoc, hpa, hpb]
    exact h
  obtain ⟨s, hs, hsu⟩ := language_equalizer_universal S hk (languageCompose hk (languageFst S hk X Y) f)
    (languageCompose hk (languageSnd S hk X Y) g) p hp
  change CompN s.val (languagePBIncl S hk f g).val = p.val at hs
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · change CompN s.val (CompN (languagePBIncl S hk f g).val (FstN S.mem X.data Y.data)) = a.val
    rw [← compN_assoc, hs, hpa]
  · change CompN s.val (CompN (languagePBIncl S hk f g).val (SndN S.mem X.data Y.data)) = b.val
    rw [← compN_assoc, hs, hpb]
  · rintro t ⟨hta, htb⟩
    apply hsu t
    have htp := hpu (languageCompose hk t (languagePBIncl S hk f g)) (by
      constructor
      · change CompN (CompN t.val (languagePBIncl S hk f g).val)
          (FstN S.mem X.data Y.data) = a.val
        rw [compN_assoc]
        exact hta
      · change CompN (CompN t.val (languagePBIncl S hk f g).val)
          (SndN S.mem X.data Y.data) = b.val
        rw [compN_assoc]
        exact htb)
    exact congrArg Subtype.val htp


-- The chosen object and map graphs survive every raising unchanged.
theorem language_raise_prod (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l)
    (F G : LanguagePresheaf S k) :
    languageRaise h (languageProd S hk F G) = languageProd S hl (languageRaise h F) (languageRaise h G) := rfl

theorem language_raise_sum (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l)
    {a b : A} (hab : a ≠ b) (F G : LanguagePresheaf S k) :
    languageRaise h (languageSum S hk hab F G) = languageSum S hl hab (languageRaise h F) (languageRaise h G) := rfl

theorem language_raise_pullback (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l)
    {X Y Z : LanguagePresheaf S k} (f : LanguageHom X Z) (g : LanguageHom Y Z) :
    languageRaise h (languagePullback S hk f g) =
      languagePullback S hl (languageRaiseMap h f) (languageRaiseMap h g) := rfl

end MLEST.MRPPT
