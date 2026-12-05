import MLEST.MRPPT.LanguageRegular
import MLEST.MRPPT.QuotientNaturality

namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {S : Frame A} {k : Nat}

theorem language_raise_one (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) (e : A) :
    languageRaise h (languageOne S hk e) = languageOne S hl e := rfl

theorem language_raise_zero (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) :
    languageRaise h (languageZero S hk) = languageZero S hl := rfl

theorem language_raise_equalizer (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l)
    {F G : LanguagePresheaf S k} (f g : LanguageHom F G) :
    languageRaise h (languageEqualizer S hk f g) =
      languageEqualizer S hl (languageRaiseMap h f) (languageRaiseMap h g) := rfl

theorem language_raise_image (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l)
    {F G : LanguagePresheaf S k} (t : LanguageHom F G) :
    languageRaise h (languageImage S hk t) = languageImage S hl (languageRaiseMap h t) := rfl

theorem language_raise_composition (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l)
    {X Y Z : LanguagePresheaf S k} (f : LanguageHom X Y) (g : LanguageHom Y Z) :
    languageRaiseMap h (languageCompose hk f g) = languageCompose hl (languageRaiseMap h f) (languageRaiseMap h g) := rfl

theorem language_equalizer_equation (hk : 3 ≤ k) {F G : LanguagePresheaf S k} (f g : LanguageHom F G) :
    CompN (languageEqIncl S hk f g).val f.val = CompN (languageEqIncl S hk f g).val g.val :=
  equalizer_equation S (forgetLanguageMap hk f) (forgetLanguageMap hk g)

theorem language_pullback_equation (hk : 3 ≤ k) {X Y Z : LanguagePresheaf S k}
    (f : LanguageHom X Z) (g : LanguageHom Y Z) :
    CompN (languagePBFst S hk f g).val f.val = CompN (languagePBSnd S hk f g).val g.val :=
  pullback_equation S (forgetLanguageMap hk f) (forgetLanguageMap hk g)

-- In a fixed-language category each subobject is represented by its image,
-- and every definable inclusion of predicates has a unique mediating map.
theorem language_factor_through_mono (hk : 3 ≤ k) {X Y F : LanguagePresheaf S k}
    (s : LanguageHom X F) (t : LanguageHom Y F) (ht : LanguageMono t) :
    PredLe (ImagePred s.val) (ImagePred t.val) ↔
      ∃ u : LanguageHom X Y, CompN u.val t.val = s.val := by
  have hinj := (language_mono_iff_pointwise hk t).mp ht
  constructor
  · intro h
    let s' := forgetLanguageMap hk s
    let t' := forgetLanguageMap hk t
    obtain ⟨u,hu⟩ := (factor_through_mono s' t' ((mono_iff_pointwise t').mpr hinj)).mp h
    have he : u.val = LiftAlong s.val t.val := by
      funext c x y
      apply propext
      constructor
      · intro hxy
        obtain ⟨z,hz,_⟩ := t.property.1.total c y (u.property.1.typed c x y hxy).2
        exact ⟨z,hu ▸ (show CompN u.val t.val c x z from ⟨y,hxy,hz⟩),hz⟩
      · rintro ⟨z,hs,htz⟩
        have h' : CompN u.val t.val c x z := hu.symm ▸ hs
        obtain ⟨y',hy',hz⟩ := h'
        exact hinj c y' y z hz htz ▸ hy'
    exact ⟨⟨u.val,u.property.1,he.symm ▸ ndef_lift S.finite hk s.property.2 t.property.2⟩,hu⟩
  · rintro ⟨u,hu⟩ c z ⟨x,hx⟩
    have h : CompN u.val t.val c x z := hu.symm ▸ hx
    obtain ⟨y,_,hy⟩ := h
    exact ⟨y,hy⟩

-- Ordinary graph composition and predicate inverse image agree with the
-- semantic actions used in the naturality squares.
theorem exponential_reindex_graph (m : Membership A) (finite : FirstFiniteSets m)
    (p s t : NRel A) (R : R4 A) :
    MapOf m (ReindexFamily p s t R) = CompN (CompN (TensorN m p s) (MapOf m R)) t := by
  funext c x b
  apply propext
  constructor
  · rintro ⟨a,d,hpair,y,hp,a',b',hs,hr,ht⟩
    obtain ⟨q,hq⟩ := exists_pair finite y a'
    exact ⟨b',⟨q,⟨a,d,y,a',hpair,hq,hp,hs⟩,y,a',hq,hr⟩,ht⟩
  · rintro ⟨b',⟨q,⟨a,d,y,a',hp,hq,hy,ha⟩,y',a'',hq',hr⟩,hb⟩
    obtain ⟨ey,ea⟩ := pair_coordinates hq' hq
    subst y'
    subst a''
    exact ⟨a,d,hp,y,hy,a',b',ha,hr,hb⟩

theorem power_reindex_graph (m : Membership A) (T : Theory m) (finite : FirstFiniteSets m)
    (p s : NRel A) (R : NRel A) :
    ProductPred m (ReindexPred p s R) = PullPred (TensorN m p s) (ProductPred m R) := by
  funext c x
  apply propext
  constructor
  · rintro ⟨a,b,hp,y,d,hy,hd,hr⟩
    obtain ⟨q,hq⟩ := exists_pair finite y d
    exact ⟨q,⟨a,b,y,d,hp,hq,hy,hd⟩,y,d,hq,hr⟩
  · rintro ⟨q,⟨a,b,y,d,hp,hq,hy,hd⟩,y',d',hq',hr⟩
    obtain ⟨ey,ed⟩ := pair_coordinates hq' hq
    subst y'
    subst d'
    exact ⟨a,b,hp,y,d,hy,hd,hr⟩

end MLEST.MRPPT
