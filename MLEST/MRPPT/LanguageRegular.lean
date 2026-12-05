import MLEST.MRPPT.LanguageQuotient

namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {S : Frame A} {k : Nat}

def LanguageMono {F G : LanguagePresheaf S k} (t : LanguageHom F G) : Prop :=
  ∀ (X : LanguagePresheaf S k) (p q : LanguageHom X F),
    CompN p.val t.val = CompN q.val t.val → p = q

theorem pdef_yoneda {m : Membership A} {C : CatFields A} (finite : FirstFiniteSets m)
    (hk : 3 ≤ k) (c : A) : PDef m k (YonedaP m C c) := by
  apply pdef_intro finite <;> fo_splice

theorem ndef_yoneda {m : Membership A} {C : CatFields A} (finite : FirstFiniteSets m)
    (hk : 3 ≤ k) {F : PData A} (hF : PDef m k F) (c x : A) : NDef m k (yonedaN m C F c x) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hF
  apply ndef_intro finite
  fo_splice

theorem language_mono_iff_pointwise (hk : 3 ≤ k) {F G : LanguagePresheaf S k} (t : LanguageHom F G) :
    LanguageMono t ↔ PointwiseInjective t.val := by
  constructor
  · intro ht c x x' y hx hx'
    have hf := (t.property.1.typed c x y hx).1
    have hf' := (t.property.1.typed c x' y hx').1
    let Y : LanguagePresheaf S k := ⟨YonedaP S.mem S.site c,yoneda_law S.laws c,pdef_yoneda S.finite hk c⟩
    let p : LanguageHom Y F := ⟨yonedaN S.mem S.site F.data c x,yonedaN_law S.laws F.laws hf,
      ndef_yoneda S.finite hk F.definable c x⟩
    let q : LanguageHom Y F := ⟨yonedaN S.mem S.site F.data c x',yonedaN_law S.laws F.laws hf',
      ndef_yoneda S.finite hk F.definable c x'⟩
    obtain ⟨i,hi,hi'⟩ := ident_exists S.laws (F.laws.typedFib c x hf)
    have hp : p.val c i x := ⟨hi',F.laws.ident c i x hi hf⟩
    have hq : q.val c i x' := ⟨hi',F.laws.ident c i x' hi hf'⟩
    have h₁ := yonedaN_unique S.laws G.laws hi (languageCompose hk p t).property.1 ⟨x,hp,hx⟩
    have h₂ := yonedaN_unique S.laws G.laws hi (languageCompose hk q t).property.1 ⟨x',hq,hx'⟩
    have he := ht Y p q (h₁.trans h₂.symm)
    have hq' : p.val c i x' := he.symm ▸ hq
    exact nat_unique p.property.1 hp hq'
  · intro ht X p q he
    apply languageForget_injective hk
    exact (mono_iff_pointwise (forgetLanguageMap hk t)).mpr ht (forgetLanguage hk X)
      (forgetLanguageMap hk p) (forgetLanguageMap hk q) he

def languageImage (S : Frame A) (hk : 3 ≤ k) {F G : LanguagePresheaf S k} (t : LanguageHom F G) :
    LanguagePresheaf S k :=
  ⟨SubP S.mem S.site G.data (ImagePred t.val),
    subP_law S.laws G.laws (imagePred_law (forgetLanguageMap hk t)).stable,
    pdef_sub S.finite hk G.definable (preddef_image S.finite hk t.property.2)⟩

def languageImageInclusion (S : Frame A) (hk : 3 ≤ k) {F G : LanguagePresheaf S k} (t : LanguageHom F G) :
    LanguageHom (languageImage S hk t) G :=
  ⟨IdN (languageImage S hk t).data,
    (subInclusion S (forgetLanguage hk G) (imagePredicate (forgetLanguageMap hk t))).property.1,
    ndef_id S.finite hk (languageImage S hk t).definable⟩

def languageImageFactor (S : Frame A) (hk : 3 ≤ k) {F G : LanguagePresheaf S k} (t : LanguageHom F G) :
    LanguageHom F (languageImage S hk t) :=
  ⟨t.val,restrict_nat_target S.laws t.property.1 (fun _ x _ h => ⟨x,h⟩),t.property.2⟩

theorem language_image_factorization (hk : 3 ≤ k) {F G : LanguagePresheaf S k} (t : LanguageHom F G) :
    PointwiseSurjective (languageImage S hk t).data (languageImageFactor S hk t).val ∧
    LanguageMono (languageImageInclusion S hk t) ∧
    CompN (languageImageFactor S hk t).val (languageImageInclusion S hk t).val = t.val := by
  refine ⟨fun _ _ h => h.2,?_,comp_idN (languageImageFactor S hk t).property.1⟩
  apply (language_mono_iff_pointwise hk _).mpr
  rintro c x x' y ⟨_,h⟩ ⟨_,h'⟩
  exact h.symm.trans h'

theorem language_pb_surjective (hk : 3 ≤ k) {Y X B : LanguagePresheaf S k}
    (q : LanguageHom Y B) (f : LanguageHom X B) (hf : PointwiseSurjective B.data f.val) :
    PointwiseSurjective Y.data (languagePBFst S hk q f).val :=
  pullback_pointwise_surjective (forgetLanguageMap hk q) (forgetLanguageMap hk f) hf

theorem language_surjection_coequalizer (hk : 3 ≤ k) {F G H : LanguagePresheaf S k}
    (t : LanguageHom F G) (ht : PointwiseSurjective G.data t.val) (h : LanguageHom F H)
    (he : CompN (languagePBFst S hk t t).val h.val = CompN (languagePBSnd S hk t t).val h.val) :
    ∃! u : LanguageHom G H, CompN t.val u.val = h.val := by
  let t' := forgetLanguageMap hk t
  let h' := forgetLanguageMap hk h
  obtain ⟨u,hu,huu⟩ := surjection_coequalizes_kernel_pair t' ht h' he
  have huval : u.val = DescendN t.val h.val := by
    funext c y z
    apply propext
    constructor
    · intro hzy
      obtain ⟨x,hx⟩ := ht c y (u.property.1.typed c y z hzy).1
      exact ⟨x,hx,hu ▸ (show CompN t.val u.val c x z from ⟨y,hx,hzy⟩)⟩
    · rintro ⟨x,hx,hxz⟩
      have hh : CompN t.val u.val c x z := hu.symm ▸ hxz
      obtain ⟨w,hw,hwz⟩ := hh
      exact nat_unique t.property.1 hw hx ▸ hwz
  let v : LanguageHom G H := ⟨u.val,u.property.1,huval.symm ▸ ndef_descend S.finite hk t.property.2 h.property.2⟩
  refine ⟨v,hu,?_⟩
  intro w hw
  apply Subtype.ext
  exact congrArg (fun z : PHom (forgetLanguage hk G) (forgetLanguage hk H) => z.val)
    (huu (forgetLanguageMap hk w) hw)

-- The same-level inverse of the canonical coproduct comparison is its
-- converse graph. Both are definable without any further comprehension.
def languageSumPullLeft (S : Frame A) (hk : 3 ≤ k) {a b : A} (hab : a ≠ b)
    {X Y Z : LanguagePresheaf S k} (f : LanguageHom Z (languageSum S hk hab X Y)) :=
  languagePullback S hk f (languageInl S hk hab X Y)

def languageSumPullRight (S : Frame A) (hk : 3 ≤ k) {a b : A} (hab : a ≠ b)
    {X Y Z : LanguagePresheaf S k} (f : LanguageHom Z (languageSum S hk hab X Y)) :=
  languagePullback S hk f (languageInr S hk hab X Y)

def languageSumComparison (S : Frame A) (hk : 3 ≤ k) {a b : A} (hab : a ≠ b)
    {X Y Z : LanguagePresheaf S k} (f : LanguageHom Z (languageSum S hk hab X Y)) :
    LanguageHom (languageSum S hk hab (languageSumPullLeft S hk hab f) (languageSumPullRight S hk hab f)) Z :=
  ⟨SumMap S.mem a b (languagePBFst S hk f (languageInl S hk hab X Y)).val
    (languagePBFst S hk f (languageInr S hk hab X Y)).val,
    sum_map_law hab (languagePBFst S hk f (languageInl S hk hab X Y)).property.1
      (languagePBFst S hk f (languageInr S hk hab X Y)).property.1,
    ndef_sum_map S.finite hk a b (languagePBFst S hk f (languageInl S hk hab X Y)).property.2
      (languagePBFst S hk f (languageInr S hk hab X Y)).property.2⟩

theorem language_coproduct_stable (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) {X Y Z : LanguagePresheaf S k}
    (f : LanguageHom Z (languageSum S hk hab X Y)) :
    ∃ i : LanguageHom Z (languageSum S hk hab (languageSumPullLeft S hk hab f) (languageSumPullRight S hk hab f)),
      CompN (languageSumComparison S hk hab f).val i.val = IdN (languageSum S hk hab (languageSumPullLeft S hk hab f) (languageSumPullRight S hk hab f)).data ∧
      CompN i.val (languageSumComparison S hk hab f).val = IdN Z.data := by
  let f' : PHom (forgetLanguage hk Z) (sumPresheaf S hab (forgetLanguage hk X) (forgetLanguage hk Y)) :=
    forgetLanguageMap hk f
  let t := sumPullComparison hab f'
  obtain ⟨hi,hs⟩ := sum_pull_comparison_bijective hab f' 
  let i := inverseBijective t hi hs
  have hd : NDef S.mem k i.val := ndef_reverse S.finite hk (languageSumComparison S hk hab f).property.2
  exact ⟨⟨i.val,i.property.1,hd⟩,inverseBijective_left t hi hs,inverseBijective_right t hi hs⟩

theorem language_coproduct_disjoint (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) (X Y : LanguagePresheaf S k) :
    (languagePullback S hk (languageInl S hk hab X Y) (languageInr S hk hab X Y)).data = ZeroP :=
  coproduct_pullback_empty hab (forgetLanguage hk X) (forgetLanguage hk Y)

end MLEST.MRPPT
