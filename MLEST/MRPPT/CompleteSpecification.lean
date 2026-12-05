import MLEST.MRPPT.FullSpecification
import MLEST.MRPPT.CompletionCoherence

/-! Strengthening of the previous combined specification. These are explicit
propositions about same-language universality and maps of actual quotient
classes, in addition to all previous component laws. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded
variable {A : Type}

structure CompletionAt (frame : Frame A) : Prop where
  language_terminal : ∀ {k : Nat} (hk : 3 ≤ k) (e : A) (X : LanguagePresheaf frame k), ∃! f : LanguageHom X (languageOne frame hk e), True
  language_initial : ∀ {k : Nat} (hk : 3 ≤ k) (X : LanguagePresheaf frame k), ∃! f : LanguageHom (languageZero frame hk) X, True
  language_product_universal : ∀ {k : Nat} (hk : 3 ≤ k) {X F G : LanguagePresheaf frame k} (f : LanguageHom X F) (g : LanguageHom X G), ∃! h : LanguageHom X (languageProd frame hk F G),
          CompN h.val (FstN frame.mem F.data G.data) = f.val ∧
          CompN h.val (SndN frame.mem F.data G.data) = g.val
  language_coproduct_universal : ∀ {k : Nat} (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) {F G H : LanguagePresheaf frame k} (f : LanguageHom F H) (g : LanguageHom G H), ∃! t : LanguageHom (languageSum frame hk hab F G) H,
          CompN (languageInl frame hk hab F G).val t.val = f.val ∧
            CompN (languageInr frame hk hab F G).val t.val = g.val
  language_equalizer_universal : ∀ {k : Nat} (hk : 3 ≤ k) {X F G : LanguagePresheaf frame k} (f g : LanguageHom F G) (h : LanguageHom X F) (he : CompN h.val f.val = CompN h.val g.val), ∃! t : LanguageHom X (languageEqualizer frame hk f g),
          CompN t.val (languageEqIncl frame hk f g).val = h.val
  language_pullback_universal : ∀ {k : Nat} (hk : 3 ≤ k) {V X Y Z : LanguagePresheaf frame k} (f : LanguageHom X Z) (g : LanguageHom Y Z) (a : LanguageHom V X) (b : LanguageHom V Y) (h : CompN a.val f.val = CompN b.val g.val), ∃! s : LanguageHom V (languagePullback frame hk f g),
          CompN s.val (languagePBFst frame hk f g).val = a.val ∧
          CompN s.val (languagePBSnd frame hk f g).val = b.val
  language_raise_prod : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) (F G : LanguagePresheaf frame k), languageRaise h (languageProd frame hk F G) = languageProd frame hl (languageRaise h F) (languageRaise h G)
  language_raise_sum : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) {a b : A} (hab : a ≠ b) (F G : LanguagePresheaf frame k), languageRaise h (languageSum frame hk hab F G) = languageSum frame hl hab (languageRaise h F) (languageRaise h G)
  language_raise_pullback : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) {X Y Z : LanguagePresheaf frame k} (f : LanguageHom X Z) (g : LanguageHom Y Z), languageRaise h (languagePullback frame hk f g) =
          languagePullback frame hl (languageRaiseMap h f) (languageRaiseMap h g)
  language_quotient_effective : ∀ {k : Nat} (hk : 3 ≤ k) (F : LanguagePresheaf frame k) (R : NRel A) (HR : EquivLaw frame.mem frame.site F.data R) (hR : NDef frame.mem k R), let Q := languageQuotient frame hk F R HR hR
    let q := languageQuotMap frame hk F R HR hR
    PointwiseSurjective Q.data q.val ∧ (∀ c x y, R c x y ↔ ∃ s, q.val c x s ∧ q.val c y s)
  language_quotient_universal : ∀ {k l : Nat} (hk : 3 ≤ k) (hkl : k+1 ≤ l) (F : LanguagePresheaf frame k) (R : NRel A) (HR : EquivLaw frame.mem frame.site F.data R) (hR : NDef frame.mem k R) (G : LanguagePresheaf frame l) (h : LanguageHom (languageRaise (by omega : k ≤ l) F) G) (hc : ConstantOn R h.val), ∃! t : LanguageHom (languageRaise hkl (languageQuotient frame hk F R HR hR)) G,
          CompN (languageQuotMap frame hk F R HR hR).val t.val = h.val
  language_mono_iff_pointwise : ∀ {k : Nat} (hk : 3 ≤ k) {F G : LanguagePresheaf frame k} (t : LanguageHom F G), LanguageMono t ↔ PointwiseInjective t.val
  language_image_factorization : ∀ {k : Nat} (hk : 3 ≤ k) {F G : LanguagePresheaf frame k} (t : LanguageHom F G), PointwiseSurjective (languageImage frame hk t).data (languageImageFactor frame hk t).val ∧
        LanguageMono (languageImageInclusion frame hk t) ∧
        CompN (languageImageFactor frame hk t).val (languageImageInclusion frame hk t).val = t.val
  language_pb_surjective : ∀ {k : Nat} (hk : 3 ≤ k) {Y X B : LanguagePresheaf frame k} (q : LanguageHom Y B) (f : LanguageHom X B) (hf : PointwiseSurjective B.data f.val), PointwiseSurjective Y.data (languagePBFst frame hk q f).val
  language_surjection_coequalizer : ∀ {k : Nat} (hk : 3 ≤ k) {F G H : LanguagePresheaf frame k} (t : LanguageHom F G) (ht : PointwiseSurjective G.data t.val) (h : LanguageHom F H) (he : CompN (languagePBFst frame hk t t).val h.val = CompN (languagePBSnd frame hk t t).val h.val), ∃! u : LanguageHom G H, CompN t.val u.val = h.val
  language_coproduct_stable : ∀ {k : Nat} (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) {X Y Z : LanguagePresheaf frame k} (f : LanguageHom Z (languageSum frame hk hab X Y)), ∃ i : LanguageHom Z (languageSum frame hk hab (languageSumPullLeft frame hk hab f) (languageSumPullRight frame hk hab f)),
          CompN (languageSumComparison frame hk hab f).val i.val = IdN (languageSum frame hk hab (languageSumPullLeft frame hk hab f) (languageSumPullRight frame hk hab f)).data ∧
          CompN i.val (languageSumComparison frame hk hab f).val = IdN Z.data
  language_coproduct_disjoint : ∀ {k : Nat} (hk : 3 ≤ k) {a b : A} (hab : a ≠ b) (X Y : LanguagePresheaf frame k), (languagePullback frame hk (languageInl frame hk hab X Y) (languageInr frame hk hab X Y)).data = ZeroP
  exp_quotient_natural : ∀ {X X' F F' G G' : Presheaf frame} (p : PHom X' X) (s : PHom F' F) (t : PHom G G'), ∃! M : ExpClasses frame X F G → ExpClasses frame X' F' G',
          ∀ x, expRead frame X' F' G' (M x) = ReindexFamily p.val s.val t.val (expRead frame X F G x)
  exp_quotient_hom_square : ∀ {X X' F F' G G' : Presheaf frame} (p : PHom X' X) (s : PHom F' F) (t : PHom G G') (M : ExpClasses frame X F G → ExpClasses frame X' F' G') (hM : ∀ x, expRead frame X' F' G' (M x) = ReindexFamily p.val s.val t.val (expRead frame X F G x)) (x : ExpClasses frame X F G), FamilyOf frame.mem ((gradedExpEquiv frame X' F' G') (M x)).val =
          ReindexFamily p.val s.val t.val (FamilyOf frame.mem ((gradedExpEquiv frame X F G) x).val)
  power_quotient_natural : ∀ {X X' F F' : Presheaf frame} (e : A) (p : PHom X' X) (s : PHom F' F), ∃! M : PowerClasses frame X F e → PowerClasses frame X' F' e,
          ∀ x, powerRead frame X' F' e (M x) = ReindexPred p.val s.val (powerRead frame X F e x)
  power_quotient_subobject_square : ∀ {X X' F F' : Presheaf frame} (e : A) (p : PHom X' X) (s : PHom F' F) (M : PowerClasses frame X F e → PowerClasses frame X' F' e) (hM : ∀ x, powerRead frame X' F' e (M x) = ReindexPred p.val s.val (powerRead frame X F e x)) (x : PowerClasses frame X F e), AcrossProduct frame.mem ((subobjectPredicateEquiv (prodPresheaf frame X' F'))
          ((gradedPowerSubobjectEquiv frame X' F' e) (M x))).val =
        ReindexPred p.val s.val (AcrossProduct frame.mem ((subobjectPredicateEquiv (prodPresheaf frame X F))
          ((gradedPowerSubobjectEquiv frame X F e) x)).val)
  dep_quotient_natural : ∀ {X X' B F D D' : Presheaf frame} (q : PHom X B) (q' : PHom X' B) (f : PHom F B) (g : PHom D F) (g' : PHom D' F) (p : PHom X' X) (t : PHom D D') (hp : CompN p.val q.val = q'.val) (ht : CompN t.val g'.val = g.val), ∃! M : DepClasses q f g → DepClasses q' f g',
          ∀ x, depRead q' f g' (M x) = ReindexDep p.val t.val (depRead q f g x)
  dep_quotient_slice_square : ∀ {X X' B F D D' : Presheaf frame} (q : PHom X B) (q' : PHom X' B) (f : PHom F B) (g : PHom D F) (g' : PHom D' F) (p : PHom X' X) (t : PHom D D') (M : DepClasses q f g → DepClasses q' f g') (hM : ∀ x, depRead q' f g' (M x) = ReindexDep p.val t.val (depRead q f g x)) (x : DepClasses q f g), FamilyOf frame.mem ((gradedDepSliceEquiv q' f g') (M x)).val.val =
          ReindexDep p.val t.val (FamilyOf frame.mem ((gradedDepSliceEquiv q f g) x).val.val)
  exp_quotient_identity : ∀ (X F G : Presheaf frame) (M : ExpClasses frame X F G → ExpClasses frame X F G) (hM : ∀ x, expRead frame X F G (M x) = ReindexFamily (IdN X.data) (IdN F.data) (IdN G.data) (expRead frame X F G x)), M = id
  exp_quotient_composition : ∀ (X F G X' F' G' X'' F'' G'' : Presheaf frame) (p p' s s' t t' : NRel A) (M : ExpClasses frame X F G → ExpClasses frame X' F' G') (N : ExpClasses frame X' F' G' → ExpClasses frame X'' F'' G'') (P : ExpClasses frame X F G → ExpClasses frame X'' F'' G'') (hM : ∀ x, expRead frame X' F' G' (M x) = ReindexFamily p s t (expRead frame X F G x)) (hN : ∀ x, expRead frame X'' F'' G'' (N x) = ReindexFamily p' s' t' (expRead frame X' F' G' x)) (hP : ∀ x, expRead frame X'' F'' G'' (P x) = ReindexFamily (CompN p' p) (CompN s' s) (CompN t t') (expRead frame X F G x)), N ∘ M = P
  power_quotient_identity : ∀ (X F : Presheaf frame) (e : A) (M : PowerClasses frame X F e → PowerClasses frame X F e) (hM : ∀ x, powerRead frame X F e (M x) = ReindexPred (IdN X.data) (IdN F.data) (powerRead frame X F e x)), M = id
  power_quotient_composition : ∀ (X F X' F' X'' F'' : Presheaf frame) (e : A) (p p' s s' : NRel A) (M : PowerClasses frame X F e → PowerClasses frame X' F' e) (N : PowerClasses frame X' F' e → PowerClasses frame X'' F'' e) (P : PowerClasses frame X F e → PowerClasses frame X'' F'' e) (hM : ∀ x, powerRead frame X' F' e (M x) = ReindexPred p s (powerRead frame X F e x)) (hN : ∀ x, powerRead frame X'' F'' e (N x) = ReindexPred p' s' (powerRead frame X' F' e x)) (hP : ∀ x, powerRead frame X'' F'' e (P x) = ReindexPred (CompN p' p) (CompN s' s) (powerRead frame X F e x)), N ∘ M = P
  dep_quotient_identity : ∀ {X B F D : Presheaf frame} (q : PHom X B) (f : PHom F B) (g : PHom D F) (M : DepClasses q f g → DepClasses q f g) (hM : ∀ x, depRead q f g (M x) = ReindexDep (IdN X.data) (IdN D.data) (depRead q f g x)), M = id
  dep_quotient_composition : ∀ {X X' X'' B F D D' D'' : Presheaf frame} (q : PHom X B) (q' : PHom X' B) (q'' : PHom X'' B) (f : PHom F B) (g : PHom D F) (g' : PHom D' F) (g'' : PHom D'' F) (p p' t t' : NRel A) (M : DepClasses q f g → DepClasses q' f g') (N : DepClasses q' f g' → DepClasses q'' f g'') (P : DepClasses q f g → DepClasses q'' f g'') (hM : ∀ x, depRead q' f g' (M x) = ReindexDep p t (depRead q f g x)) (hN : ∀ x, depRead q'' f g'' (N x) = ReindexDep p' t' (depRead q' f g' x)) (hP : ∀ x, depRead q'' f g'' (P x) = ReindexDep (CompN p' p) (CompN t t') (depRead q f g x)), N ∘ M = P
  truth_read_subobject : ∀ (X : Presheaf frame) (e : A) (x : PowerClasses frame X (onePresheaf frame e) e), ((subobjectPredicateEquiv X) ((gradedTruthSubobjectEquiv frame X e) x)).val =
          fun c a => powerRead frame X (onePresheaf frame e) e x c a e
  truth_quotient_natural : ∀ {X X' : Presheaf frame} (e : A) (p : PHom X' X), ∃! M : PowerClasses frame X (onePresheaf frame e) e → PowerClasses frame X' (onePresheaf frame e) e,
          ∀ x, powerRead frame X' (onePresheaf frame e) e (M x) =
            ReindexPred p.val (IdN (onePresheaf frame e).data) (powerRead frame X (onePresheaf frame e) e x)
  language_raise_one : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) (e : A), languageRaise h (languageOne frame hk e) = languageOne frame hl e
  language_raise_zero : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l), languageRaise h (languageZero frame hk) = languageZero frame hl
  language_raise_equalizer : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) {F G : LanguagePresheaf frame k} (f g : LanguageHom F G), languageRaise h (languageEqualizer frame hk f g) =
          languageEqualizer frame hl (languageRaiseMap h f) (languageRaiseMap h g)
  language_raise_image : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) {F G : LanguagePresheaf frame k} (t : LanguageHom F G), languageRaise h (languageImage frame hk t) = languageImage frame hl (languageRaiseMap h t)
  language_raise_composition : ∀ {k : Nat} (hk : 3 ≤ k) {l : Nat} (hl : 3 ≤ l) (h : k ≤ l) {X Y Z : LanguagePresheaf frame k} (f : LanguageHom X Y) (g : LanguageHom Y Z), languageRaiseMap h (languageCompose hk f g) = languageCompose hl (languageRaiseMap h f) (languageRaiseMap h g)
  language_equalizer_equation : ∀ {k : Nat} (hk : 3 ≤ k) {F G : LanguagePresheaf frame k} (f g : LanguageHom F G), CompN (languageEqIncl frame hk f g).val f.val = CompN (languageEqIncl frame hk f g).val g.val
  language_pullback_equation : ∀ {k : Nat} (hk : 3 ≤ k) {X Y Z : LanguagePresheaf frame k} (f : LanguageHom X Z) (g : LanguageHom Y Z), CompN (languagePBFst frame hk f g).val f.val = CompN (languagePBSnd frame hk f g).val g.val
  language_factor_through_mono : ∀ {k : Nat} (hk : 3 ≤ k) {X Y F : LanguagePresheaf frame k} (s : LanguageHom X F) (t : LanguageHom Y F) (ht : LanguageMono t), PredLe (ImagePred s.val) (ImagePred t.val) ↔
          ∃ u : LanguageHom X Y, CompN u.val t.val = s.val
  exponential_reindex_graph : ∀ (m : Membership A) (finite : FirstFiniteSets m) (p s t : NRel A) (R : R4 A), MapOf m (ReindexFamily p s t R) = CompN (CompN (TensorN m p s) (MapOf m R)) t
  power_reindex_graph : ∀ (m : Membership A) (T : Theory m) (finite : FirstFiniteSets m) (p s : NRel A) (R : NRel A), ProductPred m (ReindexPred p s R) = PullPred (TensorN m p s) (ProductPred m R)

def HasCompleteMRPPT (m : Membership A) : Prop := HasMRPPT m ∧
  ∀ (T : Theory m) (finite : FirstFiniteSets m) (C : CatFields A) (L : CatLaws m C),
    CompletionAt ⟨m,C,T,finite,L⟩

end MLEST.MRPPT
