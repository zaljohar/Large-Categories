import MLEST.MRPPT.Pullbacks

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {S : Frame A} {m : Membership A} {C : CatFields A}

def PointwiseInjective (t : NRel A) : Prop :=
  ∀ c x x' y, t c x y → t c x' y → x = x'

def PointwiseSurjective (G : PData A) (t : NRel A) : Prop :=
  ∀ c y, G.fib c y → ∃ x, t c x y

def LeftCancellable {F G : Presheaf S} (t : PHom F G) : Prop :=
  ∀ (X : Presheaf S) (p q : PHom X F), CompN p.val t.val = CompN q.val t.val → p = q

theorem yonedaN_rep (T : Theory m) (finite : FirstFiniteSets m)
    {F : PData A} (hF : FinPRep m F) (c x : A) :
    FinNRep m (yonedaN m C F c x) := by
  obtain ⟨k, hk, hF⟩ := hF
  obtain ⟨p, q, rfl⟩ := pread finite hF
  have h : DefAt m (k + 1) (fun z => ∃ d u y,
      Triple1 m d u y z ∧ yonedaN m C (readP m k p q) c x d u y) := by fo_def
  exact ⟨k + 1, by omega, comprehend T (by omega) h⟩

theorem mono_iff_pointwise {F G : Presheaf S} (t : PHom F G) :
    LeftCancellable t ↔ PointwiseInjective t.val := by
  constructor
  · intro ht c x x' y hx hx'
    have hf := (t.property.1.typed c x y hx).1
    have hf' := (t.property.1.typed c x' y hx').1
    let Y : Presheaf S := ⟨YonedaP S.mem S.site c, yoneda_law S.laws c,
      ⟨3, by decide, yoneda_rep S.theory S.site c⟩⟩
    let p : PHom Y F := ⟨yonedaN S.mem S.site F.data c x, yonedaN_law S.laws F.laws hf,
      yonedaN_rep S.theory S.finite F.finiteRep c x⟩
    let q : PHom Y F := ⟨yonedaN S.mem S.site F.data c x', yonedaN_law S.laws F.laws hf',
      yonedaN_rep S.theory S.finite F.finiteRep c x'⟩
    obtain ⟨i, hi, hi'⟩ := ident_exists S.laws (F.laws.typedFib c x hf)
    have hp : p.val c i x := ⟨hi', F.laws.ident c i x hi hf⟩
    have hq : q.val c i x' := ⟨hi', F.laws.ident c i x' hi hf'⟩
    have h₁ := yonedaN_unique S.laws G.laws hi (composePHom S p t).property.1 ⟨x, hp, hx⟩
    have h₂ := yonedaN_unique S.laws G.laws hi (composePHom S q t).property.1 ⟨x', hq, hx'⟩
    have he := ht Y p q (h₁.trans h₂.symm)
    have hq' : p.val c i x' := he.symm ▸ hq
    exact nat_unique p.property.1 hp hq'
  · intro ht X p q he
    apply Subtype.ext
    funext c a x
    apply propext
    constructor
    · intro hp
      obtain ⟨y, hy, _⟩ := t.property.1.total c x (p.property.1.typed c a x hp).2
      have hq : CompN q.val t.val c a y := he ▸ ⟨x, hp, hy⟩
      obtain ⟨x', hq', hy'⟩ := hq
      exact ht c x' x y hy' hy ▸ hq'
    · intro hq
      obtain ⟨y, hy, _⟩ := t.property.1.total c x (q.property.1.typed c a x hq).2
      have hp : CompN p.val t.val c a y := he.symm ▸ ⟨x, hq, hy⟩
      obtain ⟨x', hp', hy'⟩ := hp
      exact ht c x' x y hy' hy ▸ hp'

def ImagePred (t : NRel A) : Pred A := fun c y => ∃ x, t c x y

theorem imagePred_law {F G : Presheaf S} (t : PHom F G) :
    PredLaw S.mem S.site G.data (ImagePred t.val) := by
  constructor
  · rintro c y ⟨x, ht⟩
    exact (t.property.1.typed c x y ht).2
  · rintro c d u y y' hu hy ⟨x, ht⟩
    obtain ⟨x', hx, _⟩ := F.laws.total c d u x hu (t.property.1.typed d x y ht).1
    exact ⟨x', t.property.1.natural c d u x x' y y' hu hx ht hy⟩

theorem imagePred_rep (T : Theory m) (finite : FirstFiniteSets m)
    {t : NRel A} (ht : FinNRep m t) : FinPredRep m (ImagePred t) := by
  obtain ⟨k, hk, ht⟩ := ht
  obtain ⟨p, rfl⟩ := nread finite ht
  have h : DefAt m (k + 1) (fun z => ∃ c y, Pair1 m c y z ∧
      ImagePred (Ter m k p) c y) := by fo_def
  exact ⟨k + 1, by omega, comprehend T (by omega) h⟩

def imagePredicate {F G : Presheaf S} (t : PHom F G) : PredicateOn S.mem S.site G.data :=
  ⟨ImagePred t.val, imagePred_law t, imagePred_rep S.theory S.finite t.property.2⟩

def imageFactor {F G : Presheaf S} (t : PHom F G) :
    PHom F (subPresheaf S G (imagePredicate t)) :=
  ⟨t.val, restrict_nat_target S.laws t.property.1 (fun _ x _ h => ⟨x, h⟩), t.property.2⟩

theorem image_factorization {F G : Presheaf S} (t : PHom F G) :
    let U := imagePredicate t
    PointwiseSurjective (subPresheaf S G U).data (imageFactor t).val ∧
      LeftCancellable (subInclusion S G U) ∧
      CompN (imageFactor t).val (subInclusion S G U).val = t.val := by
  refine ⟨fun _ _ h => h.2, ?_, subInclusion_comp S (imageFactor t)⟩
  apply (mono_iff_pointwise _).mpr
  rintro c x x' y ⟨_, h⟩ ⟨_, h'⟩
  exact h.symm.trans h'

end MLEST.MRPPT
