import MLEST.MRPPT.SliceFamilies

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {S : Frame A}

theorem pullback_fst_at {Y X B : Presheaf S} {q : PHom Y B} {f : PHom X B}
    {c p y x : A} (hp : Pair1 S.mem y x p)
    (hf : (pullbackPresheaf S q f).data.fib c p) :
    (pullbackFst S q f).val c p y := by
  obtain ⟨b, hq, hf'⟩ := (pullback_fiber S q f hp).mp hf
  exact ⟨p, ⟨hf, rfl⟩, x, hp, (q.property.1.typed c y b hq).1, (f.property.1.typed c x b hf').1⟩

theorem pullback_coordinates {Y X B : Presheaf S} {q : PHom Y B} {f : PHom X B}
    {c p y : A} (h : (pullbackFst S q f).val c p y) :
    ∃ x b, q.val c y b ∧ f.val c x b ∧ (pullbackSnd S q f).val c p x := by
  obtain ⟨p', ⟨hpf, he⟩, x, hp, _, _⟩ := h
  subst p'
  obtain ⟨b, hq, hf⟩ := (pullback_fiber S q f hp).mp hpf
  exact ⟨x, b, hq, hf, pullback_snd_at hp hpf⟩

theorem existsPred_beckChevalley {Y X B : Presheaf S}
    (q : PHom Y B) (f : PHom X B) (U : Pred A) :
    PullPred q.val (ExistsPred f.val U) =
      ExistsPred (pullbackFst S q f).val (PullPred (pullbackSnd S q f).val U) := by
  funext c y
  apply propext
  constructor
  · rintro ⟨b, hq, x, hf, hU⟩
    obtain ⟨p, hp⟩ := exists_pair S.finite y x
    have hpf := (pullback_fiber S q f hp).mpr ⟨b, hq, hf⟩
    exact ⟨p, pullback_fst_at hp hpf, x, pullback_snd_at hp hpf, hU⟩
  · rintro ⟨p, hp, x, hx, hU⟩
    obtain ⟨x', b, hq, hf, hx'⟩ := pullback_coordinates hp
    have he := nat_unique (pullbackSnd S q f).property.1 hx' hx
    subst x'
    exact ⟨b, hq, x, hf, hU⟩

theorem forallPred_beckChevalley {Y X B : Presheaf S}
    (q : PHom Y B) (f : PHom X B) (U : Pred A) :
    PullPred q.val (ForallPred S.mem S.site B.data f.val U) =
      ForallPred S.mem S.site Y.data (pullbackFst S q f).val
        (PullPred (pullbackSnd S q f).val U) := by
  funext c y
  apply propext
  constructor
  · rintro ⟨b, hq, hb, ha⟩
    refine ⟨(q.property.1.typed c y b hq).1, ?_⟩
    intro d u y' p hu hy' hp
    obtain ⟨x, b', hq', hf, hx⟩ := pullback_coordinates hp
    obtain ⟨b'', hb'', _⟩ := B.laws.total d c u b hu hb
    have hq'' := q.property.1.natural d c u y y' b b'' hu hy' hq hb''
    have he := nat_unique q.property.1 hq' hq''
    subst b'
    exact ⟨x, hx, ha d u b'' x hu hb'' hf⟩
  · rintro ⟨hy, ha⟩
    obtain ⟨b, hq, _⟩ := q.property.1.total c y hy
    refine ⟨b, hq, (q.property.1.typed c y b hq).2, ?_⟩
    intro d u b' x hu hb' hf
    obtain ⟨y', hy', _⟩ := Y.laws.total d c u y hu hy
    have hq' := q.property.1.natural d c u y y' b b' hu hy' hq hb'
    obtain ⟨p, hp⟩ := exists_pair S.finite y' x
    have hpf := (pullback_fiber S q f hp).mpr ⟨b', hq', hf⟩
    obtain ⟨x', hx', hU⟩ := ha d u y' p hu hy' (pullback_fst_at hp hpf)
    have he := nat_unique (pullbackSnd S q f).property.1 hx' (pullback_snd_at hp hpf)
    exact he ▸ hU

end MLEST.MRPPT
