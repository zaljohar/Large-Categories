import MLEST.MRPPT.Pullbacks
import MLEST.MRPPT.DependentTransitions

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {S : Frame A}

def OverHom {X Y B : Presheaf S} (f : PHom X B) (g : PHom Y B) :=
  {h : PHom X Y // CompN h.val g.val = f.val}

theorem pullback_snd_at {X F B : Presheaf S} {q : PHom X B} {f : PHom F B}
    {c p x a : A} (hp : Pair1 S.mem x a p)
    (hf : (pullbackPresheaf S q f).data.fib c p) :
    (pullbackSnd S q f).val c p a := by
  obtain ⟨b, hq, hf'⟩ := (pullback_fiber S q f hp).mp hf
  exact ⟨p, ⟨hf, rfl⟩, x, hp, (q.property.1.typed c x b hq).1, (f.property.1.typed c a b hf').1⟩

theorem pullback_snd_pair {X F B : Presheaf S} {q : PHom X B} {f : PHom F B}
    {c p x a a' : A} (hp : Pair1 S.mem x a p) (h : (pullbackSnd S q f).val c p a') :
    a = a' := by
  obtain ⟨p', ⟨_, he⟩, x', hp', _, _⟩ := h
  subst p'
  exact (pair_coordinates hp hp').2

theorem pullback_family_law {X B F D : Presheaf S}
    {q : PHom X B} {f : PHom F B} {g : PHom D F}
    (h : OverHom (pullbackSnd S q f) g) :
    FamilyLaw S.mem S.site X.data F.data D.data (FamilyOf S.mem h.val.val) ∧
      DepFamily q.val f.val g.val (FamilyOf S.mem h.val.val) := by
  have hl := h.val.property.1
  constructor
  · constructor
    · rintro c x a y ⟨p, hp, hpy⟩
      obtain ⟨hx, hy⟩ := hl.typed c p y hpy
      obtain ⟨b, hq, hf⟩ := (pullback_fiber S q f hp).mp hx
      exact ⟨(q.property.1.typed c x b hq).1, (f.property.1.typed c a b hf).1, hy⟩
    · rintro c d u x a y x' a' y' hu ⟨p, hp, hpy⟩ hx ha hy
      obtain ⟨p', hp'⟩ := exists_pair S.finite x' a'
      have hAct : (prodPresheaf S X F).data.act u p p' := ⟨x, a, x', a', hp, hp', hx, ha⟩
      have hSt := agreeAt_law B.laws
        (composePHom S (prodFst S X F) q).property.1 (composePHom S (prodSnd S X F) f).property.1
      have hAgree := ((hl.typed d p y hpy).1).2
      have hAgree' := hSt.stable c d u p p' hu hAct hAgree
      exact ⟨p', hp', hl.natural c d u p p' y y' hu
        ⟨hAct, c, d, hu, hAgree, hAgree'⟩ hpy hy⟩
  · constructor
    · rintro c x a y ⟨p, hp, hpy⟩
      have hpf := (hl.typed c p y hpy).1
      have hga : CompN h.val.val g.val c p a := by
        rw [h.property]
        exact pullback_snd_at hp hpf
      obtain ⟨y', hy', hg⟩ := hga
      have he := nat_unique hl hy' hpy
      subst y'
      exact ⟨(pullback_fiber S q f hp).mp hpf, hg⟩
    · intro c x a b hq hf
      obtain ⟨p, hp⟩ := exists_pair S.finite x a
      obtain ⟨y, hy, huniq⟩ := hl.total c p ((pullback_fiber S q f hp).mpr ⟨b, hq, hf⟩)
      refine ⟨y, ⟨p, hp, hy⟩, ?_⟩
      rintro y' ⟨p', hp', hy'⟩
      have eq := pair_code_unique S.theory.ext1 hp' hp
      subst p'
      exact huniq y' hy'

theorem pullback_map_law {X B F D : Presheaf S}
    {q : PHom X B} {f : PHom F B} {g : PHom D F}
    (R : RepresentedDepFamily S.mem S.site X.data F.data D.data q.val f.val g.val) :
    NatLaw S.mem S.site (pullbackPresheaf S q f).data D.data (MapOf S.mem R.val) := by
  obtain ⟨hr, hg, _⟩ := R.property
  constructor
  · rintro c p y ⟨x, a, hp, hR⟩
    exact ⟨(pullback_fiber S q f hp).mpr (hg.1 c x a y hR).1, (hr.typed c x a y hR).2.2⟩
  · intro c p hpf
    obtain ⟨x, a, hp, _, _⟩ := hpf.1
    obtain ⟨b, hb, hb'⟩ := (pullback_fiber S q f hp).mp hpf
    obtain ⟨y, hy, hyu⟩ := hg.2 c x a b hb hb'
    refine ⟨y, ⟨x, a, hp, hy⟩, ?_⟩
    rintro y' ⟨x', a', hp', hy'⟩
    obtain ⟨ex, ea⟩ := pair_coordinates hp' hp
    subst x'
    subst a'
    exact hyu y' hy'
  · rintro c d u p p' y y' hu ⟨⟨x, a, x', a', hp, hp', hx, ha⟩, _⟩ ⟨z, b, hpb, hR⟩ hy
    obtain ⟨ez, eb⟩ := pair_coordinates hpb hp
    subst z
    subst b
    exact ⟨x', a', hp', hr.stable c d u x a y x' a' y' hu hR hx ha hy⟩

noncomputable def depFamilySliceEquiv {X B F D : Presheaf S}
    (q : PHom X B) (f : PHom F B) (g : PHom D F) :
    RepresentedDepFamily S.mem S.site X.data F.data D.data q.val f.val g.val ≃
      OverHom (pullbackSnd S q f) g where
  toFun R := by
    refine ⟨⟨MapOf S.mem R.val, pullback_map_law R, map_of_rep S.theory S.finite R.property.2.2⟩, ?_⟩
    funext c p a
    apply propext
    constructor
    · rintro ⟨y, ⟨x, a', hp, hR⟩, hy⟩
      obtain ⟨hguard, hgy⟩ := R.property.2.1.1 c x a' y hR
      have eq := nat_unique g.property.1 hy hgy
      subst a
      exact pullback_snd_at hp ((pullback_fiber S q f hp).mpr hguard)
    · intro h
      have hpf := ((pullbackSnd S q f).property.1.typed c p a h).1
      obtain ⟨x, a', hp, _, _⟩ := hpf.1
      have eq := pullback_snd_pair hp h
      subst a'
      obtain ⟨b, hq, hf⟩ := (pullback_fiber S q f hp).mp hpf
      obtain ⟨y, hy, _⟩ := R.property.2.1.2 c x a b hq hf
      exact ⟨y, ⟨x, a, hp, hy⟩, (R.property.2.1.1 c x a y hy).2⟩
  invFun h :=
    ⟨FamilyOf S.mem h.val.val, (pullback_family_law h).1, (pullback_family_law h).2,
      family_of_rep S.theory S.finite h.val.property.2⟩
  left_inv R := Subtype.ext (family_map S.finite R.val)
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext c p y
    apply propext
    constructor
    · rintro ⟨x, a, hp, p', hp', h⟩
      exact pair_code_unique S.theory.ext1 hp' hp ▸ h
    · intro hy
      obtain ⟨⟨x, a, hp, _, _⟩, _⟩ := (h.val.property.1.typed c p y hy).1
      exact ⟨x, a, hp, p, hp, hy⟩

noncomputable def gradedDepSliceEquiv {X B F D : Presheaf S}
    (q : PHom X B) (f : PHom F B) (g : PHom D F) :
    Quotient (depStageSetoid S.theory S.finite S.laws X.laws B.laws
      (F := F.data) (D := D.data) (q := q.val) (f := f.val) (g := g.val)) ≃
      OverHom (pullbackSnd S q f) g :=
  (gradedDepFamilyEquiv S.theory S.finite S.laws X.laws B.laws X.finiteRep F.finiteRep D.finiteRep
    q.property.1 q.property.2 f.property.1).trans (depFamilySliceEquiv q f g)

end MLEST.MRPPT
