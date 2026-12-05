import MLEST.MRPPT.Equalizers

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type}

def composePHom (S : Frame A) {X Y Z : Presheaf S} (f : PHom X Y) (g : PHom Y Z) :
    PHom X Z :=
  ⟨CompN f.val g.val, compN_law S.laws X.laws Y.laws Z.laws f.property.1 g.property.1,
    compN_rep S.theory S.finite f.property.2 g.property.2⟩

def prodFst (S : Frame A) (X Y : Presheaf S) : PHom (prodPresheaf S X Y) X :=
  ⟨FstN S.mem X.data Y.data, fstN_law S.laws X.laws Y.laws,
    (projections_rep S.theory S.finite X.finiteRep Y.finiteRep).1⟩

def prodSnd (S : Frame A) (X Y : Presheaf S) : PHom (prodPresheaf S X Y) Y :=
  ⟨SndN S.mem X.data Y.data, sndN_law S.laws X.laws Y.laws,
    (projections_rep S.theory S.finite X.finiteRep Y.finiteRep).2⟩

def pullbackPresheaf (S : Frame A) {X Y Z : Presheaf S} (f : PHom X Z) (g : PHom Y Z) :
    Presheaf S :=
  equalizerPresheaf S (composePHom S (prodFst S X Y) f) (composePHom S (prodSnd S X Y) g)

def pullbackInclusion (S : Frame A) {X Y Z : Presheaf S} (f : PHom X Z) (g : PHom Y Z) :
    PHom (pullbackPresheaf S f g) (prodPresheaf S X Y) :=
  equalizerInclusion S (composePHom S (prodFst S X Y) f) (composePHom S (prodSnd S X Y) g)

def pullbackFst (S : Frame A) {X Y Z : Presheaf S} (f : PHom X Z) (g : PHom Y Z) :
    PHom (pullbackPresheaf S f g) X :=
  composePHom S (pullbackInclusion S f g) (prodFst S X Y)

def pullbackSnd (S : Frame A) {X Y Z : Presheaf S} (f : PHom X Z) (g : PHom Y Z) :
    PHom (pullbackPresheaf S f g) Y :=
  composePHom S (pullbackInclusion S f g) (prodSnd S X Y)

theorem pullback_equation (S : Frame A) {X Y Z : Presheaf S} (f : PHom X Z) (g : PHom Y Z) :
    CompN (pullbackFst S f g).val f.val = CompN (pullbackSnd S f g).val g.val := by
  change CompN (CompN (pullbackInclusion S f g).val (prodFst S X Y).val) f.val =
    CompN (CompN (pullbackInclusion S f g).val (prodSnd S X Y).val) g.val
  rw [compN_assoc, compN_assoc]
  exact equalizer_equation S _ _

theorem pullback_universal (S : Frame A) {V X Y Z : Presheaf S}
    (f : PHom X Z) (g : PHom Y Z) (a : PHom V X) (b : PHom V Y)
    (h : CompN a.val f.val = CompN b.val g.val) :
    ∃! s : PHom V (pullbackPresheaf S f g),
      CompN s.val (pullbackFst S f g).val = a.val ∧
      CompN s.val (pullbackSnd S f g).val = b.val := by
  obtain ⟨p, ⟨hpa, hpb⟩, hpu⟩ := product_universal S a b
  have hp : CompN p.val (composePHom S (prodFst S X Y) f).val =
      CompN p.val (composePHom S (prodSnd S X Y) g).val := by
    change CompN p.val (CompN (FstN S.mem X.data Y.data) f.val) =
      CompN p.val (CompN (SndN S.mem X.data Y.data) g.val)
    rw [← compN_assoc, ← compN_assoc, hpa, hpb]
    exact h
  obtain ⟨s, hs, hsu⟩ := equalizer_universal S (composePHom S (prodFst S X Y) f)
    (composePHom S (prodSnd S X Y) g) p hp
  change CompN s.val (pullbackInclusion S f g).val = p.val at hs
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · change CompN s.val (CompN (pullbackInclusion S f g).val (FstN S.mem X.data Y.data)) = a.val
    rw [← compN_assoc, hs, hpa]
  · change CompN s.val (CompN (pullbackInclusion S f g).val (SndN S.mem X.data Y.data)) = b.val
    rw [← compN_assoc, hs, hpb]
  · rintro t ⟨hta, htb⟩
    apply hsu t
    have htp := hpu (composePHom S t (pullbackInclusion S f g)) (by
      constructor
      · change CompN (CompN t.val (pullbackInclusion S f g).val)
          (FstN S.mem X.data Y.data) = a.val
        rw [compN_assoc]
        exact hta
      · change CompN (CompN t.val (pullbackInclusion S f g).val)
          (SndN S.mem X.data Y.data) = b.val
        rw [compN_assoc]
        exact htb)
    exact congrArg Subtype.val htp

theorem pullback_fiber (S : Frame A) {X Y Z : Presheaf S} (f : PHom X Z) (g : PHom Y Z)
    {c p x y : A} (hp : Pair1 S.mem x y p) :
    (pullbackPresheaf S f g).data.fib c p ↔ ∃ z, f.val c x z ∧ g.val c y z := by
  constructor
  · rintro ⟨_, z, ⟨x', ⟨y', hp', _, _⟩, hx⟩, y'', ⟨x'', hp'', _, _⟩, hy⟩
    obtain ⟨ex, _⟩ := pair_coordinates hp' hp
    obtain ⟨_, ey⟩ := pair_coordinates hp'' hp
    subst x'
    subst y''
    exact ⟨z, hx, hy⟩
  · rintro ⟨z, hx, hy⟩
    have hxf := (f.property.1.typed c x z hx).1
    have hyf := (g.property.1.typed c y z hy).1
    exact ⟨⟨x, y, hp, hxf, hyf⟩,
      z, ⟨x, ⟨y, hp, hxf, hyf⟩, hx⟩, ⟨y, ⟨x, hp, hxf, hyf⟩, hy⟩⟩

end MLEST.MRPPT
