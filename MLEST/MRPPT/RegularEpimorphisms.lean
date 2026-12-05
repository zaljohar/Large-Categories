import MLEST.MRPPT.BeckChevalley
import MLEST.MRPPT.Images

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {S : Frame A} {m : Membership A}

theorem pullback_pointwise_surjective {Y X B : Presheaf S} (q : PHom Y B) (f : PHom X B)
    (hf : PointwiseSurjective B.data f.val) :
    PointwiseSurjective Y.data (pullbackFst S q f).val := by
  intro c y hy
  obtain ⟨b, hq, _⟩ := q.property.1.total c y hy
  obtain ⟨x, hx⟩ := hf c b (q.property.1.typed c y b hq).2
  obtain ⟨p, hp⟩ := exists_pair S.finite y x
  exact ⟨p, pullback_fst_at hp ((pullback_fiber S q f hp).mpr ⟨b, hq, hx⟩)⟩

def DescendN (t h : NRel A) : NRel A := fun c y z => ∃ x, t c x y ∧ h c x z

theorem descendN_rep (T : Theory m) (finite : FirstFiniteSets m)
    {t h : NRel A} (ht : FinNRep m t) (hh : FinNRep m h) : FinNRep m (DescendN t h) := by
  obtain ⟨i, hi, ht⟩ := ht
  obtain ⟨j, hj, hh⟩ := hh
  obtain ⟨p, rfl⟩ := nread finite ht
  obtain ⟨q, rfl⟩ := nread finite hh
  have h : DefAt m (max i j + 1) (fun z => ∃ c y w, Triple1 m c y w z ∧
    DescendN (Ter m i p) (Ter m j q) c y w) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

theorem surjection_coequalizes_kernel_pair {F G H : Presheaf S} (t : PHom F G)
    (ht : PointwiseSurjective G.data t.val) (h : PHom F H)
    (he : CompN (pullbackFst S t t).val h.val = CompN (pullbackSnd S t t).val h.val) :
    ∃! u : PHom G H, CompN t.val u.val = h.val := by
  have constant (c x x' y z : A) (htx : t.val c x y) (htx' : t.val c x' y)
      (hx : h.val c x z) : h.val c x' z := by
    obtain ⟨p, hp⟩ := exists_pair S.finite x x'
    have hpf := (pullback_fiber S t t hp).mpr ⟨y, htx, htx'⟩
    have hc : CompN (pullbackSnd S t t).val h.val c p z := he ▸ ⟨x, pullback_fst_at hp hpf, hx⟩
    obtain ⟨w, hw, hw'⟩ := hc
    have hwx := pullback_snd_pair hp hw
    subst w
    exact hw'
  let u : PHom G H := ⟨DescendN t.val h.val, by
    constructor
    · rintro c y z ⟨x, htx, hx⟩
      exact ⟨(t.property.1.typed c x y htx).2, (h.property.1.typed c x z hx).2⟩
    · intro c y hy
      obtain ⟨x, htx⟩ := ht c y hy
      obtain ⟨z, hz, hzu⟩ := h.property.1.total c x (t.property.1.typed c x y htx).1
      refine ⟨z, ⟨x, htx, hz⟩, ?_⟩
      rintro z' ⟨x', htx', hz'⟩
      exact hzu z' (constant c x' x y z' htx' htx hz')
    · rintro c d v y y' z z' hv hy ⟨x, htx, hx⟩ hz
      obtain ⟨x', hxx', _⟩ := F.laws.total c d v x hv (t.property.1.typed d x y htx).1
      exact ⟨x', t.property.1.natural c d v x x' y y' hv hxx' htx hy,
        h.property.1.natural c d v x x' z z' hv hxx' hx hz⟩,
    descendN_rep S.theory S.finite t.property.2 h.property.2⟩
  have hu : CompN t.val u.val = h.val := by
    funext c x z
    apply propext
    constructor
    · rintro ⟨y, htx, x', htx', hx'⟩
      exact constant c x' x y z htx' htx hx'
    · intro hx
      obtain ⟨y, htx, _⟩ := t.property.1.total c x (h.property.1.typed c x z hx).1
      exact ⟨y, htx, x, htx, hx⟩
  refine ⟨u, hu, fun v hv => ?_⟩
  apply Subtype.ext
  funext c y z
  apply propext
  have transfer (v w : PHom G H) (e : CompN t.val v.val = CompN t.val w.val)
      (hvy : v.val c y z) : w.val c y z := by
    obtain ⟨x, htx⟩ := ht c y (v.property.1.typed c y z hvy).1
    have hw : CompN t.val w.val c x z := e ▸ ⟨y, htx, hvy⟩
    obtain ⟨y', hty', hwy'⟩ := hw
    exact nat_unique t.property.1 hty' htx ▸ hwy'
  exact ⟨transfer v u (hv.trans hu.symm), transfer u v (hu.trans hv.symm)⟩

end MLEST.MRPPT
