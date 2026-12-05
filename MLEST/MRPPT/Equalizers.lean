import MLEST.MRPPT.PowerColimit

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

def AgreeAt (f g : NRel A) : Pred A :=
  fun c x => ∃ y, f c x y ∧ g c x y

theorem agreeAt_law {F G : PData A} (HG : PshLaw m C G) {f g : NRel A}
    (hf : NatLaw m C F G f) (hg : NatLaw m C F G g) :
    PredLaw m C F (AgreeAt f g) := by
  constructor
  · rintro c x ⟨y, h, _⟩
    exact (hf.typed c x y h).1
  · rintro c d u x x' hu hx ⟨y, h, h'⟩
    obtain ⟨y', hy, _⟩ := HG.total c d u y hu (hf.typed d x y h).2
    exact ⟨y', hf.natural c d u x x' y y' hu hx h hy,
      hg.natural c d u x x' y y' hu hx h' hy⟩

theorem agreeAt_rep (T : Theory m) (finite : FirstFiniteSets m) {f g : NRel A}
    (hf : FinNRep m f) (hg : FinNRep m g) : FinPredRep m (AgreeAt f g) := by
  obtain ⟨i, hi, hf⟩ := hf
  obtain ⟨j, hj, hg⟩ := hg
  obtain ⟨p, rfl⟩ := nread finite hf
  obtain ⟨q, rfl⟩ := nread finite hg
  have h : DefAt m (max i j + 1) (fun z => ∃ c x, Pair1 m c x z ∧
      AgreeAt (Ter m i p) (Ter m j q) c x) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

def subPresheaf (S : Frame A) (F : Presheaf S) (U : PredicateOn S.mem S.site F.data) :
    Presheaf S :=
  ⟨SubP S.mem S.site F.data U.val, subP_law S.laws F.laws U.property.1.stable, by
    obtain ⟨i, hi, hF⟩ := F.finiteRep
    obtain ⟨j, hj, hU⟩ := U.property.2
    exact ⟨_, by omega, subP_rep S.theory S.finite hi hj hF hU⟩⟩

def subInclusion (S : Frame A) (F : Presheaf S) (U : PredicateOn S.mem S.site F.data) :
    PHom (subPresheaf S F U) F :=
  ⟨IdN (subPresheaf S F U).data, by
    constructor
    · rintro c x y ⟨hx, hy⟩
      subst y
      exact ⟨hx, hx.1⟩
    · exact (idN_law S.laws (subPresheaf S F U).laws).total
    · rintro c d u x x' y y' hu hx ⟨_, he⟩ hy
      subst y
      exact ⟨(act_output S.laws (subPresheaf S F U).laws hu hx).2,
        act_unique F.laws hy hx.1⟩,
    idN_rep S.theory S.finite (subPresheaf S F U).finiteRep⟩

def equalizerPredicate (S : Frame A) {F G : Presheaf S} (f g : PHom F G) :
    PredicateOn S.mem S.site F.data :=
  ⟨AgreeAt f.val g.val, agreeAt_law G.laws f.property.1 g.property.1,
    agreeAt_rep S.theory S.finite f.property.2 g.property.2⟩

def equalizerPresheaf (S : Frame A) {F G : Presheaf S} (f g : PHom F G) : Presheaf S :=
  subPresheaf S F (equalizerPredicate S f g)

def equalizerInclusion (S : Frame A) {F G : Presheaf S} (f g : PHom F G) :
    PHom (equalizerPresheaf S f g) F :=
  subInclusion S F (equalizerPredicate S f g)

theorem subInclusion_comp (S : Frame A) {X F : Presheaf S}
    {U : PredicateOn S.mem S.site F.data} (t : PHom X (subPresheaf S F U)) :
    CompN t.val (subInclusion S F U).val = t.val :=
  comp_idN t.property.1

theorem equalizer_equation (S : Frame A) {F G : Presheaf S} (f g : PHom F G) :
    CompN (equalizerInclusion S f g).val f.val = CompN (equalizerInclusion S f g).val g.val := by
  funext c x y
  apply propext
  constructor
  · rintro ⟨a, ⟨hx, ha⟩, h⟩
    subst a
    obtain ⟨z, hz, hz'⟩ := hx.2
    exact ⟨x, ⟨hx, rfl⟩, nat_unique f.property.1 hz h ▸ hz'⟩
  · rintro ⟨a, ⟨hx, ha⟩, h⟩
    subst a
    obtain ⟨z, hz, hz'⟩ := hx.2
    exact ⟨x, ⟨hx, rfl⟩, nat_unique g.property.1 hz' h ▸ hz⟩

theorem equalizer_universal (S : Frame A) {X F G : Presheaf S} (f g : PHom F G)
    (h : PHom X F) (he : CompN h.val f.val = CompN h.val g.val) :
    ∃! t : PHom X (equalizerPresheaf S f g),
      CompN t.val (equalizerInclusion S f g).val = h.val := by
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
  let t : PHom X (equalizerPresheaf S f g) :=
    ⟨h.val, restrict_nat_target S.laws h.property.1 hAgree, h.property.2⟩
  refine ⟨t, subInclusion_comp S t, fun r hr => Subtype.ext ?_⟩
  exact (subInclusion_comp S r).symm.trans hr

end MLEST.MRPPT
