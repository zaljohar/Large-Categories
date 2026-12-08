import MLEST.Feferman.Operational.KanNaturalityLimit

/-! Identity, composition and interchange at the readout level. Combined
with mapRead_unique and mapRead_comp these give coherence of the induced
maps of directed limits. The graph of an identity is also represented. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {B C S : CatFields A}

def IdentityRead (m : Membership A) (C : CatFields A) (O : BinaryRel A) : BinaryRel A :=
  fun b v => ∃ c, O b c ∧ Id m C c v

theorem identity_read_finite (U : GraphModel m) {O : BinaryRel A}
    (HO : FiniteBinary m O) : FiniteBinary m (IdentityRead m C O) := by
  obtain ⟨k,g,hk,G⟩ := HO
  have E : ∃ e, ExactBin m (k+1) e (IdentityRead m C (Bin m k g)) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨e,E⟩ := E
  exact ⟨k+1,e,by omega,fun z => by
    simpa only [IdentityRead,ExactBin,bin_read U.finite G] using E z⟩

theorem identity_read_natural (LC : CatLaws m C) {o f : BinaryRel A}
    (M : ReadMaps m B C o f) (unique : ∀ u v w, f u v → f u w → v=w) :
    NatRead m B C o f o f (IdentityRead m C o) := by
  constructor
  · rintro b v ⟨c,hc,hv⟩
    exact ⟨(M.objectTyped b c hc).1,c,c,hc,hc,ident_hom LC hv⟩
  · intro b hb
    obtain ⟨c,hc,hcu⟩ := M.objectTotal b hb
    obtain ⟨i,hi,_⟩ := ident_exists LC (M.objectTyped b c hc).2
    refine ⟨i,⟨c,hc,hi⟩,?_⟩
    rintro j ⟨d,hd,hj⟩
    have eq := hcu d hd; subst d
    exact ident_unique LC hj hi
  · rintro b b' u fv gv v v' x y hu hf hg ⟨c,hc,hv⟩ ⟨d,hd,hv'⟩ hx hy
    have eq := unique u gv fv hg hf; subst gv
    have hh := M.arrowTyped b b' u c d fv hu hc hd hf
    exact (co_unique LC hx (co_leftId LC hh hv')).trans (co_unique LC hy (co_rightId LC hh hv)).symm

theorem vertical_read_left_id (LC : CatLaws m C) {o f p g P : BinaryRel A}
    (M : ReadMaps m B C o f) (N : NatRead m B C o f p g P) :
    VerticalRead m C (IdentityRead m C o) P = P := by
  funext b z
  apply propext
  constructor
  · rintro ⟨i,v,⟨c,hc,hi⟩,hv,hz⟩
    obtain ⟨hb,c',d,hc',_,hvH⟩ := N.typed b v hv
    obtain ⟨a,_,hu⟩ := M.objectTotal b hb
    have eq := (hu c' hc').trans (hu c hc).symm; subst c'
    have eq := co_unique LC hz (co_rightId LC hvH hi)
    exact eq.symm ▸ hv
  · intro hz
    obtain ⟨_,c,d,hc,_,hzH⟩ := N.typed b z hz
    obtain ⟨i,hi,_⟩ := ident_exists LC (hom_objs LC hzH).1
    exact ⟨i,z,⟨c,hc,hi⟩,hz,co_rightId LC hzH hi⟩

theorem vertical_read_right_id (LC : CatLaws m C) {o f p g P : BinaryRel A}
    (M : ReadMaps m B C p g) (N : NatRead m B C o f p g P) :
    VerticalRead m C P (IdentityRead m C p) = P := by
  funext b z
  apply propext
  constructor
  · rintro ⟨v,i,hv,⟨d,hd,hi⟩,hz⟩
    obtain ⟨hb,c,d',_,hd',hvH⟩ := N.typed b v hv
    obtain ⟨a,_,hu⟩ := M.objectTotal b hb
    have eq := (hu d' hd').trans (hu d hd).symm; subst d'
    have eq := co_unique LC hz (co_leftId LC hvH hi)
    exact eq.symm ▸ hv
  · intro hz
    obtain ⟨_,c,d,_,hd,hzH⟩ := N.typed b z hz
    obtain ⟨i,hi,_⟩ := ident_exists LC (hom_objs LC hzH).2
    exact ⟨z,i,hz,⟨d,hd,hi⟩,co_leftId LC hzH hi⟩

theorem whisker_identity_read (O P : BinaryRel A) :
    WhiskerRead O (IdentityRead m C P) = IdentityRead m C (JoinRead O P) := by
  funext a v
  apply propext
  constructor
  · rintro ⟨b,hb,c,hc,hi⟩; exact ⟨c,⟨b,hb,hc⟩,hi⟩
  · rintro ⟨c,⟨b,hb,hc⟩,hi⟩; exact ⟨b,hb,c,hc,hi⟩

-- These equations are equalities of actual graph relations, not just
-- isomorphisms of abstract categories. They specialize to the pre/post
-- operations of KanNaturality via the bridges stage_readout_iff and
-- along_readout_iff.
theorem readout_post_comp (LS : CatLaws m S) (LC : CatLaws m C)
    {ko kf o f p g e h j k P T V : BinaryRel A}
    (KM : ReadMaps m S B ko kf) (ofun : ∀ a b c, ko a b → ko a c → b=c)
    (afun : ∀ u v w, kf u v → kf u w → v=w)
    (M₁ : ReadMaps m B C p g) (M₂ : ReadMaps m B C e h)
    (N : NatRead m S C o f (JoinRead ko p) (JoinRead kf g) P)
    (TN : NatRead m B C p g e h T) (VN : NatRead m B C e h j k V) :
    VerticalRead m C (VerticalRead m C P (WhiskerRead ko T)) (WhiskerRead ko V) =
      VerticalRead m C P (WhiskerRead ko (VerticalRead m C T V)) := by
  rw [vertical_assoc_nat LC (read_maps_join LS KM M₁) (read_maps_join LS KM M₂) N
    (whisker_natural LS KM afun TN) (whisker_natural LS KM afun VN)]
  rw [whisker_vertical ko T V ofun]

theorem readout_prepost_interchange (LC : CatLaws m C)
    {o f p g e h j k T P V : BinaryRel A}
    (M₁ : ReadMaps m S C p g) (M₂ : ReadMaps m S C e h)
    (TN : NatRead m S C o f p g T) (N : NatRead m S C p g e h P)
    (VN : NatRead m S C e h j k V) :
    VerticalRead m C (VerticalRead m C T P) V = VerticalRead m C T (VerticalRead m C P V) :=
  vertical_assoc_nat LC M₁ M₂ TN N VN

end MLEST.Feferman.Operational
