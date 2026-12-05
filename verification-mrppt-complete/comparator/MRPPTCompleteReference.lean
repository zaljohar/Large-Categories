import MLEST.MRPPT.Full
import MLEST.MRPPT.CompleteSpecification

namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded
variable {A : Type}
theorem completion_at (frame : Frame A) : CompletionAt frame := by
  constructor
  · intro k hk e X
    exact MLEST.MRPPT.language_terminal (S := frame) (k := k) (hk := hk) (e := e) (X := X)
  · intro k hk X
    exact MLEST.MRPPT.language_initial (S := frame) (k := k) (hk := hk) (X := X)
  · intro k hk X F G f g
    exact MLEST.MRPPT.language_product_universal (S := frame) (k := k) (hk := hk) (X := X) (F := F) (G := G) (f := f) (g := g)
  · intro k hk a b hab F G H f g
    exact MLEST.MRPPT.language_coproduct_universal (S := frame) (k := k) (hk := hk) (a := a) (b := b) (hab := hab) (F := F) (G := G) (H := H) (f := f) (g := g)
  · intro k hk X F G f g h he
    exact MLEST.MRPPT.language_equalizer_universal (S := frame) (k := k) (hk := hk) (X := X) (F := F) (G := G) (f := f) (g := g) (h := h) (he := he)
  · intro k hk V X Y Z f g a b h
    exact MLEST.MRPPT.language_pullback_universal (S := frame) (k := k) (hk := hk) (V := V) (X := X) (Y := Y) (Z := Z) (f := f) (g := g) (a := a) (b := b) (h := h)
  · intro k hk l hl h F G
    exact MLEST.MRPPT.language_raise_prod (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h) (F := F) (G := G)
  · intro k hk l hl h a b hab F G
    exact MLEST.MRPPT.language_raise_sum (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h) (a := a) (b := b) (hab := hab) (F := F) (G := G)
  · intro k hk l hl h X Y Z f g
    exact MLEST.MRPPT.language_raise_pullback (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h) (X := X) (Y := Y) (Z := Z) (f := f) (g := g)
  · intro k hk F R HR hR
    exact MLEST.MRPPT.language_quotient_effective (S := frame) (k := k) (hk := hk) (F := F) (R := R) (HR := HR) (hR := hR)
  · intro k l hk hkl F R HR hR G h hc
    exact MLEST.MRPPT.language_quotient_universal (S := frame) (k := k) (l := l) (hk := hk) (hkl := hkl) (F := F) (R := R) (HR := HR) (hR := hR) (G := G) (h := h) (hc := hc)
  · intro k hk F G t
    exact MLEST.MRPPT.language_mono_iff_pointwise (S := frame) (k := k) (hk := hk) (F := F) (G := G) (t := t)
  · intro k hk F G t
    exact MLEST.MRPPT.language_image_factorization (S := frame) (k := k) (hk := hk) (F := F) (G := G) (t := t)
  · intro k hk Y X B q f hf
    exact MLEST.MRPPT.language_pb_surjective (S := frame) (k := k) (hk := hk) (Y := Y) (X := X) (B := B) (q := q) (f := f) (hf := hf)
  · intro k hk F G H t ht h he
    exact MLEST.MRPPT.language_surjection_coequalizer (S := frame) (k := k) (hk := hk) (F := F) (G := G) (H := H) (t := t) (ht := ht) (h := h) (he := he)
  · intro k hk a b hab X Y Z f
    exact MLEST.MRPPT.language_coproduct_stable (S := frame) (k := k) (hk := hk) (a := a) (b := b) (hab := hab) (X := X) (Y := Y) (Z := Z) (f := f)
  · intro k hk a b hab X Y
    exact MLEST.MRPPT.language_coproduct_disjoint (S := frame) (k := k) (hk := hk) (a := a) (b := b) (hab := hab) (X := X) (Y := Y)
  · intro X X' F F' G G' p s t
    exact MLEST.MRPPT.exp_quotient_natural (S := frame) (X := X) (X' := X') (F := F) (F' := F') (G := G) (G' := G') (p := p) (s := s) (t := t)
  · intro X X' F F' G G' p s t M hM x
    exact MLEST.MRPPT.exp_quotient_hom_square (S := frame) (X := X) (X' := X') (F := F) (F' := F') (G := G) (G' := G') (p := p) (s := s) (t := t) (M := M) (hM := hM) (x := x)
  · intro X X' F F' e p s
    exact MLEST.MRPPT.power_quotient_natural (S := frame) (X := X) (X' := X') (F := F) (F' := F') (e := e) (p := p) (s := s)
  · intro X X' F F' e p s M hM x
    exact MLEST.MRPPT.power_quotient_subobject_square (S := frame) (X := X) (X' := X') (F := F) (F' := F') (e := e) (p := p) (s := s) (M := M) (hM := hM) (x := x)
  · intro X X' B F D D' q q' f g g' p t hp ht
    exact MLEST.MRPPT.dep_quotient_natural (S := frame) (X := X) (X' := X') (B := B) (F := F) (D := D) (D' := D') (q := q) (q' := q') (f := f) (g := g) (g' := g') (p := p) (t := t) (hp := hp) (ht := ht)
  · intro X X' B F D D' q q' f g g' p t M hM x
    exact MLEST.MRPPT.dep_quotient_slice_square (S := frame) (X := X) (X' := X') (B := B) (F := F) (D := D) (D' := D') (q := q) (q' := q') (f := f) (g := g) (g' := g') (p := p) (t := t) (M := M) (hM := hM) (x := x)
  · intro X F G M hM
    exact MLEST.MRPPT.exp_quotient_identity (S := frame) (X := X) (F := F) (G := G) (M := M) (hM := hM)
  · intro X F G X' F' G' X'' F'' G'' p p' s s' t t' M N P hM hN hP
    exact MLEST.MRPPT.exp_quotient_composition (S := frame) (X := X) (F := F) (G := G) (X' := X') (F' := F') (G' := G') (X'' := X'') (F'' := F'') (G'' := G'') (p := p) (p' := p') (s := s) (s' := s') (t := t) (t' := t') (M := M) (N := N) (P := P) (hM := hM) (hN := hN) (hP := hP)
  · intro X F e M hM
    exact MLEST.MRPPT.power_quotient_identity (S := frame) (X := X) (F := F) (e := e) (M := M) (hM := hM)
  · intro X F X' F' X'' F'' e p p' s s' M N P hM hN hP
    exact MLEST.MRPPT.power_quotient_composition (S := frame) (X := X) (F := F) (X' := X') (F' := F') (X'' := X'') (F'' := F'') (e := e) (p := p) (p' := p') (s := s) (s' := s') (M := M) (N := N) (P := P) (hM := hM) (hN := hN) (hP := hP)
  · intro X B F D q f g M hM
    exact MLEST.MRPPT.dep_quotient_identity (S := frame) (X := X) (B := B) (F := F) (D := D) (q := q) (f := f) (g := g) (M := M) (hM := hM)
  · intro X X' X'' B F D D' D'' q q' q'' f g g' g'' p p' t t' M N P hM hN hP
    exact MLEST.MRPPT.dep_quotient_composition (S := frame) (X := X) (X' := X') (X'' := X'') (B := B) (F := F) (D := D) (D' := D') (D'' := D'') (q := q) (q' := q') (q'' := q'') (f := f) (g := g) (g' := g') (g'' := g'') (p := p) (p' := p') (t := t) (t' := t') (M := M) (N := N) (P := P) (hM := hM) (hN := hN) (hP := hP)
  · intro X e x
    exact MLEST.MRPPT.truth_read_subobject (S := frame) (X := X) (e := e) (x := x)
  · intro X X' e p
    exact MLEST.MRPPT.truth_quotient_natural (S := frame) (X := X) (X' := X') (e := e) (p := p)
  · intro k hk l hl h e
    exact MLEST.MRPPT.language_raise_one (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h) (e := e)
  · intro k hk l hl h
    exact MLEST.MRPPT.language_raise_zero (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h)
  · intro k hk l hl h F G f g
    exact MLEST.MRPPT.language_raise_equalizer (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h) (F := F) (G := G) (f := f) (g := g)
  · intro k hk l hl h F G t
    exact MLEST.MRPPT.language_raise_image (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h) (F := F) (G := G) (t := t)
  · intro k hk l hl h X Y Z f g
    exact MLEST.MRPPT.language_raise_composition (S := frame) (k := k) (hk := hk) (l := l) (hl := hl) (h := h) (X := X) (Y := Y) (Z := Z) (f := f) (g := g)
  · intro k hk F G f g
    exact MLEST.MRPPT.language_equalizer_equation (S := frame) (k := k) (hk := hk) (F := F) (G := G) (f := f) (g := g)
  · intro k hk X Y Z f g
    exact MLEST.MRPPT.language_pullback_equation (S := frame) (k := k) (hk := hk) (X := X) (Y := Y) (Z := Z) (f := f) (g := g)
  · intro k hk X Y F s t ht
    exact MLEST.MRPPT.language_factor_through_mono (S := frame) (k := k) (hk := hk) (X := X) (Y := Y) (F := F) (s := s) (t := t) (ht := ht)
  · intro m finite p s t R
    exact MLEST.MRPPT.exponential_reindex_graph (m := m) (finite := finite) (p := p) (s := s) (t := t) (R := R)
  · intro m T finite p s R
    exact MLEST.MRPPT.power_reindex_graph (m := m) (T := T) (finite := finite) (p := p) (s := s) (R := R)

-- Spell out both packages at the reference endpoint, with the same carrier
-- used for the frozen theory and every coded site.
-- Comparator matches exported theorem types structurally. This lemma checks
-- the expansion separately, and the exported declarations use the shared name.
private theorem expanded_target {m : Membership A} :
    HasCompleteMRPPT m =
      (HasMRPPT m ∧ ∀ (T : Theory m) (finite : FirstFiniteSets m)
        (site : CatFields A) (laws : CatLaws m site), CompletionAt ⟨m, site, T, finite, laws⟩) := rfl

theorem complete_mrppt_of_expanded {m : Membership A} (H : ExpandedTheory m) :
    HasCompleteMRPPT m := by
  rw [expanded_target]
  exact ⟨mrppt_of_expanded H, fun T finite site laws => completion_at ⟨m, site, T, finite, laws⟩⟩

theorem expanded_model_with_complete_mrppt : ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
    ExpandedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧ HasCompleteMRPPT m := by
  obtain ⟨A,hA,m,hE,hC,hF⟩ := expanded_model_with_categories
  exact ⟨A,hA,m,hE,hC,hF,complete_mrppt_of_expanded hE⟩

end MLEST.MRPPT
