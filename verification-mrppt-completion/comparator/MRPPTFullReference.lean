import MLEST.MRPPT.FullSpecification

/- Separate compilation fixture; same component proof library and specification.
   This is not independent mathematical authorship or semantic certification. -/

namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded
variable {A : Type}

set_option maxHeartbeats 2000000 in
theorem full_mrppt_at (frame : Frame A) : FullMRPPTAt frame := by
  refine {
    one_terminal := ?_
    product_universal := ?_
    zero_initial := ?_
    coproduct_universal := ?_
    coproduct_disjoint := ?_
    equalizer_universal := ?_
    pullback_universal := ?_
    mono_iff_pointwise := ?_
    image_factorization := ?_
    pullback_pointwise_surjective := ?_
    surjection_coequalizes_kernel_pair := ?_
    sum_injections_mono := ?_
    coproduct_stable := ?_
    coproduct_pullback_empty := ?_
    effective_quotient := ?_
    pullPred_law := ?_
    existsPred_law := ?_
    forallPred_law := ?_
    impPred_law := ?_
    existsPred_adjunction := ?_
    forallPred_adjunction := ?_
    impPred_adjunction := ?_
    existsPred_frobenius := ?_
    existsPred_beckChevalley := ?_
    forallPred_beckChevalley := ?_
    finite_presheaf_iff_def := ?_
    finite_map_iff_def := ?_
    finite_pred_iff_def := ?_
    pdef_zero := ?_
    pdef_one := ?_
    pdef_prod := ?_
    pdef_sum := ?_
    pdef_sub := ?_
    ndef_id := ?_
    ndef_comp := ?_
    preddef_logic := ?_
    ndef_fst := ?_
    ndef_snd := ?_
    ndef_pair := ?_
    ndef_to_one := ?_
    ndef_tag := ?_
    ndef_sum_map := ?_
    ndef_reverse := ?_
    ndef_descend := ?_
    ndef_lift := ?_
    preddef_agree := ?_
    preddef_image := ?_
    preddef_full := ?_
    preddef_empty := ?_
    ndef_tensor := ?_
    ndef_empty := ?_
    pdef_mono := ?_
    ndef_mono := ?_
    preddef_mono := ?_
    languageRaise_faithful := ?_
    relation_cofinal := ?_
    exponential_cofinal := ?_
    dependent_cofinal := ?_
    transition_id := ?_
    transition_comp := ?_
    transition_mono := ?_
    evaluate_transition := ?_
    exp_transition_id := ?_
    exp_transition_comp := ?_
    exp_transition_mono := ?_
    exp_eval_coherence := ?_
    exponential_uncurry := ?_
    power_member_pullback := ?_
    truth_map_law := ?_
    truth_map_rep := ?_
    truth_map_coherence := ?_
    dep_transition_id := ?_
    dep_transition_comp := ?_
    dep_transition_mono := ?_
    dep_transition_base := ?_
    dep_transition_eval := ?_
    dependentProjection_read := ?_
    dependentBase_comp := ?_
    dependentEvaluation_read := ?_
    stage_truth_iff := ?_
    truth_classifier_pullback := ?_
    exponential_reindex := ?_
    power_reindex := ?_
    dependent_reindex := ?_
    reindex_family_comp := ?_
    reindex_pred_comp := ?_
    reindex_dep_comp := ?_
    reindex_family_id := ?_
    reindex_pred_id := ?_
    reindex_dep_id := ?_
    yoneda_correspondence := ?_
    yoneda_law := ?_
    yonedaN_law := ?_
    exponential := ?_
    power := ?_
    truth := ?_
    dependent := ?_
    stages := ?_
    power_stage := ?_
    dependent_stage := ?_
    represented_transitions := ?_
    represented_dep_transitions := ?_
  }
  · intro e X
    exact one_terminal (S := frame) (e := e) (X := X)
  · intro X F G f g
    exact product_universal (S := frame) (X := X) (F := F) (G := G) (f := f) (g := g)
  · intro X
    exact zero_initial (S := frame) (X := X)
  · intro a b hab F G H f g
    exact coproduct_universal (S := frame) (a := a) (b := b) (hab := hab) (F := F) (G := G) (H := H) (f := f) (g := g)
  · intro a b hab F G c x y p hx hy
    exact coproduct_disjoint (S := frame) (a := a) (b := b) (hab := hab) (F := F) (G := G) (c := c) (x := x) (y := y) (p := p) (hx := hx) (hy := hy)
  · intro X F G f g h he
    exact equalizer_universal (S := frame) (X := X) (F := F) (G := G) (f := f) (g := g) (h := h) (he := he)
  · intro V X Y Z f g a b h
    exact pullback_universal (S := frame) (V := V) (X := X) (Y := Y) (Z := Z) (f := f) (g := g) (a := a) (b := b) (h := h)
  · intro F G t
    exact mono_iff_pointwise (F := F) (G := G) (t := t)
  · intro F G t
    exact image_factorization (F := F) (G := G) (t := t)
  · intro Y X B q f hf
    exact pullback_pointwise_surjective (Y := Y) (X := X) (B := B) (q := q) (f := f) (hf := hf)
  · intro F G H t ht h he
    exact surjection_coequalizes_kernel_pair (F := F) (G := G) (H := H) (t := t) (ht := ht) (h := h) (he := he)
  · intro a b hab X Y
    exact sum_injections_mono (a := a) (b := b) (hab := hab) (X := X) (Y := Y)
  · intro a b hab X Y Z f
    exact coproduct_stable (a := a) (b := b) (hab := hab) (X := X) (Y := Y) (Z := Z) (f := f)
  · intro a b hab X Y
    exact coproduct_pullback_empty (a := a) (b := b) (hab := hab) (X := X) (Y := Y)
  · intro F R HR hR
    exact effective_quotient (S := frame) (F := F) (R := R) (HR := HR) (hR := hR)
  · intro L F G HG t ht S hS
    exact pullPred_law (L := L) (F := F) (G := G) (HG := HG) (t := t) (ht := ht) (S := S) (hS := hS)
  · intro F G HF t ht S hS
    exact existsPred_law (F := F) (G := G) (HF := HF) (t := t) (ht := ht) (S := S) (hS := hS)
  · intro L G HG t S
    exact forallPred_law (L := L) (G := G) (HG := HG) (t := t) (S := S)
  · intro L F HF S T
    exact impPred_law (L := L) (F := F) (HF := HF) (S := S) (T := T)
  · intro F G t ht S T hS
    exact existsPred_adjunction (F := F) (G := G) (t := t) (ht := ht) (S := S) (T := T) (hS := hS)
  · intro L F G HG t ht S T hT
    exact forallPred_adjunction (L := L) (F := F) (G := G) (HG := HG) (t := t) (ht := ht) (S := S) (T := T) (hT := hT)
  · intro L F HF R S T hR
    exact impPred_adjunction (L := L) (F := F) (HF := HF) (R := R) (S := S) (T := T) (hR := hR)
  · intro F G t ht S T
    exact existsPred_frobenius (F := F) (G := G) (t := t) (ht := ht) (S := S) (T := T)
  · intro Y X B q f U
    exact existsPred_beckChevalley (Y := Y) (X := X) (B := B) (q := q) (f := f) (U := U)
  · intro Y X B q f U
    exact forallPred_beckChevalley (Y := Y) (X := X) (B := B) (q := q) (f := f) (U := U)
  · intro T finite F
    exact finite_presheaf_iff_def (T := T) (finite := finite) (F := F)
  · intro T finite t
    exact finite_map_iff_def (T := T) (finite := finite) (t := t)
  · intro T finite U
    exact finite_pred_iff_def (T := T) (finite := finite) (U := U)
  · intro finite k hk
    exact pdef_zero (finite := finite) (k := k) (hk := hk)
  · intro finite k hk e
    exact pdef_one (C := frame.site) (finite := finite) (k := k) (hk := hk) (e := e)
  · intro finite k hk F G hf hg
    exact pdef_prod (finite := finite) (k := k) (hk := hk) (F := F) (G := G) (hf := hf) (hg := hg)
  · intro finite k hk a b F G hf hg
    exact pdef_sum (finite := finite) (k := k) (hk := hk) (a := a) (b := b) (F := F) (G := G) (hf := hf) (hg := hg)
  · intro finite k hk F U hf hu
    exact pdef_sub (C := frame.site) (finite := finite) (k := k) (hk := hk) (F := F) (U := U) (hf := hf) (hu := hu)
  · intro finite k hk F hf
    exact ndef_id (finite := finite) (k := k) (hk := hk) (F := F) (hf := hf)
  · intro finite k hk s t hs ht
    exact ndef_comp (finite := finite) (k := k) (hk := hk) (s := s) (t := t) (hs := hs) (ht := ht)
  · intro finite k hk F U W t hf hu hw ht
    exact preddef_logic (C := frame.site) (finite := finite) (k := k) (hk := hk) (F := F) (U := U) (W := W) (t := t) (hf := hf) (hu := hu) (hw := hw) (ht := ht)
  · intro finite k hk F hF G hG
    exact ndef_fst (finite := finite) (k := k) (hk := hk) (F := F) (hF := hF) (G := G) (hG := hG)
  · intro finite k hk F hF G hG
    exact ndef_snd (finite := finite) (k := k) (hk := hk) (F := F) (hF := hF) (G := G) (hG := hG)
  · intro finite k hk f hf g hg
    exact ndef_pair (finite := finite) (k := k) (hk := hk) (f := f) (hf := hf) (g := g) (hg := hg)
  · intro finite k hk e F hF
    exact ndef_to_one (finite := finite) (k := k) (hk := hk) (e := e) (F := F) (hF := hF)
  · intro finite k hk e F hF
    exact ndef_tag (finite := finite) (k := k) (hk := hk) (e := e) (F := F) (hF := hF)
  · intro finite k hk a b f hf g hg
    exact ndef_sum_map (finite := finite) (k := k) (hk := hk) (a := a) (b := b) (f := f) (hf := hf) (g := g) (hg := hg)
  · intro finite k hk f hf
    exact ndef_reverse (finite := finite) (k := k) (hk := hk) (f := f) (hf := hf)
  · intro finite k hk f hf g hg
    exact ndef_descend (finite := finite) (k := k) (hk := hk) (f := f) (hf := hf) (g := g) (hg := hg)
  · intro finite k hk f hf g hg
    exact ndef_lift (finite := finite) (k := k) (hk := hk) (f := f) (hf := hf) (g := g) (hg := hg)
  · intro finite k hk f hf g hg
    exact preddef_agree (finite := finite) (k := k) (hk := hk) (f := f) (hf := hf) (g := g) (hg := hg)
  · intro finite k hk f hf
    exact preddef_image (finite := finite) (k := k) (hk := hk) (f := f) (hf := hf)
  · intro finite k hk F hF
    exact preddef_full (finite := finite) (k := k) (hk := hk) (F := F) (hF := hF)
  · intro finite k hk
    exact preddef_empty (finite := finite) (k := k) (hk := hk)
  · intro finite k hk f hf g hg
    exact ndef_tensor (finite := finite) (k := k) (hk := hk) (f := f) (hf := hf) (g := g) (hg := hg)
  · intro finite k hk
    exact ndef_empty (finite := finite) (k := k) (hk := hk)
  · intro k l h F
    exact pdef_mono (k := k) (l := l) (h := h) (F := F)
  · intro k l h t
    exact ndef_mono (k := k) (l := l) (h := h) (t := t)
  · intro k l h U
    exact preddef_mono (k := k) (l := l) (h := h) (U := U)
  · intro k l h X Y s t he
    exact languageRaise_faithful (k := k) (l := l) (h := h) (X := X) (Y := Y) (s := s) (t := t) (he := he)
  · intro X F G q N
    exact relation_cofinal (S := frame) (X := X) (F := F) (G := G) (q := q) (N := N)
  · intro X F G q N
    exact exponential_cofinal (S := frame) (X := X) (F := F) (G := G) (q := q) (N := N)
  · intro X B F D q f g s N
    exact dependent_cofinal (S := frame) (X := X) (B := B) (F := F) (D := D) (q := q) (f := f) (g := g) (s := s) (N := N)
  · intro T F G k hk
    exact transition_id (T := T) (F := F) (G := G) (k := k) (hk := hk)
  · intro T finite F G k l p hk hkl hlp
    exact transition_comp (T := T) (finite := finite) (F := F) (G := G) (k := k) (l := l) (p := p) (hk := hk) (hkl := hkl) (hlp := hlp)
  · intro T F G k l hk c s t r h h'
    exact transition_mono (T := T) (F := F) (G := G) (k := k) (l := l) (hk := hk) (c := c) (s := s) (t := t) (r := r) (h := h) (h' := h')
  · intro T finite X F G k l hk hkl q hq
    exact evaluate_transition (T := T) (finite := finite) (X := X) (F := F) (G := G) (k := k) (l := l) (hk := hk) (hkl := hkl) (q := q) (hq := hq)
  · intro T F G k hk
    exact exp_transition_id (T := T) (F := F) (G := G) (k := k) (hk := hk)
  · intro T finite F G k l p hk hkl hlp
    exact exp_transition_comp (T := T) (finite := finite) (F := F) (G := G) (k := k) (l := l) (p := p) (hk := hk) (hkl := hkl) (hlp := hlp)
  · intro T F G k l hk c s t r hs ht
    exact exp_transition_mono (T := T) (F := F) (G := G) (k := k) (l := l) (hk := hk) (c := c) (s := s) (t := t) (r := r) (hs := hs) (ht := ht)
  · intro T finite L F G k l hk hkl
    exact exp_eval_coherence (T := T) (finite := finite) (L := L) (F := F) (G := G) (k := k) (l := l) (hk := hk) (hkl := hkl)
  · intro finite L X F G k q hq
    exact exponential_uncurry (finite := finite) (L := L) (X := X) (F := F) (G := G) (k := k) (q := q) (hq := hq)
  · intro finite L X F e k q hq
    exact power_member_pullback (finite := finite) (L := L) (X := X) (F := F) (e := e) (k := k) (q := q) (hq := hq)
  · intro T finite L e n hn
    exact truth_map_law (T := T) (finite := finite) (L := L) (e := e) (n := n) (hn := hn)
  · intro T finite e n hn
    exact truth_map_rep (T := T) (finite := finite) (e := e) (n := n) (hn := hn)
  · intro T finite L e n p hn hnp
    exact truth_map_coherence (T := T) (finite := finite) (L := L) (e := e) (n := n) (p := p) (hn := hn) (hnp := hnp)
  · intro T B F D f g k hk
    exact dep_transition_id (T := T) (B := B) (F := F) (D := D) (f := f) (g := g) (k := k) (hk := hk)
  · intro T finite L B F D HB f g k l j hk hkl hlj
    exact dep_transition_comp (T := T) (finite := finite) (L := L) (B := B) (F := F) (D := D) (HB := HB) (f := f) (g := g) (k := k) (l := l) (j := j) (hk := hk) (hkl := hkl) (hlj := hlj)
  · intro T B F D f g k l hk c p p' q h h'
    exact dep_transition_mono (T := T) (B := B) (F := F) (D := D) (f := f) (g := g) (k := k) (l := l) (hk := hk) (c := c) (p := p) (p' := p') (q := q) (h := h) (h' := h')
  · intro T finite L X B F D HB f g q k l hk hkl hq
    exact dep_transition_base (T := T) (finite := finite) (L := L) (X := X) (B := B) (F := F) (D := D) (HB := HB) (f := f) (g := g) (q := q) (k := k) (l := l) (hk := hk) (hkl := hkl) (hq := hq)
  · intro T finite L X B F D HB f g q k l hk hkl hq
    exact dep_transition_eval (T := T) (finite := finite) (L := L) (X := X) (B := B) (F := F) (D := D) (HB := HB) (f := f) (g := g) (q := q) (k := k) (l := l) (hk := hk) (hkl := hkl) (hq := hq)
  · intro B F D f g k hk
    exact dependentProjection_read (S := frame) (B := B) (F := F) (D := D) (f := f) (g := g) (k := k) (hk := hk)
  · intro X B F D f g k hk t
    exact dependentBase_comp (S := frame) (X := X) (B := B) (F := F) (D := D) (f := f) (g := g) (k := k) (hk := hk) (t := t)
  · intro B F D f g k hk
    exact dependentEvaluation_read (S := frame) (B := B) (F := F) (D := D) (f := f) (g := g) (k := k) (hk := hk)
  · intro T finite L e n hn c s hs
    exact stage_truth_iff (S := frame) (T := T) (finite := finite) (L := L) (e := e) (n := n) (hn := hn) (c := c) (s := s) (hs := hs)
  · intro X e n hn q hq
    exact truth_classifier_pullback (S := frame) (X := X) (e := e) (n := n) (hn := hn) (q := q) (hq := hq)
  · intro T finite L X X' F F' G G' HX HX' HF HG hX' hF' hG' p s t hp hs ht hpRep hsRep htRep q
    exact exponential_reindex (T := T) (finite := finite) (L := L) (X := X) (X' := X') (F := F) (F' := F') (G := G) (G' := G') (HX := HX) (HX' := HX') (HF := HF) (HG := HG) (hX' := hX') (hF' := hF') (hG' := hG') (p := p) (s := s) (t := t) (hp := hp) (hs := hs) (ht := ht) (hpRep := hpRep) (hsRep := hsRep) (htRep := htRep) (q := q)
  · intro T finite L X X' F F' HX HX' HF hX' hF' p s hp hs hpRep hsRep e q
    exact power_reindex (T := T) (finite := finite) (L := L) (X := X) (X' := X') (F := F) (F' := F') (HX := HX) (HX' := HX') (HF := HF) (hX' := hX') (hF' := hF') (p := p) (s := s) (hp := hp) (hs := hs) (hpRep := hpRep) (hsRep := hsRep) (e := e) (q := q)
  · intro T finite L X X' B F D D' HX HX' HB HD hX' hF hD' p t q q' f g g' hp ht hq' hf hpRep htRep hqRep hpbase htbase s
    exact dependent_reindex (T := T) (finite := finite) (L := L) (X := X) (X' := X') (B := B) (F := F) (D := D) (D' := D') (HX := HX) (HX' := HX') (HB := HB) (HD := HD) (hX' := hX') (hF := hF) (hD' := hD') (p := p) (t := t) (q := q) (q' := q') (f := f) (g := g) (g' := g') (hp := hp) (ht := ht) (hq' := hq') (hf := hf) (hpRep := hpRep) (htRep := htRep) (hqRep := hqRep) (hpbase := hpbase) (htbase := htbase) (s := s)
  · intro p p' s s' t t' R
    exact reindex_family_comp (p := p) (p' := p') (s := s) (s' := s') (t := t) (t' := t') (R := R)
  · intro p p' s s' R
    exact reindex_pred_comp (p := p) (p' := p') (s := s) (s' := s') (R := R)
  · intro p p' t t' R
    exact reindex_dep_comp (p := p) (p' := p') (t := t) (t' := t') (R := R)
  · intro X F G R hR
    exact reindex_family_id (X := X) (F := F) (G := G) (R := R) (hR := hR)
  · intro X F R hR
    exact reindex_pred_id (X := X) (F := F) (R := R) (hR := hR)
  · intro X F D R hR
    exact reindex_dep_id (X := X) (F := F) (D := D) (R := R) (hR := hR)
  · intro L F HF c hc
    exact yoneda_correspondence (C := frame.site) (L := L) (F := F) (HF := HF) (c := c) (hc := hc)
  · intro L c
    exact yoneda_law (C := frame.site) (L := L) (c := c)
  · intro L F HF c x hx
    exact yonedaN_law (C := frame.site) (L := L) (F := F) (HF := HF) (c := c) (x := x) (hx := hx)
  · intro X F G
    exact ⟨gradedExpEquiv frame X F G⟩
  · intro X F e
    exact ⟨gradedPowerSubobjectEquiv frame X F e⟩
  · intro X e
    exact ⟨gradedTruthSubobjectEquiv frame X e⟩
  · intro X B F D q f g
    exact ⟨gradedDepSliceEquiv q f g⟩
  · intro F G k hk
    exact ⟨relationStage frame F G k hk,exponentialStage frame F G k hk,rfl,rfl,
      exponentialEvaluation frame F G k hk,rfl⟩
  · intro F e k hk
    exact ⟨powerStage frame F e k hk,rfl,stageMembership frame F e k hk,rfl⟩
  · intro B F D f g k hk
    exact ⟨dependentStage frame f g k hk,rfl,dependentProjection frame f g k hk,
      dependentProjection_read frame f g k hk,dependentEvaluation frame f g k hk,
      dependentEvaluation_read frame f g k hk⟩
  · intro F G k l hk hkl
    exact ⟨(relationTransition frame F G hk hkl).property.2,
      (exponentialTransition frame F G hk hkl).property.2⟩
  · intro B F D f g k l hk hkl
    exact (dependentTransition frame f g hk hkl).property.2

theorem mrppt_of_expanded {m : Membership A} (H : ExpandedTheory m) : HasMRPPT m := by
  refine ⟨graded_presheaf_core_of_expanded H,?_⟩
  intro T finite C L
  exact full_mrppt_at ⟨m,C,T,finite,L⟩

theorem expanded_model_with_mrppt : ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
    ExpandedTheory m ∧ HasInternalCat m ∧ HasAllInternalFunctorCategories m ∧ HasMRPPT m := by
  obtain ⟨A,hA,m,hE,hC,hF⟩ := expanded_model_with_categories
  exact ⟨A,hA,m,hE,hC,hF,mrppt_of_expanded hE⟩

end MLEST.MRPPT
