import MLEST.MRPPT.StageUniversal
import MLEST.MRPPT.Final

/-! Simultaneous MRPPT specification. The component field types are explicit
propositions, not types recovered by inspecting theorem proofs. The universe
is the carrier of the frozen ExpandedTheory. The hierarchy is external. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalExpanded
variable {A : Type}

structure FullMRPPTAt (frame : Frame A) : Prop where
  -- finite limits
  one_terminal : ∀  (e : A) (X : Presheaf frame), ∃! f : PHom X (onePresheaf frame e), True
  product_universal : ∀  {X F G : Presheaf frame}
        (f : PHom X F) (g : PHom X G), ∃! h : PHom X (prodPresheaf frame F G),
          CompN h.val (FstN frame.mem F.data G.data) = f.val ∧
          CompN h.val (SndN frame.mem F.data G.data) = g.val
  -- initial coproduct
  zero_initial : ∀  (X : Presheaf frame), ∃! f : PHom (zeroPresheaf frame) X, True
  coproduct_universal : ∀  {a b : A} (hab : a ≠ b) {F G H : Presheaf frame}
        (f : PHom F H) (g : PHom G H), ∃! t : PHom (sumPresheaf frame hab F G) H,
          CompN (sumInl frame hab F G).val t.val = f.val ∧
            CompN (sumInr frame hab F G).val t.val = g.val
  coproduct_disjoint : ∀  {a b : A} (hab : a ≠ b) (F G : Presheaf frame)
        {c x y p : A} (hx : (sumInl frame hab F G).val c x p)
        (hy : (sumInr frame hab F G).val c y p), False
  -- equalizers
  equalizer_universal : ∀  {X F G : Presheaf frame} (f g : PHom F G)
        (h : PHom X F) (he : CompN h.val f.val = CompN h.val g.val), ∃! t : PHom X (equalizerPresheaf frame f g),
          CompN t.val (equalizerInclusion frame f g).val = h.val
  -- pullbacks
  pullback_universal : ∀  {V X Y Z : Presheaf frame}
        (f : PHom X Z) (g : PHom Y Z) (a : PHom V X) (b : PHom V Y)
        (h : CompN a.val f.val = CompN b.val g.val), ∃! s : PHom V (pullbackPresheaf frame f g),
          CompN s.val (pullbackFst frame f g).val = a.val ∧
          CompN s.val (pullbackSnd frame f g).val = b.val
  -- images
  mono_iff_pointwise : ∀ {F G : Presheaf frame} (t : PHom F G), LeftCancellable t ↔ PointwiseInjective t.val
  image_factorization : ∀ {F G : Presheaf frame} (t : PHom F G), let U := imagePredicate t
        PointwiseSurjective (subPresheaf frame G U).data (imageFactor t).val ∧
          LeftCancellable (subInclusion frame G U) ∧
          CompN (imageFactor t).val (subInclusion frame G U).val = t.val
  -- regularity
  pullback_pointwise_surjective : ∀ {Y X B : Presheaf frame} (q : PHom Y B) (f : PHom X B)
        (hf : PointwiseSurjective B.data f.val), PointwiseSurjective Y.data (pullbackFst frame q f).val
  surjection_coequalizes_kernel_pair : ∀ {F G H : Presheaf frame} (t : PHom F G)
        (ht : PointwiseSurjective G.data t.val) (h : PHom F H)
        (he : CompN (pullbackFst frame t t).val h.val = CompN (pullbackSnd frame t t).val h.val), ∃! u : PHom G H, CompN t.val u.val = h.val
  -- exactness
  sum_injections_mono : ∀ {a b : A} (hab : a ≠ b) (X Y : Presheaf frame), LeftCancellable (sumInl frame hab X Y) ∧ LeftCancellable (sumInr frame hab X Y)
  coproduct_stable : ∀ {a b : A} (hab : a ≠ b) {X Y Z : Presheaf frame}
        (f : PHom Z (sumPresheaf frame hab X Y)), ∃ i : PHom Z (sumPresheaf frame hab (sumPullLeft hab f) (sumPullRight hab f)),
          CompN (sumPullComparison hab f).val i.val = IdN (sumPresheaf frame hab (sumPullLeft hab f) (sumPullRight hab f)).data ∧
          CompN i.val (sumPullComparison hab f).val = IdN Z.data
  coproduct_pullback_empty : ∀ {a b : A} (hab : a ≠ b) (X Y : Presheaf frame), (pullbackPresheaf frame (sumInl frame hab X Y) (sumInr frame hab X Y)).data = ZeroP
  effective_quotient : ∀  (F : Presheaf frame) (R : NRel A)
        (HR : EquivLaw frame.mem frame.site F.data R) (hR : FinNRep frame.mem R), ∃ (Q : Presheaf frame) (q : PHom F Q), PointwiseSurjective Q.data q.val ∧
          (∀ c x y, R c x y ↔ ∃ s, q.val c x s ∧ q.val c y s) ∧
          ∀ (G : Presheaf frame) (h : PHom F G), ConstantOn R h.val →
            ∃! t : PHom Q G, CompN q.val t.val = h.val
  -- logic
  pullPred_law : ∀ (L : CatLaws frame.mem frame.site) {F G : PData A} (HG : PshLaw frame.mem frame.site G)
        {t : NRel A} (ht : NatLaw frame.mem frame.site F G t) {S : Pred A} (hS : PredLaw frame.mem frame.site G S), PredLaw frame.mem frame.site F (PullPred t S)
  existsPred_law : ∀ {F G : PData A} (HF : PshLaw frame.mem frame.site F)
        {t : NRel A} (ht : NatLaw frame.mem frame.site F G t) {S : Pred A} (hS : PredLaw frame.mem frame.site F S), PredLaw frame.mem frame.site G (ExistsPred t S)
  forallPred_law : ∀ (L : CatLaws frame.mem frame.site) {G : PData A} (HG : PshLaw frame.mem frame.site G)
        (t : NRel A) (S : Pred A), PredLaw frame.mem frame.site G (ForallPred frame.mem frame.site G t S)
  impPred_law : ∀ (L : CatLaws frame.mem frame.site) {F : PData A} (HF : PshLaw frame.mem frame.site F)
        (S T : Pred A), PredLaw frame.mem frame.site F (ImpPred frame.mem frame.site F S T)
  existsPred_adjunction : ∀ {F G : PData A} {t : NRel A}
        (ht : NatLaw frame.mem frame.site F G t) {S T : Pred A} (hS : PredLaw frame.mem frame.site F S), PredLe (ExistsPred t S) T ↔ PredLe S (PullPred t T)
  forallPred_adjunction : ∀ (L : CatLaws frame.mem frame.site) {F G : PData A} (HG : PshLaw frame.mem frame.site G)
        {t : NRel A} (ht : NatLaw frame.mem frame.site F G t) {S T : Pred A} (hT : PredLaw frame.mem frame.site G T), PredLe (PullPred t T) S ↔ PredLe T (ForallPred frame.mem frame.site G t S)
  impPred_adjunction : ∀ (L : CatLaws frame.mem frame.site) {F : PData A} (HF : PshLaw frame.mem frame.site F)
        {R S T : Pred A} (hR : PredLaw frame.mem frame.site F R), PredLe (fun c x => R c x ∧ S c x) T ↔ PredLe R (ImpPred frame.mem frame.site F S T)
  existsPred_frobenius : ∀ {F G : PData A} {t : NRel A}
        (ht : NatLaw frame.mem frame.site F G t) (S T : Pred A), ExistsPred t (fun c x => S c x ∧ PullPred t T c x) =
          fun c y => ExistsPred t S c y ∧ T c y
  -- logic coherence
  existsPred_beckChevalley : ∀ {Y X B : Presheaf frame}
        (q : PHom Y B) (f : PHom X B) (U : Pred A), PullPred q.val (ExistsPred f.val U) =
          ExistsPred (pullbackFst frame q f).val (PullPred (pullbackSnd frame q f).val U)
  forallPred_beckChevalley : ∀ {Y X B : Presheaf frame}
        (q : PHom Y B) (f : PHom X B) (U : Pred A), PullPred q.val (ForallPred frame.mem frame.site B.data f.val U) =
          ForallPred frame.mem frame.site Y.data (pullbackFst frame q f).val
            (PullPred (pullbackSnd frame q f).val U)
  -- fixed language
  finite_presheaf_iff_def : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (F : PData A), FinPRep frame.mem F ↔ ∃ k, 3 ≤ k ∧ PDef frame.mem k F
  finite_map_iff_def : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (t : NRel A), FinNRep frame.mem t ↔ ∃ k, 3 ≤ k ∧ NDef frame.mem k t
  finite_pred_iff_def : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (U : Pred A), FinPredRep frame.mem U ↔ ∃ k, 3 ≤ k ∧ PredDef frame.mem k U
  pdef_zero : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k), PDef frame.mem k (ZeroP (A := A))
  pdef_one : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k)  (e : A), PDef frame.mem k (OneP frame.mem frame.site e)
  pdef_prod : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k)
        {F G : PData A} (hf : PDef frame.mem k F) (hg : PDef frame.mem k G), PDef frame.mem k (ProdP frame.mem F G)
  pdef_sum : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k)
        (a b : A) {F G : PData A} (hf : PDef frame.mem k F) (hg : PDef frame.mem k G), PDef frame.mem k (SumP frame.mem a b F G)
  pdef_sub : ∀ (finite : FirstFiniteSets frame.mem)  {k : Nat} (hk : 3 ≤ k)
        {F : PData A} {U : Pred A} (hf : PDef frame.mem k F) (hu : PredDef frame.mem k U), PDef frame.mem k (SubP frame.mem frame.site F U)
  ndef_id : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k)
        {F : PData A} (hf : PDef frame.mem k F), NDef frame.mem k (IdN F)
  ndef_comp : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k)
        {s t : NRel A} (hs : NDef frame.mem k s) (ht : NDef frame.mem k t), NDef frame.mem k (CompN s t)
  preddef_logic : ∀ (finite : FirstFiniteSets frame.mem)  {k : Nat} (hk : 3 ≤ k)
        {F : PData A} {U W : Pred A} {t : NRel A}
        (hf : PDef frame.mem k F) (hu : PredDef frame.mem k U) (hw : PredDef frame.mem k W) (ht : NDef frame.mem k t), PredDef frame.mem k (fun c x => U c x ∧ W c x) ∧
        PredDef frame.mem k (fun c x => U c x ∨ W c x) ∧
        PredDef frame.mem k (ImpPred frame.mem frame.site F U W) ∧
        PredDef frame.mem k (PullPred t U) ∧ PredDef frame.mem k (ExistsPred t U) ∧
        PredDef frame.mem k (ForallPred frame.mem frame.site F t U)
  ndef_fst : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {F : PData A} (hF : PDef frame.mem k F) {G : PData A} (hG : PDef frame.mem k G), NDef frame.mem k (FstN frame.mem F G)
  ndef_snd : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {F : PData A} (hF : PDef frame.mem k F) {G : PData A} (hG : PDef frame.mem k G), NDef frame.mem k (SndN frame.mem F G)
  ndef_pair : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {f : NRel A} (hf : NDef frame.mem k f) {g : NRel A} (hg : NDef frame.mem k g), NDef frame.mem k (PairN frame.mem f g)
  ndef_to_one : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) (e : A)
        {F : PData A} (hF : PDef frame.mem k F), NDef frame.mem k (ToOne F e)
  ndef_tag : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) (e : A)
        {F : PData A} (hF : PDef frame.mem k F), NDef frame.mem k (TagN frame.mem e F)
  ndef_sum_map : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) (a b : A)
        {f : NRel A} (hf : NDef frame.mem k f) {g : NRel A} (hg : NDef frame.mem k g), NDef frame.mem k (SumMap frame.mem a b f g)
  ndef_reverse : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {f : NRel A} (hf : NDef frame.mem k f), NDef frame.mem k (ReverseN f)
  ndef_descend : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {f : NRel A} (hf : NDef frame.mem k f) {g : NRel A} (hg : NDef frame.mem k g), NDef frame.mem k (DescendN f g)
  ndef_lift : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {f : NRel A} (hf : NDef frame.mem k f) {g : NRel A} (hg : NDef frame.mem k g), NDef frame.mem k (LiftAlong f g)
  preddef_agree : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {f : NRel A} (hf : NDef frame.mem k f) {g : NRel A} (hg : NDef frame.mem k g), PredDef frame.mem k (AgreeAt f g)
  preddef_image : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {f : NRel A} (hf : NDef frame.mem k f), PredDef frame.mem k (ImagePred f)
  preddef_full : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {F : PData A} (hF : PDef frame.mem k F), PredDef frame.mem k F.fib
  preddef_empty : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k), PredDef frame.mem k (fun _ _ => False)
  ndef_tensor : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k) 
        {f : NRel A} (hf : NDef frame.mem k f) {g : NRel A} (hg : NDef frame.mem k g), NDef frame.mem k (TensorN frame.mem f g)
  ndef_empty : ∀ (finite : FirstFiniteSets frame.mem) {k : Nat} (hk : 3 ≤ k), NDef frame.mem k (fun _ _ _ => False)
  pdef_mono : ∀ {k l : Nat} (h : k ≤ l) {F : PData A}, PDef frame.mem k F → PDef frame.mem l F
  ndef_mono : ∀ {k l : Nat} (h : k ≤ l) {t : NRel A}, NDef frame.mem k t → NDef frame.mem l t
  preddef_mono : ∀ {k l : Nat} (h : k ≤ l) {U : Pred A}, PredDef frame.mem k U → PredDef frame.mem l U
  languageRaise_faithful : ∀  {k l : Nat} (h : k ≤ l) {X Y : LanguagePresheaf frame k}
        (s t : LanguageHom X Y) (he : languageRaiseMap h s = languageRaiseMap h t), s=t
  -- cofinality
  relation_cofinal : ∀  (X F G : Presheaf frame)
        (q : StageMap frame.mem frame.site X.data F.data G.data) (N : Nat), ∃ r : StageMap frame.mem frame.site X.data F.data G.data,
          N ≤ r.k ∧ PRep frame.mem r.k F.data ∧ PRep frame.mem r.k G.data ∧ StageEq q r
  exponential_cofinal : ∀  (X F G : Presheaf frame)
        (q : ExpStageMap frame.mem frame.site X.data F.data G.data) (N : Nat), ∃ r : ExpStageMap frame.mem frame.site X.data F.data G.data,
          N ≤ r.k ∧ PRep frame.mem r.k F.data ∧ PRep frame.mem r.k G.data ∧ ExpStageEq q r
  dependent_cofinal : ∀  {X B F D : Presheaf frame} (q : PHom X B)
        (f : PHom F B) (g : PHom D F)
        (s : DepStageMap frame.mem frame.site X.data B.data F.data D.data f.val g.val q.val) (N : Nat), ∃ r : DepStageMap frame.mem frame.site X.data B.data F.data D.data f.val g.val q.val,
          N ≤ r.k ∧ PRep frame.mem r.k B.data ∧ PRep frame.mem r.k F.data ∧ PRep frame.mem r.k D.data ∧
          NRep frame.mem r.k f.val ∧ NRep frame.mem r.k g.val ∧ DepStageEq s r
  -- relation diagram
  transition_id : ∀ (T : Theory frame.mem) {F G : PData A} {k : Nat} (hk : 2 ≤ k), Transition frame.mem frame.site F G k k=IdN (Stage frame.mem frame.site F G k)
  transition_comp : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) {F G : PData A}
        {k l p : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hlp : l ≤ p), CompN (Transition frame.mem frame.site F G k l) (Transition frame.mem frame.site F G l p)=Transition frame.mem frame.site F G k p
  transition_mono : ∀ (T : Theory frame.mem) {F G : PData A} {k l : Nat} (hk : 2 ≤ k)
        {c s t r : A} (h : Transition frame.mem frame.site F G k l c s r) (h' : Transition frame.mem frame.site F G k l c t r), s=t
  evaluate_transition : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem)
        {X F G : PData A} {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
        {q : NRel A} (hq : NatLaw frame.mem frame.site X (Stage frame.mem frame.site F G k) q), Evaluate frame.mem frame.site l (CompN q (Transition frame.mem frame.site F G k l))=Evaluate frame.mem frame.site k q
  -- exponential diagram
  exp_transition_id : ∀ (T : Theory frame.mem) {F G : PData A} {k : Nat} (hk : 2 ≤ k), ExpTransition frame.mem frame.site F G k k = IdN (ExpP frame.mem frame.site F G k)
  exp_transition_comp : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem)
        {F G : PData A} {k l p : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hlp : l ≤ p), CompN (ExpTransition frame.mem frame.site F G k l) (ExpTransition frame.mem frame.site F G l p) =
          ExpTransition frame.mem frame.site F G k p
  exp_transition_mono : ∀ (T : Theory frame.mem) {F G : PData A} {k l : Nat}
        (hk : 2 ≤ k) {c s t r : A}
        (hs : ExpTransition frame.mem frame.site F G k l c s r) (ht : ExpTransition frame.mem frame.site F G k l c t r), s = t
  exp_eval_coherence : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {F G : PData A} {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l), UncurryN (ExpEval frame.mem frame.site F G l) (ExpTransition frame.mem frame.site F G k l) frame.mem F = ExpEval frame.mem frame.site F G k
  exponential_uncurry : ∀ (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {X F G : PData A} {k : Nat} {q : NRel A}
        (hq : NatLaw frame.mem frame.site X (ExpP frame.mem frame.site F G k) q), MapOf frame.mem (Evaluate frame.mem frame.site k q) = UncurryN (ExpEval frame.mem frame.site F G k) q frame.mem F
  -- power diagram
  power_member_pullback : ∀ (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {X F : PData A} {e : A} {k : Nat} {q : NRel A}
        (hq : NatLaw frame.mem frame.site X (PowerP frame.mem frame.site F e k) q), PullPred (TensorN frame.mem q (IdN F)) (PowerMember frame.mem frame.site F e k) =
          ProductPred frame.mem (ReadPred frame.mem frame.site k q e)
  truth_map_law : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        (e : A) {n : Nat} (hn : 3 ≤ n), NatLaw frame.mem frame.site (OneP frame.mem frame.site e) (OmegaP frame.mem frame.site e (n + 1)) (TruthMap frame.mem frame.site e (n + 1))
  truth_map_rep : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem)
        (e : A) {n : Nat} (hn : 3 ≤ n), NRep frame.mem (n + 3) (TruthMap frame.mem frame.site e (n + 1))
  truth_map_coherence : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        (e : A) {n p : Nat} (hn : 3 ≤ n) (hnp : n ≤ p), CompN (TruthMap frame.mem frame.site e (n + 1))
          (Transition frame.mem frame.site (OneP frame.mem frame.site e) (OneP frame.mem frame.site e) (n + 1) (p + 1)) =
          TruthMap frame.mem frame.site e (p + 1)
  -- dependent diagram
  dep_transition_id : ∀ (T : Theory frame.mem) {B F D : PData A} {f g : NRel A}
        {k : Nat} (hk : 2 ≤ k), DepTransition frame.mem frame.site B F D f g k k = IdN (DepP frame.mem frame.site B F D f g k)
  dep_transition_comp : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {B F D : PData A} (HB : PshLaw frame.mem frame.site B) {f g : NRel A}
        {k l j : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hlj : l ≤ j), CompN (DepTransition frame.mem frame.site B F D f g k l) (DepTransition frame.mem frame.site B F D f g l j) =
          DepTransition frame.mem frame.site B F D f g k j
  dep_transition_mono : ∀ (T : Theory frame.mem) {B F D : PData A} {f g : NRel A}
        {k l : Nat} (hk : 2 ≤ k) {c p p' q : A}
        (h : DepTransition frame.mem frame.site B F D f g k l c p q)
        (h' : DepTransition frame.mem frame.site B F D f g k l c p' q), p = p'
  dep_transition_base : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {X B F D : PData A} (HB : PshLaw frame.mem frame.site B) {f g q : NRel A}
        {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
        (hq : NatLaw frame.mem frame.site X (DepP frame.mem frame.site B F D f g k) q), DepBase frame.mem (CompN q (DepTransition frame.mem frame.site B F D f g k l)) = DepBase frame.mem q
  dep_transition_eval : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {X B F D : PData A} (HB : PshLaw frame.mem frame.site B) {f g q : NRel A}
        {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
        (hq : NatLaw frame.mem frame.site X (DepP frame.mem frame.site B F D f g k) q), DepEval frame.mem frame.site l (CompN q (DepTransition frame.mem frame.site B F D f g k l)) = DepEval frame.mem frame.site k q
  -- actual classification
  dependentProjection_read : ∀  {B F D : Presheaf frame} (f : PHom F B) (g : PHom D F)
        (k : Nat) (hk : 2 ≤ k), (dependentProjection frame f g k hk).val = DepBase frame.mem (IdN (dependentStage frame f g k hk).data)
  dependentBase_comp : ∀  {X B F D : Presheaf frame} (f : PHom F B) (g : PHom D F)
        (k : Nat) (hk : 2 ≤ k) (t : PHom X (dependentStage frame f g k hk)), CompN t.val (dependentProjection frame f g k hk).val = DepBase frame.mem t.val
  dependentEvaluation_read : ∀  {B F D : Presheaf frame} (f : PHom F B) (g : PHom D F)
        (k : Nat) (hk : 2 ≤ k), (dependentEvaluation frame f g k hk).val.val =
          MapOf frame.mem (DepEval frame.mem frame.site k (IdN (dependentStage frame f g k hk).data))
  stage_truth_iff : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        (e : A) {n : Nat} (hn : 3 ≤ n) {c s : A}
        (hs : StageFib frame.mem frame.site (OneP frame.mem frame.site e) (OneP frame.mem frame.site e) (n+1) c s), TruthMap frame.mem frame.site e (n+1) c e s ↔
          ∃ i, Id frame.mem frame.site c i ∧ Quad frame.mem (n+2) s c i e e
  truth_classifier_pullback : ∀  (X : Presheaf frame) (e : A) {n : Nat} (hn : 3 ≤ n)
        {q : NRel A} (hq : NatLaw frame.mem frame.site X.data (OmegaP frame.mem frame.site e (n+1)) q), PullPred q (ImagePred (TruthMap frame.mem frame.site e (n+1))) =
          fun c x => ReadPred frame.mem frame.site (n+1) q e c x e
  -- naturality
  exponential_reindex : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {X X' F F' G G' : PData A} (HX : PshLaw frame.mem frame.site X) (HX' : PshLaw frame.mem frame.site X')
        (HF : PshLaw frame.mem frame.site F) (HG : PshLaw frame.mem frame.site G)
        (hX' : FinPRep frame.mem X') (hF' : FinPRep frame.mem F') (hG' : FinPRep frame.mem G')
        {p s t : NRel A} (hp : NatLaw frame.mem frame.site X' X p) (hs : NatLaw frame.mem frame.site F' F s)
        (ht : NatLaw frame.mem frame.site G G' t) (hpRep : FinNRep frame.mem p) (hsRep : FinNRep frame.mem s) (htRep : FinNRep frame.mem t)
        (q : ExpStageMap frame.mem frame.site X F G), ∃ r : ExpStageMap frame.mem frame.site X' F' G',
          Evaluate frame.mem frame.site r.k r.map = ReindexFamily p s t (Evaluate frame.mem frame.site q.k q.map) ∧
          ∀ r' : ExpStageMap frame.mem frame.site X' F' G',
            Evaluate frame.mem frame.site r'.k r'.map = ReindexFamily p s t (Evaluate frame.mem frame.site q.k q.map) → ExpStageEq r r'
  power_reindex : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {X X' F F' : PData A} (HX : PshLaw frame.mem frame.site X) (HX' : PshLaw frame.mem frame.site X') (HF : PshLaw frame.mem frame.site F)
        (hX' : FinPRep frame.mem X') (hF' : FinPRep frame.mem F') {p s : NRel A}
        (hp : NatLaw frame.mem frame.site X' X p) (hs : NatLaw frame.mem frame.site F' F s)
        (hpRep : FinNRep frame.mem p) (hsRep : FinNRep frame.mem s) (e : A)
        (q : StageMap frame.mem frame.site X F (OneP frame.mem frame.site e)), ∃ r : StageMap frame.mem frame.site X' F' (OneP frame.mem frame.site e),
          ReadPred frame.mem frame.site r.k r.map e = ReindexPred p s (ReadPred frame.mem frame.site q.k q.map e) ∧
          ∀ r' : StageMap frame.mem frame.site X' F' (OneP frame.mem frame.site e),
            ReadPred frame.mem frame.site r'.k r'.map e = ReindexPred p s (ReadPred frame.mem frame.site q.k q.map e) → StageEq r r'
  dependent_reindex : ∀ (T : Theory frame.mem) (finite : FirstFiniteSets frame.mem) (L : CatLaws frame.mem frame.site)
        {X X' B F D D' : PData A} (HX : PshLaw frame.mem frame.site X) (HX' : PshLaw frame.mem frame.site X')
        (HB : PshLaw frame.mem frame.site B) (HD : PshLaw frame.mem frame.site D)
        (hX' : FinPRep frame.mem X') (hF : FinPRep frame.mem F) (hD' : FinPRep frame.mem D')
        {p t q q' f g g' : NRel A} (hp : NatLaw frame.mem frame.site X' X p) (ht : NatLaw frame.mem frame.site D D' t)
        (hq' : NatLaw frame.mem frame.site X' B q') (hf : NatLaw frame.mem frame.site F B f)
        (hpRep : FinNRep frame.mem p) (htRep : FinNRep frame.mem t) (hqRep : FinNRep frame.mem q')
        (hpbase : CompN p q = q') (htbase : CompN t g' = g)
        (s : DepStageMap frame.mem frame.site X B F D f g q), ∃ r : DepStageMap frame.mem frame.site X' B F D' f g' q',
          DepEval frame.mem frame.site r.k r.map = ReindexDep p t (DepEval frame.mem frame.site s.k s.map) ∧
          ∀ r' : DepStageMap frame.mem frame.site X' B F D' f g' q',
            DepEval frame.mem frame.site r'.k r'.map = ReindexDep p t (DepEval frame.mem frame.site s.k s.map) → DepStageEq r r'
  reindex_family_comp : ∀ (p p' s s' t t' : NRel A) (R : R4 A), ReindexFamily p' s' t' (ReindexFamily p s t R) =
        ReindexFamily (CompN p' p) (CompN s' s) (CompN t t') R
  reindex_pred_comp : ∀ (p p' s s' R : NRel A), ReindexPred p' s' (ReindexPred p s R) = ReindexPred (CompN p' p) (CompN s' s) R
  reindex_dep_comp : ∀ (p p' t t' : NRel A) (R : R4 A), ReindexDep p' t' (ReindexDep p t R) = ReindexDep (CompN p' p) (CompN t t') R
  reindex_family_id : ∀ {X F G : PData A} {R : R4 A} (hR : FamilyLaw frame.mem frame.site X F G R), ReindexFamily (IdN X) (IdN F) (IdN G) R = R
  reindex_pred_id : ∀ {X F : PData A} {R : NRel A} (hR : PredFamily frame.mem frame.site X F R), ReindexPred (IdN X) (IdN F) R = R
  reindex_dep_id : ∀ {X F D : PData A} {R : R4 A} (hR : FamilyLaw frame.mem frame.site X F D R), ReindexDep (IdN X) (IdN D) R = R
  -- yoneda
  yoneda_correspondence : ∀  (L : CatLaws frame.mem frame.site) {F : PData A} (HF : PshLaw frame.mem frame.site F)
        {c : A} (hc : Ob frame.mem frame.site c), ∀ t, NatLaw frame.mem frame.site (YonedaP frame.mem frame.site c) F t → ∃! x, F.fib c x ∧ t=yonedaN frame.mem frame.site F c x
  yoneda_law : ∀  (L : CatLaws frame.mem frame.site) (c : A), PshLaw frame.mem frame.site (YonedaP frame.mem frame.site c)
  yonedaN_law : ∀  (L : CatLaws frame.mem frame.site) {F : PData A} (HF : PshLaw frame.mem frame.site F)
        {c x : A} (hx : F.fib c x), NatLaw frame.mem frame.site (YonedaP frame.mem frame.site c) F (yonedaN frame.mem frame.site F c x)
  -- Actual filtered Hom and subobject equivalences, on common-stage quotients.
  exponential : ∀ X F G : Presheaf frame,
    Nonempty (Quotient (expStageSetoid (F := F.data) (G := G.data)
      frame.theory frame.finite frame.laws X.laws) ≃ PHom (prodPresheaf frame X F) G)
  power : ∀ (X F : Presheaf frame) (e : A),
    Nonempty (Quotient (stageSetoid (F := F.data) (G := OneP frame.mem frame.site e)
      frame.theory frame.finite frame.laws X.laws) ≃ RepresentedSubobject (prodPresheaf frame X F))
  truth : ∀ (X : Presheaf frame) (e : A),
    Nonempty (Quotient (stageSetoid (F := OneP frame.mem frame.site e) (G := OneP frame.mem frame.site e)
      frame.theory frame.finite frame.laws X.laws) ≃ RepresentedSubobject X)
  dependent : ∀ {X B F D : Presheaf frame} (q : PHom X B) (f : PHom F B) (g : PHom D F),
    Nonempty (Quotient (depStageSetoid frame.theory frame.finite frame.laws X.laws B.laws
      (F := F.data) (D := D.data) (q := q.val) (f := f.val) (g := g.val)) ≃
      OverHom (pullbackSnd frame q f) g)
  -- Each stage is a presheaf on the same carrier with its exact data.
  stages : ∀ (F G : Presheaf frame) (k : Nat) (hk : 2 ≤ k),
    ∃ (R H : Presheaf frame), R.data = Stage frame.mem frame.site F.data G.data k ∧
      H.data = ExpP frame.mem frame.site F.data G.data k ∧
      ∃ e : PHom (prodPresheaf frame H F) G, e.val = ExpEval frame.mem frame.site F.data G.data k
  power_stage : ∀ (F : Presheaf frame) (e : A) (k : Nat) (hk : 2 ≤ k),
    ∃ P : Presheaf frame, P.data = PowerP frame.mem frame.site F.data e k ∧
      ∃ U : PredicateOn frame.mem frame.site (prodPresheaf frame P F).data, U.val = PowerMember frame.mem frame.site F.data e k
  dependent_stage : ∀ {B F D : Presheaf frame} (f : PHom F B) (g : PHom D F) (k : Nat) (hk : 2 ≤ k),
    ∃ P : Presheaf frame, P.data = DepP frame.mem frame.site B.data F.data D.data f.val g.val k ∧
      ∃ q : PHom P B, q.val = DepBase frame.mem (IdN P.data) ∧
      ∃ e : OverHom (pullbackSnd frame q f) g,
        e.val.val = MapOf frame.mem (DepEval frame.mem frame.site k (IdN P.data))
  represented_transitions : ∀ (F G : Presheaf frame) {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l),
    FinNRep frame.mem (Transition frame.mem frame.site F.data G.data k l) ∧
      FinNRep frame.mem (ExpTransition frame.mem frame.site F.data G.data k l)
  represented_dep_transitions : ∀ {B F D : Presheaf frame} (f : PHom F B) (g : PHom D F)
    {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l),
    FinNRep frame.mem (DepTransition frame.mem frame.site B.data F.data D.data f.val g.val k l)

/-- One expanded model, with the complete package at each coded site. -/
def HasMRPPT (m : Membership A) : Prop :=
  HasGradedPresheafCore m ∧
    ∀ (T : Theory m) (finite : FirstFiniteSets m) (C : CatFields A) (L : CatLaws m C),
      FullMRPPTAt ⟨m,C,T,finite,L⟩

end MLEST.MRPPT
