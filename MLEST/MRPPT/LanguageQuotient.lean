import MLEST.MRPPT.LanguageUniversal

/-! Sharp language-level quotient theorem: language < k gives class codes
at membership k, and quotient data in language < k+1. The existing
pointwise quotient proofs are reused with the exact class-existence premise. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

theorem quot_law_from_classes (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F : PData A} (HF : PshLaw m C F) {R : NRel A} (HR : EquivLaw m C F R)
    {k : Nat} (hk : 2≤k) (classes : ∀ c x, ∃ s, ClassAt m k R c x s) : PshLaw m C (QuotP m C F R k) := by
  constructor
  · rintro c s ⟨x,hx,_⟩; exact HF.typedFib c x hx
  · rintro u s t ⟨c,d,x,y,hu,hxy,hs,ht⟩
    obtain ⟨hx,hy⟩ := act_output L HF hu hxy
    exact ⟨c,d,hu,⟨x,hx,hs⟩,⟨y,hy,ht⟩⟩
  · rintro c d u s hu ⟨x,hx,hs⟩
    obtain ⟨y,hy,_⟩ := HF.total c d u x hu hx
    obtain ⟨t,ht⟩ := classes c y
    refine ⟨t,⟨c,d,x,y,hu,hy,hs,ht⟩,?_⟩
    rintro t' ⟨c',d',x',y',hu',hxy',hs',ht'⟩
    obtain ⟨ec,ed⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    have hx' := (act_output L HF hu hxy').1
    have hr := HR.stable c d u x x' y y' hu (class_same HR hx hx' hs hs') hy hxy'
    exact class_unique T hk ht' (class_transfer HR hr ht)
  · rintro c i s hi ⟨x,hx,hs⟩
    exact ⟨c,c,x,x,ident_hom L hi,HF.ident c i x hi hx,hs,hs⟩
  · rintro g f h s t r hc ⟨b,c,x,y,hg,hxy,hs,ht⟩ ⟨a,b',y',z,hf,hyz,ht',hr⟩
    obtain ⟨_,_,w,hfw,hgw⟩ := (co_exact L hc).1
    have eq : b'=b := (graph_functional L.2.1 hf.2 hfw).trans (graph_functional L.1 hg.1 hgw).symm
    subst b'
    have hy := (act_output L HF hg hxy).2
    have hy' := (act_output L HF hf hyz).1
    obtain ⟨z',hz',_⟩ := HF.total a b f y hf hy
    have hrel := HR.stable a b f y y' z' z hf (class_same HR hy hy' ht ht') hz' hyz
    exact ⟨a,c,x,z',co_hom L hf hg hc,HF.comp g f h x y z' hc hxy hz',hs,
      class_transfer HR (HR.symm a z' z hrel) hr⟩


theorem quot_map_law_from_classes (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F : PData A} (HF : PshLaw m C F) {R : NRel A} (HR : EquivLaw m C F R)
    {k : Nat} (hk : 2≤k) (classes : ∀ c x, ∃ s, ClassAt m k R c x s) : NatLaw m C F (QuotP m C F R k) (QuotN m F R k) := by
  constructor
  · rintro c x s ⟨hx,hs⟩; exact ⟨hx,x,hx,hs⟩
  · intro c x hx
    obtain ⟨s,hs⟩ := classes c x
    exact ⟨s,⟨hx,hs⟩,fun t ht => class_unique T hk ht.2 hs⟩
  · rintro c d u x y s t hu hxy ⟨hx,hs⟩ ⟨c',d',x',y',hu',hxy',hs',ht⟩
    obtain ⟨ec,ed⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    have hr := HR.stable c d u x x' y y' hu
      (class_same HR hx (act_output L HF hu hxy').1 hs hs') hxy hxy'
    exact ⟨(act_output L HF hu hxy).2,class_transfer HR (HR.symm c y y' hr) ht⟩


theorem quot_kernel_from_classes (T : Theory m) (finite : FirstFiniteSets m) {F : PData A} {R : NRel A}
    (HR : EquivLaw m C F R) {k : Nat} (hk : 2≤k) (classes : ∀ c x, ∃ s, ClassAt m k R c x s) (c x y : A) :
    R c x y ↔ ∃ s, QuotN m F R k c x s ∧ QuotN m F R k c y s := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := classes c x
    exact ⟨s,⟨(HR.typed c x y h).1,hs⟩,⟨(HR.typed c x y h).2,class_transfer HR h hs⟩⟩
  · rintro ⟨s,⟨hx,hs⟩,⟨hy,ht⟩⟩; exact class_same HR hx hy hs ht


theorem factor_equation_from_classes (T : Theory m) (finite : FirstFiniteSets m) {F : PData A} {R h : NRel A}
    (HR : EquivLaw m C F R) {G : PData A} (hh : NatLaw m C F G h) (hc : ConstantOn R h)
    {k : Nat} (hk : 2≤k) (classes : ∀ c x, ∃ s, ClassAt m k R c x s) : CompN (QuotN m F R k) (QuotFactor m F R h k)=h := by
  funext c x b; apply propext
  constructor
  · rintro ⟨s,⟨hx,hs⟩,y,⟨hy,ht⟩,hb⟩
    exact hc c y x b (class_same HR hy hx ht hs) hb
  · intro hxb
    obtain ⟨s,hs⟩ := classes c x
    have hq : QuotN m F R k c x s := ⟨(hh.typed c x b hxb).1,hs⟩
    exact ⟨s,hq,x,hq,hxb⟩


theorem class_exists_def (T : Theory m) {k : Nat} (hk : 3 ≤ k)
    {R : NRel A} (hR : NDef m k R) (c x : A) : ∃ s, ClassAt m (k-1) R c x s := by
  obtain ⟨p,hp,rfl⟩ := hR
  have h : DefAt m k (fun y => TerD m p c x y) := by fo_splice
  have he : k-1+1 = k := by omega
  simpa only [ClassAt,he] using comprehend T (by omega : 2 ≤ k) h

theorem quot_def_sharp (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    {F : PData A} {R : NRel A} (hF : PDef m k F) (hR : NDef m k R) :
    PDef m (k+1) (QuotP m C F R (k-1)) ∧ NDef m (k+1) (QuotN m F R (k-1)) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := pdef_mono (Nat.le_succ k) hF
  obtain ⟨r,hr,rfl⟩ := ndef_mono (Nat.le_succ k) hR
  constructor
  · apply pdef_intro finite <;> fo_splice
  · apply ndef_intro finite
    fo_splice

theorem factor_def_sharp (finite : FirstFiniteSets m) {k l : Nat} (hk : 3 ≤ k) (hkl : k+1 ≤ l)
    {F : PData A} {R h : NRel A} (hF : PDef m k F) (hR : NDef m k R) (hh : NDef m l h) :
    NDef m l (QuotFactor m F R h (k-1)) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := pdef_mono (by omega : k ≤ l) hF
  obtain ⟨r,hr,rfl⟩ := ndef_mono (by omega : k ≤ l) hR
  obtain ⟨v,hv,rfl⟩ := hh
  apply ndef_intro finite
  fo_splice

def languageQuotient (S : Frame A) {k : Nat} (hk : 3 ≤ k) (F : LanguagePresheaf S k)
    (R : NRel A) (HR : EquivLaw S.mem S.site F.data R) (hR : NDef S.mem k R) : LanguagePresheaf S (k+1) :=
  ⟨QuotP S.mem S.site F.data R (k-1),
    quot_law_from_classes S.theory S.finite S.laws F.laws HR (by omega) (class_exists_def S.theory hk hR),
    (quot_def_sharp (C := S.site) S.finite hk F.definable hR).1⟩

def languageQuotMap (S : Frame A) {k : Nat} (hk : 3 ≤ k) (F : LanguagePresheaf S k)
    (R : NRel A) (HR : EquivLaw S.mem S.site F.data R) (hR : NDef S.mem k R) :
    LanguageHom (languageRaise (Nat.le_succ k) F) (languageQuotient S hk F R HR hR) :=
  ⟨QuotN S.mem F.data R (k-1),
    quot_map_law_from_classes S.theory S.finite S.laws F.laws HR (by omega) (class_exists_def S.theory hk hR),
    (quot_def_sharp (C := S.site) S.finite hk F.definable hR).2⟩

theorem language_quotient_effective (S : Frame A) {k : Nat} (hk : 3 ≤ k) (F : LanguagePresheaf S k)
    (R : NRel A) (HR : EquivLaw S.mem S.site F.data R) (hR : NDef S.mem k R) :
    let Q := languageQuotient S hk F R HR hR
    let q := languageQuotMap S hk F R HR hR
    PointwiseSurjective Q.data q.val ∧ (∀ c x y, R c x y ↔ ∃ s, q.val c x s ∧ q.val c y s) := by
  exact ⟨fun _ _ h => quot_surjective h,quot_kernel_from_classes S.theory S.finite HR (by omega)
    (class_exists_def S.theory hk hR)⟩

-- The same quotient remains universal at every succeeding language.
theorem language_quotient_universal (S : Frame A) {k l : Nat} (hk : 3 ≤ k) (hkl : k+1 ≤ l)
    (F : LanguagePresheaf S k) (R : NRel A) (HR : EquivLaw S.mem S.site F.data R)
    (hR : NDef S.mem k R) (G : LanguagePresheaf S l)
    (h : LanguageHom (languageRaise (by omega : k ≤ l) F) G) (hc : ConstantOn R h.val) :
    ∃! t : LanguageHom (languageRaise hkl (languageQuotient S hk F R HR hR)) G,
      CompN (languageQuotMap S hk F R HR hR).val t.val = h.val := by
  let t : LanguageHom (languageRaise hkl (languageQuotient S hk F R HR hR)) G :=
    ⟨QuotFactor S.mem F.data R h.val (k-1), factor_law S.laws F.laws HR h.property.1 hc _,
      factor_def_sharp S.finite hk hkl F.definable hR h.property.2⟩
  exact ⟨t, factor_equation_from_classes S.theory S.finite HR h.property.1 hc (by omega)
    (class_exists_def S.theory hk hR), fun u hu => Subtype.ext (factor_unique S.theory (by omega) u.property.1 hu)⟩

end MLEST.MRPPT
