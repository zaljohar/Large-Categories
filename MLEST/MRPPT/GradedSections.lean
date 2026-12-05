import MLEST.MRPPT.Presheaves

/-! A common construction for raised power objects and exponentials.
A section is a stable relation on Y_c × F × G. Its action is coded by a
quadruple graph (z,v,x,y). Restriction records are represented by their
canonical exact action graph one membership higher. This is equivalent
to quotienting restriction records by pointwise equality, and avoids an
extra encoding of equivalence classes. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}
abbrev R4 (A : Type) := A → A → A → A → Prop

def SectionLaw (m : Membership A) (C : CatFields A) (F G : PData A)
    (c : A) (R : R4 A) : Prop :=
  (∀ z v x y, R z v x y → Hom m C z c v ∧ F.fib z x ∧ G.fib z y) ∧
  (∀ z w v u h x y x' y', Hom m C w z u → Co m C v u h →
    R z v x y → F.act u x x' → G.act u y y' → R w h x' y')

theorem SectionLaw.typed {F G : PData A} {c : A} {R : R4 A}
    (h : SectionLaw m C F G c R) :
    ∀ z v x y, R z v x y → Hom m C z c v ∧ F.fib z x ∧ G.fib z y :=
  h.1

theorem SectionLaw.stable {F G : PData A} {c : A} {R : R4 A}
    (h : SectionLaw m C F G c R) :
    ∀ z w v u h x y x' y', Hom m C w z u → Co m C v u h →
      R z v x y → F.act u x x' → G.act u y y' → R w h x' y' :=
  h.2

def Restr (m : Membership A) (C : CatFields A) (c u : A) (R : R4 A) : R4 A :=
  fun z v x y => Hom m C z c v ∧ ∃ w, Co m C u v w ∧ R z w x y

theorem restr_law (L : CatLaws m C) {F G : PData A} {c d u : A} {R : R4 A}
    (hu : Hom m C c d u) (hR : SectionLaw m C F G d R) :
    SectionLaw m C F G c (Restr m C c u R) := by
  constructor
  · rintro z v x y ⟨hv,w,hw,hr⟩
    exact ⟨hv,(hR.typed z w x y hr).2⟩
  · rintro z w v a h x y x' y' ha hv ⟨hv',q,hq,hr⟩ hx hy
    have hh := co_hom L ha hv' hv
    obtain ⟨r,hrc,_⟩ := co_exists L hh hu
    obtain ⟨s,hsc,_⟩ := co_exists L ha (co_hom L hv' hu hq)
    have eq := co_assoc L hv hq hrc hsc
    exact ⟨hh,r,hrc,eq.symm ▸ hR.stable z w q a s x y x' y' ha hsc hr hx hy⟩

theorem restr_id (L : CatLaws m C) {F G : PData A} {c i : A} {R : R4 A}
    (hi : Id m C c i) (hR : SectionLaw m C F G c R) : Restr m C c i R=R := by
  funext z v x y; apply propext
  constructor
  · rintro ⟨hv,w,hw,hr⟩
    have eq := co_unique L hw (co_leftId L hv hi); subst w; exact hr
  · intro h; exact ⟨(hR.typed z v x y h).1,v,co_leftId L (hR.typed z v x y h).1 hi,h⟩

theorem restr_comp (L : CatLaws m C) {a b c u v w : A} {R : R4 A}
    (hu : Hom m C a b u) (hv : Hom m C b c v) (hw : Co m C v u w) :
    Restr m C a u (Restr m C b v R)=Restr m C a w R := by
  funext z p x y; apply propext
  constructor
  · rintro ⟨hp,q,hq,hqb,r,hr,hR⟩
    obtain ⟨s,hs,_⟩ := co_exists L hp (co_hom L hu hv hw)
    have eq := co_assoc L hq hw hr hs
    exact ⟨hp,r,eq.symm ▸ hs,hR⟩
  · rintro ⟨hp,r,hr,hR⟩
    obtain ⟨q,hq,hqb⟩ := co_exists L hp hu
    obtain ⟨s,hs,_⟩ := co_exists L hqb hv
    have eq := co_assoc L hq hw hs hr
    exact ⟨hp,q,hq,hqb,r,eq ▸ hs,hR⟩

/-- Canonical exact action codes of restrictions of k-level graph codes. -/
def StageFib (m : Membership A) (C : CatFields A) (F G : PData A) (k : Nat) (c s : A) : Prop :=
  ∃ d u t, Hom m C c d u ∧ SectionLaw m C F G d (Quad m k t) ∧
    ExactQuad m (k+1) s (Restr m C c u (Quad m k t))

def Stage (m : Membership A) (C : CatFields A) (F G : PData A) (k : Nat) : PData A where
  fib := StageFib m C F G k
  act u s t := ∃ c d, Hom m C c d u ∧ StageFib m C F G k d s ∧
    StageFib m C F G k c t ∧ ExactQuad m (k+1) t (Restr m C c u (Quad m (k+1) s))

theorem quad_read_eq (finite : FirstFiniteSets m) {k : Nat} {s : A} {R : R4 A}
    (h : ExactQuad m k s R) : Quad m k s=R := by
  funext z v x y; exact propext (quad_read finite h z v x y)

theorem stage_exact {F G : PData A} {k : Nat} {c s : A}
    (hs : StageFib m C F G k c s) : ExactQuad m (k+1) s (Quad m (k+1) s) := by
  obtain ⟨d,u,t,hu,ht,he⟩ := hs
  -- This direction uses finite coding to identify the exact readout.
  intro p; constructor
  · intro hp
    obtain ⟨a,b,x,y,hp',hr⟩ := (he p).mp hp
    exact ⟨a,b,x,y,hp',p,hp',hp⟩
  · rintro ⟨a,b,x,y,hp,q,hq,hq'⟩
    obtain ⟨a',b',x',y',hq'',hr⟩ := (he q).mp hq'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := quad_coords hq hq''
    exact (he p).mpr ⟨a,b,x,y,hp,hr⟩

theorem stage_section (L : CatLaws m C) (finite : FirstFiniteSets m) {F G : PData A}
    {k : Nat} {c s : A} (hs : StageFib m C F G k c s) : SectionLaw m C F G c (Quad m (k+1) s) := by
  obtain ⟨d,u,t,hu,ht,he⟩ := hs
  rw [quad_read_eq finite he]
  exact restr_law L hu ht

theorem restr_rep (T : Theory m) {k : Nat} (hk : 2 ≤ k) (c u t : A) :
    ∃ s, ExactQuad m (k+1) s (Restr m C c u (Quad m k t)) := by
  exact comprehend T (by omega) (by
    change DefAt m (k+1) (fun p => ∃ z v x y, Quad1 m z v x y p ∧ Restr m C c u (Quad m k t) z v x y)
    fo_def)

theorem stage_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    (F G : PData A) {k : Nat} (hk : 2 ≤ k) : PshLaw m C (Stage m C F G k) := by
  constructor
  · rintro c s ⟨d,u,t,hu,ht,he⟩; exact (hom_objs L hu).1
  · rintro u s t ⟨c,d,hu,hs,ht,he⟩; exact ⟨c,d,hu,hs,ht⟩
  · intro c d u s hu hs
    obtain ⟨e,v,t,hv,ht,he⟩ := hs
    obtain ⟨w,hw,hw'⟩ := co_exists L hu hv
    obtain ⟨r,hr⟩ := restr_rep (C := C) T hk c w t
    have hrf : StageFib m C F G k c r := ⟨e,w,t,hw',ht,hr⟩
    have hx : ExactQuad m (k+1) r (Restr m C c u (Quad m (k+1) s)) := by
      rw [quad_read_eq finite he,restr_comp L hu hv hw]; exact hr
    refine ⟨r,⟨c,d,hu,⟨e,v,t,hv,ht,he⟩,hrf,hx⟩,?_⟩
    rintro r' ⟨c',d',hu',hs',ht',hx'⟩
    obtain ⟨rfl,rfl⟩ := hom_ends L hu' hu
    exact quad_unique T (by omega) hx' hx
  · intro c i s hi hs
    refine ⟨c,c,ident_hom L hi,hs,hs,?_⟩
    rw [restr_id L hi (stage_section L finite hs)]
    exact stage_exact hs
  · rintro g f h s t r hc ⟨b,c,hg,hs,ht,hst⟩ ⟨a,b',hf,ht',hr,htr⟩
    -- The shared middle label is an object of both arrow endpoints.
    have hcomp := (co_exact L hc).1
    obtain ⟨_,_,x,hfx,hgx⟩ := hcomp
    have eb := graph_functional L.1 hg.1 hgx
    have eb' := graph_functional L.2.1 hf.2 hfx
    have eq : b'=b := eb'.trans eb.symm
    rw [eq] at hf
    refine ⟨a,c,co_hom L hf hg hc,hs,hr,?_⟩
    rw [quad_read_eq finite hst,restr_comp L hf hg hc] at htr
    exact htr

theorem stage_rep (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k : Nat} (hk : 2 ≤ k) (hf : PRep m k F) (hg : PRep m k G) :
    PRep m (k+2) (Stage m C F G k) := by
  obtain ⟨p,q,rfl⟩ := pread finite hf
  obtain ⟨r,s,rfl⟩ := pread finite hg
  let H := Stage m C (readP m k p q) (readP m k r s) k
  have hf' : DefAt m (k+2) (fun z => ∃ c x, Pair1 m c x z ∧ H.fib c x) := by fo_def
  have ha' : DefAt m (k+2) (fun z => ∃ u x y, Triple1 m u x y z ∧ H.act u x y) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) hf'
  obtain ⟨b,hb⟩ := comprehend T (by omega) ha'
  exact ⟨a,b,ha,hb⟩

/-! The classification theorem works for stable relations on X × F × G.
Power objects use G=1; exponentials are the total-functional subobjects
of these relation classifiers. The proof below does not assume those
subobjects are already constructed. -/
structure FamilyLaw (m : Membership A) (C : CatFields A) (X F G : PData A) (R : R4 A) : Prop where
  typed : ∀ c x a b, R c x a b → X.fib c x ∧ F.fib c a ∧ G.fib c b
  stable : ∀ c d u x a b x' a' b', Hom m C c d u → R d x a b →
    X.act u x x' → F.act u a a' → G.act u b b' → R c x' a' b'

def Slice (m : Membership A) (C : CatFields A) (X : PData A) (R : R4 A) (c x : A) : R4 A :=
  fun z v a b => Hom m C z c v ∧ ∃ y, X.act v x y ∧ R z y a b

theorem slice_law (L : CatLaws m C) {X F G : PData A} (HX : PshLaw m C X)
    {R : R4 A} (hR : FamilyLaw m C X F G R) (c x : A) :
    SectionLaw m C F G c (Slice m C X R c x) := by
  constructor
  · rintro z v a b ⟨hv,y,hy,hr⟩; exact ⟨hv,(hR.typed z y a b hr).2⟩
  · rintro z w v u h a b a' b' hu hh ⟨hv,y,hy,hr⟩ ha hb
    obtain ⟨y',hy',_⟩ := HX.total w z u y hu (hR.typed z y a b hr).1
    exact ⟨co_hom L hu hv hh,y',HX.comp v u h x y y' hh hy hy',
      hR.stable w z u y a b y' a' b' hu hr hy' ha hb⟩

theorem slice_restr (L : CatLaws m C) {X : PData A} (HX : PshLaw m C X)
    {R : R4 A} {c d u x x' : A} (hu : Hom m C c d u) (hx : X.act u x x') :
    Restr m C c u (Slice m C X R d x)=Slice m C X R c x' := by
  funext z v a b; apply propext
  constructor
  · rintro ⟨hv,w,hw,hw',y,hy,hr⟩
    obtain ⟨y',hy',_⟩ := HX.total z c v x' hv (act_output L HX hu hx).2
    have eq := act_unique HX hy (HX.comp u v w x x' y' hw hx hy')
    exact ⟨hv,y',hy',eq ▸ hr⟩
  · rintro ⟨hv,y,hy,hr⟩
    obtain ⟨w,hw,hw'⟩ := co_exists L hv hu
    exact ⟨hv,w,hw,hw',y,HX.comp u v w x x' y hw hx hy,hr⟩

/-- Classification relation; exactness ensures a single output code. -/
def Classify (m : Membership A) (C : CatFields A) (X F G : PData A)
    (R : R4 A) (k : Nat) : NRel A := fun c x s =>
  X.fib c x ∧ StageFib m C F G k c s ∧ ExactQuad m (k+1) s (Slice m C X R c x)

theorem slice_rep (T : Theory m) (finite : FirstFiniteSets m) {k : Nat} (hk : 2 ≤ k)
    {X : PData A} (hx : PRep m k X) {R : R4 A} (hR : ∃ r, ExactQuad m k r R) (c x : A) :
    ∃ t, ExactQuad m (k+1) t (Slice m C X R c x) := by
  obtain ⟨p,q,rfl⟩ := pread finite hx
  obtain ⟨r,hr⟩ := hR
  rw [← quad_read_eq finite hr]
  exact comprehend T (by omega) (by
    change DefAt m (k+1) (fun s => ∃ z v a b, Quad1 m z v a b s ∧ Slice m C (readP m k p q) (Quad m k r) c x z v a b)
    fo_def)

theorem classify_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) {R : R4 A} (HR : FamilyLaw m C X F G R)
    {k : Nat} (hk : 2 ≤ k) (hX : PRep m k X) (hR : ∃ r, ExactQuad m k r R) :
    NatLaw m C X (Stage m C F G (k+1)) (Classify m C X F G R (k+1)) := by
  constructor
  · rintro c x s ⟨hx,hs,_⟩; exact ⟨hx,hs⟩
  · intro c x hx
    obtain ⟨t,ht⟩ := slice_rep (C := C) T finite hk hX hR c x
    have law := slice_law L HX HR c x
    obtain ⟨i,hi,hi'⟩ := ident_exists L (HX.typedFib c x hx)
    obtain ⟨s,hs⟩ := restr_rep (C := C) T (by omega : 2 ≤ k+1) c i t
    have htlaw : SectionLaw m C F G c (Quad m (k+1) t) := by rw [quad_read_eq finite ht]; exact law
    have hsf : StageFib m C F G (k+1) c s := ⟨c,i,t,hi',htlaw,hs⟩
    rw [quad_read_eq finite ht,restr_id L hi law] at hs
    exact ⟨s,⟨hx,hsf,hs⟩,fun r hr => quad_unique T (by omega) hr.2.2 hs⟩
  · rintro c d u x x' s s' hu hxx' ⟨hx,hs,he⟩ ⟨c',d',hu',_,hs',he'⟩
    obtain ⟨rfl,rfl⟩ := hom_ends L hu' hu
    rw [quad_read_eq finite he,slice_restr L HX hu hxx'] at he'
    exact ⟨(act_output L HX hu hxx').2,hs',he'⟩

/-- The evaluated stable family, read at the identity arrow. -/
def Evaluate (m : Membership A) (C : CatFields A) (k : Nat) (q : NRel A) : R4 A :=
  fun c x a b => ∃ s i, q c x s ∧ Id m C c i ∧ Quad m (k+1) s c i a b

theorem evaluate_classify (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) {R : R4 A} (HR : FamilyLaw m C X F G R)
    {k : Nat} (hq : NatLaw m C X (Stage m C F G k) (Classify m C X F G R k)) :
    Evaluate m C k (Classify m C X F G R k)=R := by
  funext c x a b; apply propext
  constructor
  · rintro ⟨s,i,⟨hx,hs,he⟩,hi,hv⟩
    rw [quad_read_eq finite he] at hv
    obtain ⟨_,y,hy,hr⟩ := hv
    have eq := act_unique HX hy (HX.ident c i x hi hx)
    exact eq ▸ hr
  · intro hr
    have hx := (HR.typed c x a b hr).1
    obtain ⟨s,hs,_⟩ := hq.total c x hx
    obtain ⟨i,hi,hi'⟩ := ident_exists L (HX.typedFib c x hx)
    exact ⟨s,i,hs,hi,(quad_read finite hs.2.2 c i a b).mpr ⟨hi',x,HX.ident c i x hi hx,hr⟩⟩

/-- Uniqueness is among all natural transformations, not only ones with a
particular representation level. -/
theorem evaluation_determines (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) {k : Nat} (hk : 2 ≤ k)
    {q r : NRel A} (hq : NatLaw m C X (Stage m C F G k) q)
    (hr : NatLaw m C X (Stage m C F G k) r)
    (he : Evaluate m C k q=Evaluate m C k r) : q=r := by
  have recovers (p : NRel A) (hp : NatLaw m C X (Stage m C F G k) p)
      {c x s : A} (hps : p c x s) :
      Quad m (k+1) s=Slice m C X (Evaluate m C k p) c x := by
    have hs := (hp.typed c x s hps).2
    funext z v a b; apply propext
    constructor
    · intro h
      have hv := ((stage_section L finite hs).typed z v a b h).1
      obtain ⟨y,hy,_⟩ := HX.total z c v x hv (hp.typed c x s hps).1
      obtain ⟨t,ht,_⟩ := (stage_law T finite L F G hk).total z c v s hv hs
      have hpt := hp.natural z c v x y s t hv hy hps ht
      obtain ⟨i,hi,hi'⟩ := ident_exists L (hom_objs L hv).1
      obtain ⟨z',c',hv',hs',ht',hex⟩ := ht
      obtain ⟨ez,ec⟩ := hom_ends L hv' hv
      subst z'
      subst c'
      exact ⟨hv,y,hy,t,i,hpt,hi,(quad_read finite hex z i a b).mpr ⟨hi',v,co_rightId L hv hi,h⟩⟩
    · rintro ⟨hv,y,hy,t,i,hpt,hi,hit⟩
      obtain ⟨s',hs',_⟩ := (stage_law T finite L F G hk).total z c v s hv hs
      have hp' := hp.natural z c v x y s s' hv hy hps hs'
      have eq := nat_unique hp hpt hp'; subst t
      obtain ⟨z',c',hv',_,_,hex⟩ := hs'
      obtain ⟨ez,ec⟩ := hom_ends L hv' hv
      subst z'
      subst c'
      obtain ⟨_,w,hw,hw'⟩ := (quad_read finite hex z i a b).mp hit
      have eq := co_unique L hw (co_rightId L hv hi); subst w
      exact hw'
  funext c x s; apply propext
  constructor
  · intro h
    obtain ⟨t,ht,_⟩ := hr.total c x (hq.typed c x s h).1
    have eq : Quad m (k+1) s=Quad m (k+1) t := by rw [recovers q hq h,recovers r hr ht,he]
    have hs := stage_exact (hq.typed c x s h).2
    have ht' := stage_exact (hr.typed c x t ht).2
    rw [eq] at hs
    have e := quad_unique T (by omega) hs ht'; subst t; exact ht
  · intro h
    obtain ⟨t,ht,_⟩ := hq.total c x (hr.typed c x s h).1
    have eq : Quad m (k+1) s=Quad m (k+1) t := by rw [recovers r hr h,recovers q hq ht,he]
    have hs := stage_exact (hr.typed c x s h).2
    have ht' := stage_exact (hq.typed c x t ht).2
    rw [eq] at hs
    have e := quad_unique T (by omega) hs ht'; subst t; exact ht

/-! Transition arrows: action equality, not equality of labels across levels. -/
def Transition (m : Membership A) (C : CatFields A) (F G : PData A) (k l : Nat) : NRel A :=
  fun c s t => StageFib m C F G k c s ∧ StageFib m C F G l c t ∧
    Quad m (k+1) s=Quad m (l+1) t

theorem stage_raise (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) {c s : A} (hs : StageFib m C F G k c s) :
    ∃! t, Transition m C F G k l c s t := by
  obtain ⟨d,u,r,hu,hr,he⟩ := hs
  have ex : ∃ r', Rep m l r' (fun p => m k p r) := by
    rcases eq_or_lt_of_le hkl with h|h
    · subst l; exact ⟨r,fun _ => Iff.rfl⟩
    · exact ExistsUnique.exists (raise_exists T (by omega : 1 ≤ k) h r)
  obtain ⟨r',hr'⟩ := ex
  have eq : Quad m l r'=Quad m k r := by
    funext a b x y; apply propext; simp only [Quad, show ∀ p, m l p r' ↔ m k p r from hr']
  obtain ⟨t,ht⟩ := restr_rep (C := C) T (by omega : 2 ≤ l) c u r'
  have hrt : SectionLaw m C F G d (Quad m l r') := by rw [eq]; exact hr
  have htf : StageFib m C F G l c t := ⟨d,u,r',hu,hrt,ht⟩
  have heq : Quad m (k+1) s=Quad m (l+1) t := by rw [quad_read_eq finite he,quad_read_eq finite ht,eq]
  refine ⟨t,⟨⟨d,u,r,hu,hr,he⟩,htf,heq⟩,?_⟩
  rintro t' ⟨_,ht',he'⟩
  have h1 := stage_exact ht'
  have h2 := stage_exact htf
  rw [← he',heq] at h1
  exact quad_unique T (by omega) h1 h2

end MLEST.MRPPT
