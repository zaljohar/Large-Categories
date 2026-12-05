import MLEST.MRPPT.Correspondences

/-! Specializations to exponentials and power objects. The general relation
classifier is filtered by the usual total-functional condition, not by
uniformity or by a size bound on the category or its fibers. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

abbrev Pred (A : Type) := A → A → Prop

def SubP (m : Membership A) (C : CatFields A) (F : PData A) (S : Pred A) : PData A where
  fib c x := F.fib c x ∧ S c x
  act u x y := F.act u x y ∧ ∃ c d, Hom m C c d u ∧ S d x ∧ S c y

def StablePred (m : Membership A) (C : CatFields A) (F : PData A) (S : Pred A) : Prop :=
  ∀ c d u x y, Hom m C c d u → F.act u x y → S d x → S c y

theorem subP_law (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F)
    {S : Pred A} (HS : StablePred m C F S) : PshLaw m C (SubP m C F S) := by
  constructor
  · intro c x hx; exact HF.typedFib c x hx.1
  · rintro u x y ⟨ha,c,d,hu,hx,hy⟩
    obtain ⟨fx,fy⟩ := act_output L HF hu ha
    exact ⟨c,d,hu,⟨fx,hx⟩,⟨fy,hy⟩⟩
  · rintro c d u x hu ⟨hx,hs⟩
    obtain ⟨y,hy,hyu⟩ := HF.total c d u x hu hx
    exact ⟨y,⟨hy,c,d,hu,hs,HS c d u x y hu hy hs⟩,fun z hz => hyu z hz.1⟩
  · rintro c i x hi ⟨hx,hs⟩
    exact ⟨HF.ident c i x hi hx,c,c,ident_hom L hi,hs,hs⟩
  · rintro g f h x y z hc ⟨hg,b,c,hg',hx,hy⟩ ⟨hf,a,b',hf',hy',hz⟩
    obtain ⟨_,_,w,hfw,hgw⟩ := (co_exact L hc).1
    have eq : b'=b := (graph_functional L.2.1 hf'.2 hfw).trans (graph_functional L.1 hg'.1 hgw).symm
    subst b'
    exact ⟨HF.comp g f h x y z hc hg hf,a,c,co_hom L hf' hg' hc,hx,hz⟩

theorem restrict_nat_target (L : CatLaws m C) {X F : PData A}
    {S : Pred A} {t : NRel A} (ht : NatLaw m C X F t)
    (hS : ∀ c x y, t c x y → S c y) : NatLaw m C X (SubP m C F S) t := by
  constructor
  · intro c x y h; exact ⟨(ht.typed c x y h).1,(ht.typed c x y h).2,hS c x y h⟩
  · exact ht.total
  · intro c d u x x' y y' hu h1 h2 h3
    exact ht.natural c d u x x' y y' hu h1 h2 h3.1

theorem forget_nat_target (L : CatLaws m C) {X F : PData A} (HX : PshLaw m C X)
    (HF : PshLaw m C F) {S : Pred A} (HS : StablePred m C F S)
    {t : NRel A} (ht : NatLaw m C X (SubP m C F S) t) : NatLaw m C X F t := by
  constructor
  · intro c x y h; exact ⟨(ht.typed c x y h).1,(ht.typed c x y h).2.1⟩
  · exact ht.total
  · intro c d u x x' y y' hu h1 h2 h3
    have hsy := (ht.typed d x y h2).2.2
    exact ht.natural c d u x x' y y' hu h1 h2
      ⟨h3,c,d,hu,hsy,HS c d u y y' hu h3 hsy⟩

/-- A total functional relation on Y_c × F. Output typing is supplied by
SectionLaw, so this condition imposes exactly the usual function law. -/
def TotalSection (m : Membership A) (C : CatFields A) (F : PData A)
    (c : A) (R : R4 A) : Prop :=
  ∀ z v a, Hom m C z c v → F.fib z a → ∃ b, R z v a b ∧ ∀ b', R z v a b' → b'=b

def ExpGood (m : Membership A) (C : CatFields A) (F : PData A) (k : Nat) : Pred A :=
  fun c s => TotalSection m C F c (Quad m (k+1) s)

def ExpP (m : Membership A) (C : CatFields A) (F G : PData A) (k : Nat) : PData A :=
  SubP m C (Stage m C F G k) (ExpGood m C F k)

theorem exp_stable (L : CatLaws m C) (finite : FirstFiniteSets m) {F G : PData A} (k : Nat) :
    StablePred m C (Stage m C F G k) (ExpGood m C F k) := by
  rintro c d u s t hu ⟨c',d',hu',_,_,hex⟩ hs
  obtain ⟨rfl,rfl⟩ := hom_ends L hu' hu
  intro z v a hv ha
  obtain ⟨w,hw,hw'⟩ := co_exists L hv hu
  obtain ⟨b,hb,uniq⟩ := hs z w a hw' ha
  refine ⟨b,(quad_read finite hex z v a b).mpr ⟨hv,w,hw,hb⟩,?_⟩
  intro b' hb'
  obtain ⟨_,w',hw',h⟩ := (quad_read finite hex z v a b').mp hb'
  have eq := co_unique L hw' hw; subst w'
  exact uniq b' h

theorem exp_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    (F G : PData A) {k : Nat} (hk : 2 ≤ k) : PshLaw m C (ExpP m C F G k) :=
  subP_law L (stage_law T finite L F G hk) (exp_stable L finite k)

theorem exp_rep (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k : Nat} (hk : 2 ≤ k) (hf : PRep m k F) (hg : PRep m k G) :
    PRep m (k+2) (ExpP m C F G k) := by
  obtain ⟨p,q,rfl⟩ := pread finite hf
  obtain ⟨r,s,rfl⟩ := pread finite hg
  let H := ExpP m C (readP m k p q) (readP m k r s) k
  have h1 : DefAt m (k+2) (fun z => ∃ c x, Pair1 m c x z ∧ H.fib c x) := by fo_def
  have h2 : DefAt m (k+2) (fun z => ∃ u x y, Triple1 m u x y z ∧ H.act u x y) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) h1
  obtain ⟨b,hb⟩ := comprehend T (by omega) h2
  exact ⟨a,b,ha,hb⟩

def TotalFamily (X F : PData A) (R : R4 A) : Prop :=
  ∀ c x a, X.fib c x → F.fib c a → ∃ b, R c x a b ∧ ∀ b', R c x a b' → b'=b

/-- Conversion between product maps and functional stable families. -/
def FamilyOf (m : Membership A) (h : NRel A) : R4 A := fun c x a b =>
  ∃ p, Pair1 m x a p ∧ h c p b

def MapOf (m : Membership A) (R : R4 A) : NRel A := fun c p b =>
  ∃ x a, Pair1 m x a p ∧ R c x a b

theorem family_map (finite : FirstFiniteSets m) (R : R4 A) : FamilyOf m (MapOf m R)=R := by
  funext c x a b; apply propext
  constructor
  · rintro ⟨p,hp,x',a',hp',hr⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'; exact hr
  · intro h; obtain ⟨p,hp⟩ := exists_pair finite x a
    exact ⟨p,hp,x,a,hp,h⟩

theorem map_family (T : Theory m) {X F G : PData A} {h : NRel A}
    (hh : NatLaw m C (ProdP m X F) G h) : MapOf m (FamilyOf m h)=h := by
  funext c p b; apply propext
  constructor
  · rintro ⟨x,a,hp,p',hp',h'⟩
    have eq := pair_code_unique T.ext1 hp' hp; subst p'; exact h'
  · intro h'
    obtain ⟨x,a,hp,_,_⟩ := (hh.typed c p b h').1
    exact ⟨x,a,hp,p,hp,h'⟩

theorem family_of_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} {h : NRel A} (hh : NatLaw m C (ProdP m X F) G h) :
    FamilyLaw m C X F G (FamilyOf m h) ∧ TotalFamily X F (FamilyOf m h) := by
  constructor
  · constructor
    · rintro c x a b ⟨p,hp,h⟩
      obtain ⟨⟨x',a',hp',hx,ha⟩,hb⟩ := hh.typed c p b h
      obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
      exact ⟨hx,ha,hb⟩
    · rintro c d u x a b x' a' b' hu ⟨p,hp,h⟩ hx ha hb
      obtain ⟨q,hq⟩ := exists_pair finite x' a'
      exact ⟨q,hq,hh.natural c d u p q b b' hu ⟨x,a,x',a',hp,hq,hx,ha⟩ h hb⟩
  · intro c x a hx ha
    obtain ⟨p,hp⟩ := exists_pair finite x a
    obtain ⟨b,hb,hbu⟩ := hh.total c p ⟨x,a,hp,hx,ha⟩
    refine ⟨b,⟨p,hp,hb⟩,?_⟩
    rintro b' ⟨p',hp',hb'⟩
    have eq := pair_code_unique T.ext1 hp' hp; subst p'; exact hbu b' hb'

theorem map_of_law (T : Theory m) (L : CatLaws m C)
    {X F G : PData A} {R : R4 A} (HR : FamilyLaw m C X F G R) (HT : TotalFamily X F R) :
    NatLaw m C (ProdP m X F) G (MapOf m R) := by
  constructor
  · rintro c p b ⟨x,a,hp,hr⟩
    obtain ⟨hx,ha,hb⟩ := HR.typed c x a b hr
    exact ⟨⟨x,a,hp,hx,ha⟩,hb⟩
  · rintro c p ⟨x,a,hp,hx,ha⟩
    obtain ⟨b,hb,uniq⟩ := HT c x a hx ha
    refine ⟨b,⟨x,a,hp,hb⟩,?_⟩
    rintro b' ⟨x',a',hp',hr⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'; exact uniq b' hr
  · rintro c d u p p' b b' hu ⟨x,a,x',a',hp,hp',hx,ha⟩ ⟨z,w,hp'',hr⟩ hb
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp''
    exact ⟨x',a',hp',HR.stable c d u x a b x' a' b' hu hr hx ha hb⟩

theorem family_of_rep (T : Theory m) (finite : FirstFiniteSets m) {h : NRel A}
    (hh : FinNRep m h) : FinRRep m (FamilyOf m h) := by
  obtain ⟨k,hk,h⟩ := hh
  obtain ⟨r,rfl⟩ := nread finite h
  refine ⟨k+1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (k+1) (fun p => ∃ c x a b, Quad1 m c x a b p ∧ FamilyOf m (Ter m k r) c x a b)
    fo_def)

theorem map_of_rep (T : Theory m) (finite : FirstFiniteSets m) {R : R4 A}
    (hR : FinRRep m R) : FinNRep m (MapOf m R) := by
  obtain ⟨k,hk,r,hr⟩ := hR
  rw [← quad_read_eq finite hr]
  refine ⟨k+1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (k+1) (fun p => ∃ c x b, Triple1 m c x b p ∧ MapOf m (Quad m k r) c x b)
    fo_def)

theorem exp_classify_good (L : CatLaws m C) (finite : FirstFiniteSets m)
    {X F G : PData A} (HX : PshLaw m C X) {R : R4 A} (HR : TotalFamily X F R)
    {k : Nat} {c x s : A} (h : Classify m C X F G R k c x s) : ExpGood m C F k c s := by
  intro z v a hv ha
  obtain ⟨y,hy,_⟩ := HX.total z c v x hv h.1
  obtain ⟨b,hb,uniq⟩ := HR z y a (act_output L HX hv hy).2 ha
  refine ⟨b,(quad_read finite h.2.2 z v a b).mpr ⟨hv,y,hy,hb⟩,?_⟩
  intro b' hb'
  obtain ⟨_,y',hy',hr⟩ := (quad_read finite h.2.2 z v a b').mp hb'
  have eq := act_unique HX hy' hy; subst y'
  exact uniq b' hr

theorem exp_evaluate_total (L : CatLaws m C) {X F G : PData A}
    (HX : PshLaw m C X) {k : Nat} {q : NRel A}
    (hq : NatLaw m C X (ExpP m C F G k) q) : TotalFamily X F (Evaluate m C k q) := by
  intro c x a hx ha
  obtain ⟨s,hs,_⟩ := hq.total c x hx
  obtain ⟨i,hi,hi'⟩ := ident_exists L (HX.typedFib c x hx)
  obtain ⟨b,hb,uniq⟩ := (hq.typed c x s hs).2.2 c i a hi' ha
  refine ⟨b,⟨s,i,hs,hi,hb⟩,?_⟩
  rintro b' ⟨s',i',hs',hi',hb'⟩
  have eq := nat_unique hq hs' hs; subst s'
  have eq' := ident_unique L hi' hi; subst i'
  exact uniq b' hb'

/-- Actual evaluation morphism of the exponential stage. -/
def ExpEval (m : Membership A) (C : CatFields A) (F G : PData A) (k : Nat) : NRel A :=
  MapOf m (Evaluate m C k (IdN (ExpP m C F G k)))

theorem exp_eval_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F G : PData A} {k : Nat} (hk : 2 ≤ k) :
    NatLaw m C (ProdP m (ExpP m C F G k) F) G (ExpEval m C F G k) := by
  have HE := exp_law T finite L F G hk
  have ht := idN_law L HE
  have ht' := forget_nat_target L HE (stage_law T finite L F G hk) (exp_stable L finite k) ht
  exact map_of_law T L (evaluate_law T finite L HE hk ht') (exp_evaluate_total L HE ht)

theorem exp_eval_rep (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k : Nat} (hk : 2 ≤ k) (hf : PRep m k F) (hg : PRep m k G) : FinNRep m (ExpEval m C F G k) := by
  obtain ⟨p,q,rfl⟩ := pread finite hf
  obtain ⟨r,s,rfl⟩ := pread finite hg
  refine ⟨k+2,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (k+2) (fun z => ∃ c p' b, Triple1 m c p' b z ∧ ExpEval m C (readP m k p q) (readP m k r s) k c p' b)
    fo_def)

/-- Graded exponential surjectivity and uniqueness. The equality is the
pointwise currying equation. A common-stage identity is proved separately. -/
theorem graded_exponential (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X)
    (hX : FinPRep m X) (hF : FinPRep m F) (hG : FinPRep m G)
    {h : NRel A} (hh : NatLaw m C (ProdP m X F) G h) (hrep : FinNRep m h) :
    ∃ k, 2≤k ∧ ∃ q, NatLaw m C X (ExpP m C F G k) q ∧ FinNRep m q ∧
      Evaluate m C k q=FamilyOf m h ∧
      ∀ r, NatLaw m C X (ExpP m C F G k) r → Evaluate m C k r=FamilyOf m h → r=q := by
  obtain ⟨HR,HT⟩ := family_of_law T finite L hh
  obtain ⟨i,hi,hx⟩ := hX
  obtain ⟨j,hj,hf⟩ := hF
  obtain ⟨l,hl,hg⟩ := hG
  obtain ⟨r,hr,hR'⟩ := family_of_rep T finite hrep
  let n := max (max i j) (max l r)
  have hin : i≤n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hjn : j≤n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hln : l≤n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrn : r≤n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn : 2≤n := le_trans hi hin
  have hx' := p_raise T hi hin hx
  have hf' := p_raise T hj hjn hf
  have hg' := p_raise T hl hln hg
  have hR'' := r_raise T hr hrn hR'
  let q := Classify m C X F G (FamilyOf m h) (n+1)
  have hq := classify_law T finite L HX HR hn hx' hR''
  have hq' : NatLaw m C X (ExpP m C F G (n+1)) q :=
    restrict_nat_target L hq (fun c x s hs => exp_classify_good L finite HX HT hs)
  have he := evaluate_classify finite L HX HR hq
  refine ⟨n+1,by omega,q,hq',⟨n+3,by omega,classify_rep T finite hn hx' hf' hg' hR''⟩,he,?_⟩
  intro p hp hp'
  exact evaluation_determines T finite L HX (by omega)
    (forget_nat_target L HX (stage_law T finite L F G (by omega : 2≤n+1)) (exp_stable L finite (n+1)) hp)
    hq (hp'.trans he.symm)

/-- Transition morphisms restrict to the functional subpresheaves. -/
def ExpTransition (m : Membership A) (C : CatFields A) (F G : PData A) (k l : Nat) : NRel A :=
  fun c s t => ExpGood m C F k c s ∧ Transition m C F G k l c s t

theorem exp_transition_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F G : PData A} {k l : Nat} (hk : 2≤k) (hkl : k≤l) :
    NatLaw m C (ExpP m C F G k) (ExpP m C F G l) (ExpTransition m C F G k l) := by
  have ht := transition_law (F := F) (G := G) T finite L hk hkl
  constructor
  · rintro c s t ⟨hs,hs',ht',he⟩
    have hh : ExpGood m C F l c t := by unfold ExpGood at *; rw [← he]; exact hs
    exact ⟨⟨hs',hs⟩,⟨ht',hh⟩⟩
  · rintro c s ⟨hs,hs'⟩
    obtain ⟨t,ht',uniq⟩ := ht.total c s hs
    exact ⟨t,⟨hs',ht'⟩,fun r hr => uniq r hr.2⟩
  · intro c d u s s' t t' hu ha hst hb
    exact ⟨exp_stable L finite k c d u s s' hu ha.1 hst.1,
      ht.natural c d u s s' t t' hu ha.1 hst.2 hb.1⟩

/-- Singleton-valued terminal presheaf, with a fixed label as its value. -/
def OneP (m : Membership A) (C : CatFields A) (e : A) : PData A where
  fib c x := Ob m C c ∧ x=e
  act u x y := (∃ c d, Hom m C c d u) ∧ x=e ∧ y=e

theorem one_law (L : CatLaws m C) (e : A) : PshLaw m C (OneP m C e) := by
  constructor
  · intro c x h; exact h.1
  · rintro u x y ⟨⟨c,d,hu⟩,rfl,rfl⟩
    exact ⟨c,d,hu,⟨(hom_objs L hu).2,rfl⟩,⟨(hom_objs L hu).1,rfl⟩⟩
  · rintro c d u x hu ⟨_,hx⟩
    subst x
    exact ⟨e,⟨⟨c,d,hu⟩,rfl,rfl⟩,fun y hy => hy.2.2⟩
  · rintro c i x hi ⟨_,rfl⟩; exact ⟨⟨c,c,ident_hom L hi⟩,rfl,rfl⟩
  · rintro g f h x y z hc ⟨⟨b,c,hg⟩,rfl,rfl⟩ ⟨⟨a,b',hf⟩,_,rfl⟩
    obtain ⟨_,_,w,hw,hw'⟩ := (co_exact L hc).1
    have eq : b'=b := (graph_functional L.2.1 hf.2 hw).trans (graph_functional L.1 hg.1 hw').symm
    subst b'; exact ⟨⟨a,c,co_hom L hf hg hc⟩,rfl,rfl⟩

theorem one_rep (T : Theory m) (e : A) : PRep m 3 (OneP m C e) := by
  have h1 : DefAt m 3 (fun z => ∃ c x, Pair1 m c x z ∧ (OneP m C e).fib c x) := by fo_def
  have h2 : DefAt m 3 (fun z => ∃ u x y, Triple1 m u x y z ∧ (OneP m C e).act u x y) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by decide) h1
  obtain ⟨b,hb⟩ := comprehend T (by decide) h2
  exact ⟨a,b,ha,hb⟩

/-- A power stage is the relation classifier into a singleton. A relation
into a singleton is exactly a predicate; there is no totality condition. -/
def PowerP (m : Membership A) (C : CatFields A) (F : PData A) (e : A) (k : Nat) : PData A :=
  Stage m C F (OneP m C e) k

def PredFamily (m : Membership A) (C : CatFields A) (X F : PData A)
    (S : NRel A) : Prop :=
  (∀ c x a, S c x a → X.fib c x ∧ F.fib c a) ∧
  ∀ c d u x a x' a', Hom m C c d u → S d x a → X.act u x x' → F.act u a a' → S c x' a'

def PredAsRel (S : NRel A) (e : A) : R4 A := fun c x a b => S c x a ∧ b=e

def ReadPred (m : Membership A) (C : CatFields A) (k : Nat) (q : NRel A) (e : A) : NRel A :=
  fun c x a => Evaluate m C k q c x a e

theorem pred_family_law {X F : PData A} (HX : PshLaw m C X) {S : NRel A}
    (h : PredFamily m C X F S) (e : A) : FamilyLaw m C X F (OneP m C e) (PredAsRel S e) := by
  constructor
  · rintro c x a b ⟨hs,rfl⟩
    exact ⟨(h.1 c x a hs).1,(h.1 c x a hs).2,⟨HX.typedFib c x (h.1 c x a hs).1,rfl⟩⟩
  · rintro c d u x a b x' a' b' hu ⟨hs,rfl⟩ hx ha hb
    exact ⟨h.2 c d u x a x' a' hu hs hx ha,hb.2.2⟩

theorem pred_family_rep (T : Theory m) (finite : FirstFiniteSets m) {S : NRel A}
    (hs : FinNRep m S) (e : A) : FinRRep m (PredAsRel S e) := by
  obtain ⟨k,hk,hs'⟩ := hs
  obtain ⟨r,rfl⟩ := nread finite hs'
  refine ⟨k+1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (k+1) (fun p => ∃ c x a b, Quad1 m c x a b p ∧ PredAsRel (Ter m k r) e c x a b)
    fo_def)

/-- The classified predicate is exact and uniqueness holds at its stage. -/
theorem graded_power (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F : PData A} (HX : PshLaw m C X) (hX : FinPRep m X) (hF : FinPRep m F)
    {S : NRel A} (HS : PredFamily m C X F S) (hS : FinNRep m S) (e : A) :
    ∃ k, 2≤k ∧ ∃ q, NatLaw m C X (PowerP m C F e k) q ∧ FinNRep m q ∧
      ReadPred m C k q e=S ∧ ∀ r, NatLaw m C X (PowerP m C F e k) r → ReadPred m C k r e=S → r=q := by
  obtain ⟨k,hk,q,hq,hqr,he,huniq⟩ := graded_classification T finite L HX hX hF
    ⟨3,by decide,one_rep T e⟩ (pred_family_law HX HS e) (pred_family_rep T finite hS e)
  refine ⟨k,hk,q,hq,hqr,?_,?_⟩
  · funext c x a; apply propext
    change Evaluate m C k q c x a e ↔ S c x a
    rw [he]; simp [PredAsRel]
  · intro r hr hr'
    apply huniq r hr
    funext c x a b; apply propext
    constructor
    · intro hv
      have hb := (evaluate_law T finite L HX hk hr).typed c x a b hv |>.2.2.2
      subst b
      exact ⟨by rw [← hr']; exact hv,rfl⟩
    · rintro ⟨hs,hb⟩
      subst b
      change ReadPred m C k r e c x a
      rw [hr']; exact hs

/-- The filtered exponential maps inherit precisely the common-stage
identification of the general relation classifier. -/
theorem exp_common_stage (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) {k l : Nat} (hk : 2≤k) (hl : 2≤l)
    {q r : NRel A} (hq : NatLaw m C X (ExpP m C F G k) q)
    (hr : NatLaw m C X (ExpP m C F G l) r) :
    Evaluate m C k q=Evaluate m C l r ↔
    ∃ p, k≤p ∧ l≤p ∧ CompN q (ExpTransition m C F G k p)=CompN r (ExpTransition m C F G l p) := by
  have hq' := forget_nat_target L HX (stage_law T finite L F G hk) (exp_stable L finite k) hq
  have hr' := forget_nat_target L HX (stage_law T finite L F G hl) (exp_stable L finite l) hr
  have e (i j : Nat) (t : NRel A) (ht : NatLaw m C X (ExpP m C F G i) t) :
      CompN t (ExpTransition m C F G i j)=CompN t (Transition m C F G i j) := by
    funext c x y; apply propext
    constructor
    · rintro ⟨s,hs,_,ht'⟩; exact ⟨s,hs,ht'⟩
    · rintro ⟨s,hs,ht'⟩; exact ⟨s,hs,(ht.typed c x s hs).2.2,ht'⟩
  simp only [e k _ q hq,e l _ r hr]
  exact common_stage_iff T finite L HX hk hl hq' hr'

end MLEST.MRPPT
