import MLEST.MRPPT.Applications

/-! The dependent section condition is imposed on the same raised relation
classifier. It selects exactly the sections over the pullback of a generalized
element of B. No uniformity restriction appears. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

def Allowed (B : PData A) (f : NRel A) (b z v a : A) : Prop :=
  ∃ b', B.act v b b' ∧ f z a b'

def DepGood (m : Membership A) (C : CatFields A) (B F : PData A)
    (f g : NRel A) (k : Nat) (c b s : A) : Prop :=
  (∀ z v a y, Quad m (k+1) s z v a y → Allowed B f b z v a ∧ g z y a) ∧
  (∀ z v a, Hom m C z c v → F.fib z a → Allowed B f b z v a →
    ∃ y, Quad m (k+1) s z v a y ∧ ∀ y', Quad m (k+1) s z v a y' → y'=y)

def DepPred (m : Membership A) (C : CatFields A) (B F : PData A)
    (f g : NRel A) (k : Nat) : Pred A := fun c p =>
  ∃ b s, Pair1 m b s p ∧ DepGood m C B F f g k c b s

def DepP (m : Membership A) (C : CatFields A) (B F D : PData A)
    (f g : NRel A) (k : Nat) : PData A :=
  SubP m C (ProdP m B (Stage m C F D k)) (DepPred m C B F f g k)

theorem allowed_comp (L : CatLaws m C) {B : PData A} (HB : PshLaw m C B)
    {f : NRel A} {z c d u v w b b' a : A} (hu : Hom m C c d u) (hv : Hom m C z c v)
    (hw : Co m C u v w) (hb : B.act u b b') : Allowed B f b' z v a ↔ Allowed B f b z w a := by
  constructor
  · rintro ⟨x,hx,hf⟩; exact ⟨x,HB.comp u v w b b' x hw hb hx,hf⟩
  · rintro ⟨x,hx,hf⟩
    obtain ⟨y,hy,_⟩ := HB.total z c v b' hv (act_output L HB hu hb).2
    have eq := act_unique HB hx (HB.comp u v w b b' y hw hb hy)
    exact ⟨y,hy,eq ▸ hf⟩

theorem dep_stable (L : CatLaws m C) (finite : FirstFiniteSets m)
    {B F D : PData A} (HB : PshLaw m C B) (f g : NRel A) (k : Nat) :
    StablePred m C (ProdP m B (Stage m C F D k)) (DepPred m C B F f g k) := by
  rintro c d u p p' hu ⟨b,s,b',s',hp,hp',hb,⟨c',d',hu',_,_,he⟩⟩ ⟨b0,s0,hp0,hs⟩
  obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp0
  obtain ⟨rfl,rfl⟩ := hom_ends L hu' hu
  refine ⟨b',s',hp',?_⟩
  constructor
  · intro z v a y hy
    obtain ⟨hv,w,hw,hr⟩ := (quad_read finite he z v a y).mp hy
    obtain ⟨ha,hg⟩ := hs.1 z w a y hr
    exact ⟨(allowed_comp L HB hu hv hw hb).mpr ha,hg⟩
  · intro z v a hv ha hallow
    obtain ⟨w,hw,hw'⟩ := co_exists L hv hu
    obtain ⟨y,hy,huniq⟩ := hs.2 z w a hw' ha ((allowed_comp L HB hu hv hw hb).mp hallow)
    refine ⟨y,(quad_read finite he z v a y).mpr ⟨hv,w,hw,hy⟩,?_⟩
    intro y' hy'
    obtain ⟨_,w',hw',hr⟩ := (quad_read finite he z v a y').mp hy'
    have eq := co_unique L hw' hw; subst w'
    exact huniq y' hr

theorem dep_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {B F D : PData A} (HB : PshLaw m C B) (f g : NRel A) {k : Nat} (hk : 2≤k) :
    PshLaw m C (DepP m C B F D f g k) :=
  subP_law L (prod_law T finite L HB (stage_law T finite L F D hk)) (dep_stable L finite HB f g k)

theorem dep_rep (T : Theory m) (finite : FirstFiniteSets m) {B F D : PData A} {f g : NRel A}
    {k : Nat} (hk : 2≤k) (hB : PRep m k B) (hF : PRep m k F) (hD : PRep m k D)
    (hf : NRep m k f) (hg : NRep m k g) : PRep m (k+2) (DepP m C B F D f g k) := by
  obtain ⟨bp,bq,rfl⟩ := pread finite hB
  obtain ⟨fp,fq,rfl⟩ := pread finite hF
  obtain ⟨dp,dq,rfl⟩ := pread finite hD
  obtain ⟨fr,rfl⟩ := nread finite hf
  obtain ⟨gr,rfl⟩ := nread finite hg
  let H := DepP m C (readP m k bp bq) (readP m k fp fq) (readP m k dp dq) (Ter m k fr) (Ter m k gr) k
  have h1 : DefAt m (k+2) (fun z => ∃ c x, Pair1 m c x z ∧ H.fib c x) := by fo_def
  have h2 : DefAt m (k+2) (fun z => ∃ u x y, Triple1 m u x y z ∧ H.act u x y) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) h1
  obtain ⟨b,hb⟩ := comprehend T (by omega) h2
  exact ⟨a,b,ha,hb⟩

/-- A section family over a pullback, written without any extra choice of
pair labels. The totality guard is exactly q(x)=f(a). -/
def DepFamily (q f g : NRel A) (R : R4 A) : Prop :=
  (∀ c x a y, R c x a y → (∃ b, q c x b ∧ f c a b) ∧ g c y a) ∧
  (∀ c x a b, q c x b → f c a b → ∃ y, R c x a y ∧ ∀ y', R c x a y' → y'=y)

theorem dep_classify_good (L : CatLaws m C) (finite : FirstFiniteSets m)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B)
    {q f g : NRel A} (hq : NatLaw m C X B q) {R : R4 A} (HR : DepFamily q f g R)
    {k : Nat} {c x b s : A} (hb : q c x b) (hs : Classify m C X F D R k c x s) :
    DepGood m C B F f g k c b s := by
  constructor
  · intro z v a y hy
    obtain ⟨hv,x',hx',hr⟩ := (quad_read finite hs.2.2 z v a y).mp hy
    obtain ⟨⟨b',hqb',hf'⟩,hg'⟩ := HR.1 z x' a y hr
    obtain ⟨b0,hb0,_⟩ := HB.total z c v b hv (hq.typed c x b hb).2
    have eq := nat_unique hq hqb' (hq.natural z c v x x' b b0 hv hx' hb hb0)
    exact ⟨⟨b0,hb0,eq ▸ hf'⟩,hg'⟩
  · rintro z v a hv ha ⟨b',hb',hf'⟩
    obtain ⟨x',hx',_⟩ := HX.total z c v x hv hs.1
    have hqx := hq.natural z c v x x' b b' hv hx' hb hb'
    obtain ⟨y,hy,huniq⟩ := HR.2 z x' a b' hqx hf'
    refine ⟨y,(quad_read finite hs.2.2 z v a y).mpr ⟨hv,x',hx',hy⟩,?_⟩
    intro y' hy'
    obtain ⟨_,w,hw,hr⟩ := (quad_read finite hs.2.2 z v a y').mp hy'
    have eq := act_unique HX hw hx'; subst w
    exact huniq y' hr

def PairN (m : Membership A) (q r : NRel A) : NRel A := fun c x p =>
  ∃ b s, q c x b ∧ r c x s ∧ Pair1 m b s p

theorem pairN_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B H : PData A} {q r : NRel A} (hq : NatLaw m C X B q) (hr : NatLaw m C X H r) :
    NatLaw m C X (ProdP m B H) (PairN m q r) := by
  constructor
  · rintro c x p ⟨b,s,hb,hs,hp⟩
    exact ⟨(hq.typed c x b hb).1,⟨b,s,hp,(hq.typed c x b hb).2,(hr.typed c x s hs).2⟩⟩
  · intro c x hx
    obtain ⟨b,hb,_⟩ := hq.total c x hx
    obtain ⟨s,hs,_⟩ := hr.total c x hx
    obtain ⟨p,hp⟩ := exists_pair finite b s
    refine ⟨p,⟨b,s,hb,hs,hp⟩,?_⟩
    rintro p' ⟨b',s',hb',hs',hp'⟩
    have e1 := nat_unique hq hb' hb; have e2 := nat_unique hr hs' hs
    subst b'; subst s'; exact pair_code_unique T.ext1 hp' hp
  · rintro c d u x x' p p' hu hx ⟨b,s,hb,hs,hp⟩ ⟨b0,s0,b',s',hp0,hp',hb',hs'⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp0
    exact ⟨b',s',hq.natural c d u x x' b b' hu hx hb hb',hr.natural c d u x x' s s' hu hx hs hs',hp'⟩

theorem pairN_rep (T : Theory m) (finite : FirstFiniteSets m) {q r : NRel A}
    (hq : FinNRep m q) (hr : FinNRep m r) : FinNRep m (PairN m q r) := by
  obtain ⟨i,hi,hq'⟩ := hq
  obtain ⟨j,hj,hr'⟩ := hr
  obtain ⟨a,rfl⟩ := nread finite hq'
  obtain ⟨b,rfl⟩ := nread finite hr'
  refine ⟨max i j+1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (max i j+1) (fun p => ∃ c x y, Triple1 m c x y p ∧ PairN m (Ter m i a) (Ter m j b) c x y)
    fo_def)

def DepBase (m : Membership A) (t : NRel A) : NRel A := fun c x b =>
  ∃ p s, t c x p ∧ Pair1 m b s p

def DepEval (m : Membership A) (C : CatFields A) (k : Nat) (t : NRel A) : R4 A :=
  Evaluate m C k (fun c x s => ∃ p b, t c x p ∧ Pair1 m b s p)

/-- Dependent currying, with the exact domain guard and exact section law.
This statement includes finite representability of the entire classifying
map and equality of its uncurried action, not merely existence of each fiber. -/
theorem graded_dependent (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B)
    (hX : FinPRep m X) (hF : FinPRep m F) (hD : FinPRep m D)
    {q f g : NRel A} (hq : NatLaw m C X B q) (hqr : FinNRep m q)
    {R : R4 A} (HR : FamilyLaw m C X F D R) (HD : DepFamily q f g R) (hR : FinRRep m R) :
    ∃ k, 2≤k ∧ ∃ t, NatLaw m C X (DepP m C B F D f g k) t ∧ FinNRep m t ∧
      DepBase m t=q ∧ DepEval m C k t=R := by
  obtain ⟨i,hi,hx⟩ := hX
  obtain ⟨j,hj,hf⟩ := hF
  obtain ⟨l,hl,hd⟩ := hD
  obtain ⟨r,hr,hR'⟩ := hR
  let n := max (max i j) (max l r)
  have hin : i≤n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hjn : j≤n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hln : l≤n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrn : r≤n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn : 2≤n := le_trans hi hin
  have hx' := p_raise T hi hin hx
  have hf' := p_raise T hj hjn hf
  have hd' := p_raise T hl hln hd
  have hR'' := r_raise T hr hrn hR'
  let s := Classify m C X F D R (n+1)
  have hs := classify_law T finite L HX HR hn hx' hR''
  have hsrep : FinNRep m s := ⟨n+3,by omega,classify_rep T finite hn hx' hf' hd' hR''⟩
  let t := PairN m q s
  have ht := pairN_law T finite L hq hs
  have ht' : NatLaw m C X (DepP m C B F D f g (n+1)) t := by
    apply restrict_nat_target L ht
    rintro c x p ⟨b,a,hb,ha,hp⟩
    exact ⟨b,a,hp,dep_classify_good L finite HX HB hq HD hb ha⟩
  refine ⟨n+1,by omega,t,ht',pairN_rep T finite hqr hsrep,?_,?_⟩
  · funext c x b; apply propext
    constructor
    · rintro ⟨p,a,⟨b',a',hb,ha,hp⟩,hp'⟩
      obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'; exact hb
    · intro hb
      obtain ⟨a,ha,_⟩ := hs.total c x (hq.typed c x b hb).1
      obtain ⟨p,hp⟩ := exists_pair finite b a
      exact ⟨p,a,⟨b,a,hb,ha,hp⟩,hp⟩
  · have eq : (fun c x a => ∃ p b, t c x p ∧ Pair1 m b a p)=s := by
      funext c x a; apply propext
      constructor
      · rintro ⟨p,b,⟨b',a',hb,ha,hp⟩,hp'⟩
        obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'; exact ha
      · intro ha
        obtain ⟨b,hb,_⟩ := hq.total c x (hs.typed c x a ha).1
        obtain ⟨p,hp⟩ := exists_pair finite b a
        exact ⟨p,b,⟨b,a,hb,ha,hp⟩,hp⟩
    unfold DepEval
    rw [eq]
    exact evaluate_classify finite L HX HR hs

/-- Projection to the section coordinate of a map into a product. -/
def SecondN (m : Membership A) (t : NRel A) : NRel A :=
  fun c x s => ∃ p b, t c x p ∧ Pair1 m b s p

theorem second_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B H : PData A} (HB : PshLaw m C B) (HH : PshLaw m C H)
    {t : NRel A} (ht : NatLaw m C X (ProdP m B H) t) : NatLaw m C X H (SecondN m t) := by
  constructor
  · rintro c x s ⟨p,b,htp,hp⟩
    obtain ⟨hx,⟨b',s',hp',hb',hs'⟩⟩ := ht.typed c x p htp
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
    exact ⟨hx,hs'⟩
  · intro c x hx
    obtain ⟨p,hp,_⟩ := ht.total c x hx
    obtain ⟨b,s,hp',_,_⟩ := (ht.typed c x p hp).2
    refine ⟨s,⟨p,b,hp,hp'⟩,?_⟩
    rintro s' ⟨p',b',ht',hp''⟩
    have eq := nat_unique ht ht' hp; subst p'
    exact (pair_coordinates hp'' hp').2
  · rintro c d u x x' s s' hu hx ⟨p,b,htp,hp⟩ hs
    obtain ⟨b',s0,hp0,hb,_⟩ := (ht.typed d x p htp).2
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp0
    obtain ⟨b1,hb1,_⟩ := HB.total c d u b hu hb
    obtain ⟨p',hp'⟩ := exists_pair finite b1 s'
    exact ⟨p',b1,ht.natural c d u x x' p p' hu hx htp
      ⟨b,s,b1,s',hp,hp',hb1,hs⟩,hp'⟩

theorem dep_unique (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X B F D : PData A} (HX : PshLaw m C X) (HB : PshLaw m C B)
    {f g t r : NRel A} {k : Nat} (hk : 2≤k)
    (ht : NatLaw m C X (DepP m C B F D f g k) t)
    (hr : NatLaw m C X (DepP m C B F D f g k) r)
    (hb : DepBase m t=DepBase m r) (he : DepEval m C k t=DepEval m C k r) : t=r := by
  have HS := stage_law T finite L F D hk
  have HP := prod_law T finite L HB HS
  have ht0 := forget_nat_target L HX HP (dep_stable L finite HB f g k) ht
  have hr0 := forget_nat_target L HX HP (dep_stable L finite HB f g k) hr
  have hs : SecondN m t=SecondN m r := evaluation_determines T finite L HX hk
    (second_law T finite L HB HS ht0) (second_law T finite L HB HS hr0) he
  have agree (c x p p' : A) (h : t c x p) (h' : r c x p') : p=p' := by
    obtain ⟨b,s,hp,_,_⟩ := (ht0.typed c x p h).2
    obtain ⟨b',s',hp',_,_⟩ := (hr0.typed c x p' h').2
    have hbase : DepBase m r c x b := by rw [← hb]; exact ⟨p,s,h,hp⟩
    obtain ⟨p0,s0,hrp,hp0⟩ := hbase
    have eq := nat_unique hr hrp h'; subst p0
    have eb := (pair_coordinates hp0 hp').1
    have hsec : SecondN m r c x s := by rw [← hs]; exact ⟨p,b,h,hp⟩
    obtain ⟨p1,b1,hrp1,hp1⟩ := hsec
    have eq' := nat_unique hr hrp1 h'; subst p1
    have es := (pair_coordinates hp1 hp').2
    subst b'; subst s'
    exact pair_code_unique T.ext1 hp hp'
  funext c x p; apply propext
  constructor
  · intro h
    obtain ⟨p',h',_⟩ := hr.total c x (ht.typed c x p h).1
    have eq := agree c x p p' h h'; subst p'; exact h'
  · intro h
    obtain ⟨p',h',_⟩ := ht.total c x (hr.typed c x p h).1
    have eq := agree c x p' p h' h; subst p'; exact h'

end MLEST.MRPPT
