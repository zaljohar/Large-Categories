import MLEST.MRPPT.FirstOrder

/-! Relational presheaves on the actual frozen category fields. All variables
in a presheaf graph are labels of A. External relations here are semantic
readouts, never new objects of the MLEST universe. FiniteRep is imposed
explicitly whenever a theorem asserts internal representability. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A}

abbrev Ob (m : Membership A) (C : CatFields A) (c : A) := m 2 c C.objects
abbrev Id (m : Membership A) (C : CatFields A) (c u : A) := Graph2 m C.ident c u
abbrev Co (m : Membership A) (C : CatFields A) (g f h : A) := Graph3 m C.comp g f h

def Hom (m : Membership A) (C : CatFields A) (a b u : A) : Prop :=
  Graph2 m C.source u a ∧ Graph2 m C.target u b

theorem hom_objs {C : CatFields A} (L : CatLaws m C) {a b u : A}
    (h : Hom m C a b u) : Ob m C a ∧ Ob m C b :=
  ⟨(graph_endpoints L.1 h.1).2,(graph_endpoints L.2.1 h.2).2⟩

theorem hom_ends {C : CatFields A} (L : CatLaws m C) {a b c d u : A}
    (h : Hom m C a b u) (h' : Hom m C c d u) : a=c ∧ b=d :=
  ⟨graph_functional L.1 h.1 h'.1,graph_functional L.2.1 h.2 h'.2⟩

theorem ident_exists {C : CatFields A} (L : CatLaws m C) {c : A}
    (hc : Ob m C c) : ∃ i, Id m C c i ∧ Hom m C c c i := by
  obtain ⟨i,hi,_⟩ := L.2.2.1.2 c hc
  exact ⟨i,hi.2,L.2.2.2.2.2.2.1 c i hi.2⟩

theorem ident_hom {C : CatFields A} (L : CatLaws m C) {c i : A}
    (hi : Id m C c i) : Hom m C c c i := L.2.2.2.2.2.2.1 c i hi

theorem ident_unique {C : CatFields A} (L : CatLaws m C) {c i j : A}
    (hi : Id m C c i) (hj : Id m C c j) : i=j := graph_functional L.2.2.1 hi hj

theorem co_exists {C : CatFields A} (L : CatLaws m C) {a b c f g : A}
    (hf : Hom m C a b f) (hg : Hom m C b c g) : ∃ h, Co m C g f h ∧ Hom m C a c h := by
  have cp : Composable m C g f := ⟨(graph_endpoints L.1 hg.1).1,
    (graph_endpoints L.1 hf.1).1,b,hf.2,hg.1⟩
  obtain ⟨h,hh,_⟩ := L.2.2.2.2.1 g f cp
  have hs := L.2.2.2.2.2.1 g f h a hh.2
  have ht := L.2.2.2.2.2.1 g f h c hh.2
  exact ⟨h,hh.2,hs.1.mpr hf.1,ht.2.mpr hg.2⟩

theorem co_hom {C : CatFields A} (L : CatLaws m C) {a b c f g h : A}
    (hf : Hom m C a b f) (hg : Hom m C b c g) (hh : Co m C g f h) : Hom m C a c h :=
  ⟨(L.2.2.2.2.2.1 g f h a hh).1.mpr hf.1,
    (L.2.2.2.2.2.1 g f h c hh).2.mpr hg.2⟩

theorem co_exact {C : CatFields A} (L : CatLaws m C) {g f h : A}
    (hh : Co m C g f h) : Composable m C g f ∧ m 2 h C.arrows := by
  obtain ⟨p,hp,hm⟩ := hh
  obtain ⟨g',f',h',hq,hc,ha⟩ := L.2.2.2.1 p hm
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hq
  exact ⟨hc,ha⟩

theorem co_unique {C : CatFields A} (L : CatLaws m C) {g f h k : A}
    (hh : Co m C g f h) (hk : Co m C g f k) : h=k := by
  obtain ⟨w,_,hw⟩ := L.2.2.2.2.1 g f (co_exact L hh).1
  exact (hw h ⟨(co_exact L hh).2,hh⟩).trans (hw k ⟨(co_exact L hk).2,hk⟩).symm

theorem co_leftId {C : CatFields A} (L : CatLaws m C) {a b f i : A}
    (hf : Hom m C a b f) (hi : Id m C b i) : Co m C i f f :=
  L.2.2.2.2.2.2.2.1 f b i hf.2 hi

theorem co_rightId {C : CatFields A} (L : CatLaws m C) {a b f i : A}
    (hf : Hom m C a b f) (hi : Id m C a i) : Co m C f i f :=
  L.2.2.2.2.2.2.2.2.1 f a i hf.1 hi

theorem co_assoc {C : CatFields A} (L : CatLaws m C) {k g f u v w z : A}
    (h1 : Co m C g f u) (h2 : Co m C k g v)
    (h3 : Co m C k u w) (h4 : Co m C v f z) : w=z :=
  L.2.2.2.2.2.2.2.2.2 k g f u v w z h1 h2 h3 h4

structure PData (A : Type) where
  fib : A → A → Prop
  act : A → A → A → Prop

/-- The action relation is indexed by an arrow label, then input at its
codomain, then output at its domain. -/
structure PshLaw (m : Membership A) (C : CatFields A) (F : PData A) : Prop where
  typedFib : ∀ c x, F.fib c x → Ob m C c
  typedAct : ∀ u x y, F.act u x y → ∃ c d, Hom m C c d u ∧ F.fib d x ∧ F.fib c y
  total : ∀ c d u x, Hom m C c d u → F.fib d x → ∃! y, F.act u x y
  ident : ∀ c i x, Id m C c i → F.fib c x → F.act i x x
  comp : ∀ g f h x y z, Co m C g f h → F.act g x y → F.act f y z → F.act h x z

abbrev NRel (A : Type) := A → A → A → Prop

structure NatLaw (m : Membership A) (C : CatFields A) (F G : PData A) (t : NRel A) : Prop where
  typed : ∀ c x y, t c x y → F.fib c x ∧ G.fib c y
  total : ∀ c x, F.fib c x → ∃! y, t c x y
  natural : ∀ c d u x x' y y', Hom m C c d u →
    F.act u x x' → t d x y → G.act u y y' → t c x' y'

theorem act_output {C : CatFields A} (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F)
    {c d u x y : A} (hu : Hom m C c d u) (hy : F.act u x y) : F.fib d x ∧ F.fib c y := by
  obtain ⟨a,b,h,hx,hy'⟩ := HF.typedAct u x y hy
  obtain ⟨rfl,rfl⟩ := hom_ends L h hu
  exact ⟨hx,hy'⟩

theorem act_unique {C : CatFields A} {F : PData A} (HF : PshLaw m C F)
    {u x y z : A} (hy : F.act u x y) (hz : F.act u x z) : y=z := by
  obtain ⟨c,d,hu,hx,_⟩ := HF.typedAct u x y hy
  obtain ⟨w,_,hw⟩ := HF.total c d u x hu hx
  exact (hw y hy).trans (hw z hz).symm

theorem nat_unique {C : CatFields A} {F G : PData A} {t : NRel A}
    (ht : NatLaw m C F G t) {c x y z : A} (hy : t c x y) (hz : t c x z) : y=z := by
  obtain ⟨w,_,hw⟩ := ht.total c x (ht.typed c x y hy).1
  exact (hw y hy).trans (hw z hz).symm

def IdN (F : PData A) : NRel A := fun c x y => F.fib c x ∧ y=x
def CompN (s t : NRel A) : NRel A := fun c x z => ∃ y, s c x y ∧ t c y z

theorem idN_law {C : CatFields A} (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F) : NatLaw m C F F (IdN F) := by
  constructor
  · rintro c x y ⟨hx,rfl⟩; exact ⟨hx,hx⟩
  · intro c x hx; exact ⟨x,⟨hx,rfl⟩,fun _ h => h.2⟩
  · rintro c d u x x' y y' hu hx ⟨_,rfl⟩ hy
    exact ⟨(act_output L HF hu hx).2,
      act_unique HF hy hx⟩

theorem compN_law {C : CatFields A} (L : CatLaws m C) {F G H : PData A}
    (HF : PshLaw m C F) (HG : PshLaw m C G) (HH : PshLaw m C H)
    {s t : NRel A} (hs : NatLaw m C F G s) (ht : NatLaw m C G H t) :
    NatLaw m C F H (CompN s t) := by
  constructor
  · rintro c x z ⟨y,hxy,hyz⟩; exact ⟨(hs.typed c x y hxy).1,(ht.typed c y z hyz).2⟩
  · intro c x hx
    obtain ⟨y,hy,_⟩ := hs.total c x hx
    obtain ⟨z,hz,_⟩ := ht.total c y (hs.typed c x y hy).2
    refine ⟨z,⟨y,hy,hz⟩,?_⟩
    rintro z' ⟨y',hy',hz'⟩
    have eq := nat_unique hs hy' hy; subst y'
    exact nat_unique ht hz' hz
  · rintro c d u x x' z z' hu hxx' ⟨y,hxy,hyz⟩ hzz'
    obtain ⟨y',hyy',_⟩ := HG.total c d u y hu (hs.typed d x y hxy).2
    exact ⟨y',hs.natural c d u x x' y y' hu hxx' hxy hyy',
      ht.natural c d u y y' z z' hu hyy' hyz hzz'⟩

theorem compN_assoc (s t r : NRel A) : CompN (CompN s t) r = CompN s (CompN t r) := by
  funext c x z
  apply propext
  simp only [CompN]
  constructor
  · rintro ⟨y,⟨w,h1,h2⟩,h3⟩; exact ⟨w,h1,y,h2,h3⟩
  · rintro ⟨w,h1,y,h2,h3⟩; exact ⟨y,⟨w,h1,h2⟩,h3⟩

/-! Exact representation certificates; no assertion of comprehension for
arbitrary Lean predicates. The finite level is part of the witness. -/
def PRep (m : Membership A) (k : Nat) (F : PData A) : Prop :=
  ∃ p q, ExactBin m k p F.fib ∧ ExactTer m k q F.act

def NRep (m : Membership A) (k : Nat) (t : NRel A) : Prop := ∃ p, ExactTer m k p t

def FinPRep (m : Membership A) (F : PData A) : Prop := ∃ k, 2 ≤ k ∧ PRep m k F

def FinNRep (m : Membership A) (t : NRel A) : Prop := ∃ k, 2 ≤ k ∧ NRep m k t

def readP (m : Membership A) (k : Nat) (p q : A) : PData A := ⟨Bin m k p,Ter m k q⟩

theorem readP_eq (finite : FirstFiniteSets m) {k : Nat} {F : PData A} {p q : A}
    (hp : ExactBin m k p F.fib) (hq : ExactTer m k q F.act) : readP m k p q=F := by
  cases F with
  | mk fib act =>
    have hFib : Bin m k p = fib := by
      funext x y
      exact propext (bin_read finite hp x y)
    have hAct : Ter m k q = act := by
      funext x y z
      exact propext (ter_read finite hq x y z)
    simp only [readP, hFib, hAct]

theorem pread (finite : FirstFiniteSets m) {k : Nat} {F : PData A} (h : PRep m k F) :
    ∃ p q, F=readP m k p q := by
  obtain ⟨p,q,hp,hq⟩ := h
  exact ⟨p,q,(readP_eq finite hp hq).symm⟩

theorem nread (finite : FirstFiniteSets m) {k : Nat} {t : NRel A} (h : NRep m k t) :
    ∃ p, t=Ter m k p := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,by funext x y z; exact propext (ter_read finite hp x y z).symm⟩

theorem p_raise (T : Theory m) {i j : Nat} (hi : 2 ≤ i) (hij : i ≤ j)
    {F : PData A} (h : PRep m i F) : PRep m j F := by
  rcases eq_or_lt_of_le hij with rfl|hlt
  · exact h
  · obtain ⟨p,q,hp,hq⟩ := h
    obtain ⟨p',hp',_⟩ := raise_exists T (by omega : 1 ≤ i) hlt p
    obtain ⟨q',hq',_⟩ := raise_exists T (by omega : 1 ≤ i) hlt q
    exact ⟨p',q',fun x => (hp' x).trans (hp x),fun x => (hq' x).trans (hq x)⟩

theorem n_raise (T : Theory m) {i j : Nat} (hi : 2 ≤ i) (hij : i ≤ j)
    {t : NRel A} (h : NRep m i t) : NRep m j t := by
  rcases eq_or_lt_of_le hij with rfl|hlt
  · exact h
  · obtain ⟨p,hp⟩ := h
    obtain ⟨p',hp',_⟩ := raise_exists T (by omega : 1 ≤ i) hlt p
    exact ⟨p',fun x => (hp' x).trans (hp x)⟩

/-- Pointwise product using the *existing* first pair relation. -/
def ProdP (m : Membership A) (F G : PData A) : PData A where
  fib c p := ∃ x y, Pair1 m x y p ∧ F.fib c x ∧ G.fib c y
  act u p q := ∃ x y x' y', Pair1 m x y p ∧ Pair1 m x' y' q ∧ F.act u x x' ∧ G.act u y y'

theorem prod_law (T : Theory m) (finite : FirstFiniteSets m) {C : CatFields A} (L : CatLaws m C)
    {F G : PData A} (HF : PshLaw m C F) (HG : PshLaw m C G) : PshLaw m C (ProdP m F G) := by
  constructor
  · rintro c p ⟨x,y,hp,hx,hy⟩; exact HF.typedFib c x hx
  · rintro u p q ⟨x,y,x',y',hp,hq,hx,hy⟩
    obtain ⟨c,d,hu,hxd,hxc⟩ := HF.typedAct u x x' hx
    obtain ⟨hyd,hyc⟩ := act_output L HG hu hy
    exact ⟨c,d,hu,⟨x,y,hp,hxd,hyd⟩,⟨x',y',hq,hxc,hyc⟩⟩
  · rintro c d u p hu ⟨x,y,hp,hx,hy⟩
    obtain ⟨x',hx',_⟩ := HF.total c d u x hu hx
    obtain ⟨y',hy',_⟩ := HG.total c d u y hu hy
    obtain ⟨q,hq⟩ := exists_pair finite x' y'
    refine ⟨q,⟨x,y,x',y',hp,hq,hx',hy'⟩,?_⟩
    rintro r ⟨a,b,a',b',hr,hr',ha,hb⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hr
    have h1 := act_unique HF ha hx'; have h2 := act_unique HG hb hy'
    subst a'; subst b'
    exact pair_code_unique T.ext1 hr' hq
  · rintro c i p hi ⟨x,y,hp,hx,hy⟩
    exact ⟨x,y,x,y,hp,hp,HF.ident c i x hi hx,HG.ident c i y hi hy⟩
  · rintro g f h p q r hc ⟨x,y,x',y',hp,hq,h1,h2⟩ ⟨a,b,a',b',hq',hr,h3,h4⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates hq hq'
    exact ⟨x,y,a',b',hp,hr,HF.comp g f h x x' a' hc h1 h3,HG.comp g f h y y' b' hc h2 h4⟩

theorem prod_rep (T : Theory m) (finite : FirstFiniteSets m) {k : Nat} (hk : 2 ≤ k)
    {F G : PData A} (hF : PRep m k F) (hG : PRep m k G) : PRep m (k+1) (ProdP m F G) := by
  obtain ⟨p,q,rfl⟩ := pread finite hF
  obtain ⟨r,s,rfl⟩ := pread finite hG
  let R := (ProdP m (readP m k p q) (readP m k r s)).fib
  have hd : DefAt m (k+1) (fun z => ∃ c x, Pair1 m c x z ∧ R c x) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) hd
  let S := (ProdP m (readP m k p q) (readP m k r s)).act
  have hd' : DefAt m (k+1) (fun z => ∃ u x y, Triple1 m u x y z ∧ S u x y) := by fo_def
  obtain ⟨b,hb⟩ := comprehend T (by omega) hd'
  exact ⟨a,b,ha,hb⟩

/-- Semantic product morphism, used by evaluation/currying. -/
def TensorN (m : Membership A) (s t : NRel A) : NRel A := fun c p q =>
  ∃ a b a' b', Pair1 m a b p ∧ Pair1 m a' b' q ∧ s c a a' ∧ t c b b'

def UncurryN (e k : NRel A) (m : Membership A) (F : PData A) : NRel A :=
  CompN (TensorN m k (IdN F)) e

/-- Yoneda at the relational level: arrow labels are the elements of hom sets. -/
def YonedaP (m : Membership A) (C : CatFields A) (c : A) : PData A where
  fib d v := Hom m C d c v
  act u v w := ∃ a b, Hom m C a b u ∧ Hom m C b c v ∧ Co m C v u w

theorem yoneda_rep (T : Theory m) (C : CatFields A) (c : A) : PRep m 3 (YonedaP m C c) := by
  have h1 : DefAt m 3 (fun z => ∃ d v, Pair1 m d v z ∧ (YonedaP m C c).fib d v) := by fo_def
  have h2 : DefAt m 3 (fun z => ∃ u v w, Triple1 m u v w z ∧ (YonedaP m C c).act u v w) := by fo_def
  obtain ⟨p,hp⟩ := comprehend T (by decide) h1
  obtain ⟨q,hq⟩ := comprehend T (by decide) h2
  exact ⟨p,q,hp,hq⟩

theorem yoneda_law {C : CatFields A} (L : CatLaws m C) (c : A) : PshLaw m C (YonedaP m C c) := by
  constructor
  · intro d v hv; exact (hom_objs L hv).1
  · rintro u v w ⟨a,b,hu,hv,hw⟩; exact ⟨a,b,hu,hv,co_hom L hu hv hw⟩
  · intro a b u v hu hv
    obtain ⟨w,hw,_⟩ := co_exists L hu hv
    refine ⟨w,⟨a,b,hu,hv,hw⟩,?_⟩
    rintro w' ⟨a',b',hu',hv',hw'⟩
    exact co_unique L hw' hw
  · intro d i v hi hv
    exact ⟨d,d,ident_hom L hi,hv,co_rightId L hv hi⟩
  · rintro g f h v w z hc ⟨b,d,hg,hv,hw⟩ ⟨a,b',hf,hw',hz⟩
    have hbw := co_hom L hg hv hw
    obtain ⟨rfl,_⟩ := hom_ends L hw' hbw
    have hh := co_hom L hf hg hc
    obtain ⟨r,hr,_⟩ := co_exists L hh hv
    have eq := co_assoc L hc hw hr hz
    exact ⟨a,d,hh,hv,eq ▸ hr⟩

/-- Exact Yoneda natural transformation from the chosen element. -/
def yonedaN (m : Membership A) (C : CatFields A) (F : PData A) (c x : A) : NRel A :=
  fun d u y => Hom m C d c u ∧ F.act u x y

theorem yonedaN_law {C : CatFields A} (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F)
    {c x : A} (hx : F.fib c x) : NatLaw m C (YonedaP m C c) F (yonedaN m C F c x) := by
  constructor
  · rintro d u y ⟨hu,hy⟩; exact ⟨hu,(act_output L HF hu hy).2⟩
  · intro d u hu
    obtain ⟨y,hy,uniq⟩ := HF.total d c u x hu hx
    exact ⟨y,⟨hu,hy⟩,fun z hz => uniq z hz.2⟩
  · rintro a b v u u' y y' hv ⟨a',b',hv',hu,hco⟩ ⟨hu',hxy⟩ hyy'
    obtain ⟨rfl,rfl⟩ := hom_ends L hv' hv
    exact ⟨co_hom L hv hu hco,HF.comp u v u' x y y' hco hxy hyy'⟩

theorem yonedaN_unique {C : CatFields A} (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F)
    {c i x : A} (hi : Id m C c i) {t : NRel A}
    (ht : NatLaw m C (YonedaP m C c) F t) (hxi : t c i x) : t=yonedaN m C F c x := by
  funext d u y; apply propext
  constructor
  · intro hy
    have hu : Hom m C d c u := (ht.typed d u y hy).1
    obtain ⟨z,hz,_⟩ := HF.total d c u x hu (ht.typed c i x hxi).2
    have hnat := ht.natural d c u i u x z hu
      ⟨d,c,hu,ident_hom L hi,co_leftId L hu hi⟩ hxi hz
    have eq := nat_unique ht hy hnat; subst y
    exact ⟨hu,hz⟩
  · rintro ⟨hu,hy⟩
    exact ht.natural d c u i u x y hu
      ⟨d,c,hu,ident_hom L hi,co_leftId L hu hi⟩ hxi hy

theorem yoneda_correspondence {C : CatFields A} (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F)
    {c : A} (hc : Ob m C c) :
    ∀ t, NatLaw m C (YonedaP m C c) F t → ∃! x, F.fib c x ∧ t=yonedaN m C F c x := by
  intro t ht
  obtain ⟨i,hi,hi'⟩ := ident_exists L hc
  obtain ⟨x,hx,_⟩ := ht.total c i hi'
  refine ⟨x,⟨(ht.typed c i x hx).2,yonedaN_unique L HF hi ht hx⟩,?_⟩
  rintro y ⟨hy,heq⟩
  have hy' : t c i y := heq.symm ▸ ⟨hi',HF.ident c i y hi hy⟩
  exact nat_unique ht hy' hx

end MLEST.MRPPT
