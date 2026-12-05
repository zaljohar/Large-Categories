import MLEST.MRPPT.Dependent

/-! Pointwise effective quotients. The equivalence class is represented at
one higher level; there is no appeal to quotient closure of the original
object language. The universal property is against arbitrary natural maps,
with a separate finite-representation theorem for the factor. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

structure EquivLaw (m : Membership A) (C : CatFields A) (F : PData A) (R : NRel A) : Prop where
  typed : ∀ c x y, R c x y → F.fib c x ∧ F.fib c y
  refl : ∀ c x, F.fib c x → R c x x
  symm : ∀ c x y, R c x y → R c y x
  trans : ∀ c x y z, R c x y → R c y z → R c x z
  stable : ∀ c d u x y x' y', Hom m C c d u → R d x y → F.act u x x' → F.act u y y' → R c x' y'

def ClassAt (m : Membership A) (k : Nat) (R : NRel A) (c x s : A) : Prop :=
  Rep m (k+1) s (fun y => R c x y)

def QuotP (m : Membership A) (C : CatFields A) (F : PData A) (R : NRel A) (k : Nat) : PData A where
  fib c s := ∃ x, F.fib c x ∧ ClassAt m k R c x s
  act u s t := ∃ c d x y, Hom m C c d u ∧ F.act u x y ∧ ClassAt m k R d x s ∧ ClassAt m k R c y t

def QuotN (m : Membership A) (F : PData A) (R : NRel A) (k : Nat) : NRel A :=
  fun c x s => F.fib c x ∧ ClassAt m k R c x s

theorem class_exists (T : Theory m) (finite : FirstFiniteSets m) {k : Nat} (hk : 2≤k)
    {R : NRel A} (hR : NRep m k R) (c x : A) : ∃ s, ClassAt m k R c x s := by
  obtain ⟨r,rfl⟩ := nread finite hR
  exact comprehend T (by omega) (by
    change DefAt m (k+1) (fun y => Ter m k r c x y)
    fo_def)

theorem class_unique (T : Theory m) {k : Nat} (hk : 2≤k) {R : NRel A} {c x s t : A}
    (hs : ClassAt m k R c x s) (ht : ClassAt m k R c x t) : s=t :=
  (T.levels (k+1) (by omega)).ext s t (fun y => (hs y).trans (ht y).symm)

theorem class_same {F : PData A} {R : NRel A} (HR : EquivLaw m C F R)
    {k : Nat} {c x y s : A} (hx : F.fib c x) (hy : F.fib c y)
    (hs : ClassAt m k R c x s) (ht : ClassAt m k R c y s) : R c x y :=
  (hs y).mp ((ht y).mpr (HR.refl c y hy))

theorem class_transfer {F : PData A} {R : NRel A} (HR : EquivLaw m C F R)
    {k : Nat} {c x y s : A} (hxy : R c x y) (hs : ClassAt m k R c x s) : ClassAt m k R c y s := by
  intro z
  refine (hs z).trans ?_
  exact ⟨fun h => HR.trans c y x z (HR.symm c x y hxy) h,
    fun h => HR.trans c x y z hxy h⟩

theorem quot_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F : PData A} (HF : PshLaw m C F) {R : NRel A} (HR : EquivLaw m C F R)
    {k : Nat} (hk : 2≤k) (hR : NRep m k R) : PshLaw m C (QuotP m C F R k) := by
  constructor
  · rintro c s ⟨x,hx,_⟩; exact HF.typedFib c x hx
  · rintro u s t ⟨c,d,x,y,hu,hxy,hs,ht⟩
    obtain ⟨hx,hy⟩ := act_output L HF hu hxy
    exact ⟨c,d,hu,⟨x,hx,hs⟩,⟨y,hy,ht⟩⟩
  · rintro c d u s hu ⟨x,hx,hs⟩
    obtain ⟨y,hy,_⟩ := HF.total c d u x hu hx
    obtain ⟨t,ht⟩ := class_exists T finite hk hR c y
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

theorem quot_map_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F : PData A} (HF : PshLaw m C F) {R : NRel A} (HR : EquivLaw m C F R)
    {k : Nat} (hk : 2≤k) (hR : NRep m k R) : NatLaw m C F (QuotP m C F R k) (QuotN m F R k) := by
  constructor
  · rintro c x s ⟨hx,hs⟩; exact ⟨hx,x,hx,hs⟩
  · intro c x hx
    obtain ⟨s,hs⟩ := class_exists T finite hk hR c x
    exact ⟨s,⟨hx,hs⟩,fun t ht => class_unique T hk ht.2 hs⟩
  · rintro c d u x y s t hu hxy ⟨hx,hs⟩ ⟨c',d',x',y',hu',hxy',hs',ht⟩
    obtain ⟨ec,ed⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    have hr := HR.stable c d u x x' y y' hu
      (class_same HR hx (act_output L HF hu hxy').1 hs hs') hxy hxy'
    exact ⟨(act_output L HF hu hxy).2,class_transfer HR (HR.symm c y y' hr) ht⟩

theorem quot_surjective {F : PData A} {R : NRel A} {k : Nat} {c s : A}
    (h : (QuotP m C F R k).fib c s) : ∃ x, QuotN m F R k c x s := h

theorem quot_kernel (T : Theory m) (finite : FirstFiniteSets m) {F : PData A} {R : NRel A}
    (HR : EquivLaw m C F R) {k : Nat} (hk : 2≤k) (hR : NRep m k R) (c x y : A) :
    R c x y ↔ ∃ s, QuotN m F R k c x s ∧ QuotN m F R k c y s := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := class_exists T finite hk hR c x
    exact ⟨s,⟨(HR.typed c x y h).1,hs⟩,⟨(HR.typed c x y h).2,class_transfer HR h hs⟩⟩
  · rintro ⟨s,⟨hx,hs⟩,⟨hy,ht⟩⟩; exact class_same HR hx hy hs ht

def ConstantOn (R h : NRel A) : Prop := ∀ c x y b, R c x y → h c x b → h c y b

def QuotFactor (m : Membership A) (F : PData A) (R h : NRel A) (k : Nat) : NRel A :=
  fun c s b => ∃ x, QuotN m F R k c x s ∧ h c x b

theorem factor_law (L : CatLaws m C) {F G : PData A} (HF : PshLaw m C F)
    {R h : NRel A} (HR : EquivLaw m C F R) (hh : NatLaw m C F G h) (hc : ConstantOn R h) (k : Nat) :
    NatLaw m C (QuotP m C F R k) G (QuotFactor m F R h k) := by
  constructor
  · rintro c s b ⟨x,hx,hy⟩; exact ⟨⟨x,hx⟩,(hh.typed c x b hy).2⟩
  · rintro c s ⟨x,hx,hs⟩
    obtain ⟨b,hb,_⟩ := hh.total c x hx
    refine ⟨b,⟨x,⟨hx,hs⟩,hb⟩,?_⟩
    rintro b' ⟨x',⟨hx',hs'⟩,hb'⟩
    exact nat_unique hh hb' (hc c x x' b (class_same HR hx hx' hs hs') hb)
  · rintro c d u s t b b' hu ⟨c',d',x,y,hu',hxy,hs,ht⟩ ⟨x',⟨hx',hs'⟩,hb⟩ hbb'
    obtain ⟨ec,ed⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    obtain ⟨hx,hy⟩ := act_output L HF hu hxy
    have hxb := hc d x' x b (class_same HR hx' hx hs' hs) hb
    exact ⟨y,⟨hy,ht⟩,hh.natural c d u x y b b' hu hxy hxb hbb'⟩

theorem factor_equation (T : Theory m) (finite : FirstFiniteSets m) {F : PData A} {R h : NRel A}
    (HR : EquivLaw m C F R) {G : PData A} (hh : NatLaw m C F G h) (hc : ConstantOn R h)
    {k : Nat} (hk : 2≤k) (hR : NRep m k R) : CompN (QuotN m F R k) (QuotFactor m F R h k)=h := by
  funext c x b; apply propext
  constructor
  · rintro ⟨s,⟨hx,hs⟩,y,⟨hy,ht⟩,hb⟩
    exact hc c y x b (class_same HR hy hx ht hs) hb
  · intro hxb
    obtain ⟨s,hs⟩ := class_exists T finite hk hR c x
    have hq : QuotN m F R k c x s := ⟨(hh.typed c x b hxb).1,hs⟩
    exact ⟨s,hq,x,hq,hxb⟩

theorem factor_unique (T : Theory m) {F G : PData A} {R h t : NRel A} {k : Nat} (hk : 2≤k)
    (ht : NatLaw m C (QuotP m C F R k) G t)
    (he : CompN (QuotN m F R k) t=h) : t=QuotFactor m F R h k := by
  funext c s b; apply propext
  constructor
  · intro htb
    obtain ⟨x,hx⟩ := quot_surjective (ht.typed c s b htb).1
    exact ⟨x,hx,by rw [← he]; exact ⟨s,hx,htb⟩⟩
  · rintro ⟨x,hx,hxb⟩
    rw [← he] at hxb
    obtain ⟨t',ht',hb⟩ := hxb
    have hEq : s=t' := class_unique T hk hx.2 ht'.2
    subst t'; exact hb

theorem quot_rep (T : Theory m) (finite : FirstFiniteSets m) {F : PData A} {R : NRel A}
    {k : Nat} (hk : 2≤k) (hF : PRep m k F) (hR : NRep m k R) :
    PRep m (k+2) (QuotP m C F R k) ∧ NRep m (k+2) (QuotN m F R k) := by
  obtain ⟨p,q,rfl⟩ := pread finite hF
  obtain ⟨r,rfl⟩ := nread finite hR
  let H := QuotP m C (readP m k p q) (Ter m k r) k
  have h1 : DefAt m (k+2) (fun z => ∃ c x, Pair1 m c x z ∧ H.fib c x) := by fo_def
  have h2 : DefAt m (k+2) (fun z => ∃ u x y, Triple1 m u x y z ∧ H.act u x y) := by fo_def
  have h3 : DefAt m (k+2) (fun z => ∃ c x s, Triple1 m c x s z ∧ QuotN m (readP m k p q) (Ter m k r) k c x s) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) h1
  obtain ⟨b,hb⟩ := comprehend T (by omega) h2
  obtain ⟨v,hv⟩ := comprehend T (by omega) h3
  exact ⟨⟨a,b,ha,hb⟩,v,hv⟩

theorem factor_rep (T : Theory m) (finite : FirstFiniteSets m) {F : PData A} {R h : NRel A}
    {k l : Nat} (hk : 2≤k) (hl : 2≤l) (hF : PRep m k F) (hR : NRep m k R) (hh : NRep m l h) :
    FinNRep m (QuotFactor m F R h k) := by
  obtain ⟨p,q,rfl⟩ := pread finite hF
  obtain ⟨r,rfl⟩ := nread finite hR
  obtain ⟨s,rfl⟩ := nread finite hh
  refine ⟨max (k+1) l+1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (max (k+1) l+1) (fun z => ∃ c x b, Triple1 m c x b z ∧ QuotFactor m (readP m k p q) (Ter m k r) (Ter m l s) k c x b)
    fo_def)

end MLEST.MRPPT
