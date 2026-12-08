import MLEST.HUInfinity.Hereditary

/-! Ordinary (not membership-raised) HU graph operations. The predicates
below specify actual labels in the common domain, not external functions. -/
namespace MLEST.HUInfinity
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
variable {A : Type} {m : Membership A}

def ProductOn (m : Membership A) (p a b : A) : Prop :=
  Rep m 2 p (fun z => ∃ x y, Pair1 m x y z ∧ m 2 x a ∧ m 2 y b)

def FunctionsOn (m : Membership A) (e a b : A) : Prop :=
  Rep m 2 e (fun g => MapOn m g a b)

def PowerOn (m : Membership A) (p a : A) : Prop :=
  Rep m 2 p (fun b => Sub m 2 b a)

def EvalOn (m : Membership A) (v p e a b : A) : Prop :=
  MapOn m v p b ∧ ∀ z g x y, Pair1 m g x z → m 2 g e → m 2 x a →
    (Graph2 m v z y ↔ Graph2 m g x y)

theorem hu_product (U : UnlimitedTheory m) {a b : A} (ha : HU m a) (hb : HU m b) :
    ∃ p, HU m p ∧ ProductOn m p a b := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨p,hp⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun z => ∃ x y, Pair1 m x y z ∧ m 2 x a ∧ m 2 y b) (by fo_fixed)
  refine ⟨p,hu_collection L.comp L.uc ?_,hp⟩
  intro z hz
  obtain ⟨x,y,hxy,hx,hy⟩ := (hp z).mp hz
  exact hu_pair L.comp L.uc U.1.1.ext1 (hu_member2 ha hx) (hu_member2 hb hy) hxy

theorem hu_functions (U : UnlimitedTheory m) {a b : A} (ha : HU m a) (hb : HU m b) :
    ∃ e, HU m e ∧ FunctionsOn m e a b := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨e,he⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun g => FirstMapOn m g a b) (by fo_fixed)
  have R : FunctionsOn m e a b := fun g => (he g).trans
    (firstMap_iff_map L.comp L.uc U.1.1.ext1 ha hb)
  exact ⟨e,hu_collection L.comp L.uc (fun g hg => hu_map L.comp L.uc U.1.1.ext1 ha hb ((R g).mp hg)),R⟩

theorem hu_power (U : UnlimitedTheory m) {a : A} (ha : HU m a) :
    ∃ p, HU m p ∧ PowerOn m p a := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨p,hp,_⟩ := L.up a (hu_uniform ha)
  have eq (b : A) : Sub m 1 b a ↔ Sub m 2 b a := by
    constructor
    · intro h
      have hb := hu_first_collection L.comp L.uc U.1.1.ext1
        (a := b) (fun x hx => hu_member1 ha (h x hx))
      exact fun x hx => (hu_uniform ha x).mp (h x ((hu_uniform hb x).mpr hx))
    · intro h
      have hb := hu_subset L.comp L.uc ha h
      exact fun x hx => (hu_uniform ha x).mpr (h x ((hu_uniform hb x).mp hx))
  -- First members of the first powerset are HU, hence the powerset itself is HU.
  have hpu := hu_first_collection L.comp L.uc U.1.1.ext1
    (a := p) (fun b hb => hu_subset L.comp L.uc ha ((eq b).mp ((hp b).mp hb)))
  exact ⟨p,hpu,fun b => ((hu_uniform hpu b).symm.trans (hp b)).trans (eq b)⟩

/-- Exact graph readout for a represented binary relation. -/
def RelCode (m : Membership A) (g : A) (R : A → A → Prop) : Prop :=
  Rep m 2 g (fun p => ∃ x y, Pair1 m x y p ∧ R x y)

theorem rel_read (finite : FirstFiniteSets m) {g : A} {R : A → A → Prop}
    (H : RelCode m g R) (x y : A) : Graph2 m g x y ↔ R x y := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨u,v,hu,hR⟩ := (H p).mp hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hu
    exact hR
  · intro h
    obtain ⟨p,hp⟩ := exists_pair finite x y
    exact ⟨p,hp,(H p).mpr ⟨x,y,hp,h⟩⟩

theorem map_of_rel (finite : FirstFiniteSets m) {g a b : A} {R : A → A → Prop}
    (H : RelCode m g R) (ends : ∀ x y, R x y → m 2 x a ∧ m 2 y b)
    (total : ∀ x, m 2 x a → ∃! y, R x y) : MapOn m g a b := by
  constructor
  · intro p hp
    obtain ⟨x,y,hxy,hR⟩ := (H p).mp hp
    exact ⟨x,y,hxy,(ends x y hR).1,(ends x y hR).2⟩
  · intro x hx
    obtain ⟨y,hy,unique⟩ := total x hx
    exact ⟨y,⟨(ends x y hy).2,(rel_read finite H x y).mpr hy⟩,
      fun z hz => unique z ((rel_read finite H x z).mp hz.2)⟩

theorem hu_evaluation (U : UnlimitedTheory m) {a b e p : A}
    (ha : HU m a) (hb : HU m b) (he : FunctionsOn m e a b) (hp : ProductOn m p e a) :
    ∃ v, HU m v ∧ EvalOn m v p e a b := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  let R : A → A → Prop := fun z y => ∃ g x,
    Pair1 m g x z ∧ m 2 g e ∧ m 2 x a ∧ FirstGraph2 m g x y
  have H : ∃ v, RelCode m v R := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [R]
    fo_fixed
  obtain ⟨v,hv⟩ := H
  have hg (g : A) (h : m 2 g e) : HU m g :=
    hu_map L.comp L.uc U.1.1.ext1 ha hb ((he g).mp h)
  have ends (z y : A) (h : R z y) : m 2 z p ∧ m 2 y b := by
    obtain ⟨g,x,hpair,hg',hx,hy⟩ := h
    exact ⟨(hp z).mpr ⟨g,x,hpair,hg',hx⟩,
      (graph_endpoints ((he g).mp hg') ((graph_first_iff (hg g hg') x y).mp hy)).2⟩
  have total (z : A) (hz : m 2 z p) : ∃! y, R z y := by
    obtain ⟨g,x,hpair,hg',hx⟩ := (hp z).mp hz
    obtain ⟨y,hy,_⟩ := ((he g).mp hg').2 x hx
    refine ⟨y,⟨g,x,hpair,hg',hx,(graph_first_iff (hg g hg') x y).mpr hy.2⟩,?_⟩
    rintro w ⟨g',x',hpair',hg'',hx',hw⟩
    obtain ⟨hgg,hxx⟩ := pair_coordinates hpair' hpair
    subst g'
    subst x'
    exact graph_functional ((he g).mp hg') ((graph_first_iff (hg g hg') x w).mp hw) hy.2
  have vm := map_of_rel finite hv ends total
  have heu : HU m e := hu_collection L.comp L.uc hg
  have hpu : HU m p := by
    apply hu_collection L.comp L.uc
    intro z hz
    obtain ⟨g,x,hpair,hg',hx⟩ := (hp z).mp hz
    exact hu_pair L.comp L.uc U.1.1.ext1 (hu_member2 heu hg') (hu_member2 ha hx) hpair
  refine ⟨v,hu_map L.comp L.uc U.1.1.ext1 hpu hb vm,vm,?_⟩
  intro z g x y hpair hg' hx
  rw [rel_read finite hv]
  constructor
  · rintro ⟨g',x',hpair',_,_,hy⟩
    obtain ⟨hgg,hxx⟩ := pair_coordinates hpair' hpair
    subst g'
    subst x'
    exact (graph_first_iff (hg g hg') x y).mp hy
  · intro hy
    exact ⟨g,x,hpair,hg',hx,(graph_first_iff (hg g hg') x y).mpr hy⟩

/-- Every represented surjection between HU objects has a represented
    section. The section is obtained from RC₂, not external Choice. -/
theorem hu_section (U : UnlimitedTheory m) {a b f : A}
    (ha : HU m a) (hb : HU m b) (F : MapOn m f a b)
    (surj : ∀ y, m 2 y b → ∃ x, Graph2 m f x y) :
    ∃ s, HU m s ∧ MapOn m s b a ∧ ∀ y x, Graph2 m s y x → Graph2 m f x y := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  obtain ⟨r,hr⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun p => ∃ y x, Pair1 m y x p ∧ Graph2 m f x y) (by fo_fixed)
  have hr' : RelCode m r (fun y x => Graph2 m f x y) := hr
  obtain ⟨s,hs,ht⟩ := U.2.2 2 le_rfl r
  have back (y x : A) (h : Graph2 m s y x) : Graph2 m f x y := by
    obtain ⟨p,hp,hm⟩ := h
    exact (rel_read finite hr' y x).mp ⟨p,hp,(hs p hm).1⟩
  have sm : MapOn m s b a := by
    constructor
    · intro p hp
      obtain ⟨y,x,hpair⟩ := (hs p hp).2
      have ep := graph_endpoints F (back y x ⟨p,hpair,hp⟩)
      exact ⟨y,x,hpair,ep.2,ep.1⟩
    · intro y hy
      obtain ⟨x,hx⟩ := surj y hy
      obtain ⟨z,hz,hunique⟩ := ht y ⟨x,(rel_read finite hr' y x).mpr hx⟩
      exact ⟨z,⟨(graph_endpoints F (back y z hz)).1,hz⟩,fun w hw => hunique w hw.2⟩
  exact ⟨s,hu_map L.comp L.uc U.1.1.ext1 hb ha sm,sm,back⟩

/-- All the slice equations are actual first-grade equations for the
    prospective varying function label h. The graph of f is fixed. -/
def Slice (m : Membership A) (f a b x h : A) : Prop :=
  FirstMapOn m h a b ∧ ∀ u y, FirstGraph2 m h u y ↔
    m 1 u a ∧ ∃ p, Pair1 m x u p ∧ Graph2 m f p y

theorem hu_curry (U : UnlimitedTheory m) {X a b e p f : A}
    (hX : HU m X) (ha : HU m a) (hb : HU m b)
    (he : FunctionsOn m e a b) (hp : ProductOn m p X a) (F : MapOn m f p b) :
    ∃! g, MapOn m g X e ∧ ∀ x h, Graph2 m g x h → Slice m f a b x h := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  have ext := U.1.1.ext1
  have ua := hu_uniform ha
  have slice (x : A) (hx : m 2 x X) : ∃! h, Slice m f a b x h := by
    let S : A → A → Prop := fun u y => m 1 u a ∧ ∃ q, Pair1 m x u q ∧ Graph2 m f q y
    have hR : ∃ h, RelCode m h S := by
      apply fixed_comprehend (U.2.1 2 le_rfl)
      dsimp [S]
      fo_fixed
    obtain ⟨h,hr⟩ := hR
    have ends (u y : A) (H : S u y) : m 2 u a ∧ m 2 y b := by
      obtain ⟨hu,q,hq,hy⟩ := H
      exact ⟨(ua u).mp hu,(graph_endpoints F hy).2⟩
    have total (u : A) (hu : m 2 u a) : ∃! y, S u y := by
      obtain ⟨q,hq⟩ := exists_pair finite x u
      obtain ⟨y,hy,_⟩ := F.2 q ((hp q).mpr ⟨x,u,hq,hx,hu⟩)
      refine ⟨y,⟨(ua u).mpr hu,q,hq,hy.2⟩,?_⟩
      rintro w ⟨_,q',hq',hw⟩
      have eq := pair_code_unique ext hq' hq
      subst q'
      exact graph_functional F hw hy.2
    have H := map_of_rel finite hr ends total
    have hu := hu_map L.comp L.uc ext ha hb H
    refine ⟨h,⟨(firstMap_iff_map L.comp L.uc ext ha hb).mpr H,?_⟩,?_⟩
    · intro u y
      exact (graph_first_iff hu u y).trans (rel_read finite hr u y)
    · intro h' H'
      have Hm := (firstMap_iff_map L.comp L.uc ext ha hb).mp H'.1
      have hu' := hu_map L.comp L.uc ext ha hb Hm
      apply graph_ext ext L.ext Hm H
      intro u y
      exact (graph_first_iff hu' u y).symm.trans ((H'.2 u y).trans (rel_read finite hr u y).symm)
  let R : A → A → Prop := fun x h => m 2 x X ∧ Slice m f a b x h
  have H : ∃ g, RelCode m g R := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [R,Slice]
    fo_fixed
  obtain ⟨g,hg⟩ := H
  have ends (x h : A) (H : R x h) : m 2 x X ∧ m 2 h e :=
    ⟨H.1,(he h).mpr ((firstMap_iff_map L.comp L.uc ext ha hb).mp H.2.1)⟩
  have total (x : A) (hx : m 2 x X) : ∃! h, R x h := by
    obtain ⟨h,hh,uniq⟩ := slice x hx
    exact ⟨h,⟨hx,hh⟩,fun k hk => uniq k hk.2⟩
  have G := map_of_rel finite hg ends total
  refine ⟨g,⟨G,fun x h H => ((rel_read finite hg x h).mp H).2⟩,?_⟩
  intro g' H'
  apply graph_ext ext L.ext H'.1 G
  intro x h
  constructor
  · intro H
    exact (rel_read finite hg x h).mpr ⟨(graph_endpoints H'.1 H).1,H'.2 x h H⟩
  · intro H
    have S := (rel_read finite hg x h).mp H
    obtain ⟨k,hk,_⟩ := H'.1.2 x S.1
    obtain ⟨t,ht,uniq⟩ := slice x S.1
    have eq : k = h := (uniq k (H'.2 x k hk.2)).trans (uniq h S.2).symm
    subst k
    exact hk.2

/-- Empty and singleton objects, and an exact two-point object. -/
theorem hu_points (U : UnlimitedTheory m) : ∃ o one two : A,
    HU m o ∧ HU m one ∧ HU m two ∧ o ≠ one ∧
    Rep m 2 o (fun _ => False) ∧ Rep m 2 one (fun x => x=o) ∧
    Rep m 2 two (fun x => x=o ∨ x=one) := by
  have L := U.1.1.levels 2 le_rfl
  have ext := U.1.1.ext1
  obtain ⟨o,ho⟩ := U.1.2.1 []
  have huO : HU m o := hu_first_collection L.comp L.uc ext (fun x hx => False.elim (by simpa using (ho x).mp hx))
  obtain ⟨one,h1⟩ := U.1.2.1 [o]
  have hu1 : HU m one := hu_first_collection L.comp L.uc ext (fun x hx => by
    have eq : x=o := by simpa using (h1 x).mp hx
    exact eq.symm ▸ huO)
  obtain ⟨two,h2⟩ := U.1.2.1 [o,one]
  have hu2 : HU m two := by
    apply hu_first_collection L.comp L.uc ext
    intro x hx
    have h : x=o ∨ x=one := by simpa using (h2 x).mp hx
    rcases h with rfl | rfl
    · exact huO
    · exact hu1
  have ne : o ≠ one := by
    intro h
    have hh : m 1 o one := (h1 o).mpr (by simp)
    have : m 1 o o := h.symm ▸ hh
    simpa using (ho o).mp this
  exact ⟨o,one,two,huO,hu1,hu2,ne,
    fun x => (hu_uniform huO x).symm.trans (by simpa using ho x),
    fun x => (hu_uniform hu1 x).symm.trans (by simpa using h1 x),
    fun x => (hu_uniform hu2 x).symm.trans (by simpa using h2 x)⟩

/-- The exact equalizer subset of the source. Its inclusion and
    factorization are ordinary restricted graph constructions. -/
theorem hu_equalizer (U : UnlimitedTheory m) {a b f g : A}
    (ha : HU m a) (F : MapOn m f a b) (G : MapOn m g a b) :
    ∃ e, HU m e ∧ Rep m 2 e (fun x => m 2 x a ∧ ∃ y, Graph2 m f x y ∧ Graph2 m g x y) := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨e,he⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun x => m 2 x a ∧ ∃ y, Graph2 m f x y ∧ Graph2 m g x y) (by fo_fixed)
  exact ⟨e,hu_subset L.comp L.uc ha (fun x hx => ((he x).mp hx).1),he⟩

end MLEST.HUInfinity
