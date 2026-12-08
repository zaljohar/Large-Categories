import MLEST.UniformTopos.Core
import MLEST.HUInfinity.Operations

/-! Exact grade-two graph operations on sets whose members are uniform
between levels one and two. The graph interfaces are those of HUInfinity. -/
namespace MLEST.UniformTopos
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity
variable {A : Type} {m : Membership A}

theorem flat_product (U : UnlimitedTheory m) {a b : A} (ha : Flat m a) (hb : Flat m b) :
    ∃ p, Flat m p ∧ ProductOn m p a b := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨p,hp⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun z => ∃ x y, Pair1 m x y z ∧ m 2 x a ∧ m 2 y b) (by fo_fixed)
  refine ⟨p,?_,hp⟩
  intro z hz
  obtain ⟨x,y,hxy,hx,hy⟩ := (hp z).mp hz
  exact uniform_pair L.comp L.uc U.1.1.ext1 (ha x hx) (hb y hy) hxy

theorem flat_functions (U : UnlimitedTheory m) {a b : A} (ha : Flat m a) (hb : Flat m b) :
    ∃ e, Flat m e ∧ FunctionsOn m e a b := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨e,he⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun g => FirstMapOn m g a b) (by fo_fixed)
  have R : FunctionsOn m e a b := fun g => (he g).trans
    (UniformTopos.firstMap_iff_map L.comp L.uc U.1.1.ext1 ha hb)
  exact ⟨e,fun g hg => flat_uniform L.uc (flat_map L.comp L.uc U.1.1.ext1 ha hb ((R g).mp hg)),R⟩

theorem flat_power (U : UnlimitedTheory m) {a : A} (ha : Flat m a) :
    ∃ p, Flat m p ∧ PowerOn m p a := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨p,hp,_⟩ := L.up a (flat_uniform L.uc ha)
  have eq (b : A) : Sub m 1 b a ↔ Sub m 2 b a := by
    constructor
    · intro h
      have hb := flat_first_collection L.comp L.uc U.1.1.ext1
        (a := b) (fun x hx => ha x ((flat_uniform L.uc ha x).mp (h x hx)))
      exact fun x hx => (flat_uniform L.uc ha x).mp (h x ((flat_uniform L.uc hb x).mpr hx))
    · intro h
      have hb := flat_subset ha h
      exact fun x hx => (flat_uniform L.uc ha x).mpr (h x ((flat_uniform L.uc hb x).mp hx))
  have hpu := flat_first_collection L.comp L.uc U.1.1.ext1
    (a := p) (fun b hb => flat_uniform L.uc (flat_subset ha ((eq b).mp ((hp b).mp hb))))
  exact ⟨p,hpu,fun b => ((flat_uniform L.uc hpu b).symm.trans (hp b)).trans (eq b)⟩

theorem flat_evaluation (U : UnlimitedTheory m) {a b e p : A}
    (ha : Flat m a) (hb : Flat m b) (he : FunctionsOn m e a b) (hp : ProductOn m p e a) :
    ∃ v, Flat m v ∧ EvalOn m v p e a b := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  let R : A → A → Prop := fun z y => ∃ g x,
    Pair1 m g x z ∧ m 2 g e ∧ m 2 x a ∧ FirstGraph2 m g x y
  have H : ∃ v, RelCode m v R := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [R]
    fo_fixed
  obtain ⟨v,hv⟩ := H
  have hg (g : A) (h : m 2 g e) : Flat m g :=
    flat_map L.comp L.uc U.1.1.ext1 ha hb ((he g).mp h)
  have ends (z y : A) (h : R z y) : m 2 z p ∧ m 2 y b := by
    obtain ⟨g,x,hpair,hg',hx,hy⟩ := h
    exact ⟨(hp z).mpr ⟨g,x,hpair,hg',hx⟩,
      (graph_endpoints ((he g).mp hg') ((UniformTopos.graph_first_iff L.uc (hg g hg') x y).mp hy)).2⟩
  have total (z : A) (hz : m 2 z p) : ∃! y, R z y := by
    obtain ⟨g,x,hpair,hg',hx⟩ := (hp z).mp hz
    obtain ⟨y,hy,_⟩ := ((he g).mp hg').2 x hx
    refine ⟨y,⟨g,x,hpair,hg',hx,(UniformTopos.graph_first_iff L.uc (hg g hg') x y).mpr hy.2⟩,?_⟩
    rintro w ⟨g',x',hpair',hg'',hx',hw⟩
    obtain ⟨hgg,hxx⟩ := pair_coordinates hpair' hpair
    subst g'
    subst x'
    exact graph_functional ((he g).mp hg') ((UniformTopos.graph_first_iff L.uc (hg g hg') x w).mp hw) hy.2
  have vm := map_of_rel finite hv ends total
  have heu : Flat m e := fun g h => flat_uniform L.uc (hg g h)
  have hpu : Flat m p := by
    intro z hz
    obtain ⟨g,x,hpair,hg',hx⟩ := (hp z).mp hz
    exact uniform_pair L.comp L.uc U.1.1.ext1 (heu g hg') (ha x hx) hpair
  refine ⟨v,flat_map L.comp L.uc U.1.1.ext1 hpu hb vm,vm,?_⟩
  intro z g x y hpair hg' hx
  rw [rel_read finite hv]
  constructor
  · rintro ⟨g',x',hpair',_,_,hy⟩
    obtain ⟨hgg,hxx⟩ := pair_coordinates hpair' hpair
    subst g'
    subst x'
    exact (UniformTopos.graph_first_iff L.uc (hg g hg') x y).mp hy
  · intro hy
    exact ⟨g,x,hpair,hg',hx,(UniformTopos.graph_first_iff L.uc (hg g hg') x y).mpr hy⟩

/-- Every represented surjection between uniform-member objects has a represented
    section. The section is obtained from RC₂, not external Choice. -/
theorem flat_section (U : UnlimitedTheory m) {a b f : A}
    (ha : Flat m a) (hb : Flat m b) (F : MapOn m f a b)
    (surj : ∀ y, m 2 y b → ∃ x, Graph2 m f x y) :
    ∃ s, Flat m s ∧ MapOn m s b a ∧ ∀ y x, Graph2 m s y x → Graph2 m f x y := by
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
  exact ⟨s,flat_map L.comp L.uc U.1.1.ext1 hb ha sm,sm,back⟩

theorem flat_curry (U : UnlimitedTheory m) {X a b e p f : A}
    (_hX : Flat m X) (ha : Flat m a) (hb : Flat m b)
    (he : FunctionsOn m e a b) (hp : ProductOn m p X a) (F : MapOn m f p b) :
    ∃! g, MapOn m g X e ∧ ∀ x h, Graph2 m g x h → HUInfinity.Slice m f a b x h := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  have ext := U.1.1.ext1
  have ua := flat_uniform L.uc ha
  have slice (x : A) (hx : m 2 x X) : ∃! h, HUInfinity.Slice m f a b x h := by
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
    have hu := flat_map L.comp L.uc ext ha hb H
    refine ⟨h,⟨(UniformTopos.firstMap_iff_map L.comp L.uc ext ha hb).mpr H,?_⟩,?_⟩
    · intro u y
      exact (UniformTopos.graph_first_iff L.uc hu u y).trans (rel_read finite hr u y)
    · intro h' H'
      have Hm := (UniformTopos.firstMap_iff_map L.comp L.uc ext ha hb).mp H'.1
      have hu' := flat_map L.comp L.uc ext ha hb Hm
      apply graph_ext ext L.ext Hm H
      intro u y
      exact (UniformTopos.graph_first_iff L.uc hu' u y).symm.trans ((H'.2 u y).trans (rel_read finite hr u y).symm)
  let R : A → A → Prop := fun x h => m 2 x X ∧ HUInfinity.Slice m f a b x h
  have H : ∃ g, RelCode m g R := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [R,HUInfinity.Slice]
    fo_fixed
  obtain ⟨g,hg⟩ := H
  have ends (x h : A) (H : R x h) : m 2 x X ∧ m 2 h e :=
    ⟨H.1,(he h).mpr ((UniformTopos.firstMap_iff_map L.comp L.uc ext ha hb).mp H.2.1)⟩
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

theorem flat_points (U : UnlimitedTheory m) : ∃ o one two : A,
    Flat m o ∧ Flat m one ∧ Flat m two ∧ o ≠ one ∧
    Rep m 2 o (fun _ => False) ∧ Rep m 2 one (fun x => x=o) ∧
    Rep m 2 two (fun x => x=o ∨ x=one) := by
  obtain ⟨o,one,two,ho,h1,h2,ne,h0,r1,r2⟩ := hu_points U
  exact ⟨o,one,two,flat_of_hu ho,flat_of_hu h1,flat_of_hu h2,ne,h0,r1,r2⟩

/-- The exact equalizer subset of the source. Its inclusion and
    factorization are ordinary restricted graph constructions. -/
theorem flat_equalizer (U : UnlimitedTheory m) {a b f g : A}
    (ha : Flat m a) (_F : MapOn m f a b) (_G : MapOn m g a b) :
    ∃ e, Flat m e ∧ Rep m 2 e (fun x => m 2 x a ∧ ∃ y, Graph2 m f x y ∧ Graph2 m g x y) := by
  obtain ⟨e,he⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun x => m 2 x a ∧ ∃ y, Graph2 m f x y ∧ Graph2 m g x y) (by fo_fixed)
  exact ⟨e,flat_subset ha (fun x hx => ((he x).mp hx).1),he⟩

/-- A power object and one exact incidence relation at grade two. -/
def PowerIncidence (m : Membership A) (a p r : A) : Prop :=
  PowerOn m p a ∧ RelCode m r (fun b x => m 2 b p ∧ m 2 x a ∧ m 2 x b)

theorem power_incidence (U : UnlimitedTheory m) {a : A} (ha : Flat m a) :
    ∃ p r, Flat m p ∧ Flat m r ∧ PowerIncidence m a p r := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨p,hp,P⟩ := flat_power U ha
  obtain ⟨r,R⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun z => ∃ b x, Pair1 m b x z ∧ m 2 b p ∧ m 2 x a ∧ m 1 x b) (by fo_fixed)
  refine ⟨p,r,hp,?_,P,?_⟩
  · intro z hz
    obtain ⟨b,x,pair,hb,hx,_⟩ := (R z).mp hz
    exact uniform_pair L.comp L.uc U.1.1.ext1 (hp b hb) (ha x hx) pair
  · intro z
    constructor
    · intro hz
      obtain ⟨b,x,pair,hb,hx,hxb⟩ := (R z).mp hz
      exact ⟨b,x,pair,hb,hx,(hp b hb x).mp hxb⟩
    · rintro ⟨b,x,pair,hb,hx,hxb⟩
      exact (R z).mpr ⟨b,x,pair,hb,hx,(hp b hb x).mpr hxb⟩

/-- Each represented subset has exactly one incidence row on the power object. -/
theorem unique_incidence_name (U : UnlimitedTheory m) {a p r s : A}
    (P : PowerIncidence m a p r) (S : Sub m 2 s a) :
    ∃! b, m 2 b p ∧ ∀ x, m 2 x s ↔ Graph2 m r b x := by
  have read := rel_read U.1.2.1 P.2
  have hs := (P.1 s).mpr S
  refine ⟨s,⟨hs,?_⟩,?_⟩
  · intro x
    rw [read]
    exact ⟨fun hx => ⟨hs,S x hx,hx⟩,fun hx => hx.2.2⟩
  · intro b H
    apply (U.1.1.levels 2 le_rfl).ext
    have sub := (P.1 b).mp H.1
    intro x
    rw [H.2 x,read]
    exact ⟨fun hx => ⟨H.1,sub x hx,hx⟩,fun hx => hx.2.2⟩

/-- The represented transpose of a relation in the product with `a`.
The parameter container `X` can be any grade-two represented set. -/
theorem power_transpose (U : UnlimitedTheory m) {X a p r q : A} (ha : Flat m a)
    (P : PowerIncidence m a p r)
    (typed : ∀ x y, Graph2 m q x y → m 2 x X ∧ m 2 y a) :
    ∃! f, MapOn m f X p ∧
      ∀ x b, Graph2 m f x b → ∀ y, Graph2 m q x y ↔ Graph2 m r b y := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  have read := rel_read finite P.2
  have row (b : A) (hb : m 2 b p) (y : A) :
      Graph2 m r b y ↔ m 1 y b := by
    have sub := (P.1 b).mp hb
    have uni := flat_uniform L.uc (flat_subset ha sub) y
    rw [read]
    exact ⟨fun h => uni.mpr h.2.2,fun h => ⟨hb,sub y (uni.mp h),uni.mp h⟩⟩
  let R : A → A → Prop := fun x b =>
    m 2 x X ∧ m 2 b p ∧ ∀ y, Graph2 m q x y ↔ m 1 y b
  have total (x : A) (hx : m 2 x X) : ∃! b, R x b := by
    obtain ⟨b,hb⟩ := fixed_comprehend (U.2.1 2 le_rfl)
      (P := fun y => Graph2 m q x y) (by fo_fixed)
    have sub : Sub m 2 b a := fun y hy => (typed x y ((hb y).mp hy)).2
    have uni := flat_uniform L.uc (flat_subset ha sub)
    have exactRow : ∀ y, Graph2 m q x y ↔ m 1 y b :=
      fun y => ((uni y).trans (hb y)).symm
    refine ⟨b,⟨hx,(P.1 b).mpr sub,exactRow⟩,?_⟩
    intro t ht
    exact U.1.1.ext1 t b (fun y => (ht.2.2 y).symm.trans (exactRow y))
  obtain ⟨f,H⟩ : ∃ f, RelCode m f R := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [R]
    fo_fixed
  have G : MapOn m f X p :=
    map_of_rel finite H (fun _ _ h => ⟨h.1,h.2.1⟩) total
  have F (x b : A) (h : Graph2 m f x b) (y : A) :
      Graph2 m q x y ↔ Graph2 m r b y := by
    have v := (rel_read finite H x b).mp h
    exact (v.2.2 y).trans (row b v.2.1 y).symm
  refine ⟨f,⟨G,F⟩,?_⟩
  intro g G'
  apply graph_ext U.1.1.ext1 L.ext G'.1 G
  intro x b
  constructor
  · intro h
    have ends := graph_endpoints G'.1 h
    exact (rel_read finite H x b).mpr
      ⟨ends.1,ends.2,fun y => (G'.2 x b h y).trans (row b ends.2 y)⟩
  · intro h
    have hx := (graph_endpoints G h).1
    obtain ⟨c,hc,_⟩ := G'.1.2 x hx
    have gRow : R x c :=
      ⟨hx,hc.1,fun y => (G'.2 x c hc.2 y).trans (row c hc.1 y)⟩
    obtain ⟨t,_,uniq⟩ := total x hx
    have eq : c = b := (uniq c gRow).trans (uniq b ((rel_read finite H x b).mp h)).symm
    exact eq ▸ hc.2

end MLEST.UniformTopos
