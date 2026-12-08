import MLEST.UniformTopos.FFiniteLimits

/-! The classifier and splitting Choice on the full grade-two category. -/
namespace MLEST.UniformTopos.FFiniteLimits

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity (RelCode rel_read)
open MLEST.UniformTopos.FExponentials (GraphLaws)

variable {A : Type} {m : Membership A} {admitted : A → Prop}

def Monic (U : GraphLaws m) {X Y : Object m admitted} (f : Hom X Y) : Prop :=
  ∀ (Z : Object m admitted) (p q : Hom Z X), compose U p f = compose U q f → p = q

def Epic (U : GraphLaws m) {X Y : Object m admitted} (f : Hom X Y) : Prop :=
  ∀ (Z : Object m admitted) (p q : Hom Y Z), compose U f p = compose U f q → p = q

def PullbackSquare (U : GraphLaws m) {P X Y B : Object m admitted}
    (p : Hom P X) (q : Hom P Y) (f : Hom X B) (g : Hom Y B) : Prop :=
  compose U p f = compose U q g ∧
    ∀ (Z : Object m admitted) (a : Hom Z X) (b : Hom Z Y),
      compose U a f = compose U b g →
      ∃! l : Hom Z P, compose U l p = a ∧ compose U l q = b

/-- Universal property of a classifier. The terminal condition is proved
by the accompanying singleton witness. -/
def Classifier (U : GraphLaws m) {T B : Object m admitted} (truth : Hom T B) : Prop :=
  Terminal T ∧
    ∀ (X Y : Object m admitted) (i : Hom X Y), Monic U i →
      ∃! χ : Hom Y B, ∃ b : Hom X T, PullbackSquare U i b χ truth

/-- A separating terminal object, with distinct parallel global elements
as an explicit nondegeneracy witness. -/
def WellPointed (U : GraphLaws m) (T : Object m admitted) : Prop :=
  (∀ (X Y : Object m admitted) (f g : Hom X Y),
    (∀ p : Hom T X, compose U p f = compose U p g) → f = g) ∧
  ∃ (X : Object m admitted) (p q : Hom T X), p ≠ q

theorem terminal_well_pointed (U : GraphLaws m) {T B : Object m admitted}
    (v : Point T) (b₀ b₁ : Point B) (ne : b₀ ≠ b₁) : WellPointed U T := by
  constructor
  · intro X Y f g same
    apply hom_ext U
    intro x
    obtain ⟨p, hp⟩ := constant_arrow U T x
    have h := congrArg (fun k : Hom T Y => value k v) (same p)
    simpa only [value_compose, hp] using h
  · obtain ⟨p, hp⟩ := constant_arrow U T b₀
    obtain ⟨q, hq⟩ := constant_arrow U T b₁
    refine ⟨B, p, q, fun eq => ne ?_⟩
    exact (hp v).symm.trans (by rw [eq]; exact hq v)

theorem monic_iff_injective (U : GraphLaws m)
    {T : Object m admitted} {z : A} (ht : Rep m 2 T.label (fun x => x = z))
    {X Y : Object m admitted} (f : Hom X Y) : Monic U f ↔ Function.Injective (value f) := by
  constructor
  · intro hf x x' hxx
    obtain ⟨p, hp⟩ := constant_arrow U T x
    obtain ⟨q, hq⟩ := constant_arrow U T x'
    have eq : p = q := hf T p q (hom_ext U fun v => by
      rw [value_compose, value_compose, hp, hq, hxx])
    let v : Point T := ⟨z, (ht z).mpr rfl⟩
    exact (hp v).symm.trans (by rw [eq]; exact hq v)
  · intro hf Z p q h
    apply hom_ext U
    intro z
    apply hf
    have e := congrArg (fun k : Hom Z Y => value k z) h
    simpa only [value_compose] using e

private theorem exists_characteristic (U : GraphLaws m)
    {B : Object m admitted} {ff tt : A}
    (hb : Rep m 2 B.label (fun x => x = ff ∨ x = tt)) (ne : ff ≠ tt)
    {X Y : Object m admitted} (f : Hom X Y) :
    ∃ χ : Hom Y B, ∀ y,
      (value χ y).val = tt ↔ ∃ x : Point X, value f x = y := by
  classical
  let I : A → Prop := fun y => ∃ x, Graph2 m f.val x y
  let R : A → A → Prop := fun y b =>
    m 2 y Y.label ∧ (I y ∧ b = tt ∨ ¬ I y ∧ b = ff)
  have hR : ∃ g, RelCode m g R := by
    apply fixed_comprehend U.separate
    dsimp [RelCode, R, I]
    fo_fixed
  have ends : ∀ y b, R y b → m 2 y Y.label ∧ m 2 b B.label := by
    rintro y b ⟨hy, h | h⟩
    · exact ⟨hy, (hb b).mpr (Or.inr h.2)⟩
    · exact ⟨hy, (hb b).mpr (Or.inl h.2)⟩
  have total : ∀ y, m 2 y Y.label → ∃! b, R y b := by
    intro y hy
    by_cases h : I y
    · refine ⟨tt, ⟨hy, Or.inl ⟨h, rfl⟩⟩, ?_⟩
      rintro _ ⟨_, h' | h'⟩
      · exact h'.2
      · exact (h'.1 h).elim
    · refine ⟨ff, ⟨hy, Or.inr ⟨h, rfl⟩⟩, ?_⟩
      rintro _ ⟨_, h' | h'⟩
      · exact (h h'.1).elim
      · exact h'.2
  obtain ⟨χ, hχ⟩ := rel_hom U hR ends total
  refine ⟨χ, fun y => ?_⟩
  have hv := ((hχ _ _).mp (value_graph χ y)).2
  constructor
  · intro e
    have hy : I y.val := by
      rcases hv with h | h
      · exact h.1
      · exact (ne (h.2.symm.trans e)).elim
    obtain ⟨x, hx⟩ := hy
    exact ⟨⟨x, (graph_endpoints f.property hx).1⟩, (value_iff_graph f _ _).mpr hx⟩
  · rintro ⟨x, hx⟩
    have hy : I y.val := ⟨x.val, (value_iff_graph f x y).mp hx⟩
    rcases hv with h | h
    · exact h.2
    · exact (h.1 hy).elim

private theorem two_point_ext (U : GraphLaws m)
    {B : Object m admitted} {ff tt : A}
    (hb : Rep m 2 B.label (fun x => x = ff ∨ x = tt))
    {Y : Object m admitted} {p q : Hom Y B}
    (same : ∀ y, (value p y).val = tt ↔ (value q y).val = tt) : p = q := by
  apply hom_ext U
  intro y
  apply Subtype.ext
  rcases (hb _).mp (value p y).property with h | h
  · rcases (hb _).mp (value q y).property with k | k
    · exact h.trans k.symm
    · exact ((same y).mpr k).trans k.symm
  · exact h.trans ((same y).mp h).symm

private theorem image_lift (U : GraphLaws m) {X Y Z : Object m admitted}
    (i : Hom X Y) (inj : Function.Injective (value i)) (a : Hom Z Y)
    (hits : ∀ z, ∃ x, value i x = value a z) :
    ∃ l : Hom Z X, compose U l i = a := by
  let R : A → A → Prop := fun z x =>
    m 2 z Z.label ∧ m 2 x X.label ∧ ∃ y, Graph2 m a.val z y ∧ Graph2 m i.val x y
  have hR : ∃ g, RelCode m g R := by
    apply fixed_comprehend U.separate
    dsimp [RelCode, R]
    fo_fixed
  have total : ∀ z, m 2 z Z.label → ∃! x, R z x := by
    intro z hz
    let zp : Point Z := ⟨z, hz⟩
    obtain ⟨x, hx⟩ := hits zp
    refine ⟨x.val, ⟨hz, x.property, (value a zp).val, value_graph a zp,
      (value_iff_graph i x (value a zp)).mp hx⟩, ?_⟩
    rintro x' ⟨_, hx', y, hay, hiy⟩
    let yp : Point Y := ⟨y, (graph_endpoints a.property hay).2⟩
    have ea : value a zp = yp := (value_iff_graph a zp yp).mpr hay
    have ei : value i (⟨x', hx'⟩ : Point X) = yp :=
      (value_iff_graph i _ yp).mpr hiy
    exact congrArg Subtype.val (inj (ei.trans (hx.trans ea).symm))
  obtain ⟨l, hl⟩ := rel_hom U hR (fun _ _ h => ⟨h.1, h.2.1⟩) total
  refine ⟨l, hom_ext U (fun z => ?_)⟩
  rw [value_compose]
  obtain ⟨_, _, y, hay, hiy⟩ := (hl _ _).mp (value_graph l z)
  let yp : Point Y := ⟨y, (graph_endpoints a.property hay).2⟩
  exact ((value_iff_graph i _ yp).mpr hiy).trans ((value_iff_graph a z yp).mpr hay).symm

private theorem pullback_characteristic (U : GraphLaws m)
    {T B : Object m admitted} {z ff tt : A} (ht : Rep m 2 T.label (fun x => x = z))
    (hb : Rep m 2 B.label (fun x => x = ff ∨ x = tt)) (ne : ff ≠ tt)
    (truth : Hom T B) (tv : ∀ v, (value truth v).val = tt) :
    Classifier U truth := by
  refine ⟨terminal_of_singleton U ht, ?_⟩
  intro X Y i mi
  obtain ⟨χ, hχ⟩ := exists_characteristic U hb ne i
  obtain ⟨bang, _, _⟩ := terminal_of_singleton U ht X
  have inj := (monic_iff_injective U ht i).mp mi
  have square : PullbackSquare U i bang χ truth := by
    constructor
    · apply hom_ext U
      intro x
      rw [value_compose, value_compose]
      apply Subtype.ext
      exact ((hχ _).mpr ⟨x, rfl⟩).trans (tv _).symm
    · intro Z a b h
      have hits : ∀ z, ∃ x, value i x = value a z := by
        intro z
        apply (hχ (value a z)).mp
        have he := congrArg (fun k : Hom Z B => (value k z).val) h
        simpa only [value_compose, tv] using he
      obtain ⟨l, hl⟩ := image_lift U i inj a hits
      obtain ⟨terminal, _, unique⟩ := terminal_of_singleton U ht Z
      refine ⟨l, ⟨hl, (unique _ trivial).trans (unique _ trivial).symm⟩, ?_⟩
      intro l' hl'
      exact mi Z l' l (hl'.1.trans hl.symm)
  refine ⟨χ, ⟨bang, square⟩, ?_⟩
  rintro ψ ⟨c, hc⟩
  apply two_point_ext U hb
  intro y
  rw [hχ y]
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := constant_arrow U T y
    have h : compose U a ψ = compose U (identity U T) truth := by
      apply hom_ext U
      intro v
      rw [value_compose, value_compose, ha]
      exact Subtype.ext (hy.trans (tv _).symm)
    obtain ⟨l, hl, _⟩ := hc.2 T a (identity U T) h
    let v : Point T := ⟨z, (ht z).mpr rfl⟩
    have e := congrArg (fun k : Hom T Y => value k v) hl.1
    exact ⟨value l v, (value_compose U l i v).symm.trans (e.trans (ha v))⟩
  · rintro ⟨x, rfl⟩
    have e := congrArg (fun k : Hom X B => (value k x).val) hc.1
    simpa only [value_compose, tv] using e

/-- Exact singleton and two-point labels for the full represented category. -/
def TruthObjects (m : Membership A) (admitted : A → Prop) : Prop :=
  ∃ (T B : Object m admitted) (z ff tt : A), ff ≠ tt ∧ Rep m 2 T.label (fun x => x = z) ∧
    Rep m 2 B.label (fun x => x = ff ∨ x = tt)

theorem truth_objects_of_points (U : GraphLaws m) {P : A → Prop}
    (distinct : ∃ x y, P x ∧ P y ∧ x ≠ y) :
    TruthObjects m (fun a => ∀ x, m 2 x a → P x) := by
  obtain ⟨x,y,hx,hy,ne⟩ := distinct
  obtain ⟨s,hs⟩ := fixed_comprehend U.separate (P := fun z => z = x) (by fo_fixed)
  obtain ⟨b,hb⟩ := fixed_comprehend U.separate (P := fun z => z = x ∨ z = y) (by fo_fixed)
  have P₁ : ∀ z, m 2 z s → P z := fun z hz => ((hs z).mp hz).symm ▸ hx
  have P₂ : ∀ z, m 2 z b → P z := by
    intro z hz
    rcases (hb z).mp hz with rfl | rfl
    · exact hx
    · exact hy
  exact ⟨⟨s,P₁⟩,⟨b,P₂⟩,x,x,y,ne,hs,hb⟩

/-- The actual terminal-to-two arrow classifies all represented monos
by a pullback universal property, over every admitted test object. -/
theorem exists_subobject_classifier (U : GraphLaws m) (points : TruthObjects m admitted) :
    ∃ (T B : Object m admitted) (truth : Hom T B), Classifier U truth ∧ WellPointed U T := by
  obtain ⟨T,B,z,ff,tt,ne,sOne,sTwo⟩ := points
  let v : Point T := ⟨z,(sOne z).mpr rfl⟩
  let f : Point B := ⟨ff,(sTwo ff).mpr (Or.inl rfl)⟩
  let t : Point B := ⟨tt,(sTwo tt).mpr (Or.inr rfl)⟩
  obtain ⟨truth,ht⟩ := constant_arrow U T t
  exact ⟨T,B,truth,pullback_characteristic U sOne sTwo ne truth
    (fun v => congrArg Subtype.val (ht v)),terminal_well_pointed U v f t
    (fun e => ne (congrArg Subtype.val e))⟩

private theorem epic_surjective (U : GraphLaws m)
    (points : TruthObjects m admitted) {X Y : Object m admitted} (f : Hom X Y) (ef : Epic U f) :
    ∀ y, m 2 y Y.label → ∃ x, Graph2 m f.val x y := by
  obtain ⟨_,B,_,_,tt,ne,_,sTwo⟩ := points
  let t : Point B := ⟨tt,(sTwo tt).mpr (Or.inr rfl)⟩
  obtain ⟨χ, hχ⟩ := exists_characteristic U (B := B) sTwo ne f
  obtain ⟨truth, ht⟩ := constant_arrow U Y t
  have H : compose U f χ = compose U f truth := by
    apply hom_ext U
    intro x
    rw [value_compose, value_compose, ht]
    exact Subtype.ext ((hχ _).mpr ⟨x, rfl⟩)
  have he := ef B χ truth H
  intro y hy
  let yp : Point Y := ⟨y, hy⟩
  have htrue : (value χ yp).val = tt := by
    rw [he, ht]
  obtain ⟨x, hx⟩ := (hχ yp).mp htrue
  exact ⟨x.val, (value_iff_graph f x yp).mp hx⟩

/-- Epimorphisms of the full represented category are exactly the
arrows surjective on the represented points of their target. -/
theorem epic_iff_surjective (U : GraphLaws m) (points : TruthObjects m admitted)
    {X Y : Object m admitted} (f : Hom X Y) : Epic U f ↔ Function.Surjective (value f) := by
  constructor
  · intro ef y
    obtain ⟨x,hx⟩ := epic_surjective U points f ef y.val y.property
    let xp : Point X := ⟨x,(graph_endpoints f.property hx).1⟩
    exact ⟨xp,(value_iff_graph f xp y).mpr hx⟩
  · intro surjective Z p q same
    apply hom_ext U
    intro y
    obtain ⟨x,rfl⟩ := surjective y
    have h := congrArg (fun k : Hom X Z => value k x) same
    simpa only [value_compose] using h

private theorem section_of_surjection (U : GraphLaws m) (choice : ChoiceAt m 2)
    {a b f : A} (F : MapOn m f a b) (surj : ∀ y, m 2 y b → ∃ x, Graph2 m f x y) :
    ∃ s, MapOn m s b a ∧ ∀ y x, Graph2 m s y x → Graph2 m f x y := by
  obtain ⟨r,hr⟩ := fixed_comprehend U.separate
    (P := fun p => ∃ y x, Pair1 m y x p ∧ Graph2 m f x y) (by fo_fixed)
  have hr' : RelCode m r (fun y x => Graph2 m f x y) := hr
  obtain ⟨s,hs,ht⟩ := choice r
  have back (y x : A) (h : Graph2 m s y x) : Graph2 m f x y := by
    obtain ⟨p,hp,hm⟩ := h
    exact (rel_read U.finite hr' y x).mp ⟨p,hp,(hs p hm).1⟩
  refine ⟨s,?_,back⟩
  constructor
  · intro p hp
    obtain ⟨y,x,hpair⟩ := (hs p hp).2
    have ep := graph_endpoints F (back y x ⟨p,hpair,hp⟩)
    exact ⟨y,x,hpair,ep.2,ep.1⟩
  · intro y hy
    obtain ⟨x,hx⟩ := surj y hy
    obtain ⟨z,hz,hunique⟩ := ht y ⟨x,(rel_read U.finite hr' y x).mpr hx⟩
    exact ⟨z,⟨(graph_endpoints F (back y z hz)).1,hz⟩,fun w hw => hunique w hw.2⟩

/-- All epimorphisms split by the existing represented level-two Choice. -/
theorem split_epimorphism (U : GraphLaws m) (choice : ChoiceAt m 2)
    (points : TruthObjects m admitted) {X Y : Object m admitted} (f : Hom X Y) (ef : Epic U f) :
    ∃ s : Hom Y X, compose U s f = identity U Y := by
  obtain ⟨g,hg,back⟩ := section_of_surjection U choice f.property (epic_surjective U points f ef)
  let s : Hom Y X := ⟨g,hg⟩
  refine ⟨s,hom_ext U fun y => ?_⟩
  rw [value_compose,value_identity]
  exact (value_iff_graph f (value s y) y).mpr (back _ _ (value_graph s y))

end MLEST.UniformTopos.FFiniteLimits

#print axioms MLEST.UniformTopos.FFiniteLimits.exists_subobject_classifier
#print axioms MLEST.UniformTopos.FFiniteLimits.split_epimorphism

#print axioms MLEST.UniformTopos.FFiniteLimits.monic_iff_injective
#print axioms MLEST.UniformTopos.FFiniteLimits.epic_iff_surjective
