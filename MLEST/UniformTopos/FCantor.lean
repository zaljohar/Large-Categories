import MLEST.UniformTopos.FRankNames
import MLEST.UniformTopos.Cantor
import MLEST.UniformTopos.FClassifier

/-! Cantor's diagonal for the F-domain. Every step takes place at the
fixed represented graph grade, including the diagonal subset itself. -/
namespace MLEST.UniformTopos.FRankNames

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity (RelCode map_of_rel rel_read)

variable {A : Type} {m : Membership A}

/-- Every point maps to the unique first singleton name of that point. -/
theorem power_name_injection (T : RankGraphLaws m)
    {U D : A → Prop} {a e r : A} (P : PowerIncidence m U D a e r) :
    RepresentedInjection m a e := by
  let R : A → A → Prop := fun x n => m 2 x a ∧ Singleton1 m x n
  obtain ⟨f,F⟩ : ∃ f, RelCode m f R := by
    apply fixed_comprehend T.separate
    dsimp [R,RelCode]
    fo_fixed
  have ends (x n : A) (h : R x n) : m 2 x a ∧ m 2 n e :=
    ⟨h.1,(P.power n).mpr (fun y hy => ((h.2 y).mp hy).symm ▸ h.1)⟩
  have total (x : A) (hx : m 2 x a) : ∃! n, R x n := by
    obtain ⟨n,hn⟩ := T.finite [x]
    have firstSingle : Singleton1 m x n := fun y => (hn y).trans List.mem_singleton
    refine ⟨n,⟨hx,firstSingle⟩,?_⟩
    intro k hk
    exact T.ext1 k n fun y => (hk.2 y).trans (firstSingle y).symm
  refine ⟨f,map_of_rel T.finite F ends total,?_⟩
  intro x y n hx hy
  have H := ((rel_read T.finite F x n).mp hx).2
  have K := ((rel_read T.finite F y n).mp hy).2
  exact (K x).mp ((H x).mpr rfl)

/-- The power-name object cannot be sent injectively into its source
by any exact represented graph. -/
theorem no_power_name_injection (T : RankGraphLaws m)
    {U D : A → Prop} {a e r : A} (P : PowerIncidence m U D a e r) :
    ¬ RepresentedInjection m e a := by
  rintro ⟨f,F,injective⟩
  let diag : A → Prop := fun x =>
    m 2 x a ∧ ∃ b, Graph2 m f b x ∧ ¬ Graph2 m r b x
  obtain ⟨s,S⟩ : ∃ s, Rep m 2 s diag := by
    apply fixed_comprehend T.separate
    dsimp [diag]
    fo_fixed
  have sub : Sub m 2 s a := fun x hx => ((S x).mp hx).1
  obtain ⟨b,⟨hb,row⟩,_⟩ := P.names s sub
  obtain ⟨x,⟨hx,hfx⟩,_⟩ := F.2 b hb
  have impossible : Graph2 m r b x ↔ ¬ Graph2 m r b x := by
    constructor
    · intro h
      obtain ⟨_,c,hfc,hn⟩ := (S x).mp ((row x).mpr h)
      have eq := injective c b x hfc hfx
      subst c
      exact hn
    · intro hn
      exact (row x).mp ((S x).mpr ⟨hx,b,hfx,hn⟩)
  exact (fun h => (impossible.mp h) h) (impossible.mpr (fun h => (impossible.mp h) h))

/-- No exact represented graph can surject from an object onto its
power-name object. -/
theorem no_power_name_surjection (T : RankGraphLaws m)
    {U D : A → Prop} {a e r : A} (P : PowerIncidence m U D a e r) :
    ¬ ∃ f, MapOn m f a e ∧ SurjectiveGraph m f e := by
  rintro ⟨f,F,surjective⟩
  let diag : A → Prop := fun x =>
    m 2 x a ∧ ∃ b, Graph2 m f x b ∧ ¬ Graph2 m r b x
  obtain ⟨s,S⟩ : ∃ s, Rep m 2 s diag := by
    apply fixed_comprehend T.separate
    dsimp [diag]
    fo_fixed
  have sub : Sub m 2 s a := fun x hx => ((S x).mp hx).1
  obtain ⟨b,⟨hb,row⟩,_⟩ := P.names s sub
  obtain ⟨x,hfx⟩ := surjective b hb
  have hx := (graph_endpoints F hfx).1
  have impossible : Graph2 m r b x ↔ ¬ Graph2 m r b x := by
    constructor
    · intro h
      obtain ⟨_,c,hfc,hn⟩ := (S x).mp ((row x).mpr h)
      have eq := graph_functional F hfc hfx
      subst c
      exact hn
    · intro hn
      exact (row x).mp ((S x).mpr ⟨hx,b,hfx,hn⟩)
  exact (fun h => (impossible.mp h) h) (impossible.mpr (fun h => (impossible.mp h) h))

/-- For every admitted object there is an admitted object with no
represented injection into it. -/
theorem cutoff_no_dominating (T : RankGraphLaws m) {U : A → Prop} {stage : Nat → A → Prop}
    (cut : CutoffData m U stage) {a : A} (ha : Object m U (StageDomain stage) a) :
    ∃ e, Object m U (StageDomain stage) e ∧ ¬ RepresentedInjection m e a := by
  obtain ⟨e,r,P⟩ := cutoff_pr T cut ha
  exact ⟨e,P.object,no_power_name_injection T P⟩

/-- A power-name object is strictly larger in the two represented
orders: it cannot inject into its source or be its represented quotient. -/
theorem cutoff_strict_power (T : RankGraphLaws m) {U : A → Prop} {stage : Nat → A → Prop}
    (cut : CutoffData m U stage) {a : A} (ha : Object m U (StageDomain stage) a) :
    ∃ e, Object m U (StageDomain stage) e ∧ RepresentedInjection m a e ∧
      ¬ RepresentedInjection m e a ∧ ¬ ∃ f, MapOn m f a e ∧ SurjectiveGraph m f e := by
  obtain ⟨e,r,P⟩ := cutoff_pr T cut ha
  exact ⟨e,P.object,power_name_injection T P,no_power_name_injection T P,
    no_power_name_surjection T P⟩

/-- The entire partial F-domain admits no exact grade-two set label. -/
theorem cutoff_no_domain_set (T : RankGraphLaws m) {U : A → Prop} {stage : Nat → A → Prop}
    (cut : CutoffData m U stage) : ¬ ∃ d, Rep m 2 d (StageDomain stage) := by
  rintro ⟨d,D⟩
  have hd : Object m U (StageDomain stage) d :=
    ⟨fun x hx => by
       obtain ⟨i,hi⟩ := (D x).mp hx
       exact cut.inside i x hi,
     fun x hx => (D x).mp hx⟩
  obtain ⟨e,he,no⟩ := cutoff_no_dominating T cut hd
  let R : A → A → Prop := fun x y => m 2 x e ∧ x = y
  obtain ⟨f,F⟩ : ∃ f, RelCode m f R := by
    apply fixed_comprehend T.separate
    dsimp [R]
    fo_fixed
  have ends (x y : A) (h : R x y) : m 2 x e ∧ m 2 y d :=
    ⟨h.1,h.2 ▸ (D x).mpr (he.2 x h.1)⟩
  have total (x : A) (hx : m 2 x e) : ∃! y, R x y :=
    ⟨x,⟨hx,rfl⟩,fun _ hy => hy.2.symm⟩
  apply no
  refine ⟨f,map_of_rel T.finite F ends total,?_⟩
  intro x y z hx hy
  exact ((rel_read T.finite F x z).mp hx).2.trans ((rel_read T.finite F y z).mp hy).2.symm

end MLEST.UniformTopos.FRankNames

#print axioms MLEST.UniformTopos.FRankNames.power_name_injection
#print axioms MLEST.UniformTopos.FRankNames.no_power_name_injection
#print axioms MLEST.UniformTopos.FRankNames.no_power_name_surjection
#print axioms MLEST.UniformTopos.FRankNames.cutoff_no_dominating
#print axioms MLEST.UniformTopos.FRankNames.cutoff_strict_power
#print axioms MLEST.UniformTopos.FRankNames.cutoff_no_domain_set

namespace MLEST.UniformTopos.FRankNames

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.UniformTopos.FFiniteLimits
  (Hom Monic Epic TruthObjects Point value value_iff_graph monic_iff_injective epic_iff_surjective)
open MLEST.UniformTopos.FExponentials (GraphLaws)

variable {A : Type} {m : Membership A}

/-- In the full category with its actual arrows, every object has a
larger power-name object. The singleton and two-point tests identify
categorical monics and epics with the exact pointwise graph properties. -/
theorem cutoff_strict_power_categorical
    (G : GraphLaws m) (T : RankGraphLaws m)
    {U : A → Prop} {stage : Nat → A → Prop}
    (cut : CutoffData m U stage)
    (points : TruthObjects m (Object m U (StageDomain stage)))
    (a : FFiniteLimits.Object m (Object m U (StageDomain stage))) :
    ∃ e : FFiniteLimits.Object m (Object m U (StageDomain stage)),
      (∃ f : Hom a e, Monic G f) ∧
      (¬ ∃ f : Hom e a, Monic G f) ∧ (¬ ∃ f : Hom a e, Epic G f) := by
  obtain ⟨e,he,injection,noInjection,noSurjection⟩ := cutoff_strict_power T cut a.isAdmitted
  let e' : FFiniteLimits.Object m (Object m U (StageDomain stage)) := ⟨e,he⟩
  have pointsCopy := points
  obtain ⟨t,_,z,_,_,_,ht,_⟩ := pointsCopy
  refine ⟨e',?_,?_,?_⟩
  · obtain ⟨f,F,inj⟩ := injection
    let f' : Hom a e' := ⟨f,F⟩
    refine ⟨f',(monic_iff_injective G ht f').mpr ?_⟩
    intro x y h
    apply Subtype.ext
    exact inj x.val y.val (value f' y).val
      ((value_iff_graph f' x (value f' y)).mp h)
      ((value_iff_graph f' y (value f' y)).mp rfl)
  · rintro ⟨f,monic⟩
    refine noInjection ⟨f.val,f.property,?_⟩
    intro x y z hx hy
    let xp : Point e' := ⟨x,(graph_endpoints f.property hx).1⟩
    let yp : Point e' := ⟨y,(graph_endpoints f.property hy).1⟩
    let zp : Point a := ⟨z,(graph_endpoints f.property hx).2⟩
    have same := ((value_iff_graph f xp zp).mpr hx).trans ((value_iff_graph f yp zp).mpr hy).symm
    exact congrArg Subtype.val ((monic_iff_injective G ht f).mp monic same)
  · rintro ⟨f,epic⟩
    refine noSurjection ⟨f.val,f.property,?_⟩
    intro y hy
    let yp : Point e' := ⟨y,hy⟩
    obtain ⟨x,hx⟩ := (epic_iff_surjective G points f).mp epic yp
    exact ⟨x.val,(value_iff_graph f x yp).mp hx⟩

end MLEST.UniformTopos.FRankNames

#print axioms MLEST.UniformTopos.FRankNames.cutoff_strict_power_categorical
