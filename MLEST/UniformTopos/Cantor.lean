import MLEST.UniformTopos.Operations
import MLEST.UniformTopos.Size

/-! Represented size on the same carrier. The power obstruction concerns
represented injections and does not itself produce a non-HU size. -/
namespace MLEST.UniformTopos
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity (PowerOn hu_power RelCode map_of_rel rel_read)
variable {A : Type} {m : Membership A}

/-- A represented injection of level-two objects, up to their graph code. -/
def RepresentedInjection (m : Membership A) (a b : A) : Prop :=
  ∃ f, MapOn m f a b ∧ InjectiveGraph m f

theorem representedInjection_trans (U : UnlimitedTheory m) {a b c : A}
    (ab : RepresentedInjection m a b) (bc : RepresentedInjection m b c) :
    RepresentedInjection m a c := by
  obtain ⟨f,F,fi⟩ := ab
  obtain ⟨g,G,gi⟩ := bc
  let R : A → A → Prop := fun x z => ∃ y, Graph2 m f x y ∧ Graph2 m g y z
  obtain ⟨h,H⟩ : ∃ h, RelCode m h R := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [R]
    fo_fixed
  have read := rel_read U.1.2.1 H
  have ends (x z : A) (v : R x z) : m 2 x a ∧ m 2 z c := by
    obtain ⟨y,hy,hz⟩ := v
    exact ⟨(graph_endpoints F hy).1,(graph_endpoints G hz).2⟩
  have total (x : A) (hx : m 2 x a) : ∃! z, R x z := by
    obtain ⟨y,hy,_⟩ := F.2 x hx
    obtain ⟨z,hz,_⟩ := G.2 y hy.1
    refine ⟨z,⟨y,hy.2,hz.2⟩,?_⟩
    rintro w ⟨y',hy',hw⟩
    have eq := graph_functional F hy' hy.2
    subst y'
    exact graph_functional G hw hz.2
  refine ⟨h,map_of_rel U.1.2.1 H ends total,?_⟩
  intro x y z hx hy
  obtain ⟨p,hxp,hpz⟩ := (read x z).mp hx
  obtain ⟨q,hyq,hqz⟩ := (read y z).mp hy
  have eq := gi p q z hpz hqz
  subst q
  exact fi x y p hxp hyq

/-- Cantor's argument against any proposed injection of power names into
their underlying object. Incidence and the injection are both fixed
grade-two containers, so the diagonal subset is represented. -/
theorem no_power_injection (U : UnlimitedTheory m) {a p r : A}
    (P : PowerIncidence m a p r) : ¬ RepresentedInjection m p a := by
  rintro ⟨f,F,inj⟩
  let D : A → Prop := fun x =>
    m 2 x a ∧ ∃ b, Graph2 m f b x ∧ ¬ Graph2 m r b x
  obtain ⟨s,S⟩ : ∃ s, Rep m 2 s D := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [D]
    fo_fixed
  have sub : Sub m 2 s a := fun x hx => ((S x).mp hx).1
  obtain ⟨b,⟨hb,row⟩,_⟩ := unique_incidence_name U P sub
  obtain ⟨x,⟨hx,hfx⟩,_⟩ := F.2 b hb
  have bad : Graph2 m r b x ↔ ¬ Graph2 m r b x := by
    constructor
    · intro h
      obtain ⟨_,c,hfc,hn⟩ := (S x).mp ((row x).mpr h)
      have eq := inj c b x hfc hfx
      subst c
      exact hn
    · intro hn
      exact (row x).mp ((S x).mpr ⟨hx,b,hfx,hn⟩)
  exact (fun h => (bad.mp h) h) (bad.mpr (fun h => (bad.mp h) h))

/-- Every object of the proposed category has another object that does
not inject into it. This is the same property that holds in HU itself. -/
theorem no_dominating_object (U : UnlimitedTheory m) :
    ∀ a, Flat m a → ∃ p, Flat m p ∧ ¬ RepresentedInjection m p a := by
  intro a ha
  obtain ⟨p,r,hp,_,P⟩ := power_incidence U ha
  exact ⟨p,hp,no_power_injection U P⟩

/-- A sufficient witness for the outstanding size question: one
represented object admitting injections of every HU object. -/
theorem not_hu_small_of_hu_injections (U : UnlimitedTheory m) {a : A}
    (dominates : ∀ b, HUInfinity.HU m b → RepresentedInjection m b a) :
    ¬ HUSmall m a := by
  rintro ⟨b,f,hb,F,fi,_⟩
  obtain ⟨p,hp,power⟩ := hu_power U hb
  obtain ⟨q,r,_,_,Q⟩ := power_incidence U (flat_of_hu hb)
  have eq := (U.1.1.levels 2 le_rfl).ext p q
    (fun x => (power x).trans ((Q.1 x).symm))
  subst p
  exact no_power_injection U Q
    (representedInjection_trans U (dominates q hp) ⟨f,F,fi⟩)

/-- A flat object containing every HU label would witness genuine size.
This supplies a sufficient condition without assuming such a collection
is already represented. -/
theorem genuine_large_of_hu_container (T : UnlimitedTheory m) {a : A}
    (ha : Flat m a) (cover : ∀ x, HUInfinity.HU m x → m 2 x a) :
    HasGenuineLargeObject m := by
  refine ⟨a,ha,not_hu_small_of_hu_injections T ?_⟩
  intro b hb
  let R : A → A → Prop := fun x y => m 2 x b ∧ x = y
  obtain ⟨f,F⟩ : ∃ f, RelCode m f R := by
    apply fixed_comprehend (T.2.1 2 le_rfl)
    dsimp [R]
    fo_fixed
  have ends (x y : A) (h : R x y) : m 2 x b ∧ m 2 y a :=
    ⟨h.1,h.2 ▸ cover x (HUInfinity.hu_member2 hb h.1)⟩
  have total (x : A) (hx : m 2 x b) : ∃! y, R x y :=
    ⟨x,⟨hx,rfl⟩,fun _ hy => hy.2.symm⟩
  refine ⟨f,map_of_rel T.1.2.1 F ends total,?_⟩
  intro x y z hx hy
  exact ((rel_read T.1.2.1 F x z).mp hx).2.trans ((rel_read T.1.2.1 F y z).mp hy).2.symm

end MLEST.UniformTopos
