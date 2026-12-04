import MLEST.ArithmeticReservoirSyntax
import Mathlib.Tactic.FinCases

/-! Arithmetic comprehension in the actual countable ground reservoirs.
Full set quantification is relativized to all reservoir subsets of the
number domain. The elementary hull reflects the existential witness of
EACH comprehension instance from the full reference structure. -/
noncomputable section
namespace MLEST.Reference.ArithmeticReservoir
open FirstOrder FirstOrder.Language
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational

private theorem forallLabels {X : Type} (r : X → X → Prop) (P : ReservoirDomain X → Prop) :
    (∀ y, reservoirMembership r 3 y y → P y) ↔ ∀ x, P (.inl x) := by
  constructor
  · intro h x; exact h (.inl x) rfl
  · intro h y hy; cases y with
    | inl x => exact h x
    | inr s => exact False.elim hy

private theorem existsLabels {X : Type} (r : X → X → Prop) (P : ReservoirDomain X → Prop) :
    (∃ y, reservoirMembership r 3 y y ∧ P y) ↔ ∃ x, P (.inl x) := by
  constructor
  · rintro ⟨y,hy,h⟩; cases y with
    | inl x => exact ⟨x,h⟩
    | inr s => exact False.elim hy
  · rintro ⟨x,h⟩; exact ⟨.inl x,rfl,h⟩

private theorem extend_fresh {β Y : Type} (v : β → Y) (y : Y) :
    extend v y fresh = y := rfl

section Full
variable {X α : Type} (m : Membership X) [L.Structure (ReservoirDomain X)]
variable (hm : membershipOf (ReservoirDomain X) = reservoirMembership (m 1))
include hm
variable (w : α → ReservoirDomain X)

-- These explicit realization lemmas do not identify the hull with a full
-- powerset. They concern the reference structure BEFORE taking the hull.
theorem singleton_full (x p : α) (a b : X) (hx : w x = .inl a) (hp : w p = .inl b) :
    (singletonQ x p).Realize w ↔ Singleton1 m a b := by
  simp [singletonQ,labelQ,hm,hx,hp,forallLabels,reservoirMembership,Singleton1,Rep]

theorem doubleton_full (x y p : α) (a b d : X)
    (hx : w x = .inl a) (hy : w y = .inl b) (hp : w p = .inl d) :
    (doubletonQ x y p).Realize w ↔ Doubleton1 m a b d := by
  simp [doubletonQ,labelQ,hm,hx,hy,hp,forallLabels,reservoirMembership,Doubleton1,Rep]

theorem pair_full (x y p : α) (a b d : X)
    (hx : w x = .inl a) (hy : w y = .inl b) (hp : w p = .inl d) :
    (pairQ x y p).Realize w ↔ Pair1 m a b d := by
  simp only [pairQ,exOne_realize,Formula.realize_inf,labelQ,mem_realize,hm, extend_fresh, existsLabels]
  constructor
  · rintro ⟨s,hs,t,ht,hd⟩
    exact ⟨s,t,(singleton_full m hm (extend w (.inl s)) (old x) fresh a s hx rfl).mp hs,
      (doubleton_full m hm (extend (extend w (.inl s)) (.inl t)) (old (old x)) (old (old y)) fresh a b t hx hy rfl).mp ht,
      (doubleton_full m hm (extend (extend w (.inl s)) (.inl t)) (old fresh) fresh (old (old p)) s t d rfl rfl hp).mp hd⟩
  · rintro ⟨s,t,hs,ht,hd⟩
    exact ⟨s,(singleton_full m hm (extend w (.inl s)) (old x) fresh a s hx rfl).mpr hs,t,
      (doubleton_full m hm (extend (extend w (.inl s)) (.inl t)) (old (old x)) (old (old y)) fresh a b t hx hy rfl).mpr ht,
      (doubleton_full m hm (extend (extend w (.inl s)) (.inl t)) (old fresh) fresh (old (old p)) s t d rfl rfl hp).mpr hd⟩

theorem triple_full (x y z p : α) (a b d t : X)
    (hx : w x = .inl a) (hy : w y = .inl b) (hz : w z = .inl d) (hp : w p = .inl t) :
    (tripleQ x y z p).Realize w ↔ Triple1 m a b d t := by
  simp only [tripleQ,exOne_realize,Formula.realize_inf,labelQ,mem_realize,hm, extend_fresh, existsLabels]
  constructor
  · rintro ⟨q,hq,ht⟩
    exact ⟨q,(pair_full m hm (extend w (.inl q)) (old y) (old z) fresh b d q hy hz rfl).mp hq,
      (pair_full m hm (extend w (.inl q)) (old x) fresh (old p) a q t hx rfl hp).mp ht⟩
  · rintro ⟨q,hq,ht⟩
    exact ⟨q,(pair_full m hm (extend w (.inl q)) (old y) (old z) fresh b d q hy hz rfl).mpr hq,
      (pair_full m hm (extend w (.inl q)) (old x) fresh (old p) a q t hx rfl hp).mpr ht⟩

theorem graph2_full (g x y : α) (s : Set X) (a b : X)
    (hg : w g = .inr s) (ha : w x = .inl a) (hb : w y = .inl b) :
    (graph2Q g x y).Realize w ↔ ∃ p, Pair1 m a b p ∧ p ∈ s := by
  simp only [graph2Q,exOne_realize,Formula.realize_inf,labelQ,mem_realize,hm, extend_fresh, existsLabels]
  constructor
  · rintro ⟨p,hp,hm'⟩
    exact ⟨p,(pair_full m hm (extend w (.inl p)) (old x) (old y) fresh a b p ha hb rfl).mp hp,by simpa [hg,reservoirMembership] using hm'⟩
  · rintro ⟨p,hp,hm'⟩
    exact ⟨p,(pair_full m hm (extend w (.inl p)) (old x) (old y) fresh a b p ha hb rfl).mpr hp,by simpa [hg,reservoirMembership] using hm'⟩

theorem graph3_full (g x y z : α) (s : Set X) (a b d : X)
    (hg : w g = .inr s) (ha : w x = .inl a) (hb : w y = .inl b) (hd : w z = .inl d) :
    (graph3Q g x y z).Realize w ↔ ∃ p, Triple1 m a b d p ∧ p ∈ s := by
  simp only [graph3Q,exOne_realize,Formula.realize_inf,labelQ,mem_realize,hm, extend_fresh, existsLabels]
  constructor
  · rintro ⟨p,hp,hm'⟩
    exact ⟨p,(triple_full m hm (extend w (.inl p)) (old x) (old y) (old z) fresh a b d p ha hb hd rfl).mp hp,by simpa [hg,reservoirMembership] using hm'⟩
  · rintro ⟨p,hp,hm'⟩
    exact ⟨p,(triple_full m hm (extend w (.inl p)) (old x) (old y) (old z) fresh a b d p ha hb hd rfl).mpr hp,by simpa [hg,reservoirMembership] using hm'⟩

theorem number_full (c x : α) (s : Set X) (hc : w c = .inr s) :
    (numberQ c x).Realize w ↔ ∃ a, a ∈ s ∧ (Sum.inl a : ReservoirDomain X) = w x := by
  cases hx : w x <;> simp [numberQ,labelQ,hm,hc,hx,reservoirMembership]

theorem subset_full (c x : α) (s : Set X) (hc : w c = .inr s) :
    (subsetQ c x).Realize w ↔ ∃ a : Set X, a ⊆ s ∧ (Sum.inr a : ReservoirDomain X) = w x := by
  cases hx : w x with
  | inl a => simp [subsetQ,labelQ,hm,hc,hx,reservoirMembership]
  | inr t =>
    have ht : (∀ y : ReservoirDomain X, reservoirMembership (m 1) 3 y y ∧
        reservoirMembership (m 1) 2 y (.inr t) → reservoirMembership (m 1) 2 y (.inr s)) ↔ t ⊆ s := by
      constructor
      · intro h a ha; exact h (.inl a) ⟨rfl,ha⟩
      · intro h y hy; cases y with
        | inl a => exact h hy.2
        | inr a => exact False.elim hy.1
    simpa [subsetQ,labelQ,hm,hc,hx,reservoirMembership] using ht

end Full

/-- A fixed, common tuple of arithmetic seed parameters. -/
def seedConstants {X : Type} {m : Membership X} (N : StandardNumerals m) : Fin 5 → ReservoirDomain X :=
  ![Sum.inr (ArithmeticSeed.numbers N),Sum.inl (N.label 0),Sum.inr (ArithmeticSeed.succGraph N),
    Sum.inr (ArithmeticSeed.addGraph N),Sum.inr (ArithmeticSeed.mulGraph N)]

def fullReading {X : Type} {m : Membership X} (N : StandardNumerals m)
    (finite : FirstFiniteSets m) [L.Structure (ReservoirDomain X)]
    (hm : membershipOf (ReservoirDomain X) = reservoirMembership (m 1)) :
    Reading (Y := ReservoirDomain X) (ArithmeticSeed.model N Set.univ) where
  num n := .inl (N.label n)
  sets s := .inr s.val
  num_inj := fun _ _ h => N.inj (Sum.inl.inj h)
  const := seedConstants N
  zero := rfl
  number := by
    intro α w c x hc
    rw [number_full m hm w c x _ hc]
    constructor
    · rintro ⟨a,⟨n,rfl⟩,h⟩; exact ⟨n,h⟩
    · rintro ⟨n,h⟩; exact ⟨N.label n,⟨n,rfl⟩,h⟩
  subset := by
    intro α w c x hc
    rw [subset_full m hm w c x _ hc]
    constructor
    · rintro ⟨a,ha,h⟩; exact ⟨⟨a,by trivial,ha⟩,h⟩
    · rintro ⟨a,h⟩; exact ⟨a.val,a.property.2,h⟩
  succ := by
    intro α w c x y a b hc hx hy
    rw [graph2_full m hm w c x y _ _ _ hc hx hy,ArithmeticSeed.succ_test N finite]
    constructor
    · rintro ⟨i,hi,hj⟩
      have e := N.inj hi
      subst i; exact N.inj hj
    · intro h; exact ⟨a,rfl,congrArg N.label h⟩
  add := by
    intro α w c x y z a b d hc hx hy hz
    rw [graph3_full m hm w c x y z _ _ _ _ hc hx hy hz,ArithmeticSeed.add_test N finite]
    constructor
    · rintro ⟨i,j,hi,hj,hk⟩
      have e := N.inj hi
      have f := N.inj hj
      subst i; subst j; exact N.inj hk
    · intro h; exact ⟨a,b,rfl,rfl,congrArg N.label h⟩
  mul := by
    intro α w c x y z a b d hc hx hy hz
    rw [graph3_full m hm w c x y z _ _ _ _ hc hx hy hz,ArithmeticSeed.mul_test N finite]
    constructor
    · rintro ⟨i,j,hi,hj,hk⟩
      have e := N.inj hi
      have f := N.inj hj
      subst i; subst j; exact N.inj hk
    · intro h; exact ⟨a,b,rfl,rfl,congrArg N.label h⟩
  mem := by intro a b; rw [hm]; rfl

section Hull
variable {X : Type} {m : Membership X} (N : StandardNumerals m)
variable [L.Structure (ReservoirDomain X)]
variable (H : L.ElementarySubstructure (ReservoirDomain X))
variable (hlabels : ∀ x : X, (Sum.inl x : ReservoirDomain X) ∈ H)
variable (hc : ∀ i, seedConstants N i ∈ H)
variable (finite : FirstFiniteSets m)
variable (hm : membershipOf (ReservoirDomain X) = reservoirMembership (m 1))
include hm

abbrev hullSets : Set (Set X) := {s | (Sum.inr s : ReservoirDomain X) ∈ H}

def hullReading : Reading (Y := ↥H) (ArithmeticSeed.model N (hullSets H)) where
  num n := ⟨.inl (N.label n),hlabels _⟩
  sets s := ⟨.inr s.val,s.property.1⟩
  num_inj := fun _ _ h => N.inj (Sum.inl.inj (congrArg Subtype.val h))
  const i := ⟨seedConstants N i,hc i⟩
  zero := Subtype.ext rfl
  number := by
    intro α w c x h
    let f : L.ElementaryEmbedding ↥H (ReservoirDomain X) := H.subtype
    have hf := (f.map_formula (numberQ c x) w).symm
    have he := (fullReading N finite hm).number α (f ∘ w) c x (congrArg Subtype.val h)
    rw [hf,he]
    constructor
    · rintro ⟨a,ha⟩; exact ⟨a,Subtype.ext ha⟩
    · rintro ⟨a,ha⟩; exact ⟨a,congrArg Subtype.val ha⟩
  subset := by
    intro α w c x h
    let f : L.ElementaryEmbedding ↥H (ReservoirDomain X) := H.subtype
    have hf := (f.map_formula (subsetQ c x) w).symm
    have he := (fullReading N finite hm).subset α (f ∘ w) c x (congrArg Subtype.val h)
    rw [hf,he]
    constructor
    · rintro ⟨a,ha⟩
      have hin : (Sum.inr a.val : ReservoirDomain X) ∈ H := by
        change Sum.inr a.val = (w x).val at ha
        rw [ha]; exact (w x).property
      exact ⟨⟨a.val,hin,a.property.2⟩,Subtype.ext ha⟩
    · rintro ⟨a,ha⟩; exact ⟨⟨a.val,by trivial,a.property.2⟩,congrArg Subtype.val ha⟩
  succ := by
    intro α w c x y a b h hx hy
    let f : L.ElementaryEmbedding ↥H (ReservoirDomain X) := H.subtype
    exact (f.map_formula (graph2Q c x y) w).symm.trans
      ((fullReading N finite hm).succ α (f ∘ w) c x y a b
        (congrArg Subtype.val h) (congrArg Subtype.val hx) (congrArg Subtype.val hy))
  add := by
    intro α w c x y z a b d h hx hy hz
    let f : L.ElementaryEmbedding ↥H (ReservoirDomain X) := H.subtype
    exact (f.map_formula (graph3Q c x y z) w).symm.trans
      ((fullReading N finite hm).add α (f ∘ w) c x y z a b d
        (congrArg Subtype.val h) (congrArg Subtype.val hx) (congrArg Subtype.val hy) (congrArg Subtype.val hz))
  mul := by
    intro α w c x y z a b d h hx hy hz
    let f : L.ElementaryEmbedding ↥H (ReservoirDomain X) := H.subtype
    exact (f.map_formula (graph3Q c x y z) w).symm.trans
      ((fullReading N finite hm).mul α (f ∘ w) c x y z a b d
        (congrArg Subtype.val h) (congrArg Subtype.val hx) (congrArg Subtype.val hy) (congrArg Subtype.val hz))
  mem := by
    intro a b
    let f : L.ElementaryEmbedding ↥H (ReservoirDomain X) := H.subtype
    let w : Bool → ↥H := fun i => if i then ⟨.inr b.val,b.property.1⟩ else ⟨.inl (N.label a),hlabels _⟩
    have he := (f.map_formula (atomMem 2 false true) w).symm
    rw [mem_realize, mem_realize] at he
    change membershipOf (↥H) 2 (w false) (w true) ↔
      membershipOf (ReservoirDomain X) 2 (w false).val (w true).val at he
    simpa [w,hm,reservoirMembership,ArithmeticSeed.model] using he

include hlabels hc finite in
/-- Full impredicative comprehension in the countable hull, from the
actual elementary embedding. No external powerset closure is assumed. -/
theorem hull_comprehension : Z2Comp (ArithmeticSeed.model N (hullSets H)) := by
  apply comprehension_of_elementary (hullReading N H hlabels hc finite hm)
    (fullReading N finite hm) H.subtype id
    (fun s => ⟨s.val,by trivial,s.property.2⟩)
  · intro i; rfl
  · intro n; rfl
  · intro s; rfl
  · exact (ArithmeticSeed.full_model_z2 N).2.2.2.1

end Hull

/-- All five arithmetic seed codes are retained by the hull. The empty
set is included separately for the nonempty set-sort requirement. -/
theorem ground_hull_z2 (S : FiniteStage 1) (R : GroundReservoir S)
    (hH : IsGroundHull S R) (N : StandardNumerals S.m)
    (hseed : ArithmeticSeed.seeds N ⊆ R.R) : Z2 (ArithmeticSeed.model N R.R) := by
  classical
  letI : L.Structure (ReservoirDomain S.A) := structureOf (reservoirMembership (S.m 1))
  obtain ⟨H,hlabels,hR⟩ := hH
  have hconst : ∀ i, seedConstants N i ∈ H := by
    intro i
    fin_cases i
    · exact (show ArithmeticSeed.numbers N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
    · exact hlabels _
    · exact (show ArithmeticSeed.succGraph N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
    · exact (show ArithmeticSeed.addGraph N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
    · exact (show ArithmeticSeed.mulGraph N ∈ hullSets H by change _ ∈ {s | Sum.inr s ∈ H}; rw [← hR]; apply hseed; simp [ArithmeticSeed.seeds])
  have hf : FirstFiniteSets S.m := by
    intro l
    exact S.finiteSets 1 le_rfl le_rfl {x | x ∈ l} ⟨l,fun _ h => h⟩
  have hC := hull_comprehension N H hlabels hconst hf (membership_structure (reservoirMembership (S.m 1)))
  have he : (∅ : Set S.A) ∈ R.R := hseed (by simp [ArithmeticSeed.seeds])
  refine ⟨ArithmeticSeed.nonempty N _ he,ArithmeticSeed.base N _,ArithmeticSeed.extensional N _,?_,ArithmeticSeed.induction N _⟩
  rw [hR]
  exact hC

/-- One array, with all its reserved composition tables AND arithmetic
reservoirs satisfying all Z₂ axioms. This remains a ground-stage theorem;
it does not claim the shifted MLEST frame already satisfies HasZ2. -/
theorem exists_ground_arrays_with_z2_reservoirs : ∃ (G : GroundArrayData) (N : StandardNumerals G.seed.m),
    (∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R) ∧
    ∀ k, Z2 (ArithmeticSeed.model (stageNumerals G.seed N k) (G.R k).R) := by
  obtain ⟨G,N,hN⟩ := exists_ground_arithmetic_arrays
  refine ⟨G,N,hN,?_⟩
  intro k
  exact ground_hull_z2 (groundStage G.seed k) (G.R k) (G.hulls k) (stageNumerals G.seed N k) (hN k)

end MLEST.Reference.ArithmeticReservoir
