import MLEST.GroundArithmeticSeeds
import MLEST.InternalPairLabels
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Ground arithmetic for the ORIGINAL FirstSum/FirstProduct definitions.
No identification of the full NatObj domain with standard numerals is made
outside the finite/universal seed. All finite graphs below live at level 1. -/
noncomputable section
namespace MLEST.CompositionArithmetic.FirstFiniteArithmetic
open InternalCat
variable {A : Type} {m : Membership A}

/-- A represented bijection, including its exact-domain and exact-codomain
conditions, gives an actual equivalence of the two membership subtypes. -/
def equivalenceOfGraph {P Q : A → Prop} {g : A}
    (h : FirstBijection m g P Q) : {x // P x} ≃ {y // Q y} := by
  classical
  let f : {x // P x} → {y // Q y} := fun x =>
    ⟨Classical.choose (h.2.1 x.val x.property),
      (Classical.choose_spec (h.2.1 x.val x.property)).1.1⟩
  have hf (x : {x // P x}) : FirstGraph2 m g x.val (f x).val :=
    (Classical.choose_spec (h.2.1 x.val x.property)).1.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x x' he
    obtain ⟨a,_,ha⟩ := h.2.2 (f x).val (f x).property
    have h1 := ha x.val ⟨x.property,hf x⟩
    have h2 := ha x'.val ⟨x'.property,by rw [he]; exact hf x'⟩
    exact Subtype.ext (h1.trans h2.symm)
  · intro y
    obtain ⟨x,hx,_⟩ := h.2.2 y.val y.property
    let a : {x // P x} := ⟨x,hx.1⟩
    refine ⟨a,Subtype.ext ?_⟩
    exact ((Classical.choose_spec (h.2.1 x hx.1)).2 y.val ⟨y.property,hx.2⟩).symm

/-- Conversely, on a finite domain, the exact graph of an equivalence is
represented by a first finite set. This uses no first comprehension. -/
theorem graphOfEquivalence (ext : Ext m 1) (finite : FirstFiniteSets m)
    {P Q : A → Prop} [Fintype {x // P x}]
    (e : {x // P x} ≃ {y // Q y}) : ∃ g, FirstBijection m g P Q := by
  classical
  let code : {x // P x} → A := fun x => pairLabel finite x.val (e x).val
  let l := (Finset.univ : Finset {x // P x}).toList.map code
  obtain ⟨g,hg⟩ := finite l
  have reads (p : A) : m 1 p g ↔ ∃ x : {x // P x}, code x = p := by
    rw [hg p]
    constructor
    · intro h
      obtain ⟨x,_,hx⟩ := List.mem_map.mp h
      exact ⟨x,hx⟩
    · rintro ⟨x,rfl⟩
      exact List.mem_map.mpr ⟨x,by simp,rfl⟩
  have graph (x y : A) : FirstGraph2 m g x y ↔
      ∃ a : {x // P x}, a.val = x ∧ (e a).val = y := by
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨a,ha⟩ := (reads p).mp hm
      have hc : Pair1 m a.val (e a).val p := ha ▸ pairLabel_spec finite a.val (e a).val
      exact ⟨a,pair_coordinates hc hp⟩
    · rintro ⟨a,rfl,rfl⟩
      exact ⟨code a,pairLabel_spec finite _ _,(reads _).mpr ⟨a,rfl⟩⟩
  refine ⟨g,?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,rfl⟩ := (reads p).mp hp
    exact ⟨a.val,(e a).val,pairLabel_spec finite _ _,a.property,(e a).property⟩
  · intro x hx
    let a : {x // P x} := ⟨x,hx⟩
    refine ⟨(e a).val,⟨(e a).property,(graph _ _).mpr ⟨a,rfl,rfl⟩⟩,?_⟩
    intro y hy
    obtain ⟨b,hb,he⟩ := (graph x y).mp hy.2
    have hab : b = a := Subtype.ext hb
    rw [hab] at he
    exact he.symm
  · intro y hy
    let b : {y // Q y} := ⟨y,hy⟩
    let a := e.symm b
    have he : e a = b := e.apply_symm_apply b
    refine ⟨a.val,⟨a.property,(graph _ _).mpr ⟨a,rfl,congrArg Subtype.val he⟩⟩,?_⟩
    intro x hx
    obtain ⟨c,hc,hcy⟩ := (graph x y).mp hx.2
    have hcb : e c = b := Subtype.ext hcy
    have hca : c = a := e.injective (hcb.trans he.symm)
    exact hc.symm.trans (congrArg Subtype.val hca)

end MLEST.CompositionArithmetic.FirstFiniteArithmetic

namespace MLEST.Reference.StandardNumerals
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.CompositionArithmetic.FirstFiniteArithmetic
variable {A : Type} {m : Membership A} (N : StandardNumerals m)

/-- The first members of each standard numeral have the exact finite cardinality. -/
def memberEquiv (n : Nat) : Fin n ≃ {x // m 1 x (N.label n)} :=
  Equiv.ofBijective (fun i => ⟨N.label i.val,(N.mem_label i.val n).mpr i.isLt⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (N.inj (congrArg Subtype.val h))
    · intro x
      obtain ⟨i,hi,he⟩ := (N.members n x.val).mp x.property
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩)

def sumPredicate (a b : Nat) (t : A) : Prop :=
  (∃ x, m 1 x (N.label a) ∧ Pair1 m (N.label 0) x t) ∨
  (∃ y, m 1 y (N.label b) ∧ Pair1 m (N.label 1) y t)

def productPredicate (a b : Nat) (t : A) : Prop :=
  ∃ x y, m 1 x (N.label a) ∧ m 1 y (N.label b) ∧ Pair1 m x y t

/-- A tagged disjoint union, even when the underlying member sets overlap. -/
def sumEquiv (ext : Ext m 1) (finite : FirstFiniteSets m) (a b : Nat) :
    (Fin a ⊕ Fin b) ≃ {t // N.sumPredicate a b t} := by
  classical
  let f : Fin a ⊕ Fin b → {t // N.sumPredicate a b t} := fun q =>
    match q with
    | .inl i => ⟨pairLabel finite (N.label 0) (N.label i.val),
        Or.inl ⟨N.label i.val,(N.mem_label i.val a).mpr i.isLt,pairLabel_spec finite _ _⟩⟩
    | .inr j => ⟨pairLabel finite (N.label 1) (N.label j.val),
        Or.inr ⟨N.label j.val,(N.mem_label j.val b).mpr j.isLt,pairLabel_spec finite _ _⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hh := pairLabel_inj finite (congrArg (fun t : {t // N.sumPredicate a b t} => t.val) h)
        exact congrArg Sum.inl (Fin.ext (N.inj hh.2))
      | inr j =>
        have hh := pairLabel_inj finite (congrArg (fun t : {t // N.sumPredicate a b t} => t.val) h)
        exact False.elim (by have h01 := N.inj hh.1; omega)
    | inr i =>
      cases j with
      | inl j =>
        have hh := pairLabel_inj finite (congrArg (fun t : {t // N.sumPredicate a b t} => t.val) h)
        exact False.elim (by have h10 := N.inj hh.1; omega)
      | inr j =>
        have hh := pairLabel_inj finite (congrArg (fun t : {t // N.sumPredicate a b t} => t.val) h)
        exact congrArg Sum.inr (Fin.ext (N.inj hh.2))
  · intro t
    rcases t.property with ⟨x,hx,hp⟩ | ⟨y,hy,hp⟩
    · obtain ⟨i,hi,rfl⟩ := (N.members a x).mp hx
      exact ⟨Sum.inl ⟨i,hi⟩,Subtype.ext (pairLabel_eq ext finite hp).symm⟩
    · obtain ⟨j,hj,rfl⟩ := (N.members b y).mp hy
      exact ⟨Sum.inr ⟨j,hj⟩,Subtype.ext (pairLabel_eq ext finite hp).symm⟩

def productEquiv (ext : Ext m 1) (finite : FirstFiniteSets m) (a b : Nat) :
    (Fin a × Fin b) ≃ {t // N.productPredicate a b t} := by
  classical
  let f : Fin a × Fin b → {t // N.productPredicate a b t} := fun q =>
    ⟨pairLabel finite (N.label q.1.val) (N.label q.2.val),
      ⟨N.label q.1.val,N.label q.2.val,(N.mem_label q.1.val a).mpr q.1.isLt,
        (N.mem_label q.2.val b).mpr q.2.isLt,pairLabel_spec finite _ _⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    have hh := pairLabel_inj finite (congrArg (fun t : {t // N.productPredicate a b t} => t.val) h)
    exact Prod.ext (Fin.ext (N.inj hh.1)) (Fin.ext (N.inj hh.2))
  · intro t
    obtain ⟨x,y,hx,hy,hp⟩ := t.property
    obtain ⟨i,hi,rfl⟩ := (N.members a x).mp hx
    obtain ⟨j,hj,rfl⟩ := (N.members b y).mp hy
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),Subtype.ext (pairLabel_eq ext finite hp).symm⟩

theorem sum_exact (ext : Ext m 1) (finite : FirstFiniteSets m) (a b c : Nat) :
    FirstSum m (N.label a) (N.label b) (N.label c) ↔ a+b=c := by
  classical
  let d := N.memberEquiv c
  let t := N.sumEquiv ext finite a b
  letI : Fintype {x // m 1 x (N.label c)} := Fintype.ofEquiv (Fin c) d
  constructor
  · rintro ⟨z,o,g,hz,ho,hg⟩
    have hz' : z = N.label 0 := ext z _ fun x => iff_of_false (hz x) (N.zero x)
    subst z
    have ho' : o = N.label 1 := ext o _ fun x => (ho x).trans ((N.succ 0 x).symm)
    subst o
    let e := (d.trans (equivalenceOfGraph hg)).trans t.symm
    have hcard := Fintype.card_congr e
    simpa using hcard.symm
  · intro h
    let e : Fin c ≃ Fin a ⊕ Fin b := Fintype.equivOfCardEq (by simp [← h])
    obtain ⟨g,hg⟩ := graphOfEquivalence ext finite (d.symm.trans (e.trans t))
    exact ⟨N.label 0,N.label 1,g,N.zero,N.succ 0,hg⟩

theorem product_exact (ext : Ext m 1) (finite : FirstFiniteSets m) (a b c : Nat) :
    FirstProduct m (N.label a) (N.label b) (N.label c) ↔ a*b=c := by
  classical
  let d := N.memberEquiv c
  let t := N.productEquiv ext finite a b
  letI : Fintype {x // m 1 x (N.label c)} := Fintype.ofEquiv (Fin c) d
  constructor
  · rintro ⟨g,hg⟩
    let e := (d.trans (equivalenceOfGraph hg)).trans t.symm
    have hcard := Fintype.card_congr e
    simpa using hcard.symm
  · intro h
    let e : Fin c ≃ Fin a × Fin b := Fintype.equivOfCardEq (by simp [← h])
    obtain ⟨g,hg⟩ := graphOfEquivalence ext finite (d.symm.trans (e.trans t))
    exact ⟨g,hg⟩

/-- This equivalence is available only when every natural is a standard
numeral. Do not apply it to elementary extensions without a proof. -/
def allNumbersEquiv (complete : ∀ a, NatObj m a → ∃ k, N.label k = a) :
    Nat ≃ FirstNumSort m :=
  Equiv.ofBijective (fun n => ⟨N.label n,N.natural n⟩) (by
    constructor
    · intro x y h; exact N.inj (congrArg Subtype.val h)
    · intro a
      obtain ⟨k,hk⟩ := complete a.val a.property
      exact ⟨k,Subtype.ext hk⟩)

/-- The full original first-natural domain of the standard seed satisfies
PA, with the specified cardinal addition and multiplication, not newly
postulated arithmetic graphs. -/
theorem firstPA_of_complete (ext : Ext m 1) (finite : FirstFiniteSets m)
    (complete : ∀ a, NatObj m a → ∃ k, N.label k = a) : HasFirstPA m := by
  classical
  let e := N.allNumbersEquiv complete
  let C : FirstArithmetic m := {
    zero := e 0
    succ := fun a => e (e.symm a + 1)
    add := fun a b => e (e.symm a + e.symm b)
    mul := fun a b => e (e.symm a * e.symm b)
    zeroExact := N.zero
    succExact := by
      intro a b
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      constructor
      · intro h
        have h' : N.label (i+1) = N.label j := ext _ _ fun x => (N.succ i x).trans (h x).symm
        simpa using congrArg e (N.inj h')
      · intro h
        have h' : i+1=j := e.injective (by simpa using h)
        rw [← h']; exact N.succ i
    addExact := by
      intro a b c
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      obtain ⟨k,rfl⟩ := e.surjective c
      change FirstSum m (N.label i) (N.label j) (N.label k) ↔ e (e.symm (e i)+e.symm (e j))=e k
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact (N.sum_exact ext finite i j k).trans ⟨congrArg e, fun h => e.injective h⟩
    mulExact := by
      intro a b c
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      obtain ⟨k,rfl⟩ := e.surjective c
      change FirstProduct m (N.label i) (N.label j) (N.label k) ↔ e (e.symm (e i)*e.symm (e j))=e k
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact (N.product_exact ext finite i j k).trans ⟨congrArg e, fun h => e.injective h⟩ }
  let M : ArithModel Nat Unit := ⟨0,Nat.succ,Nat.add,Nat.mul,fun _ _ => False⟩
  let iso : ArithIso C.asModel M := {
    num := e.symm
    sets := Equiv.refl Unit
    zero := e.symm_apply_apply 0
    succ := fun n => e.symm_apply_apply (e.symm n+1)
    add := fun n k => e.symm_apply_apply _
    mul := fun n k => e.symm_apply_apply _
    mem := fun _ _ => Iff.rfl }
  have hb : ArithBase M := standardArithmetic_Z2.2.1
  have hi : Z2Ind M := by
    intro p v w hz hs n
    exact Nat.rec hz (fun k hk => hs k hk) n
  exact ⟨C,iso.base_of_iso hb,iso.ind_of_iso hi⟩

end MLEST.Reference.StandardNumerals

namespace MLEST.FiniteUniversalSeed
open MLEST.CompositionArithmetic MLEST.Reference

theorem seed_firstPA {f : Nat → Base.Rest} (hf : Function.Bijective f) : HasFirstPA (m f) := by
  let N : StandardNumerals (m f) := ⟨Base.numeral,Base.numeral_inj,fun _ _ => Iff.rfl⟩
  apply N.firstPA_of_complete
  · intro a b h
    apply E_inj hf.1
    ext x
    exact h x
  · intro l
    obtain ⟨a,ha⟩ := E_finite_rep hf.2 {x | x ∈ l} ⟨l,fun _ h => h⟩
    exact ⟨a,fun x => by change x ∈ E f a ↔ x ∈ l; rw [ha]; rfl⟩
  · intro a ha
    exact nat_complete hf.1 ha

end MLEST.FiniteUniversalSeed
