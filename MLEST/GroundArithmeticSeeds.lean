import MLEST.AuxiliaryInduction
import MLEST.ArithmeticTransport
import MLEST.InternalFunctorAlgebra

/-! Reserve a STANDARD copy of the naturals in each ground stage, not
all of that stage's (possibly nonstandard) NatObj objects. This is prior
to the auxiliary ultrapower; no claim of external standardness is made
about the arithmetic in its shifted extension. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

structure StandardNumerals {A : Type} (m : Membership A) where
  label : Nat → A
  inj : Function.Injective label
  members : ∀ n x, m 1 x (label n) ↔ ∃ k, k < n ∧ label k = x

namespace StandardNumerals
variable {A B : Type} {m : Membership A} {m' : Membership B}
variable (N : StandardNumerals m)

theorem zero : Zero m (N.label 0) := by
  intro x hx
  obtain ⟨k,hk,_⟩ := (N.members 0 x).mp hx
  omega

theorem succ (n : Nat) : Succ m (N.label n) (N.label (n+1)) := by
  intro x
  rw [N.members,N.members]
  constructor
  · rintro ⟨k,hk,rfl⟩
    by_cases he : k = n
    · exact Or.inr (congrArg N.label he)
    · exact Or.inl ⟨k,by omega,rfl⟩
  · rintro (⟨k,hk,rfl⟩ | rfl)
    · exact ⟨k,by omega,rfl⟩
    · exact ⟨n,by omega,rfl⟩

theorem mem_label (i k : Nat) : m 1 (N.label i) (N.label k) ↔ i < k := by
  rw [N.members]
  constructor
  · rintro ⟨j,hj,he⟩
    exact N.inj he ▸ hj
  · intro h; exact ⟨i,h,rfl⟩

theorem trans (k : Nat) : Trans m (N.label k) := by
  intro x y hxy hy
  obtain ⟨j,hj,rfl⟩ := (N.members k y).mp hy
  obtain ⟨i,hi,rfl⟩ := (N.members j x).mp hxy
  exact (N.mem_label i k).mpr (lt_trans hi hj)

theorem ord (k : Nat) : Ord m (N.label k) := by
  refine ⟨N.trans k,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := (N.members k x).mp hx
    exact N.trans i
  · intro x hx hxx
    obtain ⟨i,_,rfl⟩ := (N.members k x).mp hx
    exact (Nat.lt_irrefl i) ((N.mem_label i i).mp hxx)
  · intro x y hx hy
    obtain ⟨i,_,rfl⟩ := (N.members k x).mp hx
    obtain ⟨j,_,rfl⟩ := (N.members k y).mp hy
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl ((N.mem_label i j).mpr h))
    · exact Or.inl (congrArg N.label h)
    · exact Or.inr (Or.inr ((N.mem_label j i).mpr h))
  · intro s hs hn
    classical
    have he : ∃ i, m 1 (N.label i) s := by
      obtain ⟨x,hx⟩ := hn
      obtain ⟨i,_,rfl⟩ := (N.members k x).mp (hs x hx)
      exact ⟨i,hx⟩
    let i := Nat.find he
    refine ⟨N.label i,Nat.find_spec he,?_⟩
    intro y hy hym
    obtain ⟨j,hj,rfl⟩ := (N.members i y).mp hym
    exact (not_lt_of_ge (Nat.find_min' he hy)) hj

theorem natural (k : Nat) : NatObj m (N.label k) := by
  have h : ∀ j, Zero m (N.label j) ∨ ∃ b, Succ m b (N.label j) := by
    intro j; cases j with
    | zero => exact Or.inl N.zero
    | succ j => exact Or.inr ⟨N.label j,N.succ j⟩
  refine ⟨N.ord k,h k,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := (N.members k x).mp hx
  exact h i

/-- A finite numeral extension is unchanged by elementary enlargement.
This proves the exact membership equation in the entire later carrier. -/
def along (C : Copy m m' 2) : StandardNumerals m' where
  label := C.f ∘ N.label
  inj := C.inj.comp N.inj
  members := by
    intro n y
    have hf : Covered (oldMap m 2 (N.label n)) := by
      refine ⟨(List.range n).map N.label,?_⟩
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (N.members n x).mp hx
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    change y ∈ oldMap m' 2 (C.f (N.label n)) ↔ _
    rw [C.finite_extension_stable _ hf]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (N.members n x).mp hx
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨N.label i,(N.mem_label i n).mpr hi,rfl⟩

end StandardNumerals

/-- Expose the numeral labels of the exact original finite/universal seed.
This repeats its constructor, leaving the verified seed file unchanged. -/
theorem exists_standard_seed : ∃ S : FiniteStage 1,
    FirstPowersets S.m ∧ Nonempty (StandardNumerals S.m) := by
  obtain ⟨f,hf⟩ := Base.rest_bij
  let S : FiniteStage 1 := {
    A := Base.B
    inhabited := ⟨Base.v⟩
    enum := Base.enumerationOfCountable Base.B
    m := FiniteUniversalSeed.m f
    ext1 := by
      intro a b h
      apply FiniteUniversalSeed.E_inj hf.1
      ext x
      exact h x
    levels := by intro n hn hle; omega
    finiteSets := by
      intro n hn hle s hs
      have he : n = 1 := by omega
      subst n
      obtain ⟨a,ha⟩ := FiniteUniversalSeed.E_finite_rep hf.2 s hs
      exact ⟨a,fun x => by change x ∈ FiniteUniversalSeed.E f a ↔ x ∈ s; rw [ha]⟩
    universal := ⟨Base.v,fun _ => trivial⟩
    induction := FiniteUniversalSeed.base_induction hf.1 }
  exact ⟨S,FiniteUniversalSeed.firstPowersets hf,
    ⟨⟨Base.numeral,Base.numeral_inj,fun _ _ => Iff.rfl⟩⟩⟩

def stageNumerals (S : FiniteStage 1) (N : StandardNumerals S.m) :
    (k : Nat) → StandardNumerals (groundStage S k).m
  | 0 => N
  | k+1 => (stageNumerals S N k).along (groundStep S k).copy

namespace ArithmeticSeed
variable {A : Type} {m : Membership A} (N : StandardNumerals m)

def numbers : Set A := Set.range N.label
def succGraph : Set A := {p | ∃ i, Pair1 m (N.label i) (N.label (i+1)) p}
def addGraph : Set A := {p | ∃ i j, Triple1 m (N.label i) (N.label j) (N.label (i+j)) p}
def mulGraph : Set A := {p | ∃ i j, Triple1 m (N.label i) (N.label j) (N.label (i*j)) p}

/-- Four exact seed sets and the empty set. No infinite first-membership
arithmetic graph is asserted to exist. -/
def seeds : Set (Set A) :=
  {numbers N,succGraph N,addGraph N,mulGraph N,∅}

theorem seeds_countable : (seeds N).Countable := by
  classical
  unfold seeds
  exact (((((Set.finite_singleton (∅ : Set A)).insert (mulGraph N)).insert
    (addGraph N)).insert (succGraph N)).insert (numbers N)).countable

theorem succ_test (finite : FirstFiniteSets m) (x y : A) :
    (∃ p, Pair1 m x y p ∧ p ∈ succGraph N) ↔
      ∃ i, N.label i = x ∧ N.label (i+1) = y := by
  constructor
  · rintro ⟨p,hp,i,hi⟩
    obtain ⟨hx,hy⟩ := pair_coordinates hi hp
    exact ⟨i,hx,hy⟩
  · rintro ⟨i,rfl,rfl⟩
    obtain ⟨p,hp⟩ := exists_pair finite (N.label i) (N.label (i+1))
    exact ⟨p,hp,i,hp⟩

theorem add_test (finite : FirstFiniteSets m) (x y z : A) :
    (∃ p, Triple1 m x y z p ∧ p ∈ addGraph N) ↔
      ∃ i j, N.label i = x ∧ N.label j = y ∧ N.label (i+j) = z := by
  constructor
  · rintro ⟨p,hp,i,j,hi⟩
    obtain ⟨hx,hy,hz⟩ := triple_coordinates hi hp
    exact ⟨i,j,hx,hy,hz⟩
  · rintro ⟨i,j,rfl,rfl,rfl⟩
    obtain ⟨p,hp⟩ := exists_triple finite (N.label i) (N.label j) (N.label (i+j))
    exact ⟨p,hp,i,j,hp⟩

theorem mul_test (finite : FirstFiniteSets m) (x y z : A) :
    (∃ p, Triple1 m x y z p ∧ p ∈ mulGraph N) ↔
      ∃ i j, N.label i = x ∧ N.label j = y ∧ N.label (i*j) = z := by
  constructor
  · rintro ⟨p,hp,i,j,hi⟩
    obtain ⟨hx,hy,hz⟩ := triple_coordinates hi hp
    exact ⟨i,j,hx,hy,hz⟩
  · rintro ⟨i,j,rfl,rfl,rfl⟩
    obtain ⟨p,hp⟩ := exists_triple finite (N.label i) (N.label j) (N.label (i*j))
    exact ⟨p,hp,i,j,hp⟩

abbrev AvailableSets (R : Set (Set A)) := {s : Set A // s ∈ R ∧ s ⊆ numbers N}

def model (R : Set (Set A)) : ArithModel Nat (AvailableSets N R) where
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  mem n s := N.label n ∈ s.val

theorem base (R : Set (Set A)) : ArithBase (model N R) := by
  exact standardArithmetic_Z2.2.1

theorem extensional (R : Set (Set A)) :
    ∀ s t : AvailableSets N R, (∀ n, (model N R).mem n s ↔ (model N R).mem n t) → s = t := by
  intro s t h
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    obtain ⟨n,rfl⟩ := s.property.2 hx
    exact (h n).mp hx
  · intro hx
    obtain ⟨n,rfl⟩ := t.property.2 hx
    exact (h n).mpr hx

/-- All arithmetic formulas, with arbitrary available-set parameters,
obey induction on this externally standard ground number domain. -/
theorem induction (R : Set (Set A)) : Z2Ind (model N R) := by
  intro p v w hz hs n
  exact Nat.rec hz (fun k hk => hs k hk) n

theorem nonempty (R : Set (Set A)) (h : (∅ : Set A) ∈ R) : Nonempty (AvailableSets N R) :=
  ⟨⟨∅,h,Set.empty_subset _⟩⟩

/-- Full external powerset reference model at a ground stage. This is
NOT a claim that its countable elementary reservoir is a full powerset. -/
theorem full_model_z2 : Z2 (model N Set.univ) := by
  refine ⟨nonempty N _ (by trivial),base N _,extensional N _,?_,induction N _⟩
  intro p v w
  let s : Set A := {x | ∃ n, N.label n = x ∧ p.eval (model N Set.univ) (put v 0 n) w}
  have hsub : s ⊆ numbers N := by
    rintro x ⟨n,hn,_⟩
    exact ⟨n,hn⟩
  refine ⟨⟨s,by trivial,hsub⟩,?_⟩
  intro n
  change (∃ i, N.label i = N.label n ∧ _) ↔ _
  constructor
  · rintro ⟨i,hi,hp⟩
    exact N.inj hi ▸ hp
  · intro hp; exact ⟨n,rfl,hp⟩

end ArithmeticSeed

/-- The same recursive array contains every mixed composition table and
all five arithmetic seeds at every stage. No new matching assumption. -/
theorem exists_ground_arithmetic_arrays : ∃ G : GroundArrayData,
    ∃ N : StandardNumerals G.seed.m,
      ∀ k, ArithmeticSeed.seeds (stageNumerals G.seed N k) ⊆ (G.R k).R := by
  obtain ⟨S,hP,⟨N⟩⟩ := exists_standard_seed
  let extra : (k : Nat) → Set (Set (groundStage S k).A) := fun k =>
    ArithmeticSeed.seeds (stageNumerals S N k)
  have he : ∀ k, (extra k).Countable := fun k => ArithmeticSeed.seeds_countable _
  let G : GroundArrayData := ⟨S,ground_powersets S hP,reservoirAt S extra he,
    all_ground_hulls S extra he,fun k i => (rowAt S extra he k).incoming i,
    all_ground_tables_reserved S extra he⟩
  refine ⟨G,N,?_⟩
  intro k
  change extra k ⊆ (reservoirAt S extra he k).R
  rw [rowAt_reservoir]
  exact (rowAt S extra he k).extraIn

end MLEST.Reference
