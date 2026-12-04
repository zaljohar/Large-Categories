import MLEST.GroundReservoirMatching
import MLEST.GroundMixedTable

/-! Ground arrays: all prior-pair reservations are computed BEFORE the
current reservoir is chosen. This removes the circularity that would arise
if the mixed composition table required its own reservoir in advance.
The arithmetic seed sets can be passed as `extra`; their correctness and
auxiliary-language transfer are not asserted by the recursion. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language
open MLEST.CompositionArithmetic

/-- Retain a genuine elementary hull, rather than just a countable pool. -/
def IsGroundHull (S : FiniteStage 1) (R : GroundReservoir S) : Prop :=
  letI : L.Structure (ReservoirDomain S.A) := structureOf (reservoirMembership (S.m 1))
  ∃ H : L.ElementarySubstructure (ReservoirDomain S.A),
    (∀ x : S.A, (Sum.inl x : ReservoirDomain S.A) ∈ H) ∧
    R.R = {s : Set S.A | (Sum.inr s : ReservoirDomain S.A) ∈ H}

theorem exists_seeded_ground_reservoir (S : FiniteStage 1)
    (extra : Set (Set S.A)) (he : extra.Countable) :
    ∃ R : GroundReservoir S, IsGroundHull S R ∧ extra ⊆ R.R := by
  classical
  letI : Countable S.A := countable_of_enum S.enum
  letI : Infinite S.A := finite_not_covered_infinite (core_not_covered le_rfl (coreOf S))
  let u : Nat → S.A := Infinite.natEmbedding S.A
  have hu : Function.Injective u := (Infinite.natEmbedding S.A).injective
  let seed := groundSeed S.m u extra
  have hs : seed.Countable := groundSeed_countable S.m u extra he
  letI : L.Structure (ReservoirDomain S.A) := structureOf (reservoirMembership (S.m 1))
  obtain ⟨H,hlabel,hseed,hcount⟩ := exists_reservoir_hull (S.m 1) seed hs
  let R₀ : Set (Set S.A) := {s | (Sum.inr s : ReservoirDomain S.A) ∈ H}
  have hsub : seed ⊆ R₀ := fun s h => hseed s h
  -- Build directly so that the reservoir is definitionally R₀.
  let R : GroundReservoir S := {
    R := R₀
    countable := hcount
    allDef := fun _ h => hsub (Or.inl (Or.inl h))
    free := freeSubset S.m u
    freeInj := freeSubset_injective S.m u hu
    freeIn := fun n => hsub (Or.inl (Or.inr ⟨n,rfl⟩))
    freeNotDef := freeSubset_not_def S.m u hu }
  exact ⟨R,⟨H,hlabel,rfl⟩,fun _ h => hsub (Or.inr h)⟩

/-- Use one chosen canonical elementary path for each ordered pair of
stages. The coherence of these paths as literal inclusions into a single
auxiliary label sort still needs to be encoded. -/
noncomputable def pathBetween (S : FiniteStage 1) (i k : Nat) (h : i < k) :
    GroundLink (groundStage S i) (groundStage S k) :=
  have he : i + (k - i - 1) + 1 = k := by omega
  he ▸ groundPath S i (k - i - 1)

abbrev PairAssignment (S : FiniteStage 1) (k : Nat) (i : Fin k)
    (R : GroundReservoir (groundStage S i.val)) :=
  ReservoirMatching.Result (oldMap (groundStage S i.val).m 2)
    (pathBetween S i.val k i.isLt).copy.f R.R
    (fun s => s ∈ DefFamily (groundStage S i.val).m 2)
    (groundCandidate (pathBetween S i.val k i.isLt))

noncomputable def choosePairAssignment (S : FiniteStage 1) (k : Nat) (i : Fin k)
    (R : GroundReservoir (groundStage S i.val)) : PairAssignment S k i R := by
  letI : Countable (groundStage S i.val).A := countable_of_enum (groundStage S i.val).enum
  exact Classical.choice (R.assign (pathBetween S i.val k i.isLt))

def incomingTable (S : FiniteStage 1) (k : Nat) (i : Fin k)
    {R : GroundReservoir (groundStage S i.val)} (b : PairAssignment S k i R) :
    Set (groundStage S k).A :=
  (StageTableData.mk (groundStage S k).m (groundStage S i.val).m b.b).mixedTable

structure CompletedRow (S : FiniteStage 1) (k : Nat)
    (prior : (i : Fin k) → GroundReservoir (groundStage S i.val))
    (extra : Set (Set (groundStage S k).A)) where
  incoming : (i : Fin k) → PairAssignment S k i (prior i)
  reservoir : GroundReservoir (groundStage S k)
  hull : IsGroundHull (groundStage S k) reservoir
  tablesIn : ∀ i, incomingTable S k i (incoming i) ∈ reservoir.R
  extraIn : extra ⊆ reservoir.R

/-- This is the actual row-extension theorem: every incoming assignment
exists, and the later reservoir contains every resulting mixed table. -/
theorem exists_completed_row (S : FiniteStage 1) (k : Nat)
    (prior : (i : Fin k) → GroundReservoir (groundStage S i.val))
    (extra : Set (Set (groundStage S k).A)) (he : extra.Countable) :
    Nonempty (CompletedRow S k prior extra) := by
  classical
  let b : (i : Fin k) → PairAssignment S k i (prior i) :=
    fun i => choosePairAssignment S k i (prior i)
  let tables := Set.range (fun i : Fin k => incomingTable S k i (b i))
  have hc : (tables ∪ extra).Countable := (Set.countable_range _).union he
  obtain ⟨R,hH,hsub⟩ := exists_seeded_ground_reservoir (groundStage S k) (tables ∪ extra) hc
  exact ⟨⟨b,R,hH,fun i => hsub (Or.inl ⟨i,rfl⟩),fun _ h => hsub (Or.inr h)⟩⟩

/-- A single recursive family of reservoirs, using all earlier reservoirs
in the current row. `extra` can carry prescribed arithmetic sets. -/
noncomputable def reservoirAt (S : FiniteStage 1)
    (extra : (k : Nat) → Set (Set (groundStage S k).A))
    (he : ∀ k, (extra k).Countable) (k : Nat) : GroundReservoir (groundStage S k) :=
  (Classical.choice (exists_completed_row S k
    (fun i => reservoirAt S extra he i.val) (extra k) (he k))).reservoir
termination_by k
decreasing_by exact i.isLt

noncomputable def rowAt (S : FiniteStage 1)
    (extra : (k : Nat) → Set (Set (groundStage S k).A))
    (he : ∀ k, (extra k).Countable) (k : Nat) :
    CompletedRow S k (fun i => reservoirAt S extra he i.val) (extra k) :=
  Classical.choice (exists_completed_row S k (fun i => reservoirAt S extra he i.val) (extra k) (he k))

theorem rowAt_reservoir (S : FiniteStage 1)
    (extra : (k : Nat) → Set (Set (groundStage S k).A))
    (he : ∀ k, (extra k).Countable) (k : Nat) :
    reservoirAt S extra he k = (rowAt S extra he k).reservoir := by
  rw [reservoirAt] <;> rfl

/-- All the mixed tables are simultaneously reserved in the ground arrays.
No shift exists at this point. -/
theorem all_ground_tables_reserved (S : FiniteStage 1)
    (extra : (k : Nat) → Set (Set (groundStage S k).A))
    (he : ∀ k, (extra k).Countable) (k : Nat) (i : Fin k) :
    incomingTable S k i ((rowAt S extra he k).incoming i) ∈
      (reservoirAt S extra he k).R := by
  rw [rowAt_reservoir]
  exact (rowAt S extra he k).tablesIn i

theorem all_ground_hulls (S : FiniteStage 1)
    (extra : (k : Nat) → Set (Set (groundStage S k).A))
    (he : ∀ k, (extra k).Countable) (k : Nat) :
    IsGroundHull (groundStage S k) (reservoirAt S extra he k) := by
  rw [rowAt_reservoir]
  exact (rowAt S extra he k).hull

/-- Concrete ground composition arrays, from the finite/universal seed.
The array data, incoming reservations and reservoir hulls exist together.
This intermediate theorem does NOT provide an auxiliary shift or Z2. -/
theorem exists_ground_composition_arrays :
    ∃ S : FiniteStage 1,
      (∀ k, FirstPowersets (groundStage S k).m) ∧
      ∃ R : (k : Nat) → GroundReservoir (groundStage S k),
        (∀ k, IsGroundHull (groundStage S k) (R k)) ∧
        ∃ b : (k : Nat) → (i : Fin k) → PairAssignment S k i (R i.val),
          ∀ k i, incomingTable S k i (b k i) ∈ (R k).R := by
  obtain ⟨S,hp⟩ := FiniteUniversalSeed.seed_exists
  let extra : (k : Nat) → Set (Set (groundStage S k).A) := fun _ => ∅
  have he : ∀ k, (extra k).Countable := by intro k; simp [extra]
  refine ⟨S,ground_powersets S hp,reservoirAt S extra he,all_ground_hulls S extra he,?_⟩
  exact ⟨fun k i => (rowAt S extra he k).incoming i,all_ground_tables_reserved S extra he⟩

end MLEST.Reference
