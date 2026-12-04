import MLEST.GroundStageChain
import MLEST.ReservoirMatching
import MLEST.ReservoirHull

/-! Ground-stage reservoir seeds and actual cross-stage assignment.
The infinitely many nondefinable choices are constructed by explicit
Cantor diagonalization, not supplied as additional cardinal hypotheses. -/
noncomputable section
namespace MLEST.Reference
open MLEST

variable {A : Type} [Countable A]

/-- The even-numbered labels diagonalize against the enumeration; a
single odd-numbered label distinguishes the members of the free family. -/
def freeSubset (m : Membership A) (u : Nat → A) (k : Nat) : Set A :=
  {x | (∃ n, u (2*n) = x ∧
    x ∉ (((definableEnumeration m 2).get n).map Subtype.val).getD ∅) ∨
    x = u (2*k+1)}

theorem freeSubset_not_def (m : Membership A) (u : Nat → A)
    (hu : Function.Injective u) (k : Nat) : freeSubset m u k ∉ DefFamily m 2 := by
  intro hd
  let s : {s : Set A // s ∈ DefFamily m 2} := ⟨freeSubset m u k,hd⟩
  obtain ⟨n,hn⟩ := (definableEnumeration m 2).covers s
  have hh : u (2*n) ∈ freeSubset m u k ↔ u (2*n) ∉ freeSubset m u k := by
    constructor
    · intro hx
      change (∃ i, u (2*i) = u (2*n) ∧
        u (2*n) ∉ (((definableEnumeration m 2).get i).map Subtype.val).getD ∅) ∨
        u (2*n) = u (2*k+1) at hx
      rcases hx with ⟨i,hi,hnm⟩ | he
      · have he : i = n := by have h := hu hi; omega
        subst i
        simpa [hn,s] using hnm
      · have h := hu he
        omega
    · intro hx
      left
      refine ⟨n,rfl,?_⟩
      simpa [hn,s] using hx
  by_cases h : u (2*n) ∈ freeSubset m u k
  · exact (hh.mp h) h
  · exact h (hh.mpr h)

theorem freeSubset_injective (m : Membership A) (u : Nat → A)
    (hu : Function.Injective u) : Function.Injective (freeSubset m u) := by
  intro i k he
  have hi : u (2*i+1) ∈ freeSubset m u i := Or.inr rfl
  rw [he] at hi
  change (∃ n, u (2*n) = u (2*i+1) ∧ _) ∨ u (2*i+1) = u (2*k+1) at hi
  rcases hi with ⟨n,hn,_⟩ | hk
  · have h := hu hn; omega
  · have h := hu hk; omega

/-- A countable seed includes all definable sets, the free subsets, and
any prescribed countable family of extra subsets (e.g. incoming tables). -/
def groundSeed (m : Membership A) (u : Nat → A) (extra : Set (Set A)) : Set (Set A) :=
  (DefFamily m 2 ∪ Set.range (freeSubset m u)) ∪ extra

theorem groundSeed_countable (m : Membership A) (u : Nat → A)
    (extra : Set (Set A)) (he : extra.Countable) : (groundSeed m u extra).Countable := by
  have hd : (DefFamily m 2).Countable := by
    change Countable {s : Set A // s ∈ DefFamily m 2}
    exact countable_of_enum (definableEnumeration m 2)
  exact (hd.union (Set.countable_range _)).union he

structure GroundReservoir (S : FiniteStage 1) where
  R : Set (Set S.A)
  countable : R.Countable
  allDef : DefFamily S.m 2 ⊆ R
  free : Nat → Set S.A
  freeInj : Function.Injective free
  freeIn : ∀ n, free n ∈ R
  freeNotDef : ∀ n, free n ∉ DefFamily S.m 2

/-- This is the matching interface only; the stronger elementary-hull
property is retained separately by exists_reservoir_hull. -/
theorem GroundReservoir.of_seed (S : FiniteStage 1) [Countable S.A]
    (u : Nat → S.A) (hu : Function.Injective u)
    (extra R : Set (Set S.A)) (hR : R.Countable)
    (hseed : groundSeed S.m u extra ⊆ R) : Nonempty (GroundReservoir S) := by
  refine ⟨⟨R,hR,?_,freeSubset S.m u,freeSubset_injective S.m u hu,?_,
    freeSubset_not_def S.m u hu⟩⟩
  · intro s hs
    exact hseed (Or.inl (Or.inl hs))
  · intro k
    exact hseed (Or.inl (Or.inr ⟨k,rfl⟩))

/-- Candidate witnesses satisfy EVERY old definition of a protected
subset; the choice of its defining formula does not affect matching. -/
def groundCandidate {S T : FiniteStage 1} (e : GroundLink S T)
    (y : T.A) (s : Set S.A) : Prop :=
  ∀ p : MLEST.Formula S.A, p.belowLevel 2 →
    (∀ x, p.sat S.m x ↔ x ∈ s) → (mapFormula e.copy.f p).sat T.m y

/-- Actual reserved cross-stage assignment from an elementary link and
a countable seeded reservoir. No fresh matching assumption remains. -/
theorem GroundReservoir.assign {S T : FiniteStage 1} [Countable S.A]
    (R : GroundReservoir S) (e : GroundLink S T) :
    Nonempty (ReservoirMatching.Result (oldMap S.m 2) e.copy.f R.R
      (fun s => s ∈ DefFamily S.m 2) (groundCandidate e)) := by
  classical
  letI : Countable T.A := countable_of_enum T.enum
  letI : Countable {s : Set S.A // s ∈ R.R} := R.countable.to_subtype
  letI : Countable (ReservoirMatching.Unassigned (oldMap S.m 2) R.R) :=
    Function.Injective.countable (f := fun s : ReservoirMatching.Unassigned (oldMap S.m 2) R.R =>
      (⟨s.val,s.property.1⟩ : {s : Set S.A // s ∈ R.R}))
      (fun _ _ h => Subtype.ext (congrArg (fun s : {s : Set S.A // s ∈ R.R} => s.val) h))
  have hold (a : S.A) : oldMap S.m 2 a ∈ DefFamily S.m 2 := old_def _ _ le_rfl a
  apply ReservoirMatching.build_reserved
  refine { oldInj := ?_
           incInj := e.copy.inj
           oldInR := fun a => R.allDef (hold a)
           freshLabels := ?_
           freshProtected := ?_
           freshUnprotected := ?_
           labelEnum := T.enum.restrict (fun y => y ∉ Set.range e.copy.f)
           setEnum := Base.enumerationOfCountable _ }
  · intro a b he
    apply S.ext1 a b
    intro x
    change x ∈ oldMap S.m 2 a ↔ x ∈ oldMap S.m 2 b
    rw [he]
  · let p : MLEST.Formula S.A := .eq (.var 0) (.var 0)
    have hp : p.belowLevel 2 := trivial
    have hi : ¬ Covered {x | p.sat S.m x} := by
      have he : {x | p.sat S.m x} = (Set.univ : Set S.A) := by
        ext x; simp [p,Formula.sat,Formula.eval,Term.eval]
      rw [he]
      exact core_not_covered le_rfl (coreOf S)
    intro l
    obtain ⟨y,hy,hn⟩ := e.fresh p hp hi l
    exact ⟨y,hy.1,hn⟩
  · intro s hs hd hnr l
    obtain ⟨p,hp,hdef⟩ := hd
    have hi : ¬ Covered {x | p.sat S.m x} := by
      intro hc
      have he : {x | p.sat S.m x} = s := Set.ext hdef
      rw [he] at hc
      obtain ⟨a,ha⟩ := S.finiteSets 1 le_rfl le_rfl s hc
      exact hnr a (Set.ext ha)
    obtain ⟨y,hy,hn⟩ := e.fresh p hp hi l
    refine ⟨y,⟨hy.1,?_⟩,hn⟩
    intro q hq hqdef
    exact (e.copy.lift_same_class p q hp hq (fun x => (hdef x).trans (hqdef x).symm) y).mp hy.2
  · let f : Nat → ReservoirMatching.Unassigned (oldMap S.m 2) R.R :=
      fun k => ⟨R.free k,R.freeIn k,fun a he => R.freeNotDef k (he ▸ hold a)⟩
    have hf : Function.Injective f := fun _ _ h => R.freeInj (congrArg Subtype.val h)
    intro l
    obtain ⟨k,_,_,hn⟩ := fresh_avoid_image hf Base.natFresh [] l
    exact ⟨f k,R.freeNotDef k,hn⟩

end MLEST.Reference
