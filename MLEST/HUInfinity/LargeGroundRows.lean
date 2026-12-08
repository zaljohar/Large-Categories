import MLEST.HUInfinity.LargeMatching
import MLEST.HUInfinity.LargeReservoir
import MLEST.GroundStageChain
import MLEST.GroundMixedTable

/-!
# Large reservoirs, cross-stage assignments, and exact incoming tables

All matching is constructed from cardinal fresh-witness supplies. A row
is built by constructing its incoming assignments first, computing the
exact frozen mixed-table predicate, and only then choosing its reservoir.
Thus no reservoir is assumed to contain a table depending on itself.
-/
noncomputable section
namespace MLEST.HUInfinity.LargeGroundRows
open MLEST.Reference MLEST.CompositionArithmetic
open FirstOrder FirstOrder.Language Cardinal Set Function

variable {X Y : Type}

def IsHull (m : Membership X) (R : Set (Set X)) : Prop :=
  letI : L.Structure (ReservoirDomain X) := structureOf (reservoirMembership (m 1))
  ∃ H : L.ElementarySubstructure (ReservoirDomain X),
    (∀ x : X, (Sum.inl x : ReservoirDomain X) ∈ H) ∧
    R = {s : Set X | (Sum.inr s : ReservoirDomain X) ∈ H}

structure Reservoir (m : Membership X) (κ : Cardinal.{0}) where
  R : Set (Set X)
  card : #R = κ
  hull : IsHull m R
  allDef : DefFamily m 2 ⊆ R
  free : X → Set X
  freeInj : Injective free
  freeIn : ∀ x, free x ∈ R
  freeNotDef : ∀ x, free x ∉ DefFamily m 2

theorem exists_reservoir (m : Membership X) (κ : Cardinal.{0})
    (hκ : aleph0 ≤ κ) (hX : #X = κ)
    (extra : Set (Set X)) (he : #extra ≤ κ) :
    ∃ R : Reservoir m κ, extra ⊆ R.R := by
  obtain ⟨H,hl,_,hd,he',hc,free,hfree,hfreeIn,hfreeNot⟩ :=
    exists_large_reservoir m 2 κ hκ hX extra he
  let R₀ : Set (Set X) := {s | (Sum.inr s : ReservoirDomain X) ∈ H}
  exact ⟨⟨R₀,hc,⟨H,hl,rfl⟩,hd,free,hfree,hfreeIn,hfreeNot⟩,he'⟩

/-- These supplies are furnished by the concrete elementary chain.
They concern ambient definable sets, not the requested model endpoint. -/
structure CardinalLink (m : Membership X) (n : Membership Y) (κ : Cardinal.{0}) where
  copy : Copy m n 2
  freshLabels : κ ≤ #{y : Y // y ∉ Set.range copy.f}
  fresh : ∀ p : MLEST.Formula X, p.belowLevel 2 →
    (∀ a, ¬ Rep m 1 a (p.sat m)) →
    κ ≤ #{y : Y // y ∉ Set.range copy.f ∧ (mapFormula copy.f p).sat n y}

def candidate {m : Membership X} {n : Membership Y} {κ : Cardinal.{0}}
    (e : CardinalLink m n κ) (y : Y) (s : Set X) : Prop :=
  ∀ p : MLEST.Formula X, p.belowLevel 2 →
    (∀ x, p.sat m x ↔ x ∈ s) → (mapFormula e.copy.f p).sat n y

abbrev Assignment {m : Membership X} {n : Membership Y} {κ : Cardinal.{0}}
    (e : CardinalLink m n κ) (R : Reservoir m κ) :=
  ReservoirMatching.Result (oldMap m 2) e.copy.f R.R
    (fun s => s ∈ DefFamily m 2) (candidate e)

theorem exists_assignment {m : Membership X} {n : Membership Y} {κ : Cardinal.{0}}
    (hX : #X = κ) (hY : #Y = κ) (hext : Ext m 1)
    (e : CardinalLink m n κ) (R : Reservoir m κ) : Nonempty (Assignment e R) := by
  classical
  let old := oldMap m 2
  let P : Set X → Prop := fun s => s ∈ DefFamily m 2
  have hold (a : X) : P (old a) := old_def m 2 le_rfl a
  apply LargeMatching.build_reserved
  refine { oldInj := ?_
           incInj := e.copy.inj
           oldInR := fun a => R.allDef (hold a)
           labels_le := (Cardinal.mk_subtype_le _).trans hY.le
           sets_le := ?_
           freshLabels := e.freshLabels
           freshProtected := ?_
           freshUnprotected := ?_ }
  · intro a b hab
    apply hext a b
    intro x
    exact Set.ext_iff.mp hab x
  · let f : ReservoirMatching.Unassigned old R.R → R.R :=
      fun s => ⟨s.val,s.property.1⟩
    have hf : Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun s : R.R => s.val) h)
    exact (Cardinal.mk_le_of_injective hf).trans R.card.le
  · intro s hs
    obtain ⟨p,hp,hdef⟩ := hs
    have hnr : ∀ a, ¬ Rep m 1 a (p.sat m) := by
      intro a ha
      apply s.property.2 a
      ext x
      exact (ha x).trans (hdef x)
    let Fresh := {y : Y // y ∉ Set.range e.copy.f ∧ (mapFormula e.copy.f p).sat n y}
    let f : Fresh → {a : ReservoirMatching.NewLabel e.copy.f // candidate e a.val s.val} :=
      fun y => ⟨⟨y.val,y.property.1⟩,fun q hq hqdef =>
        (e.copy.lift_same_class p q hp hq (fun x => (hdef x).trans (hqdef x).symm) y.val).mp
          y.property.2⟩
    have hf : Injective f := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun t : {a : ReservoirMatching.NewLabel e.copy.f // candidate e a.val s.val} =>
        t.val.val) h
    exact (e.fresh p hp hnr).trans (Cardinal.mk_le_of_injective hf)
  · let f : X → {s : ReservoirMatching.Unassigned old R.R // ¬ P s.val} :=
      fun x => ⟨⟨R.free x,R.freeIn x,fun a h => R.freeNotDef x (h ▸ hold a)⟩,
        R.freeNotDef x⟩
    have hf : Injective f := by
      intro x y h
      apply R.freeInj
      exact congrArg
        (fun s : {s : ReservoirMatching.Unassigned old R.R // ¬ P s.val} => s.val.val) h
    exact hX.symm.le.trans (Cardinal.mk_le_of_injective hf)

variable {I : Type} {κ : Cardinal.{0}}

/-- One actual completed row, at an arbitrary cardinal-sized family of
predecessor stages. Its table sets use the frozen StageTableData predicate. -/
structure CompletedRow (upper : Membership Y)
    (lowerType : I → Type) (lower : (i : I) → Membership (lowerType i))
    (links : (i : I) → CardinalLink (lower i) upper κ)
    (prior : (i : I) → Reservoir (lower i) κ) (extra : Set (Set Y)) where
  incoming : (i : I) → Assignment (links i) (prior i)
  reservoir : Reservoir upper κ
  tablesIn : ∀ i, (StageTableData.mk upper (lower i) (incoming i).b).mixedTable ∈ reservoir.R
  extraIn : extra ⊆ reservoir.R

/-- Every incoming assignment exists. All of its exact mixed composition
tables are inserted into the seed before the new reservoir is chosen. -/
theorem exists_completed_row (upper : Membership Y)
    (lowerType : I → Type) (lower : (i : I) → Membership (lowerType i))
    (links : (i : I) → CardinalLink (lower i) upper κ)
    (prior : (i : I) → Reservoir (lower i) κ)
    (hκ : aleph0 ≤ κ) (hI : #I ≤ κ) (hY : #Y = κ)
    (hlower : ∀ i, #(lowerType i) = κ) (hext : ∀ i, Ext (lower i) 1)
    (extra : Set (Set Y)) (he : #extra ≤ κ) :
    Nonempty (CompletedRow upper lowerType lower links prior extra) := by
  classical
  let b : (i : I) → Assignment (links i) (prior i) :=
    fun i => Classical.choice (exists_assignment (hlower i) hY (hext i) (links i) (prior i))
  let tables : Set (Set Y) := Set.range
    (fun i => (StageTableData.mk upper (lower i) (b i).b).mixedTable)
  have ht : #tables ≤ κ := Cardinal.mk_range_le.trans hI
  have hs : #(tables ∪ extra : Set (Set Y)) ≤ κ :=
    (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hκ ht he)
  obtain ⟨R,hR⟩ := exists_reservoir upper κ hκ hY (tables ∪ extra) hs
  exact ⟨⟨b,R,fun i => hR (Or.inl ⟨i,rfl⟩),fun _ h => hR (Or.inr h)⟩⟩

end MLEST.HUInfinity.LargeGroundRows
