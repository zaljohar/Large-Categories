import MLEST.FirstFiniteArithmetic
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

/-! A concrete rank-bounded first-membership structure.

The carrier is a small copy of `V_ beta`.  The labels `(omega + n)` are
shifted forward once to free the label `omega` for the universal extension.
All other ordinary set extensions are retained.  No existence of a model,
elementary chain, reservoir, or shifted diagram is assumed here.
-/
noncomputable section
namespace MLEST.HUInfinity.LargeSeed

open Ordinal Cardinal
open MLEST.Reference MLEST.CompositionArithmetic

def chain (n : Nat) : ZFSet.{0} := (Ordinal.omega0 + n).toZFSet

theorem chain_injective : Function.Injective chain := by
  intro n k h
  have h' := Ordinal.toZFSet_injective h
  exact_mod_cast (add_left_cancel h' : (n : Ordinal) = k)

@[simp] theorem chain_rank (n : Nat) : (chain n).rank = Ordinal.omega0 + n := by
  simp [chain]

def bump (a : ZFSet.{0}) : ZFSet.{0} :=
  by
    classical
    exact if h : a ∈ Set.range chain then chain (h.choose + 1) else a

@[simp] theorem bump_chain (n : Nat) : bump (chain n) = chain (n + 1) := by
  have h : chain n ∈ Set.range chain := ⟨n,rfl⟩
  have he : h.choose = n := chain_injective h.choose_spec
  simp only [bump, dite_eq_left h, he]

theorem bump_off_chain (a : ZFSet.{0}) (h : a ∉ Set.range chain) : bump a = a := by
  simp only [bump, dite_eq_right h]

theorem bump_injective : Function.Injective bump := by
  intro a b h
  by_cases ha : a ∈ Set.range chain
  · obtain ⟨n,rfl⟩ := ha
    by_cases hb : b ∈ Set.range chain
    · obtain ⟨k,rfl⟩ := hb
      simp only [bump_chain] at h
      have hk := chain_injective h
      exact congrArg chain (Nat.add_right_cancel hk)
    · rw [bump_chain,bump_off_chain b hb] at h
      exact False.elim (hb ⟨n+1,h⟩)
  · by_cases hb : b ∈ Set.range chain
    · obtain ⟨k,rfl⟩ := hb
      rw [bump_off_chain a ha,bump_chain] at h
      exact False.elim (ha ⟨k+1,h.symm⟩)
    · simpa only [bump_off_chain a ha,bump_off_chain b hb] using h

theorem bump_ne_head (a : ZFSet.{0}) : bump a ≠ chain 0 := by
  by_cases ha : a ∈ Set.range chain
  · obtain ⟨n,rfl⟩ := ha
    rw [bump_chain]
    intro h
    have := chain_injective h
    omega
  · rw [bump_off_chain a ha]
    intro h
    exact ha ⟨0,h.symm⟩

theorem mem_range_bump_iff (a : ZFSet.{0}) : a ∈ Set.range bump ↔ a ≠ chain 0 := by
  constructor
  · rintro ⟨b,rfl⟩
    exact bump_ne_head b
  · intro h
    by_cases ha : a ∈ Set.range chain
    · obtain ⟨n,rfl⟩ := ha
      cases n with
      | zero => exact (h rfl).elim
      | succ n => exact ⟨chain n,bump_chain n⟩
    · exact ⟨a,bump_off_chain a ha⟩

theorem rank_le_bump (a : ZFSet.{0}) : a.rank ≤ (bump a).rank := by
  by_cases ha : a ∈ Set.range chain
  · obtain ⟨n,rfl⟩ := ha
    rw [bump_chain,chain_rank,chain_rank]
    gcongr
    exact Nat.le_add_right n 1
  · rw [bump_off_chain a ha]

theorem rank_bump_le (a : ZFSet.{0}) : (bump a).rank ≤ a.rank + 1 := by
  by_cases ha : a ∈ Set.range chain
  · obtain ⟨n,rfl⟩ := ha
    simp [Nat.cast_add,Nat.cast_one,add_assoc]
  · rw [bump_off_chain a ha]
    exact le_self_add

def E (x a : ZFSet.{0}) : Prop :=
  a = chain 0 ∨ ∃ t, bump t = a ∧ x ∈ t

@[simp] theorem E_head (x : ZFSet.{0}) : E x (chain 0) := Or.inl rfl

@[simp] theorem E_bump (x a : ZFSet.{0}) : E x (bump a) ↔ x ∈ a := by
  constructor
  · rintro (h | ⟨t,ht,hx⟩)
    · exact (bump_ne_head a h).elim
    · exact bump_injective ht ▸ hx
  · intro h
    exact Or.inr ⟨a,rfl,h⟩

theorem rank_lt_of_E {x a : ZFSet.{0}} (ha : a ≠ chain 0) (h : E x a) :
    x.rank < a.rank := by
  rcases h with h | ⟨t,rfl,hx⟩
  · exact (ha h).elim
  · exact (ZFSet.rank_lt_of_mem hx).trans_le (rank_le_bump t)

@[simp] theorem E_self_iff (a : ZFSet.{0}) : E a a ↔ a = chain 0 := by
  constructor
  · intro h
    by_contra ha
    exact (lt_irrefl a.rank) (rank_lt_of_E ha h)
  · rintro rfl
    exact E_head _

abbrev Carrier (beta : Ordinal.{0}) : Type := Shrink (ZFSet.vonNeumann beta)

def value (beta : Ordinal.{0}) (a : Carrier beta) : ZFSet.{0} :=
  ((equivShrink (ZFSet.vonNeumann beta)).symm a).val

theorem value_injective (beta : Ordinal.{0}) : Function.Injective (value beta) :=
  Subtype.val_injective.comp (equivShrink (ZFSet.vonNeumann beta)).symm.injective

theorem value_rank (beta : Ordinal.{0}) (a : Carrier beta) : (value beta a).rank < beta :=
  ZFSet.mem_vonNeumann.mp ((equivShrink (ZFSet.vonNeumann beta)).symm a).property

def label (beta : Ordinal.{0}) (a : ZFSet.{0}) (ha : a.rank < beta) : Carrier beta :=
  equivShrink (ZFSet.vonNeumann beta) ⟨a,ZFSet.mem_vonNeumann.mpr ha⟩

@[simp] theorem value_label (beta : Ordinal.{0}) (a : ZFSet.{0}) (ha : a.rank < beta) :
    value beta (label beta a ha) = a := by
  simp [value,label]

@[simp] theorem label_value (beta : Ordinal.{0}) (a : Carrier beta) :
    label beta (value beta a) (value_rank beta a) = a := by
  apply value_injective beta
  simp

def membership (beta : Ordinal.{0}) : Membership (Carrier beta) :=
  fun n x a => n = 1 ∧ E (value beta x) (value beta a)

@[simp] theorem mem_one (beta : Ordinal.{0}) (x a : Carrier beta) :
    membership beta 1 x a ↔ E (value beta x) (value beta a) := by
  simp [membership]

theorem chain_below {beta : Ordinal.{0}}
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) (n : Nat) : (chain n).rank < beta := by
  rw [chain_rank]
  exact ((add_lt_add_iff_left Ordinal.omega0).mpr (Ordinal.natCast_lt_omega0 n)).trans_le hbeta

theorem bump_below {beta : Ordinal.{0}}
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) {a : ZFSet.{0}}
    (ha : a.rank < beta) : (bump a).rank < beta := by
  by_cases h : a ∈ Set.range chain
  · obtain ⟨n,rfl⟩ := h
    rw [bump_chain]
    exact chain_below hbeta _
  · simpa only [bump_off_chain a h] using ha

def universal (beta : Ordinal.{0}) (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) :
    Carrier beta := label beta (chain 0) (chain_below hbeta 0)

@[simp] theorem mem_universal (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) (x : Carrier beta) :
    membership beta 1 x (universal beta hbeta) := by
  simp [universal]

def representative (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (a : ZFSet.{0}) (ha : a.rank < beta) : Carrier beta :=
  label beta (bump a) (bump_below hbeta ha)

@[simp] theorem mem_representative (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (a : ZFSet.{0}) (ha : a.rank < beta) (x : Carrier beta) :
    membership beta 1 x (representative beta hbeta a ha) ↔ value beta x ∈ a := by
  simp [representative]

theorem ext_one (beta : Ordinal.{0}) : Ext (membership beta) 1 := by
  intro a b h
  have h' : ∀ x, E (value beta x) (value beta a) ↔ E (value beta x) (value beta b) := by
    intro x
    simpa only [mem_one] using h x
  by_cases ha : value beta a = chain 0
  · have hb : value beta b = chain 0 := (E_self_iff _).mp ((h' b).mp (ha ▸ E_head _))
    exact value_injective beta (ha.trans hb.symm)
  · have hb : value beta b ≠ chain 0 := by
      intro hb
      have hh : E (value beta a) (value beta a) := (h' a).mpr (hb ▸ E_head _)
      exact ha ((E_self_iff _).mp hh)
    obtain ⟨s,hs⟩ := (mem_range_bump_iff _).mpr ha
    obtain ⟨t,ht⟩ := (mem_range_bump_iff _).mpr hb
    have hsRank : s.rank < beta := (rank_le_bump s).trans_lt (hs ▸ value_rank beta a)
    have htRank : t.rank < beta := (rank_le_bump t).trans_lt (ht ▸ value_rank beta b)
    have he : s = t := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        have hzRank := (ZFSet.rank_lt_of_mem hz).trans hsRank
        have hh := h' (label beta z hzRank)
        simp only [value_label,← hs,← ht,E_bump] at hh
        exact hh.mp hz
      · intro hz
        have hzRank := (ZFSet.rank_lt_of_mem hz).trans htRank
        have hh := h' (label beta z hzRank)
        simp only [value_label,← hs,← ht,E_bump] at hh
        exact hh.mpr hz
    exact value_injective beta (hs.symm.trans ((congrArg bump he).trans ht))

/-- The subset is represented by an actual bounded-rank ZFC set, then
relabelled. Its existence is derived from the cofinality bound. -/
theorem represent_small (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (s : Set (Carrier beta)) (hs : Cardinal.mk s < beta.cof) :
    ∃ a, Rep (membership beta) 1 a (fun x => x ∈ s) := by
  let f : s → ZFSet.{0} := fun x => value beta x.val
  let z : ZFSet.{0} := ZFSet.range f
  have hz : z.rank < beta := by
    rw [ZFSet.rank_range]
    simpa only [Order.succ_eq_add_one] using
      (Ordinal.iSup_add_one_lt_of_lt_cof hs (fun x : s => value_rank beta x.val))
  refine ⟨representative beta hbeta z hz,?_⟩
  intro x
  rw [mem_representative]
  change value beta x ∈ ZFSet.range f ↔ x ∈ s
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨y,hy⟩
    have he := value_injective beta hy
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

theorem cardinal_lower_bound (beta : Ordinal.{0}) :
    beta.card ≤ Cardinal.mk (Carrier beta) :=
  Ordinal.card_le_card_vonNeumann beta

theorem first_finite_sets (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (hcof : Cardinal.aleph0 < beta.cof) : FirstFiniteSets (membership beta) := by
  intro l
  let s : Set (Carrier beta) := {x | x ∈ l}
  have hs : s.Countable := (List.finite_toSet l).countable
  have hcard : Cardinal.mk s ≤ Cardinal.aleph0 := hs.le_aleph0
  exact represent_small beta hbeta s (hcard.trans_lt hcof)

theorem nat_rank_below {beta : Ordinal.{0}}
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) (n : Nat) :
    ((n : Ordinal.{0}).toZFSet).rank < beta := by
  simp only [Ordinal.rank_toZFSet]
  exact (Ordinal.natCast_lt_omega0 n).trans_le (le_self_add.trans hbeta)

def numeral (beta : Ordinal.{0}) (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (n : Nat) : Carrier beta := label beta (n : Ordinal.{0}).toZFSet (nat_rank_below hbeta n)

@[simp] theorem value_numeral (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) (n : Nat) :
    value beta (numeral beta hbeta n) = (n : Ordinal.{0}).toZFSet := by
  simp [numeral]

theorem numeral_injective (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) :
    Function.Injective (numeral beta hbeta) := by
  intro n k h
  have hh := congrArg (value beta) h
  simp only [value_numeral] at hh
  have he := Ordinal.toZFSet_injective hh
  exact_mod_cast he

theorem numeral_off_chain (n : Nat) : (n : Ordinal.{0}).toZFSet ∉ Set.range chain := by
  rintro ⟨k,hk⟩
  have hh := congrArg ZFSet.rank hk
  simp only [chain_rank,Ordinal.rank_toZFSet] at hh
  have hn : Ordinal.omega0 ≤ (n : Ordinal.{0}) := hh ▸ le_self_add
  exact (Ordinal.natCast_lt_omega0 n).not_ge hn

theorem E_numeral (x : ZFSet.{0}) (n : Nat) :
    E x (n : Ordinal.{0}).toZFSet ↔ x ∈ (n : Ordinal.{0}).toZFSet := by
  have h := E_bump x (n : Ordinal.{0}).toZFSet
  rwa [bump_off_chain _ (numeral_off_chain n)] at h

def standardNumerals (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) : StandardNumerals (membership beta) where
  label := numeral beta hbeta
  inj := numeral_injective beta hbeta
  members := by
    intro n x
    rw [mem_one,value_numeral,E_numeral,Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨a,ha,hx⟩
      obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp (ha.trans (Ordinal.natCast_lt_omega0 n))
      refine ⟨k,by exact_mod_cast ha,?_⟩
      apply value_injective beta
      simpa only [value_numeral] using hx
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k,by exact_mod_cast hk,(value_numeral beta hbeta k).symm⟩

def numbers (beta : Ordinal.{0}) (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) :
    Carrier beta := representative beta hbeta (chain 0) (chain_below hbeta 0)

theorem numbers_members (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) (x : Carrier beta) :
    membership beta 1 x (numbers beta hbeta) ↔ ∃ n, numeral beta hbeta n = x := by
  rw [numbers,mem_representative]
  simp only [chain,Nat.cast_zero,add_zero,Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
    refine ⟨n,?_⟩
    apply value_injective beta
    simpa only [value_numeral] using hx
  · rintro ⟨n,rfl⟩
    exact ⟨n,Ordinal.natCast_lt_omega0 n,(value_numeral beta hbeta n).symm⟩

theorem numbers_fiber_countable (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) :
    {x | membership beta 1 x (numbers beta hbeta)}.Countable := by
  have he : {x | membership beta 1 x (numbers beta hbeta)} = Set.range (numeral beta hbeta) := by
    ext x
    exact numbers_members beta hbeta x
  rw [he]
  exact Set.countable_range _

private theorem natural_member {A : Type} {m : Membership A} {a b : A}
    (ha : NatObj m a) (hb : m 1 b a) : NatObj m b := by
  have ht : ∀ x, m 1 x b → m 1 x a := fun x hx => ha.1.1 x b hx hb
  refine ⟨⟨ha.1.2.1 b hb,?_,?_,?_,?_⟩,ha.2.2 b hb,?_⟩
  · intro x hx
    exact ha.1.2.1 x (ht x hx)
  · intro x hx
    exact ha.1.2.2.1 x (ht x hx)
  · intro x y hx hy
    exact ha.1.2.2.2.1 x y (ht x hx) (ht y hy)
  · intro s hs hnon
    exact ha.1.2.2.2.2 s (fun x hx => ht x (hs x hx)) hnon
  · intro x hx
    exact ha.2.2 x (ht x hx)

/-- Rank descent rules out nonstandard first-natural objects in the
ground structure; this assertion is not made of its elementary shift. -/
theorem natural_complete (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (a : Carrier beta) (ha : NatObj (membership beta) a) :
    ∃ n, numeral beta hbeta n = a := by
  have hhead : value beta a ≠ chain 0 := by
    intro hh
    have hm : membership beta 1 a a := (mem_one _ _ _).mpr (hh ▸ E_head _)
    exact ha.1.2.2.1 a hm hm
  rcases ha.2.1 with hz | ⟨b,hs⟩
  · refine ⟨0,ext_one beta _ _ (fun x => ?_)⟩
    exact iff_of_false ((standardNumerals beta hbeta).zero x) (hz x)
  · have hb : membership beta 1 b a := (hs b).mpr (Or.inr rfl)
    obtain ⟨n,hn⟩ := natural_complete beta hbeta b (natural_member ha hb)
    refine ⟨n+1,ext_one beta _ _ (fun x => ?_)⟩
    rw [← hn] at hs
    exact ((standardNumerals beta hbeta).succ n x).trans (hs x).symm
termination_by (value beta a).rank
decreasing_by exact rank_lt_of_E hhead ((mem_one _ _ _).mp hb)

theorem first_induction (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) : IndL1 (membership beta) := by
  intro p hp z hz hzero hstep a ha
  have hz' : numeral beta hbeta 0 = z :=
    ext_one beta _ _ (fun x => iff_of_false ((standardNumerals beta hbeta).zero x) (hz x))
  obtain ⟨n,rfl⟩ := natural_complete beta hbeta a ha
  induction n with
  | zero => exact hz'.symm ▸ hzero
  | succ n ih =>
    exact hstep _ _ ((standardNumerals beta hbeta).natural n)
      ((standardNumerals beta hbeta).succ n) (ih ((standardNumerals beta hbeta).natural n))

theorem first_PA (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (hcof : Cardinal.aleph0 < beta.cof) : HasFirstPA (membership beta) :=
  (standardNumerals beta hbeta).firstPA_of_complete (ext_one beta)
    (first_finite_sets beta hbeta hcof) (natural_complete beta hbeta)

/-- Ordinary powersets followed by the explicit relabelling produce
the powerset for the new first membership. The universal case is handled
by the universal label itself. -/
theorem first_powersets (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (hlim : Order.IsSuccLimit beta) : FirstPowersets (membership beta) := by
  intro a
  by_cases ha : value beta a = chain 0
  · refine ⟨universal beta hbeta,?_⟩
    intro x
    constructor
    · intro _ y _
      exact (mem_one _ _ _).mpr (ha ▸ E_head _)
    · intro _
      exact mem_universal beta hbeta x
  · obtain ⟨t,ht⟩ := (mem_range_bump_iff _).mpr ha
    have htRank : t.rank < beta := (rank_le_bump t).trans_lt (ht ▸ value_rank beta a)
    let f : ZFSet.powerset t → ZFSet.{0} := fun s => bump s.val
    let w : ZFSet.{0} := ZFSet.range f
    have hwBound : w.rank ≤ (t.rank + 1) + 1 := by
      apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨s,rfl⟩ := ZFSet.mem_range.mp hz
      have hh : s.val.rank ≤ t.rank := ZFSet.rank_mono (ZFSet.mem_powerset.mp s.property)
      have hb : (bump s.val).rank ≤ t.rank + 1 :=
        (rank_bump_le s.val).trans (by gcongr)
      exact hb.trans_lt (lt_add_one _)
    have hw : w.rank < beta := by
      apply hwBound.trans_lt
      simpa only [Order.succ_eq_add_one] using hlim.succ_lt (hlim.succ_lt htRank)
    refine ⟨representative beta hbeta w hw,?_⟩
    intro x
    rw [mem_representative]
    constructor
    · intro hx
      obtain ⟨s,hs⟩ := ZFSet.mem_range.mp hx
      intro y hy
      have hys : value beta y ∈ s.val := by
        have hh := (mem_one _ _ _).mp hy
        rw [← hs] at hh
        exact (E_bump _ _).mp hh
      have hyt := (ZFSet.mem_powerset.mp s.property) hys
      apply (mem_one _ _ _).mpr
      rw [← ht]
      exact (E_bump _ _).mpr hyt
    · intro hx
      have hxhead : value beta x ≠ chain 0 := by
        intro hxhead
        have haa : membership beta 1 a a := hx a ((mem_one _ _ _).mpr (hxhead ▸ E_head _))
        exact ha ((E_self_iff _).mp ((mem_one _ _ _).mp haa))
      obtain ⟨s,hs⟩ := (mem_range_bump_iff _).mpr hxhead
      have hsRank : s.rank < beta := (rank_le_bump s).trans_lt (hs ▸ value_rank beta x)
      have hsub : s ⊆ t := by
        intro z hz
        have hzRank := (ZFSet.rank_lt_of_mem hz).trans hsRank
        have hzX : membership beta 1 (label beta z hzRank) x := by
          rw [mem_one,value_label,← hs,E_bump]
          exact hz
        have hzA := hx (label beta z hzRank) hzX
        simpa only [mem_one,value_label,← ht,E_bump] using hzA
      apply ZFSet.mem_range.mpr
      exact ⟨⟨s,ZFSet.mem_powerset.mpr hsub⟩,hs⟩

/-- A concrete height with cofinality strictly greater than the chosen
size of an elementary stage. No inaccessible cardinal is used. -/
def height (kappa : Cardinal.{0}) : Ordinal.{0} := (Order.succ kappa).ord

theorem height_large (kappa : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ kappa) :
    Ordinal.omega0 + Ordinal.omega0 ≤ height kappa := by
  apply le_of_lt
  rw [height,Cardinal.lt_ord]
  simpa using hk.trans_lt (Order.lt_succ kappa)

theorem height_cofinality (kappa : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ kappa) :
    (height kappa).cof = Order.succ kappa :=
  (Cardinal.isRegular_succ hk).cof_ord

theorem height_limit (kappa : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ kappa) :
    Order.IsSuccLimit (height kappa) :=
  Cardinal.isSuccLimit_ord (hk.trans (Order.le_succ kappa))

theorem carrier_large (kappa : Cardinal.{0}) :
    kappa < Cardinal.mk (Carrier (height kappa)) := by
  have h := cardinal_lower_bound (height kappa)
  simp only [height,Cardinal.card_ord] at h
  exact (Order.lt_succ kappa).trans_le h

theorem represent_le (kappa : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ kappa)
    (s : Set (Carrier (height kappa))) (hs : Cardinal.mk s ≤ kappa) :
    ∃ a, Rep (membership (height kappa)) 1 a (fun x => x ∈ s) := by
  apply represent_small (height kappa) (height_large kappa hk) s
  rw [height_cofinality kappa hk]
  exact hs.trans_lt (Order.lt_succ kappa)

end MLEST.HUInfinity.LargeSeed
