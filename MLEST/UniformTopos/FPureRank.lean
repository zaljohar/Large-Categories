import MLEST.HUInfinity.LargeSeed
import MLEST.InternalGraphAlgebra
import Mathlib.SetTheory.Cardinal.Ordinal

/-! Ordinary pure sets embedded in the exact first-membership relation of
the existing large rank ground. The renamed universal label is avoided. -/
noncomputable section
namespace MLEST.HUInfinity.LargeSeed

open Ordinal Cardinal MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

/-- Recode each member before choosing the first-extension representative. -/
def pureCode : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.fix (fun a rec => bump (ZFSet.range (fun x : a => rec x.val x.property)))

theorem pureCode_eq (a : ZFSet.{0}) :
    pureCode a = bump (ZFSet.range (fun x : a => pureCode x.val)) := by
  unfold pureCode
  rw [WellFounded.fix_eq]

theorem pureCode_ne_universal (a : ZFSet.{0}) : pureCode a ≠ chain 0 := by
  rw [pureCode_eq]
  exact bump_ne_head _

/-- Every first member of a code is itself a code, with an actual source
member as its preimage. -/
theorem E_pureCode (x a : ZFSet.{0}) : E x (pureCode a) ↔ ∃ y : a, pureCode y.val = x := by
  rw [pureCode_eq a, E_bump, ZFSet.mem_range]

theorem pureCode_injective : Function.Injective pureCode := by
  intro a
  induction a using ZFSet.mem_wf.induction with
  | _ a ih =>
    intro b eq
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      have he : E (pureCode x) (pureCode a) := (E_pureCode _ _).mpr ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨y,hy⟩ := (E_pureCode _ _).mp (eq ▸ he)
      exact (ih x hx (hy.symm)).symm ▸ y.property
    · intro hx
      have he : E (pureCode x) (pureCode b) := (E_pureCode _ _).mpr ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨y,hy⟩ := (E_pureCode _ _).mp (eq.symm ▸ he)
      exact (ih y.val y.property hy) ▸ y.property

@[simp] theorem E_pureCode_iff (x a : ZFSet.{0}) :
    E (pureCode x) (pureCode a) ↔ x ∈ a := by
  rw [E_pureCode]
  constructor
  · rintro ⟨y,h⟩
    exact (pureCode_injective h) ▸ y.property
  · intro h
    exact ⟨⟨x,h⟩,rfl⟩

/-- A uniform ordinal bound on the raw rank overhead of the coding. -/
theorem pureCode_rank_le (a : ZFSet.{0}) : (pureCode a).rank ≤ 2 * a.rank + 1 := by
  induction a using ZFSet.mem_wf.induction with
  | _ a ih =>
    rw [pureCode_eq]
    have h : (ZFSet.range (fun x : a => pureCode x.val)).rank ≤ 2 * a.rank := by
      apply ZFSet.rank_le_iff.mpr
      intro y hy
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hy
      have hx := Order.add_one_le_of_lt (ZFSet.rank_lt_of_mem x.property)
      have hstep : 2 * x.val.rank + 1 < 2 * (x.val.rank + 1) := by
        rw [mul_add, mul_one]
        exact (add_lt_add_iff_left _).mpr (by exact_mod_cast (by decide : (1 : Nat) < 2))
      exact (ih x.val x.property).trans_lt (hstep.trans_le (by gcongr))
    exact (rank_bump_le _).trans (by gcongr)

/-- Source sets below an infinite initial height remain below that height
after recoding. -/
theorem pureCode_rank_below {κ : Cardinal.{0}} (hκ : aleph0 ≤ κ) {a : ZFSet.{0}}
    (ha : a.rank < κ.ord) : (pureCode a).rank < κ.ord := by
  have hcard : a.rank.card < κ := lt_ord.mp ha
  have h₂ : (2 : Cardinal) < κ := Cardinal.ofNat_lt_aleph0.trans_le hκ
  have h₁ : (1 : Cardinal) < κ := one_lt_aleph0.trans_le hκ
  apply (pureCode_rank_le a).trans_lt
  apply lt_ord.mpr
  rw [card_add_one, card_mul]
  have hmul : (2 : Cardinal) * a.rank.card < κ := mul_lt_of_lt hκ h₂ hcard
  simpa only [card_ofNat] using add_lt_of_lt hκ hmul h₁

/-- Every raw first subset of a pure code is itself the pure code of an
ordinary source subset. The universal label cannot be such a subset. -/
theorem E_sub_pureCode (z a : ZFSet.{0}) :
    (∀ x, E x z → E x (pureCode a)) ↔ ∃ b, b ⊆ a ∧ pureCode b = z := by
  constructor
  · intro sub
    have hz : z ≠ chain 0 := by
      intro eq
      obtain ⟨x,hx⟩ := (E_pureCode _ _).mp (sub (chain 0) (eq.symm ▸ E_head _))
      exact pureCode_ne_universal x.val hx
    obtain ⟨s,hs⟩ := (mem_range_bump_iff z).mpr hz
    let b := ZFSet.sep (fun x => pureCode x ∈ s) a
    refine ⟨b,fun x hx => (ZFSet.mem_sep.mp hx).1,?_⟩
    rw [← hs, pureCode_eq b]
    congr 1
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hx
      exact (ZFSet.mem_sep.mp y.property).2
    · intro hx
      have h : E x (pureCode a) := sub x (hs ▸ (E_bump x s).mpr hx)
      obtain ⟨y,rfl⟩ := (E_pureCode _ _).mp h
      exact ZFSet.mem_range.mpr ⟨⟨y.val,ZFSet.mem_sep.mpr ⟨y.property,hx⟩⟩,rfl⟩
  · rintro ⟨b,sub,rfl⟩ x hx
    obtain ⟨y,rfl⟩ := (E_pureCode _ _).mp hx
    exact (E_pureCode_iff _ _).mpr (sub y.property)

/-- Ordinary powerset is carried to the exact first powerset. -/
theorem E_pureCode_powerset (z a : ZFSet.{0}) :
    E z (pureCode (ZFSet.powerset a)) ↔ ∀ x, E x z → E x (pureCode a) := by
  rw [E_pureCode, E_sub_pureCode]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b.val,ZFSet.mem_powerset.mp b.property,hb⟩
  · rintro ⟨b,hb,eq⟩
    exact ⟨⟨b,ZFSet.mem_powerset.mpr hb⟩,eq⟩

variable {κ : Cardinal.{0}} (hκ : aleph0 ≤ κ)

/-- A pure rank code as an actual label of the existing ground carrier. -/
def pureLabel (a : ZFSet.{0}) (ha : a.rank < κ.ord) : Carrier κ.ord :=
  label κ.ord (pureCode a) (pureCode_rank_below hκ ha)

@[simp] theorem value_pureLabel (a : ZFSet.{0}) (ha : a.rank < κ.ord) :
    value κ.ord (pureLabel hκ a ha) = pureCode a := by
  simp [pureLabel]

theorem pureLabel_injective (a b : ZFSet.{0}) (ha : a.rank < κ.ord) (hb : b.rank < κ.ord)
    (eq : pureLabel hκ a ha = pureLabel hκ b hb) : a = b := by
  apply pureCode_injective
  simpa only [value_pureLabel] using congrArg (value κ.ord) eq

theorem mem_pureLabel (x : Carrier κ.ord) (a : ZFSet.{0}) (ha : a.rank < κ.ord) :
    membership κ.ord 1 x (pureLabel hκ a ha) ↔ ∃ y : a, pureCode y.val = value κ.ord x := by
  rw [mem_one, value_pureLabel, E_pureCode]

@[simp] theorem pureLabel_mem_pureLabel (x a : ZFSet.{0})
    (hx : x.rank < κ.ord) (ha : a.rank < κ.ord) :
    membership κ.ord 1 (pureLabel hκ x hx) (pureLabel hκ a ha) ↔ x ∈ a := by
  rw [mem_one, value_pureLabel, value_pureLabel, E_pureCode_iff]

/-- Cardinal comparisons on a pure rank fiber are the ordinary cardinal
comparisons on the original source set. -/
def pureLabel_fiber_equiv (a : ZFSet.{0}) (ha : a.rank < κ.ord) :
    a ≃ {x : Carrier κ.ord // membership κ.ord 1 x (pureLabel hκ a ha)} := by
  let child : a → Carrier κ.ord := fun y =>
    pureLabel hκ y.val ((ZFSet.rank_lt_of_mem y.property).trans ha)
  let f (y : a) : {x : Carrier κ.ord // membership κ.ord 1 x (pureLabel hκ a ha)} :=
    ⟨child y, (pureLabel_mem_pureLabel _ _ _ _ _).mpr y.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y eq
    apply Subtype.ext
    exact pureLabel_injective hκ x.val y.val
      ((ZFSet.rank_lt_of_mem x.property).trans ha) ((ZFSet.rank_lt_of_mem y.property).trans ha)
      (congrArg Subtype.val eq)
  · intro x
    obtain ⟨y,hy⟩ := (mem_pureLabel hκ x.val a ha).mp x.property
    refine ⟨y,Subtype.ext (value_injective κ.ord ?_)⟩
    simpa only [f, child, value_pureLabel] using hy

/-- The ordinary powerset label reads as the complete first powerset of
the coded set on the bounded ground carrier, including non-code candidates. -/
theorem pureLabel_power (a : ZFSet.{0}) (ha : a.rank < κ.ord)
    (hp : (ZFSet.powerset a).rank < κ.ord) :
    Rep (membership κ.ord) 1 (pureLabel hκ (ZFSet.powerset a) hp)
      (fun b => Sub (membership κ.ord) 1 b (pureLabel hκ a ha)) := by
  intro b
  rw [mem_one, value_pureLabel, E_pureCode_powerset]
  constructor
  · intro sub x hx
    rw [mem_one, value_pureLabel]
    exact sub (value κ.ord x) ((mem_one _ _ _).mp hx)
  · intro sub x hx
    have hb : value κ.ord b ≠ chain 0 := by
      intro eq
      have hh : membership κ.ord 1 b b := (mem_one _ _ _).mpr (eq.symm ▸ E_head _)
      obtain ⟨y,hy⟩ := (mem_pureLabel hκ b a ha).mp (sub b hh)
      exact pureCode_ne_universal y.val (hy.trans eq)
    let w := label κ.ord x ((rank_lt_of_E hb hx).trans (value_rank κ.ord b))
    have hw : membership κ.ord 1 w b := by
      rw [mem_one, value_label]
      exact hx
    simpa only [mem_one, value_pureLabel, w, value_label] using sub w hw

/-- The cardinality of a coded first fiber is the source set cardinality. -/
theorem pureLabel_fiber_card (a : ZFSet.{0}) (ha : a.rank < κ.ord) :
    #{x : Carrier κ.ord // membership κ.ord 1 x (pureLabel hκ a ha)} = ZFSet.card a :=
  (mk_congr ((equivShrink a).symm.trans (pureLabel_fiber_equiv hκ a ha))).symm

/-- Raw transitivity transfers to transitivity over the full first ground
carrier because no encoded set has any other kinds of first members. -/
theorem pureLabel_transitive (a : ZFSet.{0}) (ha : a.rank < κ.ord)
    (transitive : a.IsTransitive) : Trans (membership κ.ord) (pureLabel hκ a ha) := by
  intro x y hxy hy
  obtain ⟨b,hb⟩ := (mem_pureLabel hκ y a ha).mp hy
  have h : E (value κ.ord x) (pureCode b.val) := hb.symm ▸ (mem_one _ _ _).mp hxy
  obtain ⟨c,hc⟩ := (E_pureCode _ _).mp h
  exact (mem_pureLabel hκ x a ha).mpr
    ⟨⟨c.val,transitive.mem_trans c.property b.property⟩,hc⟩

private theorem eq_pureLabel {z : Carrier κ.ord} {x : ZFSet.{0}} (hx : x.rank < κ.ord)
    (eq : pureCode x = value κ.ord z) : z = pureLabel hκ x hx := by
  apply value_injective κ.ord
  simpa only [value_pureLabel] using eq.symm

theorem pureLabel_singleton (x : ZFSet.{0}) (hx : x.rank < κ.ord)
    (hs : ({x} : ZFSet).rank < κ.ord) :
    Singleton1 (membership κ.ord) (pureLabel hκ x hx) (pureLabel hκ {x} hs) := by
  intro z
  rw [mem_pureLabel]
  constructor
  · rintro ⟨y,hy⟩
    have eq : y.val = x := ZFSet.mem_singleton.mp y.property
    exact eq_pureLabel hκ hx (eq ▸ hy)
  · rintro rfl
    exact ⟨⟨x,ZFSet.mem_singleton.mpr rfl⟩,(value_pureLabel hκ x hx).symm⟩

theorem pureLabel_doubleton (x y : ZFSet.{0}) (hx : x.rank < κ.ord) (hy : y.rank < κ.ord)
    (hs : ({x,y} : ZFSet).rank < κ.ord) :
    Doubleton1 (membership κ.ord) (pureLabel hκ x hx) (pureLabel hκ y hy)
      (pureLabel hκ {x,y} hs) := by
  intro z
  rw [mem_pureLabel]
  constructor
  · rintro ⟨w,hw⟩
    rcases ZFSet.mem_pair.mp w.property with eq | eq
    · exact Or.inl (eq_pureLabel hκ hx (eq ▸ hw))
    · exact Or.inr (eq_pureLabel hκ hy (eq ▸ hw))
  · rintro (rfl | rfl)
    · exact ⟨⟨x,ZFSet.mem_pair.mpr (Or.inl rfl)⟩,(value_pureLabel hκ x hx).symm⟩
    · exact ⟨⟨y,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,(value_pureLabel hκ y hy).symm⟩

/-- Separation inside a pure first set has an exact first representative
in the ground. The representing label is the code of the source subset. -/
theorem pureLabel_separate (a : ZFSet.{0}) (ha : a.rank < κ.ord)
    (P : Carrier κ.ord → Prop) :
    ∃ b, Rep (membership κ.ord) 1 b
      (fun x => membership κ.ord 1 x (pureLabel hκ a ha) ∧ P x) := by
  let s := ZFSet.sep (fun x => ∃ hx : x.rank < κ.ord, P (pureLabel hκ x hx)) a
  have sub : s ⊆ a := fun _ hx => (ZFSet.mem_sep.mp hx).1
  have hs : s.rank < κ.ord := (ZFSet.rank_mono sub).trans_lt ha
  refine ⟨pureLabel hκ s hs,?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (mem_pureLabel hκ x s hs).mp h
    obtain ⟨inA,hRank,hP⟩ := ZFSet.mem_sep.mp y.property
    exact ⟨(mem_pureLabel hκ x a ha).mpr ⟨⟨y.val,inA⟩,hy⟩, (eq_pureLabel hκ hRank hy).symm ▸ hP⟩
  · rintro ⟨h,hP⟩
    obtain ⟨y,hy⟩ := (mem_pureLabel hκ x a ha).mp h
    have hRank := (ZFSet.rank_lt_of_mem y.property).trans ha
    have inS : y.val ∈ s := ZFSet.mem_sep.mpr ⟨y.property,hRank,(eq_pureLabel hκ hRank hy) ▸ hP⟩
    exact (mem_pureLabel hκ x s hs).mpr ⟨⟨y.val,inS⟩,hy⟩

/-- The cumulative rank `V_α` in the existing large first ground. -/
def pureRank (α : Ordinal.{0}) (hα : α < κ.ord) : Carrier κ.ord :=
  pureLabel hκ (ZFSet.vonNeumann α) (by simpa using hα)

theorem pureRank_transitive (α : Ordinal.{0}) (hα : α < κ.ord) :
    Trans (membership κ.ord) (pureRank hκ α hα) :=
  pureLabel_transitive hκ _ _ (ZFSet.isTransitive_vonNeumann α)

theorem pureRank_mem_pureRank (α β : Ordinal.{0}) (hα : α < κ.ord) (hβ : β < κ.ord) :
    membership κ.ord 1 (pureRank hκ α hα) (pureRank hκ β hβ) ↔ α < β := by
  rw [pureRank, pureRank, pureLabel_mem_pureLabel, ZFSet.vonNeumann_mem_vonNeumann_iff]

theorem pureRank_fiber_card (α : Ordinal.{0}) (hα : α < κ.ord) :
    #{x : Carrier κ.ord // membership κ.ord 1 x (pureRank hκ α hα)} = Cardinal.preBeth α :=
  (pureLabel_fiber_card hκ _ _).trans (ZFSet.card_vonNeumann α)

/-- The successor rank is the full first powerset of the original rank. -/
theorem pureRank_power (α : Ordinal.{0}) (hα : α < κ.ord) (hs : α + 1 < κ.ord) :
    Rep (membership κ.ord) 1 (pureRank hκ (α + 1) hs)
      (fun x => Sub (membership κ.ord) 1 x (pureRank hκ α hα)) := by
  simpa only [pureRank, ← ZFSet.vonNeumann_add_one] using
    pureLabel_power hκ (ZFSet.vonNeumann α) (by simpa using hα)
      (by simpa only [← ZFSet.vonNeumann_add_one, ZFSet.rank_vonNeumann] using hs)

/-- Any first set in a limit cumulative rank has its full first power in
that rank. -/
theorem pureRank_member_power {α : Ordinal.{0}} (hα : α < κ.ord)
    (lim : Order.IsSuccLimit α) (a : Carrier κ.ord)
    (ha : membership κ.ord 1 a (pureRank hκ α hα)) :
    ∃ p, membership κ.ord 1 p (pureRank hκ α hα) ∧
      Rep (membership κ.ord) 1 p (fun x => Sub (membership κ.ord) 1 x a) := by
  obtain ⟨x,hx⟩ := (mem_pureLabel hκ a (ZFSet.vonNeumann α) _).mp ha
  have hxR := ZFSet.mem_vonNeumann.mp x.property
  have hxκ := hxR.trans hα
  have hpR : (ZFSet.powerset x.val).rank < α := by
    rw [ZFSet.rank_powerset]
    exact lim.succ_lt hxR
  have hpκ := hpR.trans hα
  have aEq := eq_pureLabel hκ hxκ hx
  refine ⟨pureLabel hκ (ZFSet.powerset x.val) hpκ,?_,?_⟩
  · exact (pureLabel_mem_pureLabel _ _ _ _ _).mpr (ZFSet.mem_vonNeumann.mpr hpR)
  · exact aEq.symm ▸ pureLabel_power hκ x.val hxκ hpκ

/-- All actual first Kuratowski pairs of points of a limit cumulative
rank still lie in that rank. -/
theorem pureRank_pair_closed {α : Ordinal.{0}} (hα : α < κ.ord)
    (lim : Order.IsSuccLimit α) (x y p : Carrier κ.ord)
    (hx : membership κ.ord 1 x (pureRank hκ α hα))
    (hy : membership κ.ord 1 y (pureRank hκ α hα)) (hp : Pair1 (membership κ.ord) x y p) :
    membership κ.ord 1 p (pureRank hκ α hα) := by
  obtain ⟨a,ha⟩ := (mem_pureLabel hκ x (ZFSet.vonNeumann α) _).mp hx
  obtain ⟨b,hb⟩ := (mem_pureLabel hκ y (ZFSet.vonNeumann α) _).mp hy
  have haR := ZFSet.mem_vonNeumann.mp a.property
  have hbR := ZFSet.mem_vonNeumann.mp b.property
  have haκ := haR.trans hα
  have hbκ := hbR.trans hα
  let s : ZFSet := {a.val}
  let t : ZFSet := {a.val,b.val}
  let q : ZFSet := {s,t}
  have hsR : s.rank < α := by
    rw [ZFSet.rank_singleton]
    exact lim.succ_lt haR
  have htR : t.rank < α := by
    rw [ZFSet.rank_pair]
    exact max_lt (lim.succ_lt haR) (lim.succ_lt hbR)
  have hqR : q.rank < α := by
    rw [ZFSet.rank_pair]
    exact max_lt (lim.succ_lt hsR) (lim.succ_lt htR)
  have hsκ := hsR.trans hα
  have htκ := htR.trans hα
  have hqκ := hqR.trans hα
  have exactPair : Pair1 (membership κ.ord) (pureLabel hκ a.val haκ)
      (pureLabel hκ b.val hbκ) (pureLabel hκ q hqκ) :=
    ⟨pureLabel hκ s hsκ,pureLabel hκ t htκ,pureLabel_singleton hκ a.val haκ hsκ,
      pureLabel_doubleton hκ a.val b.val haκ hbκ htκ,
      pureLabel_doubleton hκ s t hsκ htκ hqκ⟩
  have hp' := (eq_pureLabel hκ haκ ha) ▸ (eq_pureLabel hκ hbκ hb) ▸ hp
  have pe := pair_code_unique (ext_one _) hp' exactPair
  exact pe.symm ▸ (pureLabel_mem_pureLabel _ _ _ _ _).mpr (ZFSet.mem_vonNeumann.mpr hqR)

end MLEST.HUInfinity.LargeSeed

#print axioms MLEST.HUInfinity.LargeSeed.pureCode_injective
#print axioms MLEST.HUInfinity.LargeSeed.E_pureCode_iff
#print axioms MLEST.HUInfinity.LargeSeed.pureCode_rank_below
#print axioms MLEST.HUInfinity.LargeSeed.E_pureCode_powerset
#print axioms MLEST.HUInfinity.LargeSeed.pureLabel_fiber_equiv
#print axioms MLEST.HUInfinity.LargeSeed.pureLabel_power
#print axioms MLEST.HUInfinity.LargeSeed.pureLabel_separate
#print axioms MLEST.HUInfinity.LargeSeed.pureRank_transitive
#print axioms MLEST.HUInfinity.LargeSeed.pureRank_fiber_card
#print axioms MLEST.HUInfinity.LargeSeed.pureRank_member_power
#print axioms MLEST.HUInfinity.LargeSeed.pureRank_pair_closed
