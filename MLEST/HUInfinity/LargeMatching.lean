import MLEST.ReservoirMatching
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Tactic

/-!
# Cardinal-sized reserved matching

The countable ground construction uses an alternating finite matching.
Here the corresponding result for an arbitrary cardinal is derived by
well-founded choice followed by relational Schroeder--Bernstein. No
regularity assumption on the matching cardinal is needed.
-/
noncomputable section
namespace MLEST.HUInfinity.LargeMatching
open Cardinal Set Function

variable {X Y : Type}

/-- If every candidate set has at least as many elements as the domain,
one can choose distinct candidates. The recursion is along an initial
ordinal, so fewer than `#X` choices have been used at every step. -/
theorem injective_selection (R : X → Y → Prop)
    (hR : ∀ x, #X ≤ #{y : Y // R x y}) :
    ∃ f : X → Y, Injective f ∧ ∀ x, R x (f x) := by
  classical
  let I := (Cardinal.mk X).ord.ToType
  have hI : Cardinal.mk I = Cardinal.mk X := Cardinal.mk_ord_toType _
  let e : I ≃ X := Cardinal.eq.mp hI |> Classical.choice
  have hi (i : I) : Cardinal.mk (Set.Iio i) < Cardinal.mk X := by
    exact (Cardinal.mk_Iio_lt i (by simp [I])).trans_eq hI
  have avoid (i : I) (previous : ∀ j : I, j < i → Y) :
      ∃ y, R (e i) y ∧ ∀ j (hj : j < i), y ≠ previous j hj := by
    let used := Set.range (fun j : Set.Iio i => previous j j.property)
    have hused : Cardinal.mk used < Cardinal.mk {y : Y // R (e i) y} :=
      (Cardinal.mk_range_le.trans_lt (hi i)).trans_le (hR (e i))
    obtain ⟨y,hyR,hy⟩ := Cardinal.sdiff_nonempty_of_mk_lt_mk
      (S := used) (T := {y | R (e i) y}) hused
    refine ⟨y,hyR,?_⟩
    intro j hj he
    exact hy ⟨⟨j,hj⟩,he.symm⟩
  let step (i : I) (previous : ∀ j : I, j < i → Y) : Y :=
    Classical.choose (avoid i previous)
  let f : I → Y := WellFounded.fix wellFounded_lt step
  have feq (i : I) : f i = step i (fun j _ => f j) :=
    WellFounded.fix_eq wellFounded_lt step i
  have hf (i : I) : R (e i) (f i) ∧ ∀ j, j < i → f i ≠ f j := by
    rw [feq i]
    exact Classical.choose_spec (avoid i (fun j _ => f j))
  have hfinj : Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact False.elim ((hf j).2 i hij he.symm)
    · rfl
    · exact False.elim ((hf i).2 j hji he)
  refine ⟨f ∘ e.symm,hfinj.comp e.symm.injective,?_⟩
  intro x
  simpa only [Equiv.apply_symm_apply,Function.comp_apply] using (hf (e.symm x)).1

/-- A two-sided cardinal supply gives an exact bijective matching.
In particular this applies to a singular matching cardinal. -/
theorem matching (κ : Cardinal) (R : X → Y → Prop)
    (hx : #X ≤ κ) (hy : #Y ≤ κ)
    (left : ∀ x, κ ≤ #{y : Y // R x y})
    (right : ∀ y, κ ≤ #{x : X // R x y}) :
    ∃ f : X → Y, Bijective f ∧ ∀ x, R x (f x) := by
  obtain ⟨f,hf,hfR⟩ := injective_selection R (fun x => hx.trans (left x))
  obtain ⟨g,hg,hgR⟩ := injective_selection (fun y x => R x y)
    (fun y => hy.trans (right y))
  exact Function.Embedding.schroeder_bernstein_of_rel hf hg R hfR hgR

open MLEST.ReservoirMatching

/-- The precise cardinal supplies used for a reserved cross-stage
assignment. These are proved from the elementary stages and reservoir;
this interface alone is not a ground-model existence assertion. -/
structure Inputs (κ : Cardinal) (old : X → Set X) (inc : X → Y)
    (R : Set (Set X)) (P : Set X → Prop) (candidate : Y → Set X → Prop) where
  oldInj : Injective old
  incInj : Injective inc
  oldInR : ∀ a, old a ∈ R
  labels_le : #(NewLabel inc) ≤ κ
  sets_le : #(Unassigned old R) ≤ κ
  freshLabels : κ ≤ #(NewLabel inc)
  freshProtected : ∀ s : Unassigned old R, P s.val →
    κ ≤ #{a : NewLabel inc // candidate a.val s.val}
  freshUnprotected : κ ≤ #{s : Unassigned old R // ¬ P s.val}

variable {κ : Cardinal} {old : X → Set X} {inc : X → Y}
  {R : Set (Set X)} {P : Set X → Prop} {candidate : Y → Set X → Prop}

/-- The old labels retain exactly their old extensions; all other labels
and reservoir codes are matched bijectively, respecting every protected
definition. The construction has no countability assumption. -/
theorem build_reserved (H : Inputs κ old inc R P candidate) :
    Nonempty (ReservoirMatching.Result old inc R P candidate) := by
  classical
  let allowed (a : NewLabel inc) (s : Unassigned old R) : Prop :=
    P s.val → candidate a.val s.val
  have hleft (a : NewLabel inc) : κ ≤ #{s : Unassigned old R // allowed a s} := by
    apply H.freshUnprotected.trans
    apply Cardinal.mk_le_of_injective (f :=
      (fun s : {s : Unassigned old R // ¬ P s.val} =>
        (⟨s.val,fun hp => False.elim (s.property hp)⟩ :
          {s : Unassigned old R // allowed a s})))
    intro s t h
    exact Subtype.ext (congrArg
      (fun u : {s : Unassigned old R // allowed a s} => u.val) h)
  have hright (s : Unassigned old R) : κ ≤ #{a : NewLabel inc // allowed a s} := by
    by_cases hp : P s.val
    · apply (H.freshProtected s hp).trans
      apply Cardinal.mk_le_of_injective (f :=
        (fun a : {a : NewLabel inc // candidate a.val s.val} =>
          (⟨a.val,fun _ => a.property⟩ : {a : NewLabel inc // allowed a s})))
      intro a b h
      exact Subtype.ext (congrArg
        (fun u : {a : NewLabel inc // allowed a s} => u.val) h)
    · apply H.freshLabels.trans
      apply Cardinal.mk_le_of_injective (f :=
        (fun a : NewLabel inc =>
          (⟨a,fun h => False.elim (hp h)⟩ : {a : NewLabel inc // allowed a s})))
      intro a b h
      exact congrArg Subtype.val h
  obtain ⟨f,hf,hallow⟩ := matching κ allowed H.labels_le H.sets_le hleft hright
  let b : Y → Set X := fun a => if h : a ∈ Set.range inc then
    old (Classical.choose h) else (f ⟨a,h⟩).val
  have hin (x : X) : b (inc x) = old x := by
    have h : inc x ∈ Set.range inc := ⟨x,rfl⟩
    have he : Classical.choose h = x := H.incInj (Classical.choose_spec h)
    simp [b,h,he]
  have hout (a : Y) (h : a ∉ Set.range inc) : b a = (f ⟨a,h⟩).val := by
    simp only [b,dif_neg h]
  have hinj : Injective b := by
    intro a c he
    by_cases ha : a ∈ Set.range inc <;> by_cases hc : c ∈ Set.range inc
    · obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hc
      exact congrArg inc (H.oldInj ((hin x).symm.trans (he.trans (hin y))))
    · obtain ⟨x,rfl⟩ := ha
      exact False.elim ((f ⟨c,hc⟩).property.2 x
        ((hin x).symm.trans (he.trans (hout c hc))))
    · obtain ⟨y,rfl⟩ := hc
      exact False.elim ((f ⟨a,ha⟩).property.2 y
        ((hin y).symm.trans (he.symm.trans (hout a ha))))
    · have hsub : f ⟨a,ha⟩ = f ⟨c,hc⟩ := Subtype.ext
        ((hout a ha).symm.trans (he.trans (hout c hc)))
      exact congrArg Subtype.val (hf.1 hsub)
  have hrange : Set.range b = R := by
    ext s
    constructor
    · rintro ⟨a,rfl⟩
      by_cases h : a ∈ Set.range inc
      · obtain ⟨x,rfl⟩ := h
        rw [hin]
        exact H.oldInR x
      · rw [hout a h]
        exact (f ⟨a,h⟩).property.1
    · intro hs
      by_cases h : ∃ x, old x = s
      · obtain ⟨x,hx⟩ := h
        exact ⟨inc x,(hin x).trans hx⟩
      · let t : Unassigned old R := ⟨s,hs,fun x he => h ⟨x,he⟩⟩
        obtain ⟨a,ha⟩ := hf.2 t
        exact ⟨a.val,(hout a.val a.property).trans (congrArg Subtype.val ha)⟩
  refine ⟨⟨b,hinj,hrange,hin,?_⟩⟩
  intro a hp hnr
  have ha : a ∉ Set.range inc := by
    rintro ⟨x,rfl⟩
    exact hnr x (hin x).symm
  rw [hout a ha] at hp ⊢
  exact hallow ⟨a,ha⟩ hp

end MLEST.HUInfinity.LargeMatching
