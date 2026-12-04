import MLEST.Countability

/-! Countable reserved assignment between DIFFERENT stage carriers.
This is the combinatorial step for the forcing-free construction. Infinite
fresh witness and free-subset supplies must be proved for actual stages. -/
noncomputable section
namespace MLEST.ReservoirMatching
open MLEST
variable {X Y : Type}

def Unassigned (old : X → Set X) (R : Set (Set X)) :=
  {s : Set X // s ∈ R ∧ ∀ a, old a ≠ s}

def NewLabel (inc : X → Y) := {a : Y // a ∉ Set.range inc}

structure Inputs (old : X → Set X) (inc : X → Y) (R : Set (Set X))
    (P : Set X → Prop) (candidate : Y → Set X → Prop) where
  oldInj : Function.Injective old
  incInj : Function.Injective inc
  oldInR : ∀ a, old a ∈ R
  freshLabels : Fresh (fun a => a ∉ Set.range inc)
  freshProtected : ∀ s ∈ R, P s → (∀ a, old a ≠ s) →
    Fresh (fun a => a ∉ Set.range inc ∧ candidate a s)
  freshUnprotected : Fresh (fun s : Unassigned old R => ¬ P s.val)
  labelEnum : Enumeration (NewLabel inc)
  setEnum : Enumeration (Unassigned old R)

structure Result (old : X → Set X) (inc : X → Y) (R : Set (Set X))
    (P : Set X → Prop) (candidate : Y → Set X → Prop) where
  b : Y → Set X
  injective : Function.Injective b
  range_eq : Set.range b = R
  reserved : ∀ a, b (inc a) = old a
  protected_ok : ∀ a, P (b a) → (∀ x, old x ≠ b a) → candidate a (b a)

variable {old : X → Set X} {inc : X → Y} {R : Set (Set X)}
variable {P : Set X → Prop} {candidate : Y → Set X → Prop}

theorem build_reserved (H : Inputs old inc R P candidate) :
    Nonempty (Result old inc R P candidate) := by
  classical
  let allowed (a : NewLabel inc) (s : Unassigned old R) : Prop :=
    P s.val → candidate a.val s.val
  have hleft (a : NewLabel inc) : Fresh (allowed a) := by
    intro l
    obtain ⟨s,hs,hn⟩ := H.freshUnprotected l
    exact ⟨s,fun hp => False.elim (hs hp),hn⟩
  have hright (s : Unassigned old R) : Fresh (fun a => allowed a s) := by
    intro l
    have hf : Fresh (fun a => a ∉ Set.range inc ∧ (P s.val → candidate a s.val)) := by
      intro t
      by_cases hp : P s.val
      · obtain ⟨a,ha,hn⟩ := H.freshProtected s.val s.property.1 hp s.property.2 t
        exact ⟨a,⟨ha.1,fun _ => ha.2⟩,hn⟩
      · obtain ⟨a,ha,hn⟩ := H.freshLabels t
        exact ⟨a,⟨ha,fun h => False.elim (hp h)⟩,hn⟩
    obtain ⟨a,ha,hn⟩ := hf (l.map Subtype.val)
    let b : NewLabel inc := ⟨a,ha.1⟩
    exact ⟨b,ha.2,fun hb => hn (List.mem_map.mpr ⟨b,hb,rfl⟩)⟩
  obtain ⟨f,hf,hallow⟩ := matching_exists allowed hleft hright H.labelEnum H.setEnum
  let b : Y → Set X := fun a => if h : a ∈ Set.range inc then
    old (Classical.choose h) else (f ⟨a,h⟩).val
  have hin (x : X) : b (inc x) = old x := by
    have h : inc x ∈ Set.range inc := ⟨x,rfl⟩
    have he : Classical.choose h = x := H.incInj (Classical.choose_spec h)
    simp [b,h,he]
  have hout (a : Y) (h : a ∉ Set.range inc) : b a = (f ⟨a,h⟩).val := by
    simp only [b, dif_neg h]
  have hinj : Function.Injective b := by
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

end MLEST.ReservoirMatching
