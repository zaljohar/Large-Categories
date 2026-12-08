import Mathlib.Tactic.Tauto

namespace MLESTFeferman
universe u v

/- The index is the EXTERNAL standard finite grade. This quotient is a
   metatheoretic direct limit, not a claim of an internal all-grade code. -/
structure GradedSystem (X : Nat → Type u) (Y : Type v) where
  raise : ∀ r s, r ≤ s → X r → X s
  raise_id : ∀ r (x : X r), raise r r (Nat.le_refl r) x = x
  raise_comp : ∀ r s t (hrs : r ≤ s) (hst : s ≤ t) (x : X r),
    raise s t hst (raise r s hrs x) = raise r t (Nat.le_trans hrs hst) x
  read : ∀ r, X r → Y
  read_raise : ∀ r s (hrs : r ≤ s) x, read s (raise r s hrs x) = read r x
  factor : ∀ y, ∃ r x, read r x = y
  eventual_unique : ∀ r s (x : X r) (z : X s), read r x = read s z →
    ∃ (t : Nat) (hrt : r ≤ t) (hst : s ≤ t), raise r t hrt x = raise s t hst z

variable {X : Nat → Type u} {Y : Type v}

def GradedSystem.Eventual (S : GradedSystem X Y) (a b : Sigma X) : Prop :=
  ∃ (t : Nat) (ha : a.1 ≤ t) (hb : b.1 ≤ t),
    S.raise a.1 t ha a.2 = S.raise b.1 t hb b.2

theorem GradedSystem.eventual_iff (S : GradedSystem X Y) (a b : Sigma X) :
    S.Eventual a b ↔ S.read a.1 a.2 = S.read b.1 b.2 := by
  constructor
  · rintro ⟨t, ha, hb, he⟩
    calc
      S.read a.1 a.2 = S.read t (S.raise a.1 t ha a.2) :=
        (S.read_raise a.1 t ha a.2).symm
      _ = S.read t (S.raise b.1 t hb b.2) := congrArg (S.read t) he
      _ = S.read b.1 b.2 := S.read_raise b.1 t hb b.2
  · exact S.eventual_unique a.1 b.1 a.2 b.2

def GradedSystem.eventualSetoid (S : GradedSystem X Y) : Setoid (Sigma X) where
  r := S.Eventual
  iseqv := {
    refl := fun a => (S.eventual_iff a a).mpr rfl
    symm := fun {a b} h => (S.eventual_iff b a).mpr ((S.eventual_iff a b).mp h).symm
    trans := fun {a b c} h₁ h₂ => (S.eventual_iff a c).mpr
      (((S.eventual_iff a b).mp h₁).trans ((S.eventual_iff b c).mp h₂)) }

def GradedSystem.DirectLimit (S : GradedSystem X Y) := Quotient S.eventualSetoid

def GradedSystem.desc (S : GradedSystem X Y) : S.DirectLimit → Y :=
  Quotient.lift (fun a => S.read a.1 a.2) (fun a b h => (S.eventual_iff a b).mp h)

theorem GradedSystem.desc_injective (S : GradedSystem X Y) :
    ∀ a b, S.desc a = S.desc b → a = b := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x z h
  exact Quotient.sound ((S.eventual_iff x z).mpr h)

theorem GradedSystem.desc_surjective (S : GradedSystem X Y) :
    ∀ y, ∃ a, S.desc a = y := by
  intro y
  obtain ⟨r, x, hx⟩ := S.factor y
  exact ⟨Quotient.mk S.eventualSetoid ⟨r,x⟩, hx⟩

theorem GradedSystem.direct_limit_universal (S : GradedSystem X Y) :
    (∀ a b, S.desc a = S.desc b → a = b) ∧
    (∀ y, ∃ a, S.desc a = y) :=
  ⟨S.desc_injective, S.desc_surjective⟩

end MLESTFeferman
