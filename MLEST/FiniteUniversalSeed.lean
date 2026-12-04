import MLEST.Base
import MLEST.CompositionArithmetic

/-! A seed for the forcing-free construction. Unlike Base.E, this
assignment has no first extension equal to the whole numeral domain.
All finite subsets and the universal subset are represented. -/
namespace MLEST.FiniteUniversalSeed
open MLEST Base

def E (f : Nat → Rest) : B → Set B
  | Sum.inl k => initial k
  | Sum.inr 0 => Set.univ
  | Sum.inr (k+1) => (f k).val

theorem E_inj {f : Nat → Rest} (hf : Function.Injective f) : Function.Injective (E f) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (initial_inj h)
    | inr j =>
      cases j with
      | zero => exact False.elim (univ_not_finite ((congrArg Covered h).mp (initial_finite i)))
      | succ j => exact False.elim ((f j).property.2 i h.symm)
  | inr i =>
    cases b with
    | inl j =>
      cases i with
      | zero => exact False.elim (univ_not_finite ((congrArg Covered h.symm).mp (initial_finite j)))
      | succ i => exact False.elim ((f i).property.2 j h)
    | inr j =>
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact False.elim (univ_not_finite ((congrArg Covered h.symm).mp (f j).property.1))
      | succ i =>
        cases j with
        | zero => exact False.elim (univ_not_finite ((congrArg Covered h).mp (f i).property.1))
        | succ j =>
          have hh : f i = f j := Subtype.ext h
          exact congrArg Sum.inr (congrArg Nat.succ (hf hh))

theorem E_finite_rep {f : Nat → Rest} (hf : Function.Surjective f)
    (s : Set B) (hs : Covered s) : ∃ a, E f a = s := by
  classical
  by_cases h : ∃ k, s = initial k
  · obtain ⟨k,hk⟩ := h
    exact ⟨numeral k,hk.symm⟩
  · let t : Rest := ⟨s,hs,fun k he => h ⟨k,he⟩⟩
    obtain ⟨k,hk⟩ := hf t
    exact ⟨Sum.inr (k+1),congrArg Subtype.val hk⟩

def m (f : Nat → Rest) : Membership B := fun _ x y => x ∈ E f y

@[simp] theorem num_relation (f : Nat → Rest) (i k : Nat) :
    m f 1 (numeral i) (numeral k) ↔ i < k := num_mem i k

theorem member_num {f : Nat → Rest} {x : B} {k : Nat} :
    m f 1 x (numeral k) → ∃ i, i < k ∧ numeral i = x := fun h => h

theorem num_zero (f : Nat → Rest) : Zero (m f) (numeral 0) := by
  intro x hx
  obtain ⟨i,hi,_⟩ := member_num hx
  omega

theorem num_succ (f : Nat → Rest) (k : Nat) : Succ (m f) (numeral k) (numeral (k+1)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := member_num hx
    by_cases h : i = k
    · exact Or.inr (he.symm.trans (congrArg numeral h))
    · exact Or.inl ⟨i,by omega,he⟩
  · rintro (hx | rfl)
    · obtain ⟨i,hi,he⟩ := member_num hx
      exact ⟨i,by omega,he⟩
    · exact ⟨k,by omega,rfl⟩

theorem num_trans (f : Nat → Rest) (k : Nat) : Trans (m f) (numeral k) := by
  intro x y hxy hy
  obtain ⟨j,hj,rfl⟩ := member_num hy
  obtain ⟨i,hi,he⟩ := member_num hxy
  exact ⟨i,lt_trans hi hj,he⟩

theorem num_ord (f : Nat → Rest) (k : Nat) : Ord (m f) (numeral k) := by
  refine ⟨num_trans f k,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := member_num hx
    exact num_trans f i
  · intro x hx hxx
    obtain ⟨i,_,rfl⟩ := member_num hx
    exact Nat.lt_irrefl i ((num_relation f i i).mp hxx)
  · intro x y hx hy
    obtain ⟨i,_,rfl⟩ := member_num hx
    obtain ⟨j,_,rfl⟩ := member_num hy
    rcases lt_trichotomy i j with hij | he | hji
    · exact Or.inr (Or.inl ((num_relation f i j).mpr hij))
    · exact Or.inl (congrArg numeral he)
    · exact Or.inr (Or.inr ((num_relation f j i).mpr hji))
  · intro s hs hnon
    classical
    have he : ∃ i, m f 1 (numeral i) s := by
      obtain ⟨x,hx⟩ := hnon
      obtain ⟨i,_,rfl⟩ := member_num (hs x hx)
      exact ⟨i,hx⟩
    let i := Nat.find he
    have hi : m f 1 (numeral i) s := Nat.find_spec he
    refine ⟨numeral i,hi,?_⟩
    intro y hy hyn
    obtain ⟨j,hj,rfl⟩ := member_num hyn
    have hle : i ≤ j := Nat.find_min' he hy
    omega

theorem num_nat (f : Nat → Rest) (k : Nat) : NatObj (m f) (numeral k) := by
  have hz : ∀ j, Zero (m f) (numeral j) ∨ ∃ b, Succ (m f) b (numeral j) := by
    intro j
    cases j with
    | zero => exact Or.inl (num_zero f)
    | succ j => exact Or.inr ⟨numeral j,num_succ f j⟩
  refine ⟨num_ord f k,hz k,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := member_num hx
  exact hz i

theorem zero_unique {f : Nat → Rest} (hf : Function.Injective f) {a : B}
    (ha : Zero (m f) a) : a = numeral 0 := by
  apply E_inj hf
  ext x
  exact iff_of_false (ha x) (num_zero f x)

theorem succ_unique {f : Nat → Rest} (hf : Function.Injective f) {a : B} {k : Nat}
    (ha : Succ (m f) (numeral k) a) : a = numeral (k+1) := by
  apply E_inj hf
  ext x
  exact (ha x).trans ((num_succ f k x).symm)

/-- Induction on the external size of a finite extension. -/
theorem finite_nat_complete {f : Nat → Rest} (hf : Function.Injective f) (n : Nat) :
    ∀ (s : Finset B), s.card ≤ n → ∀ a, NatObj (m f) a →
      (∀ x, m f 1 x a → x ∈ s) → ∃ k, numeral k = a := by
  classical
  induction n with
  | zero =>
    intro s hs a ha hcover
    have hzero : Zero (m f) a := by
      intro x hx
      have hmem := hcover x hx
      have hcard : 0 < s.card := Finset.card_pos.mpr ⟨x,hmem⟩
      omega
    exact ⟨0,(zero_unique hf hzero).symm⟩
  | succ n ih =>
    intro s hs a ha hcover
    rcases ha.2.1 with hz | ⟨b,hb⟩
    · exact ⟨0,(zero_unique hf hz).symm⟩
    · have hba : m f 1 b a := (hb b).mpr (Or.inr rfl)
      have hbs : b ∈ s := hcover b hba
      have hbn := nat_member ha hba
      have hnot : ¬ m f 1 b b := ha.1.2.2.1 b hba
      have hcard : (s.erase b).card < s.card := Finset.card_erase_lt_of_mem hbs
      have hc : (s.erase b).card ≤ n := by omega
      have hsub : ∀ x, m f 1 x b → x ∈ s.erase b := by
        intro x hx
        apply Finset.mem_erase.mpr
        refine ⟨?_,hcover x ((hb x).mpr (Or.inl hx))⟩
        intro he
        exact hnot (he ▸ hx)
      obtain ⟨k,hk⟩ := ih (s.erase b) hc b hbn hsub
      rw [← hk] at hb
      exact ⟨k+1,(succ_unique hf hb).symm⟩

theorem v_not_nat (f : Nat → Rest) : ¬ NatObj (m f) v := by
  intro h
  have hv : m f 1 v v := by trivial
  exact h.1.2.2.1 v hv hv

theorem nat_complete {f : Nat → Rest} (hf : Function.Injective f) {a : B}
    (ha : NatObj (m f) a) : ∃ k, numeral k = a := by
  classical
  have hfinite : Covered (E f a) := by
    cases a with
    | inl k => exact initial_finite k
    | inr k =>
      cases k with
      | zero => exact False.elim (v_not_nat f ha)
      | succ k => exact (f k).property.1
  obtain ⟨l,hl⟩ := hfinite
  exact finite_nat_complete hf l.toFinset.card l.toFinset le_rfl a ha
    (fun x hx => List.mem_toFinset.mpr (hl x hx))

theorem base_induction {f : Nat → Rest} (hf : Function.Injective f) : IndL1 (m f) := by
  intro p _ z hz h0 hs a ha
  have he := zero_unique hf hz
  have hnum : ∀ k, p.sat (m f) (numeral k) := by
    intro k
    induction k with
    | zero => simpa [he] using h0
    | succ k ih => exact hs (numeral k) (numeral (k+1)) (num_nat f k) (num_succ f k) ih
  obtain ⟨k,rfl⟩ := nat_complete hf ha
  exact hnum k

theorem finite_or_universal (f : Nat → Rest) (a : B) :
    Covered (E f a) ∨ E f a = Set.univ := by
  cases a with
  | inl k => exact Or.inl (initial_finite k)
  | inr k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k => exact Or.inl (f k).property.1

theorem firstPowersets {f : Nat → Rest} (hf : Function.Bijective f) :
    CompositionArithmetic.FirstPowersets (m f) := by
  intro a
  rcases finite_or_universal f a with hc | hu
  · have hs : Covered {x | E f x ⊆ E f a} := power_covered (E_inj hf.1) hc
    obtain ⟨p,hp⟩ := E_finite_rep hf.2 _ hs
    refine ⟨p,fun x => ?_⟩
    change x ∈ E f p ↔ E f x ⊆ E f a
    rw [hp]
    rfl
  · refine ⟨v,fun x => ?_⟩
    change x ∈ Set.univ ↔ E f x ⊆ E f a
    rw [hu]
    simp

/-- Both the seed stage and its first-powerset property, on one carrier. -/
theorem seed_exists : ∃ S : FiniteStage 1,
    CompositionArithmetic.FirstPowersets S.m := by
  obtain ⟨f,hf⟩ := rest_bij
  let S : FiniteStage 1 := {
    A := B
    inhabited := ⟨v⟩
    enum := enumerationOfCountable B
    m := m f
    ext1 := by
      intro a b h
      apply E_inj hf.1
      ext x
      exact h x
    levels := by intro n hn hle; omega
    finiteSets := by
      intro n hn hle s hs
      have he : n = 1 := by omega
      subst n
      obtain ⟨a,ha⟩ := E_finite_rep hf.2 s hs
      exact ⟨a,fun x => by change x ∈ E f a ↔ x ∈ s; rw [ha]⟩
    universal := ⟨v,fun _ => trivial⟩
    induction := base_induction hf.1 }
  exact ⟨S,firstPowersets hf⟩

end MLEST.FiniteUniversalSeed
