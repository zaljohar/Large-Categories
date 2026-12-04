import MLEST.ShiftTransport
import MLEST.Assembly

/-! Conditional verification of the two-level shift construction.
The separation/reservation hypotheses are explicit. In particular, this is
NOT a proof of their joint existence in ZFC, nor an all-level model theorem. -/
namespace MLEST.CompositionArithmetic

universe u
variable {A B : Type u}

/-- Interpret a term in the lower stage, transporting literal parameters. -/
def ShiftFrame.auxTerm (F : ShiftFrame A B) (v : Nat → B) : Term A → B
  | .var i => v i
  | .par a => F.j a

/-- Bounded auxiliary computation for fixed-container formulas. The branch
for a variable second container is deliberately invalid; the transport
lemma below requires `FixedContainerFormula`. -/
def ShiftFrame.auxEval (F : ShiftFrame A B) (v : Nat → B) : Formula A → Prop
  | .eq t s => F.auxTerm v t = F.auxTerm v s
  | .mem i t s => if i = 1 then F.firstB 1 (F.auxTerm v t) (F.auxTerm v s)
      else match s with
        | .par a => F.auxTerm v t ∈ F.b a
        | .var _ => False
  | .neg p => ¬ F.auxEval v p
  | .conj p q => F.auxEval v p ∧ F.auxEval v q
  | .disj p q => F.auxEval v p ∨ F.auxEval v q
  | .impl p q => F.auxEval v p → F.auxEval v q
  | .iff p q => F.auxEval v p ↔ F.auxEval v q
  | .all i p => ∀ b, F.auxEval (put v i b) p
  | .ex i p => ∃ b, F.auxEval (put v i b) p

@[simp] theorem ShiftFrame.auxTerm_transport (F : ShiftFrame A B)
    (v : Nat → A) (t : Term A) :
    F.auxTerm (F.j ∘ v) t = F.j (t.eval v) := by
  cases t <;> rfl

theorem ShiftFrame.put_transport (F : ShiftFrame A B) (v : Nat → A)
    (i : Nat) (a : A) :
    F.j ∘ put v i a = put (F.j ∘ v) i (F.j a) := by
  funext k
  by_cases h : k = i <;> simp [put, h, Function.comp_def]

/-- Fixed-container separation reduces to ordinary bounded computation in B.
This covers the whole syntax, including repeated lexical binders. -/
theorem ShiftFrame.auxEval_transport (F : ShiftFrame A B) (p : Formula A)
    (v : Nat → A) (hp : FixedContainerFormula p) :
    p.eval F.membership v ↔ F.auxEval (F.j ∘ v) p := by
  induction p generalizing v with
  | eq t s =>
    simp only [Formula.eval, ShiftFrame.auxEval, ShiftFrame.auxTerm_transport]
    exact ⟨congrArg F.j, fun h => F.j.injective h⟩
  | mem i t s =>
    rcases hp with h | ⟨h, hs⟩
    · subst i
      simp only [Formula.eval, ShiftFrame.mem1, ShiftFrame.auxEval, if_pos rfl,
        ShiftFrame.auxTerm_transport]
      exact F.transport _ _
    · subst i
      cases s with
      | var k => exact False.elim hs
      | par a =>
        simp [Formula.eval, ShiftFrame.auxEval, Term.eval]
  | neg p ih => exact not_congr (ih v hp)
  | conj p q ihp ihq => exact and_congr (ihp v hp.1) (ihq v hp.2)
  | disj p q ihp ihq => exact or_congr (ihp v hp.1) (ihq v hp.2)
  | impl p q ihp ihq => exact imp_congr (ihp v hp.1) (ihq v hp.2)
  | iff p q ihp ihq => exact iff_congr (ihp v hp.1) (ihq v hp.2)
  | all i p ih =>
    change (∀ a, p.eval F.membership (put v i a)) ↔
      ∀ b, F.auxEval (put (F.j ∘ v) i b) p
    constructor
    · intro h b
      obtain ⟨a, rfl⟩ := F.j.surjective b
      rw [← F.put_transport]
      exact (ih (put v i a) hp).mp (h a)
    · intro h a
      apply (ih (put v i a) hp).mpr
      rw [F.put_transport]
      exact h (F.j a)
  | ex i p ih =>
    change (∃ a, p.eval F.membership (put v i a)) ↔
      ∃ b, F.auxEval (put (F.j ∘ v) i b) p
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨F.j a, ?_⟩
      rw [← F.put_transport]
      exact (ih (put v i a) hp).mp ha
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := F.j.surjective b
      refine ⟨a, (ih (put v i a) hp).mpr ?_⟩
      rw [F.put_transport]
      exact hb

theorem firstFormula_fixed {p : Formula A} (h : p.belowLevel 2) :
    FixedContainerFormula p := by
  induction p with
  | eq t s => trivial
  | mem i t s =>
    change 1 ≤ i ∧ i < 2 at h
    exact Or.inl (by omega)
  | neg p ih => exact ih h
  | conj p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | disj p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | impl p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | iff p q ihp ihq => exact ⟨ihp h.1, ihq h.2⟩
  | all i p ih => exact ih h
  | ex i p ih => exact ih h

def ShiftFrame.auxClass (F : ShiftFrame A B) (p : Formula A) : Set B :=
  {y | F.auxEval (fun _ => y) p}

theorem ShiftFrame.auxClass_correct (F : ShiftFrame A B) (p : Formula A)
    (hp : FixedContainerFormula p) (x : A) :
    F.j x ∈ F.auxClass p ↔ p.sat F.membership x := by
  exact (F.auxEval_transport p (fun _ => x) hp).symm

/-- Exact explicit hypothesis: separation in the auxiliary reservoir must
put each of these *translated* subsets in the range of the assignment. -/
def ShiftFrame.AuxSeparation (F : ShiftFrame A B) : Prop :=
  ∀ p : Formula A, FixedContainerFormula p → F.auxClass p ∈ Set.range F.b

theorem ShiftFrame.fixedComp_of_separation (F : ShiftFrame A B)
    (H : F.AuxSeparation) : FixedContainerComp F.membership := by
  intro p hp
  exact F.rep_from_pullback _ (F.auxClass p) (F.auxClass_correct p hp) (H p hp)

theorem ShiftFrame.comp2_of_separation (F : ShiftFrame A B)
    (H : F.AuxSeparation) : CompAt F.membership 2 := by
  intro p hp
  exact F.fixedComp_of_separation H p (firstFormula_fixed hp)

/-- The old representative case and the fresh self-member case of the
reserved assignment. The two clauses must be proved in the stage-array
construction, not postulated as object-language axioms. -/
structure ReservationLaws (F : ShiftFrame A B) : Prop where
  represented_fixed : ∀ p : Formula A, p.belowLevel 2 →
    p.good (fun a => a = F.inc (F.j a)) → ∀ q : B,
    {y | F.firstB 1 y q} = F.auxClass p → F.j (F.inc q) = q
  unrepresented_self : ∀ p : Formula A, p.belowLevel 2 →
    p.good (fun a => a = F.inc (F.j a)) → ∀ a : A,
    F.b a = F.auxClass p →
    (¬ ∃ q : B, {y | F.firstB 1 y q} = F.auxClass p) → F.j a ∈ F.b a

theorem ShiftFrame.uniformity_of_reservations (F : ShiftFrame A B)
    (H : ReservationLaws F) : UniformAt F.membership 2 := by
  classical
  intro p hp hg a ha hn
  have hgood := (Formula.good_congr (F.uniform_iff_fixed) p).mp hg
  have hb : F.b a = F.auxClass p := by
    ext y
    obtain ⟨x, rfl⟩ := F.j.surjective y
    exact (F.mem2 x a).symm.trans ((ha x).trans
      (F.auxClass_correct p (firstFormula_fixed hp) x).symm)
  by_cases h : ∃ q : B, {y | F.firstB 1 y q} = F.auxClass p
  · obtain ⟨q, hq⟩ := h
    have he : a = F.inc q := F.bInj (hb.trans (hq.symm.trans (F.reserved q).symm))
    have hf := H.represented_fixed p hp hgood q hq
    apply (F.uniform_iff_fixed a).mpr
    rw [he, hf]
  · exact False.elim (hn ((F.mem2 a a).mpr (H.unrepresented_self p hp hgood a hb h)))

/-- The finite fixed-subset lemma needed for unrestricted UC₂. Its input
is restricted to sets in the reservoir, NOT arbitrary external subsets.
The intended proof uses internal ordinal enumeration and finite-extension
stability. No external finiteness conclusion is asserted. -/
def ShiftFrame.FixedSubsetRep (F : ShiftFrame A B) : Prop :=
  ∀ s : Set B, s ∈ Set.range F.b →
    (∀ y ∈ s, F.j (F.inc y) = y) →
    ∃ q : B, {y | F.firstB 1 y q} = s ∧ F.j (F.inc q) = q

theorem ShiftFrame.uc2_of_fixedSubsetRep (F : ShiftFrame A B)
    (H : F.FixedSubsetRep) : UCAt F.membership 2 := by
  intro a ha
  have hf : ∀ y ∈ F.b a, F.j (F.inc y) = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := F.j.surjective y
    have hu := (F.uniform_iff_fixed x).mp (ha x ((F.mem2 x a).mpr hy))
    exact (congrArg F.j hu).symm
  obtain ⟨q, hq, hfix⟩ := H (F.b a) ⟨a, rfl⟩ hf
  have he : a = F.inc q := F.bInj (hq.symm.trans (F.reserved q).symm)
  apply (F.uniform_iff_fixed a).mpr
  rw [he, hfix]

/-- Transport an arbitrary first-language unary representation under j. -/
theorem ShiftFrame.rep1_transport (F : ShiftFrame A B) (a : A)
    (P : A → Prop) (Q : B → Prop) (h : ∀ x, P x ↔ Q (F.j x)) :
    Rep F.membership 1 a P ↔ Rep F.firstB 1 (F.j a) Q := by
  constructor
  · intro H y
    obtain ⟨x, rfl⟩ := F.j.surjective y
    exact (F.transport x a).symm.trans ((F.mem1 x a).symm.trans ((H x).trans (h x)))
  · intro H x
    exact (F.mem1 x a).trans ((F.transport x a).trans ((H (F.j x)).trans (h x).symm))

theorem ShiftFrame.singleton_transport (F : ShiftFrame A B) (x s : A) :
    Singleton1 F.membership x s ↔ Singleton1 F.firstB (F.j x) (F.j s) := by
  apply F.rep1_transport
  intro y
  exact ⟨congrArg F.j, fun h => F.j.injective h⟩

theorem ShiftFrame.doubleton_transport (F : ShiftFrame A B) (x y s : A) :
    Doubleton1 F.membership x y s ↔ Doubleton1 F.firstB (F.j x) (F.j y) (F.j s) := by
  apply F.rep1_transport
  intro z
  exact or_congr ⟨congrArg F.j, fun h => F.j.injective h⟩ ⟨congrArg F.j, fun h => F.j.injective h⟩

theorem ShiftFrame.pair_transport (F : ShiftFrame A B) (x y p : A) :
    Pair1 F.membership x y p ↔ Pair1 F.firstB (F.j x) (F.j y) (F.j p) := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    exact ⟨F.j s, F.j t, (F.singleton_transport x s).mp hs,
      (F.doubleton_transport x y t).mp ht, (F.doubleton_transport s t p).mp hp⟩
  · rintro ⟨s, t, hs, ht, hp⟩
    obtain ⟨s', rfl⟩ := F.j.surjective s
    obtain ⟨t', rfl⟩ := F.j.surjective t
    exact ⟨s', t', (F.singleton_transport x s').mpr hs,
      (F.doubleton_transport x y t').mpr ht, (F.doubleton_transport s' t' p).mpr hp⟩

theorem ShiftFrame.triple_transport (F : ShiftFrame A B) (x y z p : A) :
    Triple1 F.membership x y z p ↔ Triple1 F.firstB (F.j x) (F.j y) (F.j z) (F.j p) := by
  constructor
  · rintro ⟨q, hq, hp⟩
    exact ⟨F.j q, (F.pair_transport y z q).mp hq, (F.pair_transport x q p).mp hp⟩
  · rintro ⟨q, hq, hp⟩
    obtain ⟨q', rfl⟩ := F.j.surjective q
    exact ⟨q', (F.pair_transport y z q').mpr hq, (F.pair_transport x q' p).mpr hp⟩

/-- Record codes and graph labels live in different stages. These lemmas
are the label-side bridge for the bounded composition-table computation. -/
theorem ShiftFrame.graph2_transport (F : ShiftFrame A B) (g x y : A) :
    Graph2 F.membership g x y ↔
      ∃ p : B, Pair1 F.firstB (F.j x) (F.j y) p ∧ p ∈ F.b g := by
  constructor
  · rintro ⟨p, hp, hm⟩
    exact ⟨F.j p, (F.pair_transport x y p).mp hp, (F.mem2 p g).mp hm⟩
  · rintro ⟨p, hp, hm⟩
    obtain ⟨p', rfl⟩ := F.j.surjective p
    exact ⟨p', (F.pair_transport x y p').mpr hp, (F.mem2 p' g).mpr hm⟩

theorem ShiftFrame.graph3_transport (F : ShiftFrame A B) (g x y z : A) :
    Graph3 F.membership g x y z ↔
      ∃ p : B, Triple1 F.firstB (F.j x) (F.j y) (F.j z) p ∧ p ∈ F.b g := by
  constructor
  · rintro ⟨p, hp, hm⟩
    exact ⟨F.j p, (F.triple_transport x y z p).mp hp, (F.mem2 p g).mp hm⟩
  · rintro ⟨p, hp, hm⟩
    obtain ⟨p', rfl⟩ := F.j.surjective p
    exact ⟨p', (F.triple_transport x y z p').mpr hp, (F.mem2 p' g).mpr hm⟩

/-- Transport of the first universal object and first powersets along the
inclusion (these are elementary sentences). -/
structure InclusionClosure (F : ShiftFrame A B) : Prop where
  universal : ∃ v : B, ∀ x, F.firstB 1 x v
  universal_up : ∀ v : B, (∀ x, F.firstB 1 x v) → ∀ x, F.firstA 1 x (F.inc v)
  powers : FirstPowersets F.firstB
  powers_up : ∀ a p : B, Rep F.firstB 1 p (fun x => Sub F.firstB 1 x a) →
    Rep F.firstA 1 (F.inc p) (fun x => Sub F.firstA 1 x (F.inc a))

/-- First extensionality descends along the isomorphism. -/
theorem ShiftFrame.extB (F : ShiftFrame A B) (H : Ext F.firstA 1) : Ext F.firstB 1 := by
  intro a b hab
  obtain ⟨a', rfl⟩ := F.j.surjective a
  obtain ⟨b', rfl⟩ := F.j.surjective b
  apply congrArg F.j
  apply H
  intro x
  exact (F.transport x a').trans ((hab (F.j x)).trans (F.transport x b').symm)

theorem ShiftFrame.sub1_transport (F : ShiftFrame A B) (a b : A) :
    Sub F.firstA 1 a b ↔ Sub F.firstB 1 (F.j a) (F.j b) := by
  constructor
  · intro H x hx
    obtain ⟨y, rfl⟩ := F.j.surjective x
    exact (F.transport y b).mp (H y ((F.transport y a).mpr hx))
  · intro H x hx
    exact (F.transport x b).mpr (H (F.j x) ((F.transport x a).mp hx))

theorem ShiftFrame.uv2_of_inclusion (F : ShiftFrame A B) (H : Ext F.firstA 1)
    (I : InclusionClosure F) : UVAt F.membership 2 := by
  obtain ⟨v, hv⟩ := I.universal
  have hA := I.universal_up v hv
  have hf : F.j (F.inc v) = v := by
    apply F.extB H
    intro y
    obtain ⟨x, rfl⟩ := F.j.surjective y
    exact ⟨fun _ => hv _, fun _ => (F.transport x (F.inc v)).mp (hA x)⟩
  refine ⟨F.inc v, fun x => (F.mem1 x _).mpr (hA x), (F.uniform_iff_fixed _).mpr ?_⟩
  rw [hf]

theorem ShiftFrame.up2_of_inclusion (F : ShiftFrame A B) (H : Ext F.firstA 1)
    (I : InclusionClosure F) : UPAt F.membership 2 := by
  intro a ha
  have he := (F.uniform_iff_fixed a).mp ha
  obtain ⟨p, hp⟩ := I.powers (F.j a)
  have hA := I.powers_up (F.j a) p hp
  rw [← he] at hA
  have hf : F.j (F.inc p) = p := by
    apply F.extB H
    intro y
    obtain ⟨x, rfl⟩ := F.j.surjective y
    exact (F.transport x (F.inc p)).symm.trans ((hA x).trans
      ((F.sub1_transport x a).trans (hp (F.j x)).symm))
  refine ⟨F.inc p, ?_, (F.uniform_iff_fixed _).mpr ?_⟩
  · intro x
    change F.membership 1 x (F.inc p) ↔ Sub F.membership 1 x a
    exact (F.mem1 x _).trans ((hA x).trans (by
      constructor
      · intro H' y hy
        exact (F.mem1 y a).mpr (H' y ((F.mem1 y x).mp hy))
      · intro H' y hy
        exact (F.mem1 y a).mp (H' y ((F.mem1 y x).mpr hy))))
  · rw [hf]

/-- All SIX original second-level axioms, on one frame. The input is the
precise auxiliary separation/reservation/closure interface, not the target
`AtLevel` structure itself. -/
theorem ShiftFrame.atLevel2_of_auxiliary (F : ShiftFrame A B)
    (H : Ext F.firstA 1) (S : F.AuxSeparation) (R : ReservationLaws F)
    (I : InclusionClosure F) (C : F.FixedSubsetRep) : AtLevel F.membership 2 :=
  ⟨F.ext2, F.comp2_of_separation S, F.uniformity_of_reservations R,
   F.uv2_of_inclusion H I, F.up2_of_inclusion H I, F.uc2_of_fixedSubsetRep C⟩

end MLEST.CompositionArithmetic
