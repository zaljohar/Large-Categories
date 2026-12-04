import MLEST.TwoLevelCertification
import MLEST.NamedPreservation
import MLEST.MixedTable

/-! Actual link between the conditional two-level theory and the generic
higher-level preservation theorem. The latter preserves reified named
laws, not arbitrary metatheoretic predicates on structures. -/
noncomputable section
namespace MLEST.CompositionArithmetic
open MLEST.Reference

variable {A K : Type} {m : Membership A}

theorem firstFiniteRep (H : FirstFiniteSets m) : FiniteRepAt m 1 := by
  intro s hs
  classical
  obtain ⟨l,hl⟩ := hs
  let t := l.filter (fun x => decide (x ∈ s))
  obtain ⟨a,ha⟩ := H t
  refine ⟨a,fun x => (ha x).trans ?_⟩
  constructor
  · intro hx
    have hh : x ∈ l ∧ x ∈ s := by simpa [t,List.mem_filter] using hx
    exact hh.2
  · intro hx
    have hh : x ∈ l ∧ x ∈ s := ⟨hl x hx,hx⟩
    simpa [t,List.mem_filter] using hh

theorem firstFiniteSets_of_rep (H : FiniteRepAt m 1) : FirstFiniteSets m := by
  intro l
  exact H {x | x ∈ l} ⟨l,fun _ h => h⟩

def TwoLevelTheory.toStage [Nonempty A] [Countable A] (H : TwoLevelTheory m) :
    FiniteStage 2 where
  A := A
  inhabited := inferInstance
  enum := Base.enumerationOfCountable A
  m := m
  ext1 := H.ext1
  levels := by
    intro n hn hnd
    have he : n = 2 := by omega
    subst n
    exact H.at2
  finiteSets := by
    intro n hn hnd
    by_cases he : n = 1
    · subst n
      exact firstFiniteRep H.finite1
    · have he' : n = 2 := by omega
      subst n
      exact finiteRep_of_comp H.at2.comp
  universal := by
    obtain ⟨v,hv,_⟩ := H.at2.uv
    exact ⟨v,hv⟩
  induction := H.ind1

/-- Once the desired extra axioms have been given adequate first-order
translations with common names, they can be retained without any new
higher-level uniformity assumption. -/
theorem TwoLevelTheory.complete_named [Nonempty A] [Countable A]
    (H : TwoLevelTheory m) (t : K → A) {laws : Set (MLEST.Formula K)}
    (hlow : LowLaws laws) (hv : NamedValid m t laws) :
    ∃ (B : Type) (_ : Nonempty B) (m' : Membership B) (t' : K → B),
      Theory m' ∧ FirstFiniteSets m' ∧ NamedValid m' t' laws := by
  obtain ⟨B,hB,m',t',hT,hF,hV⟩ :=
    extend_named_theory hlow (⟨H.toStage,t,hv⟩ : NamedStage K laws 2)
  exact ⟨B,hB,m',t',hT,firstFiniteSets_of_rep hF,hV⟩

/-- A concrete application of the preservation mechanism: first powersets.
All variables are explicitly bound, and no named constants are needed. -/
def firstPowersLaw (K : Type) : MLEST.Formula K :=
  .all 0 (.ex 1 (.all 2 (.iff (.mem 1 (.var 2) (.var 1))
    (.all 3 (.impl (.mem 1 (.var 3) (.var 2)) (.mem 1 (.var 3) (.var 0)))))))

theorem firstPowersLaw_low : (firstPowersLaw K).belowLevel 3 := by
  simp [firstPowersLaw,Formula.belowLevel]

theorem firstPowersLaw_correct (t : K → A) (x : A) :
    (mapFormula t (firstPowersLaw K)).sat m x ↔ FirstPowersets m := by
  simp [firstPowersLaw, mapFormula, mapTerm, Formula.sat, Formula.eval,
    Term.eval, put, FirstPowersets, Rep, Sub]

theorem TwoLevelTheory.complete_firstPowers [Nonempty A] [Countable A]
    (H : TwoLevelTheory m) :
    ∃ (B : Type) (_ : Nonempty B) (m' : Membership B),
      Theory m' ∧ FirstFiniteSets m' ∧ FirstPowersets m' := by
  classical
  let laws : Set (MLEST.Formula Empty) := {firstPowersLaw Empty}
  have hl : LowLaws laws := by
    intro p hp
    have he : p = firstPowersLaw Empty := by simpa [laws] using hp
    rw [he]
    exact firstPowersLaw_low
  let t : Empty → A := Empty.elim
  have hv : NamedValid m t laws := by
    intro p hp x
    have he : p = firstPowersLaw Empty := by simpa [laws] using hp
    rw [he]
    exact (firstPowersLaw_correct t x).mpr H.powers1
  obtain ⟨B,hB,m',t',hT,hF,hV⟩ := H.complete_named t hl hv
  refine ⟨B,hB,m',hT,hF,?_⟩
  exact (firstPowersLaw_correct t' (Classical.choice hB)).mp
    (hV _ (by simp [laws]) (Classical.choice hB))

end MLEST.CompositionArithmetic
