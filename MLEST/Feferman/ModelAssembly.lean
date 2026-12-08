import MLEST.Feferman.ExtendedSchemas

/-! Simultaneous all-level completion. The only low-stage premise is an
actual two-level model of the ORIGINAL expanded checkpoint plus ChoiceAt 2.
All higher FCC and RC stages are constructed by advance_ordered.
The parameter-free schema transfer and original named laws use the SAME
ultraproduct. The low-stage selector theorem is in SecondChoice.lean. -/
noncomputable section
namespace MLEST.Feferman
open MLEST.Reference MLEST.Reference.FinalExpanded
open MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open FirstOrder FirstOrder.Language Filter
open scoped Filter

structure StrengthenedStage (d : Nat) where
  old : NamedStage Names allLaws d
  fcc : ∀ r, 2 ≤ r → r ≤ d → FixedCompAt old.stage.m r
  rc : ∀ r, 2 ≤ r → r ≤ d → ChoiceAt old.stage.m r

theorem advance_strengthened {d : Nat} (hd : 2 ≤ d) (S : StrengthenedStage d) :
    Nonempty (StrengthenedStage (d+1)) := by
  obtain ⟨T,C,hf,hc⟩ := advance_ordered hd S.old.stage
  letI : Nonempty S.old.stage.A := S.old.stage.inhabited
  letI : Nonempty T.A := T.inhabited
  have hlow : ∀ p ∈ allLaws, p.belowLevel (d+1) :=
    fun p hp => below_mono (by omega : 3 ≤ d+1) p (allLaws_low p hp)
  refine ⟨⟨⟨T,C.f ∘ S.old.names,C.namedValid S.old.names hlow S.old.valid⟩,?_,?_⟩⟩
  · intro r hr hrd
    by_cases h : r=d+1
    · subst r; exact hf
    · exact copy_fixedComp hr (by omega) C (S.fcc r hr (by omega))
  · intro r hr hrd
    by_cases h : r=d+1
    · subst r; exact hc
    · exact copy_choice hr (by omega) C (S.rc r hr (by omega))

theorem all_strengthened_stages (S : StrengthenedStage 2) : ∀ i : Nat, Nonempty (StrengthenedStage (i+2)) := by
  intro i
  induction i with
  | zero => exact ⟨S⟩
  | succ i ih => obtain ⟨T⟩ := ih; exact advance_strengthened (by omega : 2 ≤ i+2) T

theorem strengthened_limit (h : ∀ i : Nat, Nonempty (StrengthenedStage (i+2))) :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B), UnlimitedTheory m := by
  classical
  let S : (i : Nat) → StrengthenedStage (i+2) := fun i => Classical.choice (h i)
  let A : Nat → Type := fun i => (S i).old.stage.A
  letI : ∀ i, Nonempty (A i) := fun i => (S i).old.stage.inhabited
  letI : ∀ i, L.Structure (A i) := fun i => structureOf (S i).old.stage.m
  let B := Product A
  letI : Nonempty B := ⟨mk (fun i => Classical.choice (S i).old.stage.inhabited)⟩
  have H (d : Nat) (hd : 1 ≤ d) : Core (membershipOf B) d := by
    apply core_of_valid hd
    intro P c hc w
    apply product_valid c.formula _ w
    filter_upwards [eventual_tail d] with i hi
    intro val
    have Hc : Core (membershipOf (A i)) (i+2) := by
      change Core (@membershipOf (A i) (structureOf (S i).old.stage.m)) (i+2)
      rw [membership_structure]
      exact coreOf (S i).old.stage
    exact core_valid Hc c (Code.allowed_mono (by omega) c hc) val
  let t : Names → B := fun k => mk (fun i => (S i).old.names k)
  have HT : Theory (membershipOf B) := ⟨(H 1 le_rfl).ext1,fun n hn => (H n (by omega)).levels n hn le_rfl,(H 1 le_rfl).induction⟩
  have HV : NamedValid (membershipOf B) t allLaws := by
    intro p hp x
    let q : Names ⊕ Nat → (i : Nat) → A i := Sum.elim
      (fun k i => (S i).old.names k) (fun _ => representative x)
    let w : Names ⊕ Nat → B := fun a => mk (q a)
    have hw : w ∘ prm = t := rfl
    have hx : w (v 0) = x := mk_representative x
    have hf : (unary p 0).Realize w := by
      apply (Ultraproduct.realize_formula_cast (u := UF) (unary p 0) q).mpr
      apply Filter.Eventually.of_forall
      intro i
      apply (unary_realize p 0 (fun a => q a i)).mpr
      change (mapFormula (S i).old.names p).sat
        (@membershipOf (A i) (structureOf (S i).old.stage.m)) (representative x i)
      rw [membership_structure]
      exact (S i).old.valid p hp _
    simpa only [unary_realize,hw,hx] using hf
  -- An arbitrary closed parameter-free law holding eventually transfers
  -- to exactly the same ultraproduct as the five arithmetic names.
  have transfer (p : MLEST.Formula Empty)
      (hp : ∀ᶠ i in (↑UF : Filter Nat), AuxValid (S i).old.stage.m p) : AuxValid (membershipOf B) p := by
    intro x
    let w : Empty ⊕ Nat → B := Sum.elim Empty.elim (fun _ => x)
    have hw : w ∘ prm = (Empty.elim : Empty → B) := by funext a; exact a.elim
    have hf : (unary p 0).Realize w := by
      apply product_valid _ _ w
      filter_upwards [hp] with i hi
      intro v'
      apply (unary_realize p 0 v').mpr
      have he : v' ∘ prm = (Empty.elim : Empty → A i) := by funext a; exact a.elim
      rw [he]
      change (mapFormula Empty.elim p).sat (@membershipOf (A i) (structureOf (S i).old.stage.m)) (v' (v 0))
      rw [membership_structure]
      exact hi _
    have hfx := (unary_realize p 0 w).mp hf
    rw [hw] at hfx
    exact hfx
  have HF : FCC (membershipOf B) := by
    intro r hr p hp
    obtain ⟨q,t',he,_⟩ := recode p
    have hq : FixedAt r q := (fixedAt_map t' r q).mp (he.symm ▸ hp)
    have hv : AuxValid (membershipOf B) (fixedClosedLaw r q) := by
      apply transfer
      filter_upwards [eventual_tail r] with i hi
      apply (fixedClosedLaw_valid _ r q).mpr
      intro u
      exact (S i).fcc r hr (by omega) _ ((fixedAt_map u r q).mpr hq)
    have hrep := (fixedClosedLaw_valid _ r q).mp hv t'
    rwa [he] at hrep
  have HC : RC (membershipOf B) := by
    intro r hr
    have hv : AuxValid (membershipOf B) (choiceLaw (P := Empty) r) := by
      apply transfer
      filter_upwards [eventual_tail r] with i hi
      intro x
      exact (choiceLaw_eval _ r Empty.elim (fun _ => x)).mpr ((S i).rc r hr (by omega))
    exact (choiceLaw_eval _ r Empty.elim (fun _ => Classical.choice inferInstance)).mp (hv (Classical.choice inferInstance))
  exact ⟨B,inferInstance,membershipOf B,
    allLaws_decode HT (firstFiniteSets_of_rep ((H 1 le_rfl).finiteSets 1 le_rfl le_rfl)) t HV,HF,HC⟩

/-- The exact residual low-stage obligation is visible in this statement.
No model-existence conclusion is claimed from a bare abstract reservoir. -/
theorem unlimited_of_twoLevelChoice {A : Type} [Nonempty A] [Countable A] {m : Membership A}
    (H : TwoLevelTheory m) (HC : ChoiceAt m 2) :
    ∃ (B : Type) (_ : Nonempty B) (m' : Membership B), UnlimitedTheory m' := by
  obtain ⟨t,h⟩ := allLaws_valid H
  let S : StrengthenedStage 2 := {
    old := ⟨H.toStage,t,h⟩
    fcc := by
      intro r hr hr'
      have he : r = 2 := by omega
      subst r
      exact fun p hp => H.fixedComp p ((fixedAt_two p).mp hp)
    rc := by
      intro r hr hr'
      have he : r = 2 := by omega
      subst r
      exact HC }
  exact strengthened_limit (all_strengthened_stages S)

end MLEST.Feferman
