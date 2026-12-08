import MLEST.HUInfinity.NNO
import MLEST.Feferman.ModelAssembly

/-! Preserve the additional HU NNO law on the SAME all-level model. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Feferman
open MLEST.Reference MLEST.Reference.FinalExpanded
open MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open FirstOrder FirstOrder.Language Filter
open scoped Filter

/-- Same old named arithmetic witnesses and an additional closed, finite
    low-language sentence asserting the graph-coded HU NNO. -/
def huLaws : Set (MLEST.Formula Names) := allLaws ∪ {nnoLaw}

theorem huLaws_low (p : MLEST.Formula Names) (hp : p ∈ huLaws) : p.belowLevel 3 := by
  rcases hp with h | h
  · exact allLaws_low p h
  · have he : p = nnoLaw := Set.mem_singleton_iff.mp h
    rw [he]
    exact nnoLaw_low

structure HUStage (d : Nat) where
  old : NamedStage Names huLaws d
  fcc : ∀ r, 2 ≤ r → r ≤ d → FixedCompAt old.stage.m r
  rc : ∀ r, 2 ≤ r → r ≤ d → ChoiceAt old.stage.m r

theorem advance_hu {d : Nat} (hd : 2 ≤ d) (S : HUStage d) :
    Nonempty (HUStage (d+1)) := by
  obtain ⟨T,C,hf,hc⟩ := advance_ordered hd S.old.stage
  letI : Nonempty S.old.stage.A := S.old.stage.inhabited
  letI : Nonempty T.A := T.inhabited
  have hlow : ∀ p ∈ huLaws, p.belowLevel (d+1) :=
    fun p hp => below_mono (by omega : 3 ≤ d+1) p (huLaws_low p hp)
  refine ⟨⟨⟨T,C.f ∘ S.old.names,C.namedValid S.old.names hlow S.old.valid⟩,?_,?_⟩⟩
  · intro r hr hrd
    by_cases h : r=d+1
    · subst r; exact hf
    · exact copy_fixedComp hr (by omega) C (S.fcc r hr (by omega))
  · intro r hr hrd
    by_cases h : r=d+1
    · subst r; exact hc
    · exact copy_choice hr (by omega) C (S.rc r hr (by omega))

theorem all_hu_stages (S : HUStage 2) : ∀ i : Nat, Nonempty (HUStage (i+2)) := by
  intro i
  induction i with
  | zero => exact ⟨S⟩
  | succ i ih => obtain ⟨T⟩ := ih; exact advance_hu (by omega : 2 ≤ i+2) T

theorem hu_limit (h : ∀ i : Nat, Nonempty (HUStage (i+2))) :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B), UnlimitedTheory m ∧ HasHUNNO m := by
  classical
  let S : (i : Nat) → HUStage (i+2) := fun i => Classical.choice (h i)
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
  have HV : NamedValid (membershipOf B) t huLaws := by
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
  have Vbase : NamedValid (membershipOf B) t allLaws :=
    fun p hp => HV p (Or.inl hp)
  have hn : HasHUNNO (membershipOf B) :=
    (nnoLaw_correct (membershipOf B) t (fun _ => Classical.choice inferInstance)).mp
      (HV nnoLaw (Or.inr (by simp)) (Classical.choice inferInstance))
  exact ⟨B,inferInstance,membershipOf B,
    ⟨allLaws_decode HT (firstFiniteSets_of_rep ((H 1 le_rfl).finiteSets 1 le_rfl le_rfl)) t Vbase,HF,HC⟩,hn⟩

/-- The exact residual low-stage obligation is visible in this statement.
No model-existence conclusion is claimed from a bare abstract reservoir. -/
theorem unlimited_hu_of_twoLevelChoice {A : Type} [Nonempty A] [Countable A] {m : Membership A}
    (H : TwoLevelTheory m) (HC : ChoiceAt m 2) (HN : HasHUNNO m) :
    ∃ (B : Type) (_ : Nonempty B) (m' : Membership B), UnlimitedTheory m' ∧ HasHUNNO m' := by
  obtain ⟨t,h⟩ := allLaws_valid H
  have hv : NamedValid m t huLaws := by
    intro p hp x
    rcases hp with hp | hp
    · exact h p hp x
    · have he : p = nnoLaw := Set.mem_singleton_iff.mp hp
      rw [he]
      exact (nnoLaw_correct m t (fun _ => x)).mpr HN
  let S : HUStage 2 := {
    old := ⟨H.toStage,t,hv⟩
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
  exact hu_limit (all_hu_stages S)

end MLEST.HUInfinity
