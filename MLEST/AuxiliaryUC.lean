import MLEST.AuxiliaryAssignment

/-! Internal finiteness, not metatheoretic finiteness, is transferred
through the shifted auxiliary diagram. All finite-representation and
enumeration assertions below are first-order. Their ground proofs use
actual finite sets; their shifted interpretations need not be externally
finite. This module targets unrestricted UC at the second level. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic
variable {A : Type}

def ExactFirst (m : Membership A) (i s a : A) : Prop :=
  ∀ x, m 8 x s ↔ m 5 i x ∧ m 7 x a

def AuxEnum (m : Membership A) (s i x : A) : Prop :=
  ∃ t, m 13 t t ∧ m 100 t s ∧ m 101 t i ∧ m 102 t x

namespace AuxLaw

-- Variables 7 and 8 are locally bound, distinct from every argument.
def exactFirst (i s a : Nat) : MLEST.Formula Empty :=
  .all 7 (.iff (atom 8 7 s) (.conj (atom 5 i 7) (atom 7 7 a)))

def enum (s i x : Nat) : MLEST.Formula Empty :=
  .ex 8 (.conj (atom 13 8 8) (.conj (atom 100 8 s)
    (.conj (atom 101 8 i) (atom 102 8 x))))

def finiteRep : MLEST.Formula Empty :=
  .all 0 (.all 1 (.impl (atom 6 0 1) (.impl (atom 9 1 1)
    (.ex 2 (.conj (atom 5 0 2) (exactFirst 0 1 2))))))

def finiteStable : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.impl (atom 4 0 1)
    (.impl (atom 5 0 2) (.impl (atom 3 3 3) (.impl (atom 9 3 3)
      (.impl (exactFirst 0 3 2) (exactFirst 1 3 2)))))))))

def enumTotal : MLEST.Formula Empty :=
  .all 0 (.all 1 (.impl (atom 3 0 0) (.impl (.neg (atom 9 0 0))
    (.impl (atom 1 1 1) (.ex 2 (.conj (atom 8 2 0) (enum 0 1 2)))))))

def enumInjective : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.impl (enum 0 1 3)
    (.impl (enum 0 2 3) (equal 1 2))))))

theorem finiteRep_low : finiteRep.belowLevel 104 := by
  simp [finiteRep,exactFirst,atom,MLEST.Formula.belowLevel]
theorem finiteStable_low : finiteStable.belowLevel 104 := by
  simp [finiteStable,exactFirst,atom,MLEST.Formula.belowLevel]
theorem enumTotal_low : enumTotal.belowLevel 104 := by
  simp [enumTotal,enum,atom,MLEST.Formula.belowLevel]
theorem enumInjective_low : enumInjective.belowLevel 104 := by
  simp [enumInjective,enum,atom,equal,MLEST.Formula.belowLevel]

variable (m : Membership A) [Nonempty A]

theorem finiteRep_correct : AuxValid m finiteRep ↔
    ∀ i s, m 6 i s → m 9 s s → ∃ a, m 5 i a ∧ ExactFirst m i s a := by
  constructor
  · intro h
    simpa [finiteRep,exactFirst,atom,ExactFirst,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [finiteRep,exactFirst,atom,ExactFirst,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem finiteStable_correct : AuxValid m finiteStable ↔
    ∀ i k a s, m 4 i k → m 5 i a → m 3 s s → m 9 s s →
      ExactFirst m i s a → ExactFirst m k s a := by
  constructor
  · intro h
    simpa [finiteStable,exactFirst,atom,ExactFirst,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [finiteStable,exactFirst,atom,ExactFirst,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem enumTotal_correct : AuxValid m enumTotal ↔
    ∀ s i, m 3 s s → ¬ m 9 s s → m 1 i i → ∃ x, m 8 x s ∧ AuxEnum m s i x := by
  constructor
  · intro h
    simpa [enumTotal,enum,atom,AuxEnum,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [enumTotal,enum,atom,AuxEnum,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem enumInjective_correct : AuxValid m enumInjective ↔
    ∀ s i k x, AuxEnum m s i x → AuxEnum m s k x → i = k := by
  constructor
  · intro h
    simpa [enumInjective,enum,atom,equal,AuxEnum,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [enumInjective,enum,atom,equal,AuxEnum,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

end AuxLaw

namespace GroundArrayData
variable (G : GroundArrayData)
local notation "r" => G.auxiliaryMembership

/-- Actual finiteness in the ground is converted into the old finite
list interface. No such conversion is used after taking the shift. -/
theorem covered_of_finite {X : Type} {s : Set X} (h : s.Finite) : Covered s := by
  classical
  refine ⟨h.toFinset.toList,?_⟩
  intro x hx
  simpa using hx

theorem covered_of_label_finite (i : Nat) (s : Set (groundStage G.seed i).A)
    (h : (labelSet G.seed i s).Finite) : Covered s := by
  obtain ⟨l,hl⟩ := covered_of_finite h
  obtain ⟨t,ht⟩ := preimage_list (groundLabel_injective G.seed i) l
  exact ⟨t,fun x hx => ht x (hl _ ⟨x,hx,rfl⟩)⟩

theorem ground_finite_rep : AuxValid r AuxLaw.finiteRep := by
  apply (AuxLaw.finiteRep_correct r).mpr
  intro i s hi hf
  obtain ⟨n,t,rfl,rfl,ht⟩ := G.reservoir_view hi
  obtain ⟨u,hu,he⟩ := ht
  have hfinite : t.val.Finite := hf
  have hcovered : Covered u := G.covered_of_label_finite n u (by rwa [he])
  obtain ⟨a,ha⟩ := (groundStage G.seed n).finiteSets 1 le_rfl le_rfl u hcovered
  have hext : oldMap (groundStage G.seed n).m 2 a = u := Set.ext ha
  have hcode : G.firstExtension n a = t := by
    apply Subtype.ext
    change labelSet G.seed n (oldMap (groundStage G.seed n).m 2 a) = t.val
    rw [hext,he]
  refine ⟨G.labelNode (groundLabel G.seed n a),⟨a,rfl⟩,?_⟩
  intro x
  rw [← hcode]
  exact G.firstExtension_incidence n a x

theorem ground_finite_stable : AuxValid r AuxLaw.finiteStable := by
  apply (AuxLaw.finiteStable_correct r).mpr
  intro i k a s hik ha hs hf hexact
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨n',a',hn,rfl⟩ := G.stage_view ha
  have hn' : n = n' := G.indexNode_inj hn
  subst n'
  obtain ⟨t,rfl⟩ := G.code_view hs
  have hcode : t = G.firstExtension n a' := by
    apply G.code_ext
    intro x
    exact (hexact (G.labelNode x)).trans (G.firstExtension_incidence n a' (G.labelNode x)).symm
  subst t
  have hc : Covered (oldMap (groundStage G.seed n).m 2 a') :=
    G.covered_of_label_finite n _ hf
  have hstable := G.firstExtension_finite_stable n l hnl a' hc
  intro x
  rw [← hstable]
  have h := G.firstExtension_incidence l ((pathBetween G.seed n l hnl).copy.f a') x
  rw [groundLabel_between] at h
  exact h

theorem enum_tag_view {t : G.Node} (ht : r 13 t t) :
    ∃ (s : G.Code) (n : Nat) (x : G.Labels),
      t = .inr [.code s,.index n,.label x] ∧ G.enumTest s n x := by
  cases t with
  | inl a => cases a <;> simp [auxiliaryMembership] at ht
  | inr l =>
    rcases l with _ | ⟨a,l⟩
    · simp [auxiliaryMembership] at ht
    rcases l with _ | ⟨b,l⟩
    · cases a <;> simp [auxiliaryMembership] at ht
    rcases l with _ | ⟨c,l⟩
    · cases a <;> cases b <;> simp [auxiliaryMembership] at ht
    cases l with
    | nil =>
      cases a <;> cases b <;> cases c <;> simp [auxiliaryMembership] at ht
      exact ⟨_,_,_,rfl,ht⟩
    | cons d l =>
      cases a <;> cases b <;> cases c <;> simp [auxiliaryMembership] at ht

theorem enum_view {s i x : G.Node} (h : AuxEnum r s i x) :
    ∃ (t : G.Code) (n : Nat) (y : G.Labels),
      s = G.codeNode t ∧ i = G.indexNode n ∧ x = G.labelNode y ∧ G.enumTest t n y := by
  obtain ⟨q,hq,hs,hi,hx⟩ := h
  obtain ⟨t,n,y,rfl,ht⟩ := G.enum_tag_view hq
  have hs' : s = G.codeNode t := by
    cases s with
    | inr l => simp [auxiliaryMembership] at hs
    | inl s => simpa [auxiliaryMembership,codeNode,eq_comm] using hs
  have hi' : i = G.indexNode n := by
    cases i with
    | inr l => simp [auxiliaryMembership] at hi
    | inl i => simpa [auxiliaryMembership,indexNode,eq_comm] using hi
  have hx' : x = G.labelNode y := by
    cases x with
    | inr l => simp [auxiliaryMembership] at hx
    | inl x => simpa [auxiliaryMembership,labelNode,eq_comm] using hx
  exact ⟨t,n,y,hs',hi',hx',ht⟩

theorem enum_nodes (s : G.Code) (n : Nat) (x : G.Labels) (h : G.enumTest s n x) :
    AuxEnum r (G.codeNode s) (G.indexNode n) (G.labelNode x) := by
  refine ⟨.inr [.code s,.index n,.label x],?_⟩
  simp [auxiliaryMembership,codeNode,indexNode,labelNode,h]

theorem ground_enum_total : AuxValid r AuxLaw.enumTotal := by
  apply (AuxLaw.enumTotal_correct r).mpr
  intro s i hs hn hi
  obtain ⟨t,rfl⟩ := G.code_view hs
  obtain ⟨n,rfl⟩ := G.index_view hi
  obtain ⟨x,hx⟩ := G.enum_total t hn n
  exact ⟨G.labelNode x,G.enum_mem t n x hx,G.enum_nodes t n x hx⟩

theorem ground_enum_injective : AuxValid r AuxLaw.enumInjective := by
  apply (AuxLaw.enumInjective_correct r).mpr
  intro s i k x h₁ h₂
  obtain ⟨t,n,y,rfl,rfl,rfl,ht⟩ := G.enum_view h₁
  obtain ⟨t',l,y',hs,rfl,hx,ht'⟩ := G.enum_view h₂
  simp [codeNode,labelNode] at hs hx
  subst t'; subst y'
  exact congrArg G.indexNode (G.enum_inj t n l y ht ht')

end GroundArrayData

namespace CountableStageDiagram
variable {G : GroundArrayData} (D : CountableStageDiagram G)

theorem enum_shift {s i x : D.B} (h : AuxEnum D.m s i x) :
    AuxEnum D.m (D.j s) (D.j i) (D.j x) := by
  obtain ⟨t,ht,hs,hi,hx⟩ := h
  exact ⟨D.j t,(D.preserves 13 _ _ (by omega)).mp ht,
    (D.preserves 100 _ _ (by omega)).mp hs,(D.preserves 101 _ _ (by omega)).mp hi,
    (D.preserves 102 _ _ (by omega)).mp hx⟩

/-- Every code all of whose incident labels are fixed by the shift is
itself fixed and internally finite. The moved index is a stage index,
not an externally quantified nonstandard natural. -/
theorem fixed_code_finite (s : D.B) (hs : D.m 3 s s)
    (hmem : ∀ x, D.m 8 x s → D.j x = x) : D.j s = s ∧ D.m 9 s s := by
  letI : Nonempty D.B := D.inhabited
  have hfix : D.j s = s := by
    apply D.code_ext _ _ ((D.preserves 3 _ _ (by omega)).mp hs) hs
    intro x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := D.j.surjective x
      have hy := (D.preserves 8 y s (by omega)).mpr hx
      rwa [hmem y hy]
    · intro hx
      have hh := (D.preserves 8 x s (by omega)).mp hx
      rwa [hmem x hx] at hh
  refine ⟨hfix,?_⟩
  by_contra hnot
  have htotal := (AuxLaw.enumTotal_correct D.m).mp
    ((D.transfer _ _ AuxLaw.enumTotal_low).mp G.ground_enum_total)
  have hinj := (AuxLaw.enumInjective_correct D.m).mp
    ((D.transfer _ _ AuxLaw.enumInjective_low).mp G.ground_enum_injective)
  obtain ⟨x,hx,he⟩ := htotal s (D.c 0) hs hnot (D.sort 0)
  have he' := D.enum_shift he
  rw [hfix,hmem x hx,D.shift 0] at he'
  have heq := D.distinct (hinj _ _ _ _ he he')
  omega

/-- Discharge the fixed-subset representation hypothesis of the original
ShiftFrame certification. Finite stability and first extensionality
force the old representative to be fixed. -/
theorem fixedSubsetRep : D.frame.FixedSubsetRep := by
  letI : Nonempty D.B := D.inhabited
  rintro s ⟨a,rfl⟩ hfixed
  let t := D.assigned a
  have hmem (x : D.B) (hx : D.m 8 x t) : D.j x = x := by
    have hx' := D.code_subset _ _ _ (D.assigned_spec a).1 hx
    have h := hfixed ⟨x,hx'⟩ hx
    exact congrArg Subtype.val h
  obtain ⟨htfix,htfin⟩ := D.fixed_code_finite t (D.assigned_spec a).2.1 hmem
  have hrep := (AuxLaw.finiteRep_correct D.m).mp
    ((D.transfer _ _ AuxLaw.finiteRep_low).mp G.ground_finite_rep)
  have hstable := (AuxLaw.finiteStable_correct D.m).mp
    ((D.transfer _ _ AuxLaw.finiteStable_low).mp G.ground_finite_stable)
  obtain ⟨q,hq,hqext⟩ := hrep _ t (D.assigned_spec a).1 htfin
  let b : D.Lower := ⟨q,hq⟩
  have hqUp := hstable _ _ q t (D.ordered (-1) 0 (by decide)) hq
    (D.assigned_spec a).2.1 htfin hqext
  have hqfixed : D.frame.j (D.frame.inc b) = b := by
    apply D.first_ext (-1)
    intro x
    have hxUp : D.m 5 (D.c 0) (D.j.symm x.val) :=
      (D.shift_stage 0 (D.j.symm x.val)).mpr (by simpa using x.property)
    have h₁ : D.m 8 (D.j.symm x.val) t ↔ D.m 7 (D.j.symm x.val) q :=
      (hqUp _).trans ⟨fun h => h.2,fun h => ⟨hxUp,h⟩⟩
    have h₂ := D.preserves 8 (D.j.symm x.val) t (by omega)
    have h₃ := D.preserves 7 (D.j.symm x.val) q (by omega)
    rw [D.j.apply_symm_apply,htfix] at h₂
    rw [D.j.apply_symm_apply] at h₃
    have he₁ : D.m 8 x.val t ↔ D.m 7 x.val (D.j q) :=
      h₂.symm.trans (h₁.trans h₃)
    have he₂ : D.m 8 x.val t ↔ D.m 7 x.val q :=
      (hqext _).trans ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩
    change (1 = 1 ∧ D.m 7 x.val (D.j q)) ↔ (1 = 1 ∧ D.m 7 x.val q)
    exact and_congr Iff.rfl (he₁.symm.trans he₂)
  refine ⟨b,?_,hqfixed⟩
  ext x
  change (1 = 1 ∧ D.m 7 x.val q) ↔ D.m 8 x.val t
  exact ⟨fun h => (hqext _).mpr ⟨x.property,h.2⟩,
    fun h => ⟨rfl,((hqext _).mp h).2⟩⟩

theorem frame_uc2 : UCAt D.frame.membership 2 :=
  D.frame.uc2_of_fixedSubsetRep D.fixedSubsetRep

end CountableStageDiagram

/-- Structural model-existence milestone including unrestricted UC₂.
No new mathematical assumptions in the statement. The other second-
level axioms and the categorical/arithmetic requirements remain open
formalization obligations. -/
theorem exists_countable_frame_with_uc2 :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ Ext F.membership 2 ∧ UCAt F.membership 2 := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,
    D.stage_countable (-1),D.frame,D.frame_extensional.1,D.frame_extensional.2,D.frame_uc2⟩

end MLEST.Reference
