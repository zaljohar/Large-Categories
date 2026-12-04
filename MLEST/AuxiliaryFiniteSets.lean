import MLEST.AuxiliaryOpenFormula

/-! A finite-code closure scheme is unnecessary: two first-order laws,
empty code and insertion of a single stage label, suffice. Transfer them
before externally inducting on a finite list. Internal finiteness in the
shifted diagram is never identified with external finiteness. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic
variable {A : Type}

namespace AuxLaw

def finiteEmpty : MLEST.Formula Empty :=
  .all 0 (.impl (atom 1 0 0) (.ex 1 (.conj (atom 6 0 1)
    (.conj (atom 9 1 1) (.all 2 (.neg (atom 8 2 1)))))))

def finiteInsert : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.impl (atom 6 0 1) (.impl (atom 9 1 1)
    (.impl (atom 5 0 2) (.ex 3 (.conj (atom 6 0 3) (.conj (atom 9 3 3)
      (.all 4 (.iff (atom 8 4 3) (.disj (atom 8 4 1) (equal 4 2))))))))))))

theorem finiteEmpty_low : finiteEmpty.belowLevel 10 := by
  simp [finiteEmpty,atom,MLEST.Formula.belowLevel]
theorem finiteInsert_low : finiteInsert.belowLevel 10 := by
  simp [finiteInsert,atom,equal,MLEST.Formula.belowLevel]

variable (m : Membership A) [Nonempty A]

theorem finiteEmpty_correct : AuxValid m finiteEmpty ↔
    ∀ i, m 1 i i → ∃ s, m 6 i s ∧ m 9 s s ∧ ∀ x, ¬ m 8 x s := by
  constructor
  · intro h
    simpa [finiteEmpty,atom,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,
      MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [finiteEmpty,atom,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,
      MLEST.Term.eval,put] using h

theorem finiteInsert_correct : AuxValid m finiteInsert ↔
    ∀ i s a, m 6 i s → m 9 s s → m 5 i a →
      ∃ t, m 6 i t ∧ m 9 t t ∧ ∀ x, m 8 x t ↔ m 8 x s ∨ x = a := by
  constructor
  · intro h
    simpa [finiteInsert,atom,equal,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,
      MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [finiteInsert,atom,equal,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,
      MLEST.Term.eval,put] using h

end AuxLaw

namespace GroundArrayData
variable (G : GroundArrayData)
local notation "r" => G.auxiliaryMembership

/-- Finite represented first extensions are already in the reservoir. -/
theorem firstExtension_at (i : Nat) (a : (groundStage G.seed i).A) :
    G.hasCodeAt i (G.firstExtension i a) :=
  ⟨oldMap (groundStage G.seed i).m 2 a,(G.R i).allDef (old_def _ _ le_rfl a),rfl⟩

theorem ground_finite_empty : AuxValid r AuxLaw.finiteEmpty := by
  apply (AuxLaw.finiteEmpty_correct r).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := G.index_view hi
  obtain ⟨a,ha⟩ := (groundStage G.seed n).finiteSets 1 le_rfl le_rfl ∅ ⟨[],by simp⟩
  let s := G.firstExtension n a
  have he : oldMap (groundStage G.seed n).m 2 a = ∅ := Set.ext ha
  have hs : s.val = ∅ := by
    change labelSet G.seed n (oldMap (groundStage G.seed n).m 2 a) = ∅
    rw [he]
    simp [labelSet]
  refine ⟨G.codeNode s,G.firstExtension_at n a,?_,?_⟩
  · change s.val.Finite
    rw [hs]
    exact Set.finite_empty
  · intro x h
    obtain ⟨y,_,hy⟩ := G.incident_view h
    rw [hs] at hy
    exact hy

theorem ground_finite_insert : AuxValid r AuxLaw.finiteInsert := by
  apply (AuxLaw.finiteInsert_correct r).mpr
  intro i s a hi hs ha
  obtain ⟨n,t,rfl,rfl,ht⟩ := G.reservoir_view hi
  obtain ⟨y,rfl⟩ := G.atNode_view ha
  obtain ⟨u,hu,he⟩ := ht
  have hf : t.val.Finite := hs
  obtain ⟨l,hl⟩ := G.covered_of_label_finite n u (by rwa [he])
  let v : Set (groundStage G.seed n).A := insert y u
  have hv : Covered v := by
    refine ⟨y::l,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · simp
    · exact List.mem_cons.mpr (Or.inr (hl _ h))
  obtain ⟨b,hb⟩ := (groundStage G.seed n).finiteSets 1 le_rfl le_rfl v hv
  let q := G.firstExtension n b
  have hb' : oldMap (groundStage G.seed n).m 2 b = v := Set.ext hb
  have hq : q.val = insert (groundLabel G.seed n y) t.val := by
    change labelSet G.seed n (oldMap (groundStage G.seed n).m 2 b) = _
    rw [hb',← he]
    simp [v,labelSet,Set.image_insert_eq]
  refine ⟨G.codeNode q,G.firstExtension_at n b,?_,?_⟩
  · change q.val.Finite
    rw [hq]
    exact hf.insert _
  · intro x
    cases x with
    | inr l => simp [auxiliaryMembership,codeNode,atNode,labelNode]
    | inl x =>
      cases x <;> simp [auxiliaryMembership,codeNode,atNode,labelNode,hq,Set.mem_insert_iff,or_comm,eq_comm]

end GroundArrayData

namespace CountableStageDiagram
variable {G : GroundArrayData} (D : CountableStageDiagram G)

/-- External induction on a given list is legitimate. At each step the
transferred internal-finiteness predicate supplies the next code. -/
theorem stage_finite_code (i : Int) (l : List (D.Stage i)) :
    ∃ s, D.m 6 (D.c i) s ∧ D.m 9 s s ∧
      ∀ x, D.m 8 x s ↔ x ∈ l.map Subtype.val := by
  letI : Nonempty D.B := D.inhabited
  have h0 := (AuxLaw.finiteEmpty_correct D.m).mp
    ((D.transfer _ _ AuxLaw.finiteEmpty_low).mp G.ground_finite_empty)
  have hI := (AuxLaw.finiteInsert_correct D.m).mp
    ((D.transfer _ _ AuxLaw.finiteInsert_low).mp G.ground_finite_insert)
  induction l with
  | nil =>
    obtain ⟨s,hs,hf,hx⟩ := h0 (D.c i) (D.sort i)
    exact ⟨s,hs,hf,fun x => by simp [hx x]⟩
  | cons a l ih =>
    obtain ⟨s,hs,hf,hmem⟩ := ih
    obtain ⟨t,ht,htf,htmem⟩ := hI _ _ _ hs hf a.property
    refine ⟨t,ht,htf,?_⟩
    intro x
    rw [htmem,hmem,List.map_cons,List.mem_cons]
    exact or_comm

theorem stage_first_finite_sets (i : Int) : FirstFiniteSets (D.first i) := by
  letI : Nonempty D.B := D.inhabited
  intro l
  obtain ⟨s,hs,hf,hmem⟩ := D.stage_finite_code i l
  have h := (AuxLaw.finiteRep_correct D.m).mp
    ((D.transfer _ _ AuxLaw.finiteRep_low).mp G.ground_finite_rep)
  obtain ⟨a,ha,hex⟩ := h _ _ hs hf
  refine ⟨⟨a,ha⟩,?_⟩
  intro x
  change (1 = 1 ∧ D.m 7 x.val a) ↔ x ∈ l
  have he : D.m 7 x.val a ↔ D.m 8 x.val s :=
    ⟨fun hx => (hex _).mpr ⟨x.property,hx⟩,fun hx => ((hex _).mp hx).2⟩
  rw [he,hmem]
  constructor
  · rintro ⟨_,hxl⟩
    obtain ⟨y,hy,heq⟩ := List.mem_map.mp hxl
    have hh : y = x := Subtype.ext heq
    rwa [hh] at hy
  · intro hx
    exact ⟨rfl,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem frame_first_finite_sets : FirstFiniteSets D.frame.membership := by
  intro l
  obtain ⟨a,ha⟩ := D.stage_first_finite_sets 0 l
  exact ⟨a,fun x => (D.frame.mem1 x a).trans (ha x)⟩

theorem frame_first_powers : FirstPowersets D.frame.membership := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.powerExists_correct D.m).mp
    ((D.transfer _ _ AuxLaw.powerExists_low).mp G.ground_power_exists)
  intro a
  obtain ⟨p,hp,hpow⟩ := h (D.c 0) a.val a.property
  let b : D.Upper := ⟨p,hp⟩
  have hb := (D.stage_power 0 a b).mp hpow
  refine ⟨b,?_⟩
  intro x
  have hs : Sub D.frame.firstA 1 x a ↔ Sub D.frame.membership 1 x a := by
    constructor
    · intro H y hy
      exact (D.frame.mem1 y a).mpr (H y ((D.frame.mem1 y x).mp hy))
    · intro H y hy
      exact (D.frame.mem1 y a).mp (H y ((D.frame.mem1 y x).mpr hy))
  exact (D.frame.mem1 x b).trans ((hb x).trans hs)

end CountableStageDiagram

/-- All properties below belong to one and the same extracted frame.
Comprehension, conditional uniformity, induction and the additional
arithmetic and composition requirements are NOT claimed here. -/
theorem exists_countable_structural_frame :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ Ext F.membership 2 ∧
        UVAt F.membership 2 ∧ UPAt F.membership 2 ∧ UCAt F.membership 2 ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,
    D.stage_countable (-1),D.frame,D.frame_extensional.1,D.frame_extensional.2,
    D.frame_uv2,D.frame_up2,D.frame_uc2,D.frame_first_finite_sets,D.frame_first_powers⟩

end MLEST.Reference
