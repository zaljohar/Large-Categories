import MLEST.AuxiliaryQuery
import MLEST.Soundness

/-! Fixed-container separation: ground hull separation, a finite-parameter
first-order schema in the auxiliary diagram, and extraction of its codes.
No unrestricted second-container quantification is used. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic
open FirstOrder FirstOrder.Language

namespace StageQuery
variable {P X : Type}

theorem fixed_map {Q : Type} (f : P → Q) (p : MLEST.Formula P) :
    FixedContainerFormula (mapFormula f p) ↔ FixedContainerFormula p := by
  induction p with
  | eq a b => rfl
  | mem n a b => cases b <;> rfl
  | neg p ih | all _ p ih | ex _ p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact and_congr ihp ihq

/-- Each individual formula requires only finitely many literal parameters.
The extra default ensures the recoding type is nonempty. -/
theorem finite_recode [Nonempty X] (p : MLEST.Formula X) (hp : FixedContainerFormula p) :
    ∃ (P : Type) (_ : Fintype P) (q : MLEST.Formula P) (t : P → X),
      mapFormula t q = p ∧ FixedContainerFormula q := by
  classical
  let d : X := Classical.choice inferInstance
  let l : Finset X := (formulaParams p).toFinset ∪ {d}
  let g : X → ↥l := fun a => if h : a ∈ l then ⟨a,h⟩ else ⟨d,by simp [l]⟩
  refine ⟨↥l,inferInstance,mapFormula g p,Subtype.val,?_,(fixed_map g p).mpr hp⟩
  rw [map_comp]
  apply map_fixed
  apply Formula.good_mono _ p (params_good p)
  intro a ha
  have h : a ∈ l := by simp [l,ha]
  simp [Function.comp_def,g,h]

/-- Separate label and code inputs are admitted by the same hull. -/
theorem ground_hull_query (S : FiniteStage 1) (R : GroundReservoir S)
    (H : IsGroundHull S R) (p : MLEST.Formula P) (hp : FixedContainerFormula p)
    (t : P → S.A) (s : P → Set S.A) (hs : ∀ a, s a ∈ R.R) :
    query S.m t s p ∈ R.R := by
  classical
  let Z := ReservoirDomain S.A
  let M := reservoirMembership (S.m 1)
  letI : L.Structure Z := structureOf M
  obtain ⟨H₀,hlabels,hR⟩ := H
  let d : S.A := Classical.choice S.inhabited
  letI : Nonempty ↥H₀ := ⟨⟨Sum.inl d,hlabels d⟩⟩
  let ρ : Params P → ↥H₀
    | none => ⟨Sum.inl d,hlabels d⟩
    | some (.inl a) => ⟨Sum.inl (t a),hlabels (t a)⟩
    | some (.inr a) => ⟨Sum.inr (s a),by have h := hs a; rw [hR] at h; exact h⟩
  let q := compile .hull p (fun _ => 0)
  obtain ⟨u,hu,hdef⟩ := reservoir_hull_separation (S.m 1)
    (membership_structure M) H₀ hlabels (mapFormula ρ q)
  have hEq : u = query S.m t s p := by
    ext x
    have h := hdef x
    rw [map_comp,membership_structure] at h
    apply h.trans
    apply unary_correct .hull S.m M (Sum.inl : S.A → Z) (fun _ _ h => Sum.inl.inj h)
      t s (H₀.subtype ∘ ρ) _ _ _ _ p hp (fun _ => Sum.inl x) x rfl
    · intro a; rfl
    · intro y; cases y <;> simp [Mode.guardSem,M,reservoirMembership]
    · intro a b; rfl
    · intro a b; rfl
  rw [← hEq,hR]
  exact hu

/-- Finite conjunction of the input-domain checks. -/
def guardInputs (l : List P) : MLEST.Formula (Params P) :=
  match l with
  | [] => .eq (.par none) (.par none)
  | a :: l => .conj (.conj (.mem 5 (.par none) (.par (label a)))
      (.mem 6 (.par none) (.par (code a)))) (guardInputs l)

theorem guardInputs_correct {Y : Type} (m : Membership Y) (ρ : Params P → Y)
    (w : Nat → Y) (l : List P) :
    (mapFormula ρ (guardInputs l)).eval m w ↔
      ∀ a ∈ l, m 5 (ρ none) (ρ (label a)) ∧ m 6 (ρ none) (ρ (code a)) := by
  induction l with
  | nil => simp [guardInputs,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval]
  | cons a l ih =>
    simp only [guardInputs,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,ih]
    constructor
    · rintro ⟨ha,hl⟩ b hb
      rcases List.mem_cons.mp hb with h | h
      · subst b; exact ha
      · exact hl b h
    · intro h
      exact ⟨h a List.mem_cons_self,fun b hb => h b (List.mem_cons.mpr (Or.inr hb))⟩

theorem guardInputs_low (l : List P) : (guardInputs l).belowLevel 9 := by
  induction l <;> simp [guardInputs,MLEST.Formula.belowLevel, *]

def sepLaw (p : MLEST.Formula P) (l : List P) : MLEST.Formula (Params P) :=
  .impl (.mem 1 (.par none) (.par none)) (.impl (guardInputs l)
    (.ex 1 (.conj (.mem 6 (.par none) (.var 1))
      (.all 0 (.impl (.mem 5 (.par none) (.var 0))
        (.iff (.mem 8 (.var 0) (.var 1)) (compile .stage p (fun _ => 0))))))))

theorem sepLaw_low (p : MLEST.Formula P) (l : List P) : (sepLaw p l).belowLevel 9 := by
  simp [sepLaw,MLEST.Formula.belowLevel,guardInputs_low,compile_low]

theorem sepLaw_correct {Y : Type} (m : Membership Y) (ρ : Params P → Y)
    (w : Nat → Y) (p : MLEST.Formula P) (l : List P) :
    (mapFormula ρ (sepLaw p l)).eval m w ↔
      (m 1 (ρ none) (ρ none) →
      (∀ a ∈ l, m 5 (ρ none) (ρ (label a)) ∧ m 6 (ρ none) (ρ (code a))) →
      ∃ s, m 6 (ρ none) s ∧ ∀ x, m 5 (ρ none) x →
        (m 8 x s ↔ (mapFormula ρ (compile .stage p (fun _ => 0))).eval m (put (put w 1 s) 0 x))) := by
  simp [sepLaw,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,guardInputs_correct,put]

end StageQuery

namespace GroundArrayData
open StageQuery
variable (G : GroundArrayData) {P : Type}
local notation "r" => G.auxiliaryMembership

theorem atNode_injective (i : Nat) : Function.Injective (G.atNode i) := by
  intro a b h
  apply groundLabel_injective G.seed i
  exact Atom.label.inj (Sum.inl.inj h)

theorem atNode_guard (i : Nat) (x : G.Node) : r 5 (G.indexNode i) x ↔ ∃ a, G.atNode i a = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := G.atNode_view h
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,rfl⟩; exact G.atNode_stage i a

theorem codeNode_at (i : Nat) (s : Set (groundStage G.seed i).A) (hs : s ∈ (G.R i).R) :
    r 6 (G.indexNode i) (G.codeNode (G.code i s hs)) := ⟨s,hs,rfl⟩

theorem codeNode_test (i : Nat) (s : Set (groundStage G.seed i).A) (hs : s ∈ (G.R i).R)
    (a : (groundStage G.seed i).A) :
    r 8 (G.atNode i a) (G.codeNode (G.code i s hs)) ↔ a ∈ s :=
  labelSet_mem G.seed i s a

theorem codeNode_at_view (i : Nat) (y : G.Node) (hy : r 6 (G.indexNode i) y) :
    ∃ s : Set (groundStage G.seed i).A, ∃ hs : s ∈ (G.R i).R,
      y = G.codeNode (G.code i s hs) := by
  obtain ⟨n,c,hn,rfl,hc⟩ := G.reservoir_view hy
  have he : i = n := G.indexNode_inj hn
  subst n
  obtain ⟨s,hs,he⟩ := hc
  have he' : c = G.code i s hs := Subtype.ext he.symm
  exact ⟨s,hs,congrArg G.codeNode he'⟩

/-- The ground separation law is true for *every* parameter valuation.
The list covers the finite parameter type, not just one selected instance. -/
theorem ground_sepLaw (p : MLEST.Formula P) (hp : FixedContainerFormula p)
    (l : List P) (hl : ∀ a : P, a ∈ l) : SchemaValid r (sepLaw p l) := by
  classical
  intro ρ w
  apply (sepLaw_correct r ρ w p l).mpr
  intro hi hg
  obtain ⟨i,hi'⟩ := G.index_view hi
  have hlabel : ∀ a : P, ∃ x, G.atNode i x = ρ (StageQuery.label a) := by
    intro a
    apply (G.atNode_guard i _).mp
    simpa only [hi'] using (hg a (hl a)).1
  have hcode : ∀ a : P, ∃ s : Set (groundStage G.seed i).A, ∃ hs : s ∈ (G.R i).R,
      ρ (StageQuery.code a) = G.codeNode (G.code i s hs) := by
    intro a
    apply G.codeNode_at_view i
    simpa only [hi'] using (hg a (hl a)).2
  choose t ht using hlabel
  choose s hs he using hcode
  let u := query (groundStage G.seed i).m t s p
  have hu : u ∈ (G.R i).R := ground_hull_query _ _ (G.hulls i) p hp t s hs
  let c := G.codeNode (G.code i u hu)
  refine ⟨c,?_,?_⟩
  · simpa only [hi'] using G.codeNode_at i u hu
  · intro x hx
    have hx' : r 5 (G.indexNode i) x := by simpa only [hi'] using hx
    obtain ⟨a,rfl⟩ := G.atNode_view hx'
    apply (G.codeNode_test i u hu a).trans
    symm
    apply unary_correct .stage (groundStage G.seed i).m r (G.atNode i)
      (G.atNode_injective i) t s ρ (fun a => (ht a).symm) _ (G.atNode_mem i) _ p hp
      (put (put w 1 c) 0 (G.atNode i a)) a (by simp [put])
    · intro y; simpa only [Mode.guardSem,hi'] using G.atNode_guard i y
    · intro x b; rw [he b]; exact G.codeNode_test i (s b) (hs b) x

end GroundArrayData

namespace CountableStageDiagram
open StageQuery
variable {G : GroundArrayData} (D : CountableStageDiagram G)

/-- The actual extracted lower-stage reservoir has fixed-container query
separation, with an independently valued label and code input for every
parameter. The proof transfers the whole universal law. -/
theorem lower_query_separation {P : Type} [Fintype P] (p : MLEST.Formula P)
    (hp : FixedContainerFormula p) (t : P → D.Lower) (s : P → D.B)
    (hs : ∀ a, D.m 6 (D.c (-1)) (s a)) :
    ∃ u, D.m 6 (D.c (-1)) u ∧ ∀ x : D.Lower,
      D.m 8 x.val u ↔ x ∈ query (D.first (-1)) t (fun a => {x | D.m 8 x.val (s a)}) p := by
  classical
  let l : List P := Finset.univ.toList
  have hl : ∀ a : P, a ∈ l := by intro a; simp [l]
  let ρ : Params P → D.B
    | none => D.c (-1)
    | some (.inl a) => (t a).val
    | some (.inr a) => s a
  let w : Nat → D.B := fun _ => D.c (-1)
  have H := (D.transfer_schema (sepLaw p l) 9 (sepLaw_low p l)).mp
    (G.ground_sepLaw p hp l hl) ρ w
  obtain ⟨u,hu,hdef⟩ := (sepLaw_correct D.m ρ w p l).mp H (D.sort (-1))
    (fun a _ => ⟨(t a).property,hs a⟩)
  refine ⟨u,hu,?_⟩
  intro x
  apply (hdef x.val x.property).trans
  apply unary_correct .stage (D.first (-1)) D.m Subtype.val Subtype.val_injective t
    (fun a => {y : D.Lower | D.m 8 y.val (s a)}) ρ (fun _ => rfl) _ _ _ p hp
    (put (put w 1 u) 0 x.val) x (by simp [put])
  · intro y
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.property⟩
  · intro a b; simp [Mode.firstRel,CountableStageDiagram.first]
  · intro a b; rfl

/-- Semantic query evaluation agrees with the already-certified shift
translation, even when the source parameter type is recoded. -/
theorem query_eq_auxEval {P : Type} (p : MLEST.Formula P) (t : P → D.Upper)
    (v : Nat → D.Lower) :
    StageQuery.eval D.frame.firstB (D.frame.j ∘ t) (D.frame.b ∘ t) v p ↔
      D.frame.auxEval v (mapFormula t p) := by
  have ht (a : MLEST.Term P) (v : Nat → D.Lower) :
      StageQuery.evalTerm (D.frame.j ∘ t) v a = D.frame.auxTerm v (mapTerm t a) := by
    cases a <;> rfl
  induction p generalizing v with
  | eq a b => simp only [StageQuery.eval,mapFormula,ShiftFrame.auxEval,ht]
  | mem n a b =>
    simp only [StageQuery.eval, ht, mapFormula]
    cases b <;> rfl
  | neg p ih => exact not_congr (ih v)
  | conj p q ihp ihq => exact and_congr (ihp v) (ihq v)
  | disj p q ihp ihq => exact or_congr (ihp v) (ihq v)
  | impl p q ihp ihq => exact imp_congr (ihp v) (ihq v)
  | iff p q ihp ihq => exact iff_congr (ihp v) (ihq v)
  | all i p ih => exact forall_congr' (fun x => ih (put v i x))
  | ex i p ih => exact exists_congr (fun x => ih (put v i x))

/-- Discharge the precise separation hypothesis of ShiftCertification. -/
theorem frame_auxSeparation : D.frame.AuxSeparation := by
  intro p hp
  letI : Nonempty D.Upper := D.nonempty 0
  obtain ⟨P,hP,q,t,ht,hq⟩ := finite_recode p hp
  letI : Fintype P := hP
  obtain ⟨u,hu,hdef⟩ := D.lower_query_separation q hq (D.frame.j ∘ t)
    (D.assigned ∘ t) (fun a => (D.assigned_spec (t a)).1)
  obtain ⟨a,ha⟩ := D.reservoir_represented u hu
  refine ⟨a,?_⟩
  ext x
  change D.m 8 x.val (D.assigned a) ↔ D.frame.auxEval (fun _ => x) p
  rw [ha,← ht]
  exact (hdef x).trans (D.query_eq_auxEval q t (fun _ => x))

theorem frame_fixedComp : FixedContainerComp D.frame.membership :=
  D.frame.fixedComp_of_separation D.frame_auxSeparation

theorem frame_comp2 : CompAt D.frame.membership 2 :=
  D.frame.comp2_of_separation D.frame_auxSeparation

end CountableStageDiagram

/-- Intermediate endpoint on a single frame, now including fixed-container
comprehension. Adjacent conditional uniformity and the expanded endpoint
are deliberately not asserted in this theorem. -/
theorem exists_countable_frame_with_fixedComp :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ Ext F.membership 2 ∧
        UVAt F.membership 2 ∧ UPAt F.membership 2 ∧ UCAt F.membership 2 ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧
        FixedContainerComp F.membership ∧ CompAt F.membership 2 := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,
    D.stage_countable (-1),D.frame,D.frame_extensional.1,D.frame_extensional.2,
    D.frame_uv2,D.frame_up2,D.frame_uc2,D.frame_first_finite_sets,D.frame_first_powers,
    D.frame_fixedComp,D.frame_comp2⟩

end MLEST.Reference
