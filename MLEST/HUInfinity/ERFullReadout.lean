import MLEST.HUInfinity.ERReadout
import MLEST.AuxiliaryInduction
import MLEST.Feferman.SecondChoice

/-!
Read out the remaining first- and second-level axioms from their actual
first-order auxiliary laws. The laws here are formulas of the frozen
syntax; no field assumes an extracted MLEST axiom or model existence.
This module is independent of the particular construction of the large
ground array and uses the same ER frame as the exact table readout.
-/
noncomputable section
namespace MLEST.HUInfinity.ER
open MLEST.Reference MLEST.CompositionArithmetic MLEST.Feferman MLEST.MRPPT
open MLEST.Reference.StageQuery MLEST.Reference.NativeInduction

variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}

/-- Ground syntax needed for all level-two axioms, first finite sets and
powersets, first-language induction, and represented Choice. -/
structure TheoryLaws (m : Membership A) : Prop where
  readout : ReadoutLaws m
  universalExists : AuxValid m AuxLaw.universalExists
  universalUp : AuxValid m AuxLaw.universalUp
  powerExists : AuxValid m AuxLaw.powerExists
  powerUp : AuxValid m AuxLaw.powerUp
  finiteEmpty : AuxValid m AuxLaw.finiteEmpty
  finiteInsert : AuxValid m AuxLaw.finiteInsert
  separation : ∀ {P : Type} [Fintype P] (p : MLEST.Formula P),
    FixedContainerFormula p → ∀ (l : List P), (∀ a : P, a ∈ l) →
      SchemaValid m (StageQuery.sepLaw p l)
  allUp : ∀ {P : Type} [Fintype P] (p : MLEST.Formula P),
    p.belowLevel 2 → ∀ (l : List P), (∀ a : P, a ∈ l) →
      SchemaValid m (StageQuery.allUpLaw p l)
  matching : ∀ {P : Type} [Fintype P] (p : MLEST.Formula P),
    p.belowLevel 2 → ∀ (l : List P), (∀ a : P, a ∈ l) →
      SchemaValid m (StageQuery.matchingLaw p l)
  induction : ∀ {P : Type} [Fintype P] (p : MLEST.Formula P),
    p.belowLevel 2 → ∀ (l : List P), (∀ a : P, a ∈ l) →
      SchemaValid m (StageQuery.inductionLaw p l)
  selector : SchemaValid m MLEST.Feferman.stageSelectorLaw

namespace CountableDiagram
variable (D : CountableDiagram m names) (Laws : TheoryLaws m)
include Laws



theorem stage_universal (i : Int) (a : D.Stage i) :
    AuxUniversal D.r (D.c i) a.val ↔ ∀ x, D.first i 1 x a := by
  constructor
  · intro h x
    exact ⟨rfl,h x.val x.property⟩
  · intro h x hx
    exact (h ⟨x,hx⟩).2

theorem stage_power (i : Int) (a p : D.Stage i) :
    AuxPower D.r (D.c i) a.val p.val ↔ Rep (D.first i) 1 p (fun x => Sub (D.first i) 1 x a) := by
  constructor
  · intro h x
    have hx := h x.val x.property
    constructor
    · intro hm y hy
      exact ⟨rfl,hx.mp hm.2 y.val y.property hy.2⟩
    · intro hs
      refine ⟨rfl,hx.mpr ?_⟩
      intro y hy hym
      exact (hs ⟨y,hy⟩ ⟨rfl,hym⟩).2
  · intro h x hx
    let x' : D.Stage i := ⟨x,hx⟩
    constructor
    · intro hm y hy hym
      have hh := (h x').mp ⟨rfl,hm⟩
      exact (hh ⟨y,hy⟩ ⟨rfl,hym⟩).2
    · intro hs
      have hh : Sub (D.first i) 1 x' a := fun y hy => ⟨rfl,hs y.val y.property hy.2⟩
      exact ((h x').mpr hh).2

/-- Discharge the precise universal and powerset inclusion hypotheses
of the earlier conditional second-level certification. -/
theorem inclusionClosure : InclusionClosure (D.frame Laws.readout) := by
  letI : Nonempty D.B := D.inhabited
  have hu := (AuxLaw.universalExists_correct D.r).mp
    ((D.transfer _ _ AuxLaw.universalExists_low).mp Laws.universalExists)
  have huu := (AuxLaw.universalUp_correct D.r).mp
    ((D.transfer _ _ AuxLaw.universalUp_low).mp Laws.universalUp)
  have hp := (AuxLaw.powerExists_correct D.r).mp
    ((D.transfer _ _ AuxLaw.powerExists_low).mp Laws.powerExists)
  have hpu := (AuxLaw.powerUp_correct D.r).mp
    ((D.transfer _ _ AuxLaw.powerUp_low).mp Laws.powerUp)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨v,hv,huv⟩ := hu (D.c (-1)) (D.sort (-1))
    exact ⟨⟨v,hv⟩,((D.stage_universal Laws) (-1) ⟨v,hv⟩).mp huv⟩
  · intro v hv
    let v' := (D.inc Laws.readout) (-1) 0 (by decide) v
    exact ((D.stage_universal Laws) 0 v').mp
      (huu _ _ v.val (D.ordered (-1) 0 (by decide)) v.property (((D.stage_universal Laws) (-1) v).mpr hv))
  · intro a
    obtain ⟨p,hp',h⟩ := hp (D.c (-1)) a.val a.property
    exact ⟨⟨p,hp'⟩,((D.stage_power Laws) (-1) a ⟨p,hp'⟩).mp h⟩
  · intro a p h
    let a' := (D.inc Laws.readout) (-1) 0 (by decide) a
    let p' := (D.inc Laws.readout) (-1) 0 (by decide) p
    exact ((D.stage_power Laws) 0 a' p').mp
      (hpu _ _ a.val p.val (D.ordered (-1) 0 (by decide)) a.property p.property
        (((D.stage_power Laws) (-1) a p).mpr h))

theorem frame_uv2 : UVAt (D.frame Laws.readout).membership 2 :=
  (D.frame Laws.readout).uv2_of_inclusion ((D.first_ext Laws.readout) 0) (D.inclusionClosure Laws)

theorem frame_up2 : UPAt (D.frame Laws.readout).membership 2 :=
  (D.frame Laws.readout).up2_of_inclusion ((D.first_ext Laws.readout) 0) (D.inclusionClosure Laws)




/-- External induction on a given list is legitimate. At each step the
transferred internal-finiteness predicate supplies the next code. -/
theorem stage_finite_code (i : Int) (l : List (D.Stage i)) :
    ∃ s, D.r 6 (D.c i) s ∧ D.r 9 s s ∧
      ∀ x, D.r 8 x s ↔ x ∈ l.map Subtype.val := by
  letI : Nonempty D.B := D.inhabited
  have h0 := (AuxLaw.finiteEmpty_correct D.r).mp
    ((D.transfer _ _ AuxLaw.finiteEmpty_low).mp Laws.finiteEmpty)
  have hI := (AuxLaw.finiteInsert_correct D.r).mp
    ((D.transfer _ _ AuxLaw.finiteInsert_low).mp Laws.finiteInsert)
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
  obtain ⟨s,hs,hf,hmem⟩ := (D.stage_finite_code Laws) i l
  have h := (AuxLaw.finiteRep_correct D.r).mp
    ((D.transfer _ _ AuxLaw.finiteRep_low).mp Laws.readout.collection.smallRep)
  obtain ⟨a,ha,hex⟩ := h _ _ hs hf
  refine ⟨⟨a,ha⟩,?_⟩
  intro x
  change (1 = 1 ∧ D.r 7 x.val a) ↔ x ∈ l
  have he : D.r 7 x.val a ↔ D.r 8 x.val s :=
    ⟨fun hx => (hex _).mpr ⟨x.property,hx⟩,fun hx => ((hex _).mp hx).2⟩
  rw [he,hmem]
  constructor
  · rintro ⟨_,hxl⟩
    obtain ⟨y,hy,heq⟩ := List.mem_map.mp hxl
    have hh : y = x := Subtype.ext heq
    rwa [hh] at hy
  · intro hx
    exact ⟨rfl,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

theorem frame_first_finite_sets : FirstFiniteSets (D.frame Laws.readout).membership := by
  intro l
  obtain ⟨a,ha⟩ := (D.stage_first_finite_sets Laws) 0 l
  exact ⟨a,fun x => ((D.frame Laws.readout).mem1 x a).trans (ha x)⟩

theorem frame_first_powers : FirstPowersets (D.frame Laws.readout).membership := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.powerExists_correct D.r).mp
    ((D.transfer _ _ AuxLaw.powerExists_low).mp Laws.powerExists)
  intro a
  obtain ⟨p,hp,hpow⟩ := h (D.c 0) a.val a.property
  let b : D.Upper := ⟨p,hp⟩
  have hb := ((D.stage_power Laws) 0 a b).mp hpow
  refine ⟨b,?_⟩
  intro x
  have hs : Sub (D.frame Laws.readout).firstA 1 x a ↔ Sub (D.frame Laws.readout).membership 1 x a := by
    constructor
    · intro H y hy
      exact ((D.frame Laws.readout).mem1 y a).mpr (H y (((D.frame Laws.readout).mem1 y x).mp hy))
    · intro H y hy
      exact ((D.frame Laws.readout).mem1 y a).mp (H y (((D.frame Laws.readout).mem1 y x).mpr hy))
  exact ((D.frame Laws.readout).mem1 x b).trans ((hb x).trans hs)


open StageQuery


/-- The actual extracted lower-stage reservoir has fixed-container query
separation, with an independently valued label and code input for every
parameter. The proof transfers the whole universal law. -/
theorem lower_query_separation {P : Type} [Fintype P] (p : MLEST.Formula P)
    (hp : FixedContainerFormula p) (t : P → D.Lower) (s : P → D.B)
    (hs : ∀ a, D.r 6 (D.c (-1)) (s a)) :
    ∃ u, D.r 6 (D.c (-1)) u ∧ ∀ x : D.Lower,
      D.r 8 x.val u ↔ x ∈ query (D.first (-1)) t (fun a => {x | D.r 8 x.val (s a)}) p := by
  classical
  let l : List P := Finset.univ.toList
  have hl : ∀ a : P, a ∈ l := by intro a; simp [l]
  let ρ : Params P → D.B
    | none => D.c (-1)
    | some (.inl a) => (t a).val
    | some (.inr a) => s a
  let w : Nat → D.B := fun _ => D.c (-1)
  have H := (D.transfer_schema (sepLaw p l) 9 (sepLaw_low p l)).mp
    (Laws.separation p hp l hl) ρ w
  obtain ⟨u,hu,hdef⟩ := (sepLaw_correct D.r ρ w p l).mp H (D.sort (-1))
    (fun a _ => ⟨(t a).property,hs a⟩)
  refine ⟨u,hu,?_⟩
  intro x
  apply (hdef x.val x.property).trans
  apply unary_correct .stage (D.first (-1)) D.r Subtype.val Subtype.val_injective t
    (fun a => {y : D.Lower | D.r 8 y.val (s a)}) ρ (fun _ => rfl) _ _ _ p hp
    (put (put w 1 u) 0 x.val) x (by simp [put])
  · intro y
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.property⟩
  · intro a b; simp [Mode.firstRel,CountableDiagram.first]
  · intro a b; rfl

/-- Semantic query evaluation agrees with the already-certified shift
translation, even when the source parameter type is recoded. -/
theorem query_eq_auxEval {P : Type} (p : MLEST.Formula P) (t : P → D.Upper)
    (v : Nat → D.Lower) :
    StageQuery.eval (D.frame Laws.readout).firstB ((D.frame Laws.readout).j ∘ t) ((D.frame Laws.readout).b ∘ t) v p ↔
      (D.frame Laws.readout).auxEval v (mapFormula t p) := by
  have ht (a : MLEST.Term P) (v : Nat → D.Lower) :
      StageQuery.evalTerm ((D.frame Laws.readout).j ∘ t) v a = (D.frame Laws.readout).auxTerm v (mapTerm t a) := by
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
theorem frame_auxSeparation : (D.frame Laws.readout).AuxSeparation := by
  intro p hp
  letI : Nonempty D.Upper := (D.stage_nonempty Laws.readout) 0
  obtain ⟨P,hP,q,t,ht,hq⟩ := finite_recode p hp
  letI : Fintype P := hP
  obtain ⟨u,hu,hdef⟩ := (D.lower_query_separation Laws) q hq ((D.frame Laws.readout).j ∘ t)
    ((D.assigned Laws.readout) ∘ t) (fun a => ((D.assigned_spec Laws.readout) (t a)).1)
  obtain ⟨a,ha⟩ := (D.reservoir_represented Laws.readout) u hu
  refine ⟨a,?_⟩
  ext x
  change D.r 8 x.val ((D.assigned Laws.readout) a) ↔ (D.frame Laws.readout).auxEval (fun _ => x) p
  rw [ha,← ht]
  exact (hdef x).trans ((D.query_eq_auxEval Laws) q t (fun _ => x))

theorem frame_fixedComp : FixedContainerComp (D.frame Laws.readout).membership :=
  (D.frame Laws.readout).fixedComp_of_separation (D.frame_auxSeparation Laws)

theorem frame_comp2 : CompAt (D.frame Laws.readout).membership 2 :=
  (D.frame Laws.readout).comp2_of_separation (D.frame_auxSeparation Laws)


open StageQuery


/-- Named common parameters, with literal inclusion into the upper stage. -/
def pairVal {P : Type} (t : P → D.Lower) : PairParams P → D.B
  | .inl false => D.c (-1)
  | .inl true => D.c 0
  | .inr a => (t a).val

theorem frame_read_pair {P : Type} (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (t : P → D.Lower) :
    (∀ w (x : D.Lower), Read D.r (D.pairVal t) w false p x.val ↔ (mapFormula t p).sat (D.first (-1)) x) ∧
    (∀ w (x : D.Upper), Read D.r (D.pairVal t) w true p x.val ↔
      (mapFormula ((D.frame Laws.readout).inc ∘ t) p).sat (D.first 0) x) := by
  constructor
  · intro w x
    exact atStage_correct false p hp _ D.r Subtype.val Subtype.val_injective t (D.pairVal t)
      (fun _ => rfl) (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩)
      (fun _ _ => by simp [first]) (put w 0 x.val) x (by simp [put])
  · intro w x
    exact atStage_correct true p hp _ D.r Subtype.val Subtype.val_injective ((D.frame Laws.readout).inc ∘ t) (D.pairVal t)
      (fun _ => rfl) (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩)
      (fun _ _ => by simp [first]) (put w 0 x.val) x (by simp [put])

theorem pairVal_guards {P : Type} (t : P → D.Lower) (l : List P) (w : Nat → D.B) :
    (mapFormula (D.pairVal t) (labelGuards l)).eval D.r w :=
  (labelGuards_correct _ _ _ _).mpr (fun a _ => (t a).property)

/-- Transfer of elementary inclusion for all first-language unary formulas,
not just powerset and universal-set predicates. -/
theorem stage_all_up_finite {P : Type} [Fintype P] (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (t : P → D.Lower) (h : ∀ x, (mapFormula t p).sat (D.first (-1)) x) :
    ∀ x, (mapFormula ((D.frame Laws.readout).inc ∘ t) p).sat (D.first 0) x := by
  classical
  let l : List P := Finset.univ.toList
  let w : Nat → D.B := fun _ => D.c 0
  let ρ := D.pairVal t
  have H := (D.transfer_schema (allUpLaw p l) 104 (allUpLaw_low p l)).mp
    (Laws.allUp p hp l (fun a => by simp [l])) ρ w
  simp only [allUpLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval] at H
  have R := (D.frame_read_pair Laws) p hp t
  intro x
  apply (R.2 w x).mp
  apply H (D.ordered (-1) 0 (by decide)) ((D.pairVal_guards Laws) t l w)
  · intro y hy
    exact (R.1 w ⟨y,hy⟩).mpr (h ⟨y,hy⟩)
  · exact x.property

theorem stage_all_up (p : MLEST.Formula D.Lower) (hp : p.belowLevel 2)
    (h : ∀ x, p.sat (D.first (-1)) x) :
    ∀ x, (mapFormula (D.frame Laws.readout).inc p).sat (D.first 0) x := by
  letI : Nonempty D.Lower := (D.stage_nonempty Laws.readout) (-1)
  obtain ⟨P,hP,q,t,ht,_⟩ := finite_recode p (firstFormula_fixed hp)
  letI : Fintype P := hP
  have hq : q.belowLevel 2 := (map_below t q 2).mp (by rw [ht]; exact hp)
  have hsmall : ∀ x, (mapFormula t q).sat (D.first (-1)) x := by rw [ht]; exact h
  rw [← ht,map_comp]
  exact (D.stage_all_up_finite Laws) q hq t hsmall

/-- Transfer of the protected/unrepresented assignment clause. -/
theorem stage_match_finite {P : Type} [Fintype P] (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (t : P → D.Lower) (a : D.Upper)
    (hrep : ∀ x : D.Lower, x ∈ (D.frame Laws.readout).b a ↔ (mapFormula t p).sat (D.first (-1)) x)
    (hnone : ¬ ∃ q : D.Lower, ∀ x, D.first (-1) 1 x q ↔ (mapFormula t p).sat (D.first (-1)) x) :
    (mapFormula ((D.frame Laws.readout).inc ∘ t) p).sat (D.first 0) a := by
  classical
  let l : List P := Finset.univ.toList
  let w : Nat → D.B := put (fun _ => a.val) 1 ((D.assigned Laws.readout) a)
  let ρ := D.pairVal t
  have H := (D.transfer_schema (matchingLaw p l) 104 (matchingLaw_low p l)).mp
    (Laws.matching p hp l (fun a => by simp [l])) ρ w
  simp only [matchingLaw,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval] at H
  have R := (D.frame_read_pair Laws) p hp t
  have ha : D.r 5 (ρ (.inl true)) (w 0) := by simpa [ρ,pairVal,w,put] using a.property
  have hass : (mapFormula ρ (assignedAt : MLEST.Formula (PairParams P))).eval D.r w := by
    have hh := ((D.assigned_spec Laws.readout) a).2.2
    simpa [assignedAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,
      ρ,pairVal,w,put,AuxAssign] using hh
  have hrep' : (mapFormula ρ (repAt p 8 1)).eval D.r w := by
    have h : ∀ x, D.r 5 (ρ (.inl false)) x → (D.r 8 x (w 1) ↔ Read D.r ρ w false p x) := by
      intro x hx
      let y : D.Lower := ⟨x,hx⟩
      have hh := (hrep y).trans (R.1 w y).symm
      change D.r 8 y.val ((D.assigned Laws.readout) a) ↔ Read D.r ρ w false p y.val at hh
      simpa [w,put,y] using hh
    simpa [repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using h
  have hnone' : (mapFormula ρ (unrepresented p)).eval D.r w := by
    have h : ¬ ∃ q, D.r 5 (ρ (.inl false)) q ∧ ∀ x, D.r 5 (ρ (.inl false)) x →
        (D.r 7 x q ↔ Read D.r ρ (put w 2 q) false p x) := by
      rintro ⟨q,hq,h⟩
      apply hnone
      refine ⟨⟨q,hq⟩,fun x => ?_⟩
      have hh := (h x.val x.property).trans (R.1 (put w 2 q) x)
      simpa [first] using hh
    simpa [unrepresented,repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using h
  have ht := H (D.ordered (-1) 0 (by decide)) ((D.pairVal_guards Laws) t l w) ha hass hrep' hnone'
  apply (R.2 w a).mp
  have hw : put w 0 a.val = w := by funext n; by_cases h : n = 0 <;> simp [w,put,h]
  simpa only [Read,hw] using ht

theorem stage_match (p : MLEST.Formula D.Lower) (hp : p.belowLevel 2) (a : D.Upper)
    (hrep : ∀ x : D.Lower, x ∈ (D.frame Laws.readout).b a ↔ p.sat (D.first (-1)) x)
    (hnone : ¬ ∃ q : D.Lower, ∀ x, D.first (-1) 1 x q ↔ p.sat (D.first (-1)) x) :
    (mapFormula (D.frame Laws.readout).inc p).sat (D.first 0) a := by
  letI : Nonempty D.Lower := (D.stage_nonempty Laws.readout) (-1)
  obtain ⟨P,hP,q,t,ht,_⟩ := finite_recode p (firstFormula_fixed hp)
  letI : Fintype P := hP
  have hq : q.belowLevel 2 := (map_below t q 2).mp (by rw [ht]; exact hp)
  rw [← ht,map_comp]
  exact (D.stage_match_finite Laws) q hq t a (by simpa only [ht] using hrep) (by simpa only [ht] using hnone)

/-- First-language satisfaction transported by the actual shift. -/
theorem first_sat_shift (p : MLEST.Formula D.Upper) (hp : p.belowLevel 2) (x : D.Upper) :
    (mapFormula (D.frame Laws.readout).j p).sat (D.frame Laws.readout).firstB ((D.frame Laws.readout).j x) ↔ p.sat (D.frame Laws.readout).firstA x := by
  change (mapFormula (D.frame Laws.readout).j p).eval (D.frame Laws.readout).firstB ((D.frame Laws.readout).j ∘ (fun _ => x)) ↔ p.eval (D.frame Laws.readout).firstA (fun _ => x)
  apply map_eval_equiv (D.frame Laws.readout).j _ p (fun _ => x) hp
  intro n hn hn' y a
  have he : n = 1 := by omega
  subst n
  exact ((D.frame Laws.readout).transport y a).symm

theorem first_auxClass (p : MLEST.Formula D.Upper) (hp : p.belowLevel 2) (y : D.Lower) :
    y ∈ (D.frame Laws.readout).auxClass p ↔ (mapFormula (D.frame Laws.readout).j p).sat (D.frame Laws.readout).firstB y := by
  obtain ⟨x,rfl⟩ := (D.frame Laws.readout).j.surjective y
  have h : p.sat (D.frame Laws.readout).membership x ↔ p.sat (D.frame Laws.readout).firstA x := by
    apply MLEST.Formula.eval_congr _ p _ hp
    intro n hn hn' a b
    have he : n = 1 := by omega
    subst n
    exact (D.frame Laws.readout).mem1 a b
  exact ((D.frame Laws.readout).auxClass_correct p (firstFormula_fixed hp) x).trans
    (h.trans ((D.first_sat_shift Laws) p hp x).symm)

/-- Both clauses of the pre-existing ReservationLaws interface follow from
actual first-language stage inclusion and the protected ground matching. -/
theorem frame_reservations : ReservationLaws (D.frame Laws.readout) := by
  constructor
  · intro p hp hg q hq
    let r := mapFormula (D.frame Laws.readout).j p
    have hr : r.belowLevel 2 := (map_below _ _ _).mpr hp
    have hfix : mapFormula (D.frame Laws.readout).inc r = p := by
      change mapFormula (D.frame Laws.readout).inc (mapFormula (D.frame Laws.readout).j p) = p
      rw [map_comp]
      exact map_fixed _ p (MLEST.Formula.good_mono (fun _ h => h.symm) p hg)
    let f : MLEST.Formula D.Lower := .iff (.mem 1 (.var 0) (.par q)) r
    have hf : f.belowLevel 2 := ⟨⟨by decide,by decide⟩,hr⟩
    have hsmall : ∀ x, f.sat (D.first (-1)) x := by
      intro x
      change (D.frame Laws.readout).firstB 1 x q ↔ r.sat (D.frame Laws.readout).firstB x
      have h : x ∈ ({y | (D.frame Laws.readout).firstB 1 y q} : Set D.Lower) ↔ x ∈ (D.frame Laws.readout).auxClass p := by rw [hq]
      exact h.trans ((D.first_auxClass Laws) p hp x)
    have hbig := (D.stage_all_up Laws) f hf hsmall
    apply (D.first_ext Laws.readout) (-1)
    intro y
    obtain ⟨x,rfl⟩ := (D.frame Laws.readout).j.surjective y
    have hupper := hbig x
    change (D.frame Laws.readout).firstA 1 x ((D.frame Laws.readout).inc q) ↔ (mapFormula (D.frame Laws.readout).inc r).sat (D.frame Laws.readout).firstA x at hupper
    rw [hfix] at hupper
    have hsmall' := hsmall ((D.frame Laws.readout).j x)
    change (D.frame Laws.readout).firstB 1 ((D.frame Laws.readout).j x) q ↔ r.sat (D.frame Laws.readout).firstB ((D.frame Laws.readout).j x) at hsmall'
    exact ((D.frame Laws.readout).transport x ((D.frame Laws.readout).inc q)).symm.trans
      (hupper.trans (((D.first_sat_shift Laws) p hp x).symm.trans hsmall'.symm))
  · intro p hp hg a hb hnone
    let r := mapFormula (D.frame Laws.readout).j p
    have hr : r.belowLevel 2 := (map_below _ _ _).mpr hp
    have hfix : mapFormula (D.frame Laws.readout).inc r = p := by
      change mapFormula (D.frame Laws.readout).inc (mapFormula (D.frame Laws.readout).j p) = p
      rw [map_comp]
      exact map_fixed _ p (MLEST.Formula.good_mono (fun _ h => h.symm) p hg)
    have hrep : ∀ x : D.Lower, x ∈ (D.frame Laws.readout).b a ↔ r.sat (D.frame Laws.readout).firstB x := by
      intro x; rw [hb]; exact (D.first_auxClass Laws) p hp x
    have hn : ¬ ∃ q : D.Lower, ∀ x, (D.frame Laws.readout).firstB 1 x q ↔ r.sat (D.frame Laws.readout).firstB x := by
      rintro ⟨q,hq⟩
      apply hnone
      refine ⟨q,?_⟩
      ext x
      exact (hq x).trans ((D.first_auxClass Laws) p hp x).symm
    have ha := (D.stage_match Laws) r hr a hrep hn
    rw [hfix] at ha
    rw [hb]
    exact ((D.first_auxClass Laws) p hp ((D.frame Laws.readout).j a)).mpr (((D.first_sat_shift Laws) p hp a).mpr ha)

theorem frame_uniformity2 : UniformAt (D.frame Laws.readout).membership 2 :=
  (D.frame Laws.readout).uniformity_of_reservations (D.frame_reservations Laws)

theorem frame_atLevel2 : AtLevel (D.frame Laws.readout).membership 2 :=
  ⟨(D.frame_extensional Laws.readout).2,(D.frame_comp2 Laws),(D.frame_uniformity2 Laws),(D.frame_uv2 Laws),(D.frame_up2 Laws),(D.frame_uc2 Laws.readout)⟩


open StageQuery NativeInduction


theorem stage_induction_finite (i : Int) {P : Type} [Fintype P] (p : MLEST.Formula P)
    (hp : p.belowLevel 2) (t : P → D.Stage i) :
    ∀ z, Zero (D.first i) z → (mapFormula t p).sat (D.first i) z →
      (∀ a b, NatObj (D.first i) a → Succ (D.first i) a b →
        (mapFormula t p).sat (D.first i) a → (mapFormula t p).sat (D.first i) b) →
      ∀ a, NatObj (D.first i) a → (mapFormula t p).sat (D.first i) a := by
  classical
  let l : List P := Finset.univ.toList
  let w : Nat → D.B := fun _ => D.c i
  let ρ : PairParams P → D.B := fun q => match q with
    | .inl _ => D.c i
    | .inr a => (t a).val
  have H := (D.transfer_schema (inductionLaw p l) 104 (inductionLaw_low p l)).mp
    (Laws.induction p hp l (fun a => by simp [l])) ρ w
  simp only [inductionLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval] at H
  have hg := (labelGuards_correct D.r ρ w l).mpr (fun a _ => (t a).property)
  letI : Nonempty (D.Stage i) := (D.stage_nonempty Laws.readout) i
  let a : D.Stage i := Classical.choice inferInstance
  have ht := H (D.sort i) hg a.val a.property
  have hnat := (atStage_correct false (indSchema p) (indSchema_low p hp) (D.first i) D.r
    Subtype.val Subtype.val_injective t ρ (fun _ => rfl)
    (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨x,h⟩ => h ▸ x.property⟩)
    (fun _ _ => by simp [first]) (put w 0 a.val) a (by simp [put])).mp ht
  exact (indSchema_correct _ _ _ _).mp hnat

theorem stage_induction (i : Int) : IndL1 (D.first i) := by
  intro p hp
  letI : Nonempty (D.Stage i) := (D.stage_nonempty Laws.readout) i
  obtain ⟨P,hP,q,t,ht,_⟩ := StageQuery.finite_recode p (firstFormula_fixed hp)
  letI : Fintype P := hP
  have hq : q.belowLevel 2 := (map_below t q 2).mp (by rw [ht]; exact hp)
  simpa only [ht] using (D.stage_induction_finite Laws) i q hq t

theorem frame_ind1 : IndL1 (D.frame Laws.readout).membership := by
  apply induction_congr _ ((D.stage_induction Laws) 0)
  funext x a
  exact propext ((D.frame Laws.readout).mem1 x a)


theorem lower_selector_closed (r : D.B)
    (hr : D.r 6 (D.c (-1)) r) : ∃ s, D.r 6 (D.c (-1)) s ∧
      IsSelector (D.first (-1)) {x : D.Lower | D.r 8 x.val r} {x : D.Lower | D.r 8 x.val s} := by
  let w : Nat → D.B := fun _ => D.c (-1)
  have h := (D.transfer_schema stageSelectorLaw 9 stageSelectorLaw_low).mp Laws.selector Empty.elim w
  obtain ⟨s,hs,hbody⟩ := (stageSelectorLaw_eval D.r w).mp h _ (D.sort (-1)) r hr
  refine ⟨s,hs,?_⟩
  apply (selBody_correct .stage (D.first (-1)) D.r Subtype.val Subtype.val_injective
    _ _ Empty.elim _ ?_ ?_ ?_ ?_).mp hbody
  · intro y; simp only [readGuard,put,if_pos rfl,if_neg (by decide : (2:Nat) ≠ 0),if_neg (by decide : (2:Nat) ≠ 1)]
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.property⟩
  · intro a b; simp [SelectorMode.first,CountableDiagram.first]
  · intro a; simp [SelectorMode.incidence,put]
  · intro a; simp [SelectorMode.incidence,put]

theorem frame_choice2 : ChoiceAt (D.frame Laws.readout).membership 2 := by
  intro R
  obtain ⟨s,hs,hsel⟩ := D.lower_selector_closed Laws ((D.assigned Laws.readout) R) ((D.assigned_spec Laws.readout) R).1
  obtain ⟨v,hv⟩ := (D.reservoir_represented Laws.readout) s hs
  have he : (D.frame Laws.readout).b v = {x : D.Lower | D.r 8 x.val s} := by
    change (D.assignedSet Laws.readout) v = _
    simp [CountableDiagram.assignedSet,hv]
  have bin (g x y : D.Upper) : Bin (D.frame Laws.readout).membership 2 g x y ↔ SetBin (D.frame Laws.readout).firstB ((D.frame Laws.readout).b g) ((D.frame Laws.readout).j x) ((D.frame Laws.readout).j y) :=
    (D.frame Laws.readout).graph2_transport g x y
  change IsSelector (D.frame Laws.readout).firstB ((D.frame Laws.readout).b R) _ at hsel
  rw [← he] at hsel
  refine ⟨v,?_,?_⟩
  · intro z hz
    obtain ⟨hr,x,y,hp⟩ := hsel.1 ((D.frame Laws.readout).j z) (((D.frame Laws.readout).mem2 z v).mp hz)
    obtain ⟨x',rfl⟩ := (D.frame Laws.readout).j.surjective x
    obtain ⟨y',rfl⟩ := (D.frame Laws.readout).j.surjective y
    exact ⟨((D.frame Laws.readout).mem2 z R).mpr hr,x',y',((D.frame Laws.readout).pair_transport x' y' z).mpr hp⟩
  · rintro x ⟨y,hy⟩
    obtain ⟨z,hz,hu⟩ := hsel.2 ((D.frame Laws.readout).j x) ⟨(D.frame Laws.readout).j y,(bin R x y).mp hy⟩
    obtain ⟨z',rfl⟩ := (D.frame Laws.readout).j.surjective z
    exact ⟨z',(bin v x z').mpr hz,fun y' hy' => (D.frame Laws.readout).j.injective (hu _ ((bin v x y').mp hy'))⟩


end CountableDiagram
end MLEST.HUInfinity.ER
