import MLEST.HUInfinity.ERNamedSyntax
import MLEST.HUInfinity.ERFullReadout
import MLEST.ArithmeticGraphExtractionCore
import MLEST.FinalArithmetic

/-! Arithmetic on the same ER frame, extracted from fixed ground names
and actual compiled first-order arithmetic laws. No arithmetic model or
arithmetic operations on the shifted carrier are postulated. -/
noncomputable section
namespace MLEST.HUInfinity.ER
open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic.ArithmeticRelational
open ArithmeticSyntax


variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}

/-- The arithmetic input consists of the actual ground syntax, evaluated
with the shared five arithmetic names. These are not arithmetic-model
existence assumptions. -/
structure ArithmeticLaws (m : Membership A) (names : Nat → A) : Prop where
  firstPA : ∀ p ∈ paLaws, SchemaValid m (paStage p)
  domains : ∀ x, (mapFormula names (stageNamed ArithmeticSyntax.domains)).sat m x
  graph : ∀ x, (mapFormula names (stageNamed
    (ArithmeticGraphLaws.compile ArithmeticGraphLaws.law))).sat m x
  base : ∀ x, (mapFormula names (stageNamed
    (StageArithmetic.sentence StageArithmetic.baseQ))).sat m x
  comprehension : ∀ p, ∀ x, (mapFormula names (stageNamed
    (StageArithmetic.sentence (ArithmeticReservoir.compQ p)))).sat m x
  induction : ∀ p, ∀ x, (mapFormula names (stageNamed
    (StageArithmetic.sentence (indQ p)))).sat m x

namespace CountableDiagram
variable (D : CountableDiagram m names) (Laws : TheoryLaws m) (Arith : ArithmeticLaws m names)

def arithNames (i : Int) : Fin 6 → D.B := stageVal D.named (D.c i)

@[simp] theorem arithNames_stage (i : Int) : D.arithNames i 0 = D.c i := by
  simp [arithNames,stageVal]

/-- Transfer a fixed-name law uniformly to any shifted stage. -/
theorem transfer_arithmetic (p : MLEST.Formula (Fin 6)) (hp : p.belowLevel 9)
    (H : ∀ x, (mapFormula names (stageNamed p)).sat m x) (i : Int) (w : Nat → D.B) :
    (mapFormula (D.arithNames i) p).eval D.r w := by
  letI : Nonempty D.B := D.inhabited
  have h := (D.namedTransfer (stageNamed p) 9 (stageNamed_low p (by decide) hp)).mp H
  exact (stageNamed_correct D.r D.named p (fun _ => D.c i)).mp (h (D.c i))
    (D.c i) (D.sort i) w

include Arith in
theorem arith_domains (i : Int) :
    D.r 6 (D.c i) (D.arithNames i 1) ∧ D.r 5 (D.c i) (D.arithNames i 2) ∧
    D.r 6 (D.c i) (D.arithNames i 3) ∧ D.r 6 (D.c i) (D.arithNames i 4) ∧
    D.r 6 (D.c i) (D.arithNames i 5) := by
  have h := D.transfer_arithmetic ArithmeticSyntax.domains domains_low Arith.domains i (fun _ => D.c i)
  simpa only [ArithmeticSyntax.domains,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,
    arithNames_stage] using h

include Arith in
theorem arith_code_at (i : Int) (a : Fin 6) (ha : GroundArrayData.ArithCodeSlot a) :
    D.r 6 (D.c i) (D.arithNames i a) := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact (D.arith_domains Arith i).1
  · exact (D.arith_domains Arith i).2.2.1
  · exact (D.arith_domains Arith i).2.2.2.1
  · exact (D.arith_domains Arith i).2.2.2.2

def lowerNamedSet (a : Fin 6) : Set D.Lower := {x | D.r 8 x.val (D.arithNames (-1) a)}

include Arith in
theorem lower_named_represented (a : Fin 6) (ha : GroundArrayData.ArithCodeSlot a) :
    D.lowerNamedSet a ∈ Set.range (D.frame Laws.readout).b := by
  obtain ⟨x,hx⟩ := D.reservoir_represented Laws.readout _ (D.arith_code_at Arith (-1) a ha)
  refine ⟨x,?_⟩
  ext y
  change D.r 8 y.val (D.assigned Laws.readout x) ↔ D.r 8 y.val (D.arithNames (-1) a)
  rw [hx]

def lowerZeroLabel : D.Lower := ⟨D.arithNames (-1) 2,(D.arith_domains Arith (-1)).2.1⟩

def extractedSeeds : ArithmeticGraphLaws.Seeds D.Lower :=
  ⟨D.lowerNamedSet 1,D.lowerZeroLabel Arith,D.lowerNamedSet 3,D.lowerNamedSet 4,D.lowerNamedSet 5⟩

def extractedLabels : StageArithmetic.Labels (D.first (-1)) D.r (D.arithNames (-1)) where
  label := Subtype.val
  injective := Subtype.val_injective
  guard := by
    intro y; rw [arithNames_stage]
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨x,h⟩ => h ▸ x.property⟩
  first := fun a b => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

theorem extracted_laws : ArithmeticGraphLaws.Laws (D.first (-1)) (D.extractedSeeds Arith) := by
  have ht : ∀ k x, D.r 8 x.val (D.arithNames (-1) (ArithmeticGraphLaws.slot k)) ↔
      x ∈ ArithmeticGraphLaws.seedSet (D.extractedSeeds Arith) k := by
    intro k x
    by_cases h2 : k = 2
    · subst k; rfl
    by_cases h3 : k = 3
    · subst k; rfl
    by_cases h4 : k = 4
    · subst k; rfl
    simp only [ArithmeticGraphLaws.slot,ArithmeticGraphLaws.seedSet,h2,h3,h4,if_false]
    rfl
  have H := D.transfer_arithmetic (ArithmeticGraphLaws.compile ArithmeticGraphLaws.law)
    (ArithmeticGraphLaws.compile_low ArithmeticGraphLaws.law) Arith.graph (-1) (fun _ => D.c (-1))
  have h := (ArithmeticGraphLaws.compile_correct D.extractedLabels (D.extractedSeeds Arith) rfl ht
    ArithmeticGraphLaws.law (fun _ => D.lowerZeroLabel Arith) (fun _ => D.c (-1))
    (by intro i hi; rw [ArithmeticGraphLaws.law_closed] at hi; simp at hi)).mp H
  exact (ArithmeticGraphLaws.law_correct _ _ _).mp h

/-- The intermediate arithmetic record is constructed from graph truth
and the reservoir assignment; its arithmetic axioms will be proved below. -/
structure NamedLowerData where
  arith : LowerArithmetic (D.frame Laws.readout)
  numbers_eq : arith.numbers = D.lowerNamedSet 1
  zero_eq : arith.zero.val.val = D.arithNames (-1) 2
  succ_eq : arith.succGraph = D.lowerNamedSet 3
  add_eq : arith.addGraph = D.lowerNamedSet 4
  mul_eq : arith.mulGraph = D.lowerNamedSet 5
  code_at : ∀ a : Fin 6, GroundArrayData.ArithCodeSlot a → D.r 6 (D.c (-1)) (D.arithNames (-1) a)

def exactLowerData : NamedLowerData D Laws := by
  let s := D.extractedSeeds Arith
  have h : ArithmeticGraphLaws.Laws (D.frame Laws.readout).firstB s := D.extracted_laws Arith
  have hU := h.2.2.2.1
  have hS := h.2.2.2.2.1
  have hA := h.2.2.2.2.2.1
  have hM := h.2.2.2.2.2.2
  have he : Ext (D.frame Laws.readout).firstB 1 := D.first_ext Laws.readout (-1)
  let C : LowerArithmetic (D.frame Laws.readout) := {
    numbers := s.numbers
    zero := ⟨s.zero,h.2.1⟩
    succ := hU.op
    add := hA.op
    mul := hM.op
    succGraph := s.succ
    addGraph := s.add
    mulGraph := s.mul
    numbersIn := D.lower_named_represented Laws Arith 1 (Or.inl rfl)
    succIn := D.lower_named_represented Laws Arith 3 (Or.inr (Or.inl rfl))
    addIn := D.lower_named_represented Laws Arith 4 (Or.inr (Or.inr (Or.inl rfl)))
    mulIn := D.lower_named_represented Laws Arith 5 (Or.inr (Or.inr (Or.inr rfl)))
    natural := h.1
    zeroFirst := h.2.2.1
    succFirst := fun x => hS x (hU.op x) (hU.op_spec x)
    succExact := hU.exact_graph he
    addExact := hA.exact_graph he
    mulExact := hM.exact_graph he }
  exact ⟨C,rfl,rfl,rfl,rfl,rfl,D.arith_code_at Arith (-1)⟩

namespace NamedLowerData
variable {D} {Laws} (C : NamedLowerData D Laws)
open StageArithmetic
local notation "AA" => C.arith
local notation "ρ" => D.arithNames (-1)

def labels : StageArithmetic.Labels (D.frame Laws.readout).firstB D.r ρ where
  label := Subtype.val
  injective := Subtype.val_injective
  guard := by
    intro y; rw [D.arithNames_stage]
    constructor
    · intro h; exact ⟨⟨y,h⟩,rfl⟩
    · rintro ⟨x,rfl⟩; exact x.property
  first := fun a b => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

/-- A represented subset can be read by its unique assigned reservoir
code. The range of this map will be the entire restricted reservoir. -/
def setRep (s : (AA).Sets) : D.Upper := Classical.choose s.property.1

theorem setRep_spec (s : (AA).Sets) : (D.frame Laws.readout).b (C.setRep s) = s.val :=
  Classical.choose_spec s.property.1

def setNode (s : (AA).Sets) : D.B := (D.assigned Laws.readout) (C.setRep s)

theorem setNode_test (s : (AA).Sets) (x : D.Lower) : D.r 8 x.val (C.setNode s) ↔ x ∈ s.val := by
  change x ∈ (D.frame Laws.readout).b (C.setRep s) ↔ x ∈ s.val
  rw [C.setRep_spec]

theorem setNode_at (s : (AA).Sets) : D.r 6 (D.c (-1)) (C.setNode s) :=
  ((D.assigned_spec Laws.readout) (C.setRep s)).1

theorem setNode_of_code (s : (AA).Sets) (q : D.B) (hq : D.r 6 (D.c (-1)) q)
    (ht : ∀ x : D.Lower, x ∈ s.val ↔ D.r 8 x.val q) : C.setNode s = q := by
  obtain ⟨a,ha⟩ := (D.reservoir_represented Laws.readout) q hq
  have he : (D.frame Laws.readout).b a = s.val := by
    ext x
    change D.r 8 x.val ((D.assigned Laws.readout) a) ↔ x ∈ s.val
    rw [ha]; exact (ht x).symm
  have he' : C.setRep s = a := (D.frame Laws.readout).bInj ((C.setRep_spec s).trans he.symm)
  exact (congrArg (D.assigned Laws.readout) he').trans ha

def top : (AA).Sets := ⟨(AA).numbers,(AA).numbersIn,fun _ h => h⟩

theorem top_name : C.setNode C.top = ρ 1 := by
  apply C.setNode_of_code _ _ (C.code_at 1 (Or.inl rfl))
  intro x
  change x ∈ (AA).numbers ↔ D.r 8 x.val (ρ 1)
  rw [C.numbers_eq] <;> rfl

theorem number_test (x : D.Lower) : D.r 8 x.val (ρ 1) ↔ x ∈ (AA).numbers := by
  rw [C.numbers_eq] <;> rfl

/-- All guards and graph-atom equivalences are proved using the existing
assignment bijection and exact lower graph equations. -/
def reading : StageArithmetic.Reading (AA).model D.r ρ where
  num a := a.val.val
  sets := C.setNode
  num_inj := fun _ _ h => Subtype.ext (Subtype.ext h)
  zero := C.zero_eq.symm
  number := by
    intro y; rw [D.arithNames_stage]
    constructor
    · rintro ⟨hy,hn⟩
      let x : D.Lower := ⟨y,hy⟩
      exact ⟨⟨x,(C.number_test x).mp hn⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a.val.property,(C.number_test a.val).mpr a.property⟩
  subset := by
    intro w t ht
    rw [(labels (D := D) (Laws := Laws)).setGuard_correct w t ht,D.arithNames_stage]
    constructor
    · rintro ⟨hq,hsub⟩
      obtain ⟨a,ha⟩ := (D.reservoir_represented Laws.readout) _ hq
      let s : (AA).Sets := ⟨(D.frame Laws.readout).b a,⟨a,rfl⟩,by
        intro x hx
        change D.r 8 x.val ((D.assigned Laws.readout) a) at hx
        rw [ha] at hx
        exact (C.number_test x).mp (hsub x hx)⟩
      exact ⟨s,C.setNode_of_code s _ hq (fun x => by
        change D.r 8 x.val ((D.assigned Laws.readout) a) ↔ _; rw [ha])⟩
    · rintro ⟨s,he⟩
      rw [← he]
      exact ⟨C.setNode_at s,fun x hx => (C.number_test x).mpr (s.property.2 ((C.setNode_test s x).mp hx))⟩
  succ := by
    intro w t u a b ht hu ha hb
    rw [(labels (D := D) (Laws := Laws)).graph2_correct w succCode t u a.val b.val (AA).succGraph (by trivial) ht hu ha hb (fun x => by
      change D.r 8 x.val (ρ 3) ↔ x ∈ (AA).succGraph
      rw [C.succ_eq] <;> rfl)]
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨q,hq⟩ := ((AA).succExact p).mp hm
      obtain ⟨hx,hy⟩ := pair_coordinates hq hp
      have he : q = a := Subtype.ext hx
      subst q; exact Subtype.ext hy
    · intro h
      change (AA).succ a = b at h
      obtain ⟨p,hp⟩ := exists_pair ((D.stage_first_finite_sets Laws) (-1)) a.val b.val
      exact ⟨p,hp,((AA).succExact p).mpr ⟨a,by rw [h]; exact hp⟩⟩
  add := by
    intro w t u v a b c ht hu hv ha hb hc
    rw [(labels (D := D) (Laws := Laws)).graph3_correct w addCode t u v a.val b.val c.val (AA).addGraph (by trivial) ht hu hv ha hb hc (fun x => by
      change D.r 8 x.val (ρ 4) ↔ x ∈ (AA).addGraph
      rw [C.add_eq] <;> rfl)]
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨q,r,hq⟩ := ((AA).addExact p).mp hm
      obtain ⟨hx,hy,hz⟩ := triple_coordinates hq hp
      have he : q = a := Subtype.ext hx
      have hf : r = b := Subtype.ext hy
      subst q; subst r; exact Subtype.ext hz
    · intro h
      change (AA).add a b = c at h
      obtain ⟨p,hp⟩ := exists_triple ((D.stage_first_finite_sets Laws) (-1)) a.val b.val c.val
      exact ⟨p,hp,((AA).addExact p).mpr ⟨a,b,by rw [h]; exact hp⟩⟩
  mul := by
    intro w t u v a b c ht hu hv ha hb hc
    rw [(labels (D := D) (Laws := Laws)).graph3_correct w mulCode t u v a.val b.val c.val (AA).mulGraph (by trivial) ht hu hv ha hb hc (fun x => by
      change D.r 8 x.val (ρ 5) ↔ x ∈ (AA).mulGraph
      rw [C.mul_eq] <;> rfl)]
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨q,r,hq⟩ := ((AA).mulExact p).mp hm
      obtain ⟨hx,hy,hz⟩ := triple_coordinates hq hp
      have he : q = a := Subtype.ext hx
      have hf : r = b := Subtype.ext hy
      subst q; subst r; exact Subtype.ext hz
    · intro h
      change (AA).mul a b = c at h
      obtain ⟨p,hp⟩ := exists_triple ((D.stage_first_finite_sets Laws) (-1)) a.val b.val c.val
      exact ⟨p,hp,((AA).mulExact p).mpr ⟨a,b,by rw [h]; exact hp⟩⟩
  mem a b := C.setNode_test b a.val

theorem extensional : ∀ s t : (AA).Sets, (∀ n, (AA).model.mem n s ↔ (AA).model.mem n t) → s = t := by
  intro s t h
  apply Subtype.ext
  ext x
  constructor
  · intro hx; exact (h ⟨x,s.property.2 hx⟩).mp hx
  · intro hx; exact (h ⟨x,t.property.2 hx⟩).mpr hx


/-- The compiled base axioms transfer to this exact graph extraction. -/
theorem lower_base (Arith : ArithmeticLaws m names) : ArithBase C.arith.model := by
  have ht := D.transfer_arithmetic (sentence baseQ) (sentence_low baseQ)
    Arith.base (-1) (fun _ => D.c (-1))
  exact (baseQ_correct C.arith.model (fun _ => C.arith.zero) (fun _ => C.top)).mp
    ((C.reading.sentence_correct C.top C.top_name _ (fun _ => D.c (-1))).mp ht _ _)

/-- Full comprehension and induction, including all shifted parameters. -/
theorem lower_schemas (Arith : ArithmeticLaws m names) :
    Z2Comp C.arith.model ∧ Z2Ind C.arith.model := by
  constructor
  · intro p v u
    have ht := D.transfer_arithmetic (sentence (ArithmeticReservoir.compQ p))
      (sentence_low _) (Arith.comprehension p) (-1) (fun _ => D.c (-1))
    exact (ArithmeticReservoir.compQ_correct C.arith.model p v u).mp
      ((C.reading.sentence_correct C.top C.top_name _ (fun _ => D.c (-1))).mp ht v u)
  · intro p v u
    have ht := D.transfer_arithmetic (sentence (indQ p))
      (sentence_low _) (Arith.induction p) (-1) (fun _ => D.c (-1))
    exact (indQ_correct C.arith.model p v u).mp
      ((C.reading.sentence_correct C.top C.top_name _ (fun _ => D.c (-1))).mp ht v u)

theorem lower_z2 (Arith : ArithmeticLaws m names) : Z2 C.arith.model :=
  ⟨⟨C.top⟩,C.lower_base Arith,C.extensional,C.lower_schemas Arith⟩

include C in
theorem internal_z2 (Arith : ArithmeticLaws m names) : HasZ2 (D.frame Laws.readout).membership :=
  C.arith.hasZ2 (D.frame_first_finite_sets Laws) (C.lower_z2 Arith)
end NamedLowerData

include Arith

theorem frame_hasZ2 : HasZ2 (D.frame Laws.readout).membership :=
  (D.exactLowerData Laws Arith).internal_z2 Arith

include Arith in
theorem stage_pa_valid (i : Int) : NamedValid (D.first i) Empty.elim paLaws := by
  intro p hp x
  let ρ : Bool ⊕ Empty → D.B := fun _ => D.c i
  let w : Nat → D.B := fun _ => D.c i
  have ht := (D.transfer_schema (paStage p) 104 (paStage_low p)).mp (Arith.firstPA p hp) ρ w
  change D.r 1 (D.c i) (D.c i) → _ at ht
  have hv := ht (D.sort i)
  change ∀ y, D.r 5 (D.c i) y → _ at hv
  exact (StageQuery.atStage_correct false p (paLaws_low hp) (D.first i) D.r Subtype.val
    Subtype.val_injective Empty.elim ρ (fun p => p.elim)
    (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩)
    (fun _ _ => by simp [CountableDiagram.first])
    (put w 0 x.val) x (by simp [put])).mp (hv x.val x.property)

include Arith in
theorem frame_pa_valid : NamedValid (D.frame Laws.readout).membership Empty.elim paLaws := by
  intro p hp x
  have hm : ∀ k, 1 ≤ k → k < 2 → ∀ a b,
      (D.frame Laws.readout).membership k a b ↔ D.first 0 k a b := by
    intro k hk hk' a b
    have he : k=1 := by omega
    subst k
    exact (D.frame Laws.readout).mem1 a b
  exact (MLEST.Formula.eval_congr hm (mapFormula Empty.elim p) (fun _ => x)
    ((map_below _ _ _).mpr (paLaws_low hp))).mpr (D.stage_pa_valid Arith 0 p hp x)

theorem frame_hasFirstPA : HasFirstPA (D.frame Laws.readout).membership := by
  letI : Nonempty D.Upper := D.stage_nonempty Laws.readout 0
  exact pa_of_laws (D.frame_extensional Laws.readout).1 (D.frame_pa_valid Laws Arith)

/-- The exact readout now has the full two-level theory, on one frame,
including both arithmetic structures extracted from the ground syntax. -/
theorem frame_twoLevelTheory : TwoLevelTheory (D.frame Laws.readout).membership :=
  ⟨(D.frame_extensional Laws.readout).1,D.frame_atLevel2 Laws,D.frame_ind1 Laws,
    D.frame_first_finite_sets Laws,D.frame_first_powers Laws,D.frame_fixedComp Laws,
    D.frame_hasCompositionTable Laws.readout,D.frame_hasFirstPA Laws Arith,D.frame_hasZ2 Laws Arith⟩

end CountableDiagram
end MLEST.HUInfinity.ER
