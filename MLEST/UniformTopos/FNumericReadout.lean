import MLEST.HUInfinity.ERNamedSyntax
import MLEST.HUInfinity.LargeArithmeticSeeds
import MLEST.UniformTopos.FMarkedPattern
import MLEST.UniformTopos.FRankGround
import MLEST.UniformTopos.FRankNames

/-! First-language numerical labels on the marked countable diagram. -/
noncomputable section
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.Reference.StageQuery MLEST.CompositionArithmetic
open MLEST.UniformTopos.FRankNames
open Cardinal

/-- Preserve all existing arithmetic and NNO names. -/
def numeralSlot (n : Nat) : Nat := n + 13

def withNumeralNames {X : Type} (names : Nat → X) (num : Nat → X) : Nat → X :=
  fun k => if 13 ≤ k then num (k - 13) else names k

@[simp] theorem withNumeralNames_slot {X : Type} (names num : Nat → X) (n : Nat) :
    withNumeralNames names num (numeralSlot n) = num n := by
  simp [withNumeralNames,numeralSlot]

theorem withNumeralNames_stageVal {X : Type} (names num : Nat → X) (i : X) :
    ArithmeticSyntax.stageVal (withNumeralNames names num) i =
      ArithmeticSyntax.stageVal names i := by
  funext a
  fin_cases a <;> simp [ArithmeticSyntax.stageVal,withNumeralNames]

def numeralStageLaw (n : Nat) : MLEST.Formula Nat :=
  .all 0 (.impl (.mem 1 (.var 0) (.var 0)) (.mem 5 (.var 0) (.par (numeralSlot n))))

def numeralZeroLaw : MLEST.Formula Nat :=
  .all 0 (.neg (.mem 7 (.var 0) (.par (numeralSlot 0))))

def numeralSuccLaw (n : Nat) : MLEST.Formula Nat :=
  .all 0 (.iff (.mem 7 (.var 0) (.par (numeralSlot (n+1))))
    (.disj (.mem 7 (.var 0) (.par (numeralSlot n))) (.eq (.var 0) (.par (numeralSlot n)))))

def numeralNumberLaw (n : Nat) : MLEST.Formula Nat :=
  .mem 7 (.par (numeralSlot n)) (.par 10)

def naturalFormula (P : Type) : MLEST.Formula P := NativeInduction.natQ 0

theorem naturalFormula_low {P : Type} : (naturalFormula P).belowLevel 2 := by
  simp [naturalFormula,NativeInduction.natQ,NativeInduction.ordQ,NativeInduction.transQ,
    NativeInduction.subQ,NativeInduction.succQ,NativeInduction.zeroQ,NativeInduction.memQ,
    NativeInduction.eqQ,MLEST.Formula.belowLevel]

theorem naturalFormula_read {X P : Type} (m : Membership X) (t : P → X) (x : X) :
    (mapFormula t (naturalFormula P)).sat m x ↔ NatObj m x := by
  simp [naturalFormula,NativeInduction.natQ,NativeInduction.ordQ,NativeInduction.transQ,
    NativeInduction.subQ,NativeInduction.succQ,NativeInduction.zeroQ,NativeInduction.memQ,
    NativeInduction.eqQ,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,mapFormula,
    mapTerm,put,NatObj,Ord,Trans,Sub,Succ,Zero]

/-- A stage-specific rule asserting that every first member of its named
number set is a natural object in that stage. -/
def numberNaturalSource : MLEST.Formula Unit :=
  .impl (.mem 1 (.var 0) (.par ())) (naturalFormula Unit)

def numberNaturalSlot : PairParams Unit → Fin 6
  | .inl _ => 0
  | .inr _ => 1

def numberNaturalStageLaw : MLEST.Formula (Fin 6) :=
  .conj (.mem 5 (.par 0) (.par 1))
    (mapFormula numberNaturalSlot (allAt false numberNaturalSource))

def numberNameSlot (n : Nat) : Nat := if n = 1 then 10 else n

def numberNaturalLaw : MLEST.Formula Nat :=
  mapFormula numberNameSlot (ArithmeticSyntax.stageNamed numberNaturalStageLaw)

theorem numberNaturalLaw_low : numberNaturalLaw.belowLevel 104 := by
  apply (map_below _ _ _).mpr
  apply ArithmeticSyntax.stageNamed_low _ (by decide)
  simp [numberNaturalStageLaw,allAt,MLEST.Formula.belowLevel,map_below,atStage_low]

theorem numberNaturalStageLaw_read {X Y : Type} (m : Membership X) (r : Membership Y)
    (f : X → Y) (hf : Function.Injective f) (n : X) (ρ : Fin 6 → Y)
    (hn : ρ 1 = f n) (hg : ∀ y, r 5 (ρ 0) y ↔ ∃ (x : X), f x = y)
    (hm : ∀ x y, r 7 (f x) (f y) ↔ m 1 x y) (w : Nat → Y) :
    (mapFormula ρ numberNaturalStageLaw).eval r w ↔
      ∀ x, m 1 x n → NatObj m x := by
  have hp : numberNaturalSource.belowLevel 2 := ⟨by simp [MLEST.Formula.belowLevel],naturalFormula_low⟩
  have hread (x : X) : (mapFormula (ρ ∘ numberNaturalSlot)
      (atStage false numberNaturalSource)).eval r (put w 0 (f x)) ↔
      (m 1 x n → NatObj m x) := by
    apply (atStage_correct false numberNaturalSource hp m r f hf (fun _ => n)
      (ρ ∘ numberNaturalSlot) (fun _ => hn) hg hm _ x (by simp [put])).trans
    simp only [numberNaturalSource,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,
      MLEST.Term.eval]
    exact imp_congr_right (fun _ => naturalFormula_read m (fun _ : Unit => n) x)
  have hguard : r 5 (ρ 0) (ρ 1) := (hg _).mpr ⟨n,hn.symm⟩
  change (r 5 (ρ 0) (ρ 1) ∧ (mapFormula ρ (mapFormula numberNaturalSlot
    (allAt false numberNaturalSource))).eval r w) ↔ _
  rw [map_comp]
  change (_ ∧ ∀ y, r 5 (ρ 0) y → (mapFormula (ρ ∘ numberNaturalSlot)
    (atStage false numberNaturalSource)).eval r (put w 0 y)) ↔ _
  constructor
  · intro h x
    exact (hread x).mp (h.2 _ ((hg _).mpr ⟨x,rfl⟩))
  · intro h
    refine ⟨hguard,?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (hg y).mp hy
    exact (hread x).mpr (h x)

/-- Actual open/source formulas and closed named number facts. -/
structure NumberedLaws {A : Type} (r : Membership A) (names : Nat → A) : Prop where
  stage : ∀ n x, (mapFormula names (numeralStageLaw n)).sat r x
  zero : ∀ x, (mapFormula names numeralZeroLaw).sat r x
  succ : ∀ n x, (mapFormula names (numeralSuccLaw n)).sat r x
  number : ∀ n x, (mapFormula names (numeralNumberLaw n)).sat r x
  natural : ∀ x, (mapFormula names numberNaturalLaw).sat r x

namespace CountableDiagram

variable {A : Type} {r : Membership A} {names : Nat → A}
variable (D : CountableDiagram r names) (laws : NumberedLaws r names)

include laws

theorem numeral_in_stage (i : Int) (n : Nat) : D.r 5 (D.c i) (D.named (numeralSlot n)) := by
  have result := (D.namedTransfer (numeralStageLaw n) 8 (by simp [numeralStageLaw,MLEST.Formula.belowLevel])).mp (laws.stage n) (D.c i)
  exact result _ (D.sort i)

def namedNumeral (i : Int) (n : Nat) : D.Stage i :=
  ⟨D.named (numeralSlot n),D.numeral_in_stage laws i n⟩

theorem namedNumeral_zero (i : Int) : Zero (D.first i) (D.namedNumeral laws i 0) := by
  have result := (D.namedTransfer numeralZeroLaw 8 (by simp [numeralZeroLaw,MLEST.Formula.belowLevel])).mp laws.zero (D.c i)
  exact fun y h => result y.val h.2

theorem namedNumeral_succ (i : Int) (n : Nat) :
    Succ (D.first i) (D.namedNumeral laws i n) (D.namedNumeral laws i (n+1)) := by
  have result := (D.namedTransfer (numeralSuccLaw n) 8 (by simp [numeralSuccLaw,MLEST.Formula.belowLevel])).mp (laws.succ n) (D.c i)
  intro y
  constructor
  · intro h
    rcases (result y.val).mp h.2 with h₁ | h₂
    · exact Or.inl ⟨rfl,h₁⟩
    · exact Or.inr (Subtype.ext h₂)
  · intro h
    exact ⟨rfl,(result y.val).mpr (h.elim (fun h₁ => Or.inl h₁.2)
      (fun h₂ => Or.inr (congrArg Subtype.val h₂)))⟩

theorem namedNumeral_in_numbers (n : Nat) : D.r 7 (D.named (numeralSlot n)) (D.named 10) :=
  (D.namedTransfer (numeralNumberLaw n) 8 (by simp [numeralNumberLaw,MLEST.Formula.belowLevel])).mp (laws.number n) (D.c 0)

theorem namedNumber_natural (i : Int) (n : D.Stage i) (h : n.val = D.named 10)
    (x : D.Stage i) (hx : D.r 7 x.val (D.named 10)) : NatObj (D.first i) x := by
  let : Nonempty D.B := D.inhabited
  have transferred := (D.namedTransfer numberNaturalLaw 104 numberNaturalLaw_low).mp laws.natural (D.c i)
  have stage := (ArithmeticSyntax.stageNamed_correct D.r (D.named ∘ numberNameSlot)
    numberNaturalStageLaw (fun _ => D.c i)).mp
      (by simpa only [numberNaturalLaw,map_comp,MLEST.Formula.sat] using transferred)
      (D.c i) (D.sort i) (fun _ => D.c i)
  apply (numberNaturalStageLaw_read (D.first i) D.r Subtype.val Subtype.val_injective n
    (ArithmeticSyntax.stageVal (D.named ∘ numberNameSlot) (D.c i))
    (by simpa [ArithmeticSyntax.stageVal,numberNameSlot] using h.symm)
    (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.property⟩)
    (fun _ _ => ⟨fun hmem => ⟨rfl,hmem⟩,fun hmem => hmem.2⟩) _).mp stage
  exact ⟨rfl,h.symm ▸ hx⟩

end CountableDiagram

end MLEST.HUInfinity.ER

namespace MLEST.HUInfinity.LargeArrayData

open MLEST.Reference MLEST.CompositionArithmetic ER Cardinal

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}

theorem ground_numbered_laws (G : LargeArrayData I m κ δ) (rank power : I → A)
    (N : StandardNumerals m) (hδ : aleph0 ≤ δ) (numbers : A)
    (allNumbers : Rep m 1 numbers (fun x => ∃ n, N.label n = x))
    (numbersPresent : ∀ i, numbers ∈ (G.stage i).hull)
    (names : Nat → G.Node) (namedNumbers : names 10 = G.labelNode numbers)
    (namedNumerals : ∀ n, names (numeralSlot n) = G.labelNode (N.label n)) :
    NumberedLaws (G.withRankMarks rank power) names := by
  let r := G.withRankMarks rank power
  constructor
  · intro n w a ha
    obtain ⟨i,rfl⟩ := G.index_view (show G.auxiliaryMembership 1 a a from ha)
    change r 5 (G.indexNode i) (names (numeralSlot n))
    rw [namedNumerals]
    exact G.stage_numeral_mem N hδ i n
  · intro w a ha
    change r 7 a (names (numeralSlot 0)) at ha
    rw [namedNumerals] at ha
    cases a with
    | inr a => simp [r,withRankMarks,auxiliaryMembership,labelNode] at ha
    | inl a =>
      cases a with
      | index _ => exact ha
      | code _ => exact ha
      | label a => exact N.zero a ha
  · intro n w a
    change r 7 a (names (numeralSlot (n+1))) ↔
      r 7 a (names (numeralSlot n)) ∨ a = names (numeralSlot n)
    rw [namedNumerals,namedNumerals]
    cases a with
    | inr a => simp [r,withRankMarks,auxiliaryMembership,labelNode]
    | inl a =>
      cases a with
      | index _ | code _ => simp [r,withRankMarks,auxiliaryMembership,labelNode]
      | label a =>
        simpa [r,withRankMarks,auxiliaryMembership,labelNode] using N.succ n a
  · intro n w
    change r 7 (names (numeralSlot n)) (names 10)
    rw [namedNumerals,namedNumbers]
    exact (allNumbers _).mpr ⟨n,rfl⟩
  · intro w
    simp only [numberNaturalLaw,map_comp,MLEST.Formula.sat]
    apply (ArithmeticSyntax.stageNamed_correct r (names ∘ numberNameSlot)
      numberNaturalStageLaw (fun _ => w)).mpr
    intro i hi v
    obtain ⟨i,rfl⟩ := G.index_view (show G.auxiliaryMembership 1 i i from hi)
    let n : G.Stage i := ⟨numbers,numbersPresent i⟩
    apply (numberNaturalStageLaw_read (G.first i) r (G.atNode i)
      (G.atNode_injective i) n
      (ArithmeticSyntax.stageVal (names ∘ numberNameSlot) (G.indexNode i))
      (by simp [ArithmeticSyntax.stageVal,numberNameSlot,namedNumbers,atNode,n])
      (G.atNode_guard i) (G.atNode_mem i) v).mpr
    intro x hx
    obtain ⟨j,hj⟩ := (allNumbers x.val).mp hx
    let p := mapFormula (Empty.elim : Empty → G.Stage i) (naturalFormula Empty)
    apply (naturalFormula_read (G.first i) Empty.elim x).mp
    apply ((G.stage i).stage_sat p x).mp
    rw [map_comp]
    exact (naturalFormula_read m (Subtype.val ∘ Empty.elim) x.val).mpr
      (hj ▸ N.natural j)

end MLEST.HUInfinity.LargeArrayData

#print axioms MLEST.HUInfinity.ER.CountableDiagram.namedNumeral_succ
#print axioms MLEST.HUInfinity.ER.CountableDiagram.namedNumber_natural
#print axioms MLEST.HUInfinity.LargeArrayData.ground_numbered_laws
