import MLEST.HUInfinity.FirstNNOSyntax
import MLEST.HUInfinity.ERNamedSyntax
import MLEST.HUInfinity.ERFullReadout

/-! Transfer the actual named first-language recursion theorem through
the auxiliary diagram. The only ground inputs are its concrete finite
sentence and the external countability of the named number fiber.
The NNO predicate on the extracted frame is proved, not assumed. -/
noncomputable section
set_option maxRecDepth 8192
namespace MLEST.HUInfinity.ER
open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.Reference.StageQuery

namespace NNOSyntax

def source : MLEST.Formula (Fin 3) := FirstNNOSyntax.named 0 1 2

def param : PairParams (Fin 3) → Fin 6
  | .inl _ => 0
  | .inr a => ⟨a.val+1,by omega⟩

/-- The three names are stage labels, including the first-member
successor graph. They are not the separately named reservoir codes. -/
def stageLaw : MLEST.Formula (Fin 6) :=
  .conj (.mem 5 (.par 0) (.par 1))
  (.conj (.mem 5 (.par 0) (.par 2))
  (.conj (.mem 5 (.par 0) (.par 3))
    (mapFormula param (allAt false source))))

def nameSlot (i : Nat) : Nat :=
  if i = 1 then 10 else if i = 2 then 11 else if i = 3 then 12 else i

def law : MLEST.Formula Nat :=
  mapFormula nameSlot (ArithmeticSyntax.stageNamed stageLaw)

theorem source_low : source.belowLevel 2 := FirstNNOSyntax.named_low _ _ _

theorem stageLaw_low : stageLaw.belowLevel 104 := by
  simp [stageLaw,allAt,MLEST.Formula.belowLevel,map_below,atStage_low]

theorem law_low : law.belowLevel 104 :=
  (map_below _ _ _).mpr (ArithmeticSyntax.stageNamed_low _ (by decide) stageLaw_low)

/-- Read the compiled sentence in any actual embedded stage. This form
also applies to the large elementary ground stages. -/
theorem stageLaw_correct {X Y : Type} (m : Membership X) (M : Membership Y)
    (f : X → Y) (hf : Function.Injective f) (t : Fin 3 → X)
    (ρ : Fin 6 → Y)
    (ht : ∀ a, ρ (param (.inr a)) = f (t a))
    (hg : ∀ y, M 5 (ρ 0) y ↔ ∃ x, f x = y)
    (hm : ∀ x y, M 7 (f x) (f y) ↔ m 1 x y)
    (w : Nat → Y) :
    (mapFormula ρ stageLaw).eval M w ↔
      FirstNNOAt m (t 0) (t 1) (t 2) ∧ Trans m (t 0) := by
  have hn : M 5 (ρ 0) (ρ 1) := by
    have h := ht 0
    change ρ 1 = f (t 0) at h
    exact h.symm ▸ (hg _).mpr ⟨t 0,rfl⟩
  have hz : M 5 (ρ 0) (ρ 2) := by
    have h := ht 1
    change ρ 2 = f (t 1) at h
    exact h.symm ▸ (hg _).mpr ⟨t 1,rfl⟩
  have hs : M 5 (ρ 0) (ρ 3) := by
    have h := ht 2
    change ρ 3 = f (t 2) at h
    exact h.symm ▸ (hg _).mpr ⟨t 2,rfl⟩
  have read (x : X) :
      (mapFormula (ρ ∘ param) (atStage false source)).eval M (put w 0 (f x)) ↔
        FirstNNOAt m (t 0) (t 1) (t 2) ∧ Trans m (t 0) :=
    (atStage_correct false source source_low m M f hf t (ρ ∘ param) ht hg hm
      (put w 0 (f x)) x (by simp [put])).trans
        (FirstNNOSyntax.named_correct m t (fun _ => x) 0 1 2)
  change (M 5 (ρ 0) (ρ 1) ∧ M 5 (ρ 0) (ρ 2) ∧ M 5 (ρ 0) (ρ 3) ∧
    (mapFormula ρ (mapFormula param (allAt false source))).eval M w) ↔ _
  rw [map_comp]
  change (_ ∧ _ ∧ _ ∧ ∀ y, M 5 (ρ 0) y →
    (mapFormula (ρ ∘ param) (atStage false source)).eval M (put w 0 y)) ↔ _
  constructor
  · intro h
    exact (read (t 0)).mp (h.2.2.2 _ ((hg _).mpr ⟨t 0,rfl⟩))
  · intro h
    refine ⟨hn,hz,hs,?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (hg y).mp hy
    exact (read x).mpr h

theorem law_correct {X : Type} [Nonempty X] (m : Membership X)
    (names : Nat → X) (w : Nat → X) :
    (mapFormula names law).eval m w ↔
      ∀ i, m 1 i i → ∀ v,
        (mapFormula (ArithmeticSyntax.stageVal (names ∘ nameSlot) i) stageLaw).eval m v := by
  rw [law,map_comp]
  exact ArithmeticSyntax.stageNamed_correct m _ stageLaw w

end NNOSyntax

namespace CountableDiagram
variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names)
variable (H : ∀ a, (mapFormula names NNOSyntax.law).sat m a)

include H in
theorem named_nno_stage_law (i : Int) (w : Nat → D.B) :
    (mapFormula (ArithmeticSyntax.stageVal (D.named ∘ NNOSyntax.nameSlot) (D.c i))
      NNOSyntax.stageLaw).eval D.r w := by
  letI : Nonempty D.B := D.inhabited
  have h := (D.namedTransfer NNOSyntax.law 104 NNOSyntax.law_low).mp H (D.c i)
  exact (NNOSyntax.law_correct D.r D.named (fun _ => D.c i)).mp h _ (D.sort i) w

include H in
theorem named_nno_members (i : Int) :
    D.r 5 (D.c i) (D.named 10) ∧ D.r 5 (D.c i) (D.named 11) ∧
      D.r 5 (D.c i) (D.named 12) := by
  have h := D.named_nno_stage_law H i (fun _ => D.c i)
  change (_ ∧ _ ∧ _ ∧ _) at h
  simpa [mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,
    ArithmeticSyntax.stageVal,NNOSyntax.nameSlot] using
    And.intro h.1 (And.intro h.2.1 h.2.2.1)

def namedN (i : Int) : D.Stage i := ⟨D.named 10,(D.named_nno_members H i).1⟩
def namedZero (i : Int) : D.Stage i := ⟨D.named 11,(D.named_nno_members H i).2.1⟩
def namedSuccessor (i : Int) : D.Stage i := ⟨D.named 12,(D.named_nno_members H i).2.2⟩

theorem stage_named_nno (i : Int) :
    FirstNNOAt (D.first i) (D.namedN H i) (D.namedZero H i) (D.namedSuccessor H i) ∧
      Trans (D.first i) (D.namedN H i) := by
  let t : Fin 3 → D.Stage i := ![D.namedN H i,D.namedZero H i,D.namedSuccessor H i]
  have h := D.named_nno_stage_law H i (fun _ => D.c i)
  exact (NNOSyntax.stageLaw_correct (D.first i) D.r Subtype.val Subtype.val_injective t
    (ArithmeticSyntax.stageVal (D.named ∘ NNOSyntax.nameSlot) (D.c i))
    (by intro a; fin_cases a <;> simp [t,NNOSyntax.param,ArithmeticSyntax.stageVal,
      NNOSyntax.nameSlot,namedN,namedZero,namedSuccessor])
    (by intro y; exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩)
    (by intro x y; simp [first]) (fun _ => D.c i)).mp h

theorem frame_first_named_nno (Laws : ReadoutLaws m) :
    FirstNNOAt (D.frame Laws).membership (D.namedN H 0) (D.namedZero H 0)
      (D.namedSuccessor H 0) ∧ Trans (D.frame Laws).membership (D.namedN H 0) := by
  let t : Fin 3 → D.Upper := ![D.namedN H 0,D.namedZero H 0,D.namedSuccessor H 0]
  let w : Nat → D.Upper := fun _ => D.namedN H 0
  have h := (FirstNNOSyntax.named_correct (D.first 0) t w 0 1 2).mpr
    (D.stage_named_nno H 0)
  have hrel : ∀ k, 1 ≤ k → k < 2 → ∀ x y,
      D.first 0 k x y ↔ (D.frame Laws).membership k x y := by
    intro k hk hk' x y
    have he : k = 1 := by omega
    subst k
    exact ((D.frame Laws).mem1 x y).symm
  have ht := (MLEST.Formula.eval_congr hrel (mapFormula t (FirstNNOSyntax.named 0 1 2)) w
    ((map_below _ _ _).mpr (FirstNNOSyntax.named_low _ _ _))).mp h
  exact (FirstNNOSyntax.named_correct (D.frame Laws).membership t w 0 1 2).mp ht

/-- The fixed-fiber clause forces every first member of N to be uniform.
Transitivity and comprehension then produce its hereditary witness. -/
theorem frame_namedN_hu (Laws : TheoryLaws m)
    (hcount : ({x : A | m 7 x (names 10)} : Set A).Countable) :
    HU (D.frame Laws.readout).membership (D.namedN H 0) := by
  apply hu_of_transitive (D.frame_comp2 Laws) (D.frame_uc2 Laws.readout)
    (D.frame_first_named_nno H Laws.readout).2
  · apply ((D.frame Laws.readout).uniform_iff_fixed _).mpr
    apply Subtype.ext
    exact (D.named_fixed 10).symm
  · intro x hx
    apply ((D.frame Laws.readout).uniform_iff_fixed x).mpr
    apply Subtype.ext
    have hx' := ((D.frame Laws.readout).mem1 x (D.namedN H 0)).mp hx
    exact (D.fiberFixed 7 10 hcount x.val hx'.2).symm

/-- The full graph recursion universal property, on the same extracted
frame as the MLEST and composition-table laws. -/
theorem frame_named_nno (Laws : TheoryLaws m)
    (hcount : ({x : A | m 7 x (names 10)} : Set A).Countable) :
    NNOAt (D.frame Laws.readout).membership (D.namedN H 0) (D.namedZero H 0)
      (D.namedSuccessor H 0) :=
  nno_of_first (D.frame_comp2 Laws) (D.frame_uc2 Laws.readout)
    (D.frame_extensional Laws.readout).1 (D.frame_namedN_hu H Laws hcount)
    (D.frame_first_named_nno H Laws.readout).1

include H in
theorem frame_hasHUNNO (Laws : TheoryLaws m)
    (hcount : ({x : A | m 7 x (names 10)} : Set A).Countable) :
    HasHUNNO (D.frame Laws.readout).membership :=
  ⟨D.namedN H 0,D.namedZero H 0,D.namedSuccessor H 0,D.frame_named_nno H Laws hcount⟩

end CountableDiagram

end MLEST.HUInfinity.ER
