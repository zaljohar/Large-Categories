import MLEST.ShiftTransport
import MLEST.HUInfinity.Operations

/-! Readout of a bounded interpretation from a shifted MLEST frame.
The hypotheses are exact first-membership facts intended for protected
source ranks. No existence of a window in a final model is assumed. -/
namespace MLEST.UniformTopos.FWindow

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A B : Type}

/-- The first power of the lower rank is present on both stages with
the same points. All assigned lower fibres supported on that rank have
exact first representatives. -/
structure RankWindow (F : ShiftFrame A B) where
  upper : A
  lowerPower : B
  isPower : Rep F.firstB 1 lowerPower (fun a => Sub F.firstB 1 a (F.j upper))
  stablePower : ∀ a, F.firstA 1 a (F.inc lowerPower) ↔
    ∃ b, a = F.inc b ∧ F.firstB 1 b lowerPower
  powerInside : Sub F.firstA 1 (F.inc lowerPower) upper
  boundedRepresentative : ∀ a : A, F.b a ⊆ {x | F.firstB 1 x (F.j upper)} →
    ∃ b, Rep F.firstB 1 b (fun x => x ∈ F.b a)

namespace RankWindow

variable {F : ShiftFrame A B} (W : RankWindow F)

def Carrier (x : A) : Prop := F.firstA 1 x W.upper

def IsSet (a : A) : Prop := F.firstA 1 a (F.inc W.lowerPower)

def InterpretedMem (x a : A) : Prop := W.IsSet a ∧ F.membership 2 x a

def Object (named : A → Prop) (a : A) : Prop :=
  W.IsSet a ∧ ∀ x, F.membership 2 x a → named x

theorem sets_inside {a : A} (h : W.IsSet a) : W.Carrier a :=
  W.powerInside a h

theorem reserved_mem2 (x : A) (a : B) :
    F.membership 2 x (F.inc a) ↔ F.firstB 1 (F.j x) a := by
  rw [F.mem2,F.reserved]
  rfl

/-- Pulling a first extension across the shift yields its unique exact
second-level code. -/
theorem first_extension_readout (a : A) :
    Rep F.membership 2 (F.inc (F.j a)) (fun x => F.firstA 1 x a) :=
  fun x => (reserved_mem2 x (F.j a)).trans (F.transport x a).symm

/-- Both directions of the bounded readout. In particular, every ambient
level-two graph supported on the interpreted carrier has interpreted sethood. -/
theorem sethood_iff_support (a : A) :
    W.IsSet a ↔ ∀ x, F.membership 2 x a → W.Carrier x := by
  constructor
  · intro ha
    obtain ⟨b,rfl,hb⟩ := (W.stablePower a).mp ha
    intro x hx
    have sub := (W.isPower b).mp hb
    exact (F.transport x W.upper).mpr
      (sub (F.j x) ((reserved_mem2 x b).mp hx))
  · intro hasSupport
    have sub : F.b a ⊆ {x | F.firstB 1 x (F.j W.upper)} := by
      intro y hy
      obtain ⟨x,rfl⟩ := F.j.surjective y
      exact (F.transport x W.upper).mp (hasSupport x ((F.mem2 x a).mpr hy))
    obtain ⟨b,rep⟩ := W.boundedRepresentative a sub
    have eq : a = F.inc b := by
      apply F.bInj
      rw [F.reserved]
      exact Set.ext (fun y => (rep y).symm)
    have bound : Sub F.firstB 1 b (F.j W.upper) :=
      fun y hy => sub ((rep y).mp hy)
    exact (W.stablePower a).mpr ⟨b,eq,(W.isPower b).mpr bound⟩

/-- Every interpreted set has an exact first-extension readout on
the same upper carrier. This is the source for the named powers. -/
theorem first_representative {a : A} (ha : W.IsSet a) :
    ∃ x, Rep F.firstA 1 x (fun y => F.membership 2 y a) := by
  obtain ⟨b,rfl,_⟩ := (W.stablePower a).mp ha
  refine ⟨F.j.symm b,fun y => ?_⟩
  have read := F.transport y (F.j.symm b)
  rw [F.j.apply_symm_apply] at read
  exact read.trans (reserved_mem2 y b).symm

/-- The represented universal set of the interpreted carrier. -/
def universal : A := F.inc (F.j W.upper)

theorem universal_readout :
    W.IsSet W.universal ∧ ∀ x, W.InterpretedMem x W.universal ↔ W.Carrier x := by
  have read := first_extension_readout (F := F) W.upper
  have hSet := (W.sethood_iff_support W.universal).mpr (fun x hx => (read x).mp hx)
  exact ⟨hSet,fun x => ⟨fun h => (read x).mp h.2,fun h => ⟨hSet,(read x).mpr h⟩⟩⟩

/-- The exact all-interpreted-sets label is the raw second-level copy
of the stable first power of the lower rank. -/
def allSets : A := F.inc (F.j (F.inc W.lowerPower))

theorem all_sets_readout : W.IsSet W.allSets ∧
    Rep F.membership 2 W.allSets W.IsSet := by
  have read := first_extension_readout (F := F) (F.inc W.lowerPower)
  have typed := (W.sethood_iff_support W.allSets).mpr (fun x hx =>
    W.powerInside x ((read x).mp hx))
  exact ⟨typed,read⟩

theorem all_sets_object (named : A → Prop) (names : ∀ x, W.IsSet x → named x) :
    W.Object named W.allSets ∧
      (∀ x, W.InterpretedMem x W.allSets ↔ W.IsSet x) := by
  have ⟨hs,read⟩ := W.all_sets_readout
  exact ⟨⟨hs,fun x hx => names x ((read x).mp hx)⟩,
    fun x => ⟨fun h => (read x).mp h.2,fun h => ⟨hs,(read x).mpr h⟩⟩⟩

/-- The interpreted universal set is excluded from the category as soon
as one of its points has no F-name. -/
theorem universal_not_object {named : A → Prop} {x : A}
    (inside : W.Carrier x) (omitted : ¬ named x) :
    ¬ W.Object named W.universal := by
  intro h
  exact omitted (h.2 x ((W.universal_readout.2 x).mpr inside).2)

/-- Singleton comprehension holds throughout the interpreted carrier,
including for its universal-set label. -/
theorem interpreted_singleton (C : CompAt F.membership 2) {x : A} (hx : W.Carrier x) :
    ∃ s, W.IsSet s ∧ ∀ y, W.InterpretedMem y s ↔ y = x := by
  obtain ⟨s,h⟩ := C (.eq (.var 0) (.par x)) (by simp [Formula.belowLevel])
  have rep : Rep F.membership 2 s (fun y => y = x) := h
  have hs := (W.sethood_iff_support s).mpr (fun y hy => ((rep y).mp hy).symm ▸ hx)
  exact ⟨s,hs,fun y => ⟨fun h => (rep y).mp h.2,fun h => ⟨hs,(rep y).mpr h⟩⟩⟩

/-- Fullness of the ordinary graph representation. When first pairs
stay in the rank, no exact ambient graph between admitted objects is lost. -/
theorem represented_map_is_interpreted_set
    (pairClosed : ∀ x y p, W.Carrier x → W.Carrier y → Pair1 F.membership x y p → W.Carrier p)
    {a b g : A} (ha : W.IsSet a) (hb : W.IsSet b) (G : MapOn F.membership g a b) :
    W.IsSet g := by
  apply (W.sethood_iff_support g).mpr
  intro p hp
  obtain ⟨x,y,pair,hx,hy⟩ := G.1 p hp
  exact pairClosed x y p ((W.sethood_iff_support a).mp ha x hx)
    ((W.sethood_iff_support b).mp hb y hy) pair

end RankWindow
end MLEST.UniformTopos.FWindow

#print axioms MLEST.UniformTopos.FWindow.RankWindow.sethood_iff_support
#print axioms MLEST.UniformTopos.FWindow.RankWindow.all_sets_object
#print axioms MLEST.UniformTopos.FWindow.RankWindow.interpreted_singleton
#print axioms MLEST.UniformTopos.FWindow.RankWindow.represented_map_is_interpreted_set
#print axioms MLEST.UniformTopos.FWindow.RankWindow.first_representative
