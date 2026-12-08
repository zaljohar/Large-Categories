import MLEST.HUInfinity.ERReadout
import MLEST.AuxiliaryUniformity

/-! Capture-safe binding of a varying stage and shared literal names. -/
noncomputable section
namespace MLEST.HUInfinity.ER
open MLEST.Reference MLEST.CompositionArithmetic

namespace ArithmeticSyntax

/-- Slot zero is the varying stage. Slots one through five are shared
number, zero, successor, addition and multiplication names. -/
def stageVal {X : Type} (names : Nat → X) (i : X) : Fin 6 → X :=
  fun a => if a = 0 then i else names a.val

def guards : MLEST.Formula Nat :=
  .conj (.eq (.var 3) (.par 1))
  (.conj (.eq (.var 5) (.par 2))
  (.conj (.eq (.var 7) (.par 3))
  (.conj (.eq (.var 9) (.par 4)) (.eq (.var 11) (.par 5)))))

def body (p : MLEST.Formula (Fin 6)) : MLEST.Formula Nat :=
  .impl (.mem 1 (.var 1) (.var 1)) (.impl guards
    (mapFormula (Empty.elim : Empty → Nat) (abstractFormula Fin.val p)))

/-- Abstract parameters to odd variables before closure; the compiled
formula binds only even variables. The five literals cannot be captured. -/
def stageNamed (p : MLEST.Formula (Fin 6)) : MLEST.Formula Nat := closeAll (body p)

theorem guards_correct {X : Type} (m : Membership X) (names : Nat → X) (w : Nat → X) :
    (mapFormula names guards).eval m w ↔ oddVal Fin.val w = stageVal names (w 1) := by
  simp only [guards,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5⟩
    funext a
    fin_cases a <;> simp [oddVal,stageVal,h1,h2,h3,h4,h5]
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simpa [oddVal,stageVal] using And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5)))

theorem abstract_named_correct {X : Type} (m : Membership X) (names : Nat → X)
    (p : MLEST.Formula (Fin 6)) (w : Nat → X) :
    (mapFormula names (mapFormula (Empty.elim : Empty → Nat) (abstractFormula Fin.val p))).eval m w ↔
      (mapFormula (oddVal Fin.val w) p).eval m (evenVal w) := by
  rw [map_comp]
  have he : names ∘ (Empty.elim : Empty → Nat) = (Empty.elim : Empty → X) := by
    funext a; exact a.elim
  rw [he]
  exact abstractFormula_eval m Fin.val p w

theorem stageNamed_correct {X : Type} [Nonempty X] (m : Membership X) (names : Nat → X)
    (p : MLEST.Formula (Fin 6)) (w : Nat → X) :
    (mapFormula names (stageNamed p)).eval m w ↔
      ∀ i, m 1 i i → ∀ v, (mapFormula (stageVal names i) p).eval m v := by
  rw [stageNamed,closeAll_map,closeAll_eval]
  have core (u : Nat → X) : (mapFormula names (body p)).eval m u ↔
      (m 1 (u 1) (u 1) → oddVal Fin.val u = stageVal names (u 1) →
        (mapFormula (oddVal Fin.val u) p).eval m (evenVal u)) := by
    simp only [body,mapFormula,MLEST.Formula.eval,mapTerm,MLEST.Term.eval]
    exact imp_congr Iff.rfl (imp_congr (guards_correct m names u) (abstract_named_correct m names p u))
  constructor
  · intro H i hi v
    obtain ⟨u,he,ho⟩ := combineVal_exists (A := X) Fin.val Fin.val_injective (stageVal names i) v
    have hu : u 1 = i := by
      simpa [oddVal,stageVal] using congrFun ho (0 : Fin 6)
    have hn : oddVal Fin.val u = stageVal names (u 1) := by rw [ho,hu]
    have h := (core u).mp (H u) (hu.symm ▸ hi) hn
    simpa only [ho,he] using h
  · intro H u
    apply (core u).mpr
    intro hi ho
    have h := H (u 1) hi (evenVal u)
    rwa [← ho] at h

theorem stageNamed_low (p : MLEST.Formula (Fin 6)) {n : Nat} (hn : 2 ≤ n)
    (hp : p.belowLevel n) : (stageNamed p).belowLevel n := by
  simp [stageNamed,closeAll_low,body,guards,MLEST.Formula.belowLevel,
    map_below,abstractFormula_low,hp,show 1 < n by omega]

/-- Code-sort guards and the zero label; naturalness and zero membership
are supplied by the separate compiled arithmetic graph law. -/
def domains : MLEST.Formula (Fin 6) :=
  .conj (.mem 6 (.par 0) (.par 1))
  (.conj (.mem 5 (.par 0) (.par 2))
  (.conj (.mem 6 (.par 0) (.par 3))
  (.conj (.mem 6 (.par 0) (.par 4)) (.mem 6 (.par 0) (.par 5)))))

theorem domains_low : domains.belowLevel 9 := by simp [domains,MLEST.Formula.belowLevel]

def paStage (p : MLEST.Formula Empty) : MLEST.Formula (Bool ⊕ Empty) :=
  .impl (.mem 1 (StageQuery.stageParam false) (StageQuery.stageParam false))
    (StageQuery.allAt false p)

theorem paStage_low (p : MLEST.Formula Empty) : (paStage p).belowLevel 104 := by
  simp [paStage,StageQuery.allAt,MLEST.Formula.belowLevel,StageQuery.atStage_low]

end ArithmeticSyntax
end MLEST.HUInfinity.ER
