import MLEST.EnlargementWithCopy

/-! Retain agreement with the old structure when assigning the new relation.
No original theorem or frozen target is changed. -/
namespace MLEST

theorem advance_with_agreement {d : Nat} (hd : 1 ≤ d) (I : StepInput d) :
    ∃ T : FiniteStage (d+1), ∃ e : I.previous.A ≃ T.A,
      ∀ i, i ≤ d → ∀ x y, T.m i (e x) (e y) ↔ I.previous.m i x y := by
  classical
  let S := I.previous
  have hdn : 2 ≤ d+1 := by omega
  let F := frame_of_enlargement S.m (d+1) hdn I.small I.enlargement
  obtain ⟨m',hbelow,hnew⟩ := extend_at_level S.m (d+1) hdn (finitePool S.m (d+1) I.small) F
  have h1 := hbelow 1 (by omega)
  refine ⟨{ A := S.A
            inhabited := S.inhabited
            enum := S.enum
            m := m'
            ext1 := ?_
            levels := ?_
            finiteSets := ?_
            universal := ?_
            induction := induction_congr h1 S.induction }, Equiv.refl _, ?_⟩
  · simpa [Ext,h1] using S.ext1
  · intro n hn hnd
    by_cases he : n = d+1
    · subst n
      exact hnew
    · have hle : n ≤ d := by omega
      exact AtLevel.congr hn (fun i _ hi => hbelow i (by omega)) (S.levels n hn hle)
  · intro n hn hnd
    by_cases he : n = d+1
    · subst n
      exact finiteRep_of_comp hnew.comp
    · have hle : n ≤ d := by omega
      simpa [FiniteRepAt,Rep,hbelow n (by omega)] using S.finiteSets n hn hle
  · simpa [h1] using S.universal

  · intro i hi x y
    change m' i x y ↔ S.m i x y
    rw [hbelow i (by omega)]

end MLEST
