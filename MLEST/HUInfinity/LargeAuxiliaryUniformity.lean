import MLEST.HUInfinity.LargeAuxiliaryTheory
import MLEST.HUInfinity.LargeAuxiliarySeparation

/-! Ground first-language elementarity, exact protected matching, and
induction for the actual large array. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic Cardinal
open MLEST.Reference.StageQuery MLEST.Reference.NativeInduction
variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}
namespace LargeArrayData
variable (G : LargeArrayData I m κ δ) {P : Type}
local notation "r" => G.auxiliaryMembership

/-- Read a lower-stage query and its elementary lift in the same valuation. -/
theorem ground_read_pair (i k : I) (hik : i < k) (p : MLEST.Formula P)
    (hp : p.belowLevel 2) (ρ : PairParams P → G.Node)
    (hi : ρ (.inl false) = G.indexNode i) (hk : ρ (.inl true) = G.indexNode k)
    (t : P → G.Stage i) (ht : ∀ a, G.atNode i (t a) = ρ (.inr a)) :
    (∀ w x, Read r ρ w false p (G.atNode i x) ↔
      (mapFormula t p).sat (G.first i) x) ∧
    (∀ w x, Read r ρ w true p (G.atNode k x) ↔
      (mapFormula ((G.link i k hik).copy.f ∘ t) p).sat (G.first k) x) := by
  constructor
  · intro w x
    exact atStage_correct false p hp _ r (G.atNode i) (G.atNode_injective i) t ρ
      (fun a => (ht a).symm) (fun y => by rw [hi]; exact G.atNode_guard i y)
      (G.atNode_mem i) (put w 0 _) x (by simp [put])
  · intro w x
    exact atStage_correct true p hp _ r (G.atNode k) (G.atNode_injective k)
      ((G.link i k hik).copy.f ∘ t) ρ
      (fun a => (ht a).symm.trans (G.atNode_between i k hik (t a)).symm)
      (fun y => by rw [hk]; exact G.atNode_guard k y)
      (G.atNode_mem k) (put w 0 _) x (by simp [put])

/-- Ground law for elementary inclusion, including all literal parameters. -/
theorem ground_allUpLaw (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (l : List P) (hl : ∀ a : P, a ∈ l) : SchemaValid r (allUpLaw p l) := by
  classical
  intro ρ w
  simp only [allUpLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval]
  intro horder hg hall x hx
  obtain ⟨i,k,hi,hk,hik⟩ := G.order_view horder
  have hlabels := (labelGuards_correct r ρ w l).mp hg
  have ht : ∀ a : P, ∃ x, G.atNode i x = ρ (.inr a) := by
    intro a; apply (G.atNode_guard i _).mp
    rw [← hi]; exact hlabels a (hl a)
  choose t ht using ht
  have H := G.ground_read_pair i k hik p hp ρ hi hk t ht
  have hsmall : ∀ a, (mapFormula t p).sat (G.first i) a := by
    intro a
    apply (H.1 w a).mp
    apply hall
    rw [hi]; exact G.atNode_stage i a
  have hbig := (G.link i k hik).copy.all (mapFormula t p)
    ((map_below _ _ _).mpr hp) hsmall
  rw [hk] at hx
  obtain ⟨a,rfl⟩ := G.atNode_view hx
  apply (H.2 w a).mpr
  simpa only [map_comp] using hbig a

/-- Ground matching: the assigned set is an old definable class with no
old representative. The actual reserved matching supplies a witness for
its lifted definition, not merely a witness for a chosen defining formula. -/
theorem ground_matchingLaw (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (l : List P) (hl : ∀ a : P, a ∈ l) : SchemaValid r (matchingLaw p l) := by
  classical
  intro ρ w
  simp only [matchingLaw,MLEST.Formula.eval,mapFormula,mapTerm,MLEST.Term.eval,stageParam]
  intro horder hg ha hassign hrep hnone
  have hass : AuxAssign r (ρ (.inl false)) (ρ (.inl true)) (w 0) (w 1) := by
    simpa [assignedAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,AuxAssign] using hassign
  obtain ⟨i,k,hi,hk,hik⟩ := G.order_view horder
  have hlabels := (labelGuards_correct r ρ w l).mp hg
  have ht : ∀ a : P, ∃ x, G.atNode i x = ρ (.inr a) := by
    intro a; apply (G.atNode_guard i _).mp
    rw [← hi]; exact hlabels a (hl a)
  choose t ht using ht
  have H := G.ground_read_pair i k hik p hp ρ hi hk t ht
  have ha' : r 5 (G.indexNode k) (w 0) := by rw [← hk]; exact ha
  obtain ⟨a,hea⟩ := G.atNode_view ha'
  let s := (G.b i k hik).b a
  have hs : s ∈ (G.reservoir i).R := by
    rw [← (G.b i k hik).range_eq]; exact ⟨a,rfl⟩
  have hcode : w 1 = G.codeNode (G.assignedCode i k hik a) := by
    apply (AuxLaw.assignSingle_correct r).mp G.ground_assign_single
      (G.indexNode i) (G.indexNode k) (G.atNode k a)
    · simpa only [hi,hk,hea] using hass
    · exact (G.assign_nodes _ _ _ _).mpr ⟨hik,a,rfl,rfl⟩
  have hrep' : ∀ x, r 5 (ρ (.inl false)) x → (r 8 x (w 1) ↔ Read r ρ w false p x) := by
    simpa [repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using hrep
  have hnone' : ¬ ∃ q, r 5 (ρ (.inl false)) q ∧
      ∀ x, r 5 (ρ (.inl false)) x → (r 7 x q ↔ Read r ρ (put w 2 q) false p x) := by
    simpa [unrepresented,repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using hnone
  have hdef : ∀ x, (mapFormula t p).sat (G.first i) x ↔ x ∈ s := by
    intro x
    have hh : r 8 (G.atNode i x) (w 1) ↔ Read r ρ w false p (G.atNode i x) := by
      exact hrep' _ (by rw [hi]; exact G.atNode_stage i x)
    rw [hcode] at hh
    exact (H.1 w x).symm.trans (hh.symm.trans (G.codeNode_test i s hs x))
  have hnr : ∀ q, oldMap (G.first i) 2 q ≠ s := by
    intro q heq
    apply hnone'
    refine ⟨G.atNode i q,?_,?_⟩
    · rw [hi]; exact G.atNode_stage i q
    · intro x hx
      have hx' : r 5 (G.indexNode i) x := by simpa [stageParam,mapTerm,MLEST.Term.eval,put,hi] using hx
      obtain ⟨y,rfl⟩ := G.atNode_view hx'
      have hq : (G.first i) 1 y q ↔ y ∈ s := by
        change y ∈ oldMap (G.first i) 2 q ↔ y ∈ s
        rw [heq]
      have hr := (G.atNode_mem i y q).trans (hq.trans ((hdef y).symm.trans (H.1 (put w 2 (G.atNode i q)) y).symm))
      exact hr
  have hp' : (mapFormula t p).belowLevel 2 := (map_below _ _ _).mpr hp
  have hsat := (G.b i k hik).protected_ok a ⟨mapFormula t p,hp',hdef⟩ hnr
    (mapFormula t p) hp' hdef
  have htruth := (H.2 w a).mpr (by simpa only [map_comp,LargeLink.toCardinalLink] using hsat)
  simpa only [Read,← hea,show put w 0 (w 0) = w from by funext n; by_cases h : n = 0 <;> simp [put,h]] using htruth

theorem ground_inductionLaw (hind : IndL1 m) (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (l : List P) (hl : ∀ a : P, a ∈ l) : SchemaValid r (inductionLaw p l) := by
  classical
  intro ρ w
  simp only [inductionLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval]
  intro hi hg x hx
  obtain ⟨i,hi'⟩ := G.index_view hi
  have hlabels := (labelGuards_correct r ρ w l).mp hg
  have ht : ∀ a : P, ∃ y, G.atNode i y = ρ (.inr a) := by
    intro a
    apply (G.atNode_guard i _).mp
    rw [← hi']; exact hlabels a (hl a)
  choose t ht using ht
  rw [hi'] at hx
  obtain ⟨a,rfl⟩ := G.atNode_view hx
  apply (atStage_correct false (indSchema p) (indSchema_low p hp) _ r (G.atNode i)
    (G.atNode_injective i) t ρ (fun a => (ht a).symm)
    (fun y => by rw [hi']; exact G.atNode_guard i y) (G.atNode_mem i)
    (put w 0 (G.atNode i a)) a (by simp [put])).mpr
  apply (indSchema_correct _ _ _ _).mpr
  exact (G.stage_induction hind i) _ ((map_below _ _ _).mpr hp)

/-- Every field is a verified ground law; the concrete rank construction
supplies the three ambient hypotheses in the final existence theorem. -/
theorem theoryLaws (hδ : ℵ₀ ≤ δ) (hu : ∃ a, ∀ x, m 1 x a)
    (hp : FirstPowersets m) (hind : IndL1 m) : ER.TheoryLaws r where
  readout := G.readoutLaws
  universalExists := G.ground_universal_exists hu
  universalUp := G.ground_universal_up
  powerExists := G.ground_power_exists hp
  powerUp := G.ground_power_up
  finiteEmpty := G.ground_finite_empty hδ
  finiteInsert := G.ground_finite_insert hδ
  separation := fun p hp l hl => G.ground_sepLaw p hp l hl
  allUp := fun p hp l hl => G.ground_allUpLaw p hp l hl
  matching := fun p hp l hl => G.ground_matchingLaw p hp l hl
  induction := fun p hp l hl => G.ground_inductionLaw hind p hp l hl
  selector := G.ground_stageSelector

end LargeArrayData
end MLEST.HUInfinity
