import MLEST.HUInfinity.LargeAuxiliary
import MLEST.HUInfinity.LargeReservoirClosure

/-! Universal separation and selector laws of the constructed large array.
These are derived from its actual elementary reservoirs. -/
noncomputable section
namespace MLEST.HUInfinity.LargeArrayData
open MLEST.Reference MLEST.Reference.StageQuery MLEST.CompositionArithmetic
open MLEST.Feferman FirstOrder FirstOrder.Language
variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) {P : Type}
local notation "r" => G.auxiliaryMembership

theorem codeNode_test (i : I) (s : Set (G.Stage i)) (hs : s ∈ (G.reservoir i).R)
    (a : G.Stage i) :
    r 8 (G.atNode i a) (G.codeNode (G.code i s hs)) ↔ a ∈ s :=
  G.labelSet_mem i s a

theorem codeNode_at_view (i : I) (y : G.Node) (hy : r 6 (G.indexNode i) y) :
    ∃ s : Set (G.Stage i), ∃ hs : s ∈ (G.reservoir i).R,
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
  have hcode : ∀ a : P, ∃ s : Set (G.Stage i), ∃ hs : s ∈ (G.reservoir i).R,
      ρ (StageQuery.code a) = G.codeNode (G.code i s hs) := by
    intro a
    apply G.codeNode_at_view i
    simpa only [hi'] using (hg a (hl a)).2
  choose t ht using hlabel
  choose s hs he using hcode
  let u := query (G.first i) t s p
  have hu : u ∈ (G.reservoir i).R := LargeGroundRows.hull_query (G.first i) (G.reservoir i) (G.reservoir i).hull p hp t s hs
  let c := G.codeNode (G.code i u hu)
  refine ⟨c,?_,?_⟩
  · simpa only [hi'] using G.codeNode_at i u hu
  · intro x hx
    have hx' : r 5 (G.indexNode i) x := by simpa only [hi'] using hx
    obtain ⟨a,rfl⟩ := (G.atNode_guard i _).mp hx'
    apply (G.codeNode_test i u hu a).trans
    symm
    apply unary_correct .stage (G.first i) r (G.atNode i)
      (G.atNode_injective i) t s ρ (fun a => (ht a).symm) _ (G.atNode_mem i) _ p hp
      (put (put w 1 c) 0 (G.atNode i a)) a (by simp [put])
    · intro y; simpa only [Mode.guardSem,hi'] using G.atNode_guard i y
    · intro x b; rw [he b]; exact G.codeNode_test i (s b) (hs b) x

theorem ground_stageSelector : SchemaValid G.auxiliaryMembership stageSelectorLaw := by
  intro t w
  have ht : t = Empty.elim := by funext x; exact x.elim
  rw [ht,stageSelectorLaw_eval]
  intro i hi codeIn hr
  obtain ⟨k,hk⟩ := G.index_view hi
  have hr' : G.auxiliaryMembership 6 (G.indexNode k) codeIn := by simpa only [hk] using hr
  obtain ⟨R,hR,he⟩ := G.codeNode_at_view k codeIn hr'
  obtain ⟨S,hS,hsel⟩ := LargeGroundRows.selector_closed (G.first k) (G.reservoir k) (G.reservoir k).hull R hR
  let s := G.codeNode (G.code k S hS)
  refine ⟨s,by simpa only [hk] using G.codeNode_at k S hS,?_⟩
  apply (selBody_correct .stage (G.first k) G.auxiliaryMembership
    (G.atNode k) (G.atNode_injective k) R S Empty.elim _ ?_ ?_ ?_ ?_).mpr hsel
  · intro y; simpa [readGuard,put,hk] using G.atNode_guard k y
  · intro x y; exact G.atNode_mem k x y
  · intro x; simp only [SelectorMode.incidence,put,if_pos rfl,if_neg (by decide : (1:Nat) ≠ 0),he]; exact G.codeNode_test k R hR x
  · intro x; simp [SelectorMode.incidence,put,s,G.codeNode_test]

end MLEST.HUInfinity.LargeArrayData
