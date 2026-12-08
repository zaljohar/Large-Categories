import MLEST.HUInfinity.ERNamedNNO
import MLEST.HUInfinity.LargeAuxiliary
import MLEST.HUInfinity.LargeSeedRecursion

/-! The named recursion premise is true in the concrete large array.
It follows from the actual rank-model recursion theorem and elementary
stage inclusion; the number fiber is the image of an external countable
set under the explicit label constructor. -/
noncomputable section
set_option maxRecDepth 8192
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.HUInfinity.ER

namespace LargeArrayData
variable {A I : Type} [Nonempty A] [LinearOrder I]
  {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ)

theorem label_fiber_countable (n : A)
    (hc : ({x : A | m 1 x n} : Set A).Countable) :
    ({x : G.Node | G.auxiliaryMembership 7 x (G.labelNode n)} : Set G.Node).Countable := by
  have he : ({x : G.Node | G.auxiliaryMembership 7 x (G.labelNode n)} : Set G.Node) =
      G.labelNode '' {x : A | m 1 x n} := by
    ext x
    cases x with
    | inr l => simp [auxiliaryMembership,labelNode]
    | inl a => cases a <;> simp [auxiliaryMembership,labelNode]
  rw [he]
  exact hc.image _

/-- A finite named auxiliary law derived from first-language elementarity.
All hypotheses refer to the actual ambient seed and its literal stages. -/
theorem ground_named_nno (n z s : A)
    (hn : ∀ i, n ∈ (G.stage i).hull)
    (hz : ∀ i, z ∈ (G.stage i).hull)
    (hs : ∀ i, s ∈ (G.stage i).hull)
    (hrec : FirstNNOAt m n z s) (htrans : Trans m n)
    (names : Nat → G.Node)
    (h10 : names 10 = G.labelNode n) (h11 : names 11 = G.labelNode z)
    (h12 : names 12 = G.labelNode s) :
    ∀ x, (mapFormula names NNOSyntax.law).sat G.auxiliaryMembership x := by
  intro x
  apply (NNOSyntax.law_correct G.auxiliaryMembership names (fun _ => x)).mpr
  intro i hi w
  obtain ⟨i,rfl⟩ := G.index_view hi
  let n' : G.Stage i := ⟨n,hn i⟩
  let z' : G.Stage i := ⟨z,hz i⟩
  let s' : G.Stage i := ⟨s,hs i⟩
  let t : Fin 3 → G.Stage i := ![n',z',s']
  apply (NNOSyntax.stageLaw_correct (G.first i) G.auxiliaryMembership
    (G.atNode i) (G.atNode_injective i) t
    (ER.ArithmeticSyntax.stageVal (names ∘ NNOSyntax.nameSlot) (G.indexNode i))
    (by intro a; fin_cases a <;> simp [NNOSyntax.param,ER.ArithmeticSyntax.stageVal,
      NNOSyntax.nameSlot,t,n',z',s',h10,h11,h12,atNode])
    (G.atNode_guard i) (G.atNode_mem i) w).mpr
  exact FirstNNOSyntax.closedStage_transfer (G.stage i) n' z' s' hrec htrans

end LargeArrayData

namespace LargeSeed
variable {I : Type} [LinearOrder I] {κ δ : Cardinal.{0}}

/-- Choose the actual first-successor graph before choosing the array.
Every array preserving these three labels then has the concrete named
NNO law and its countable auxiliary number fiber. -/
theorem exists_rank_nno_ground (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (hcof : Cardinal.aleph0 < beta.cof) [Nonempty (Carrier beta)] :
    ∃ s : Carrier beta,
      ∀ (G : LargeArrayData I (membership beta) κ δ),
        (∀ i, numbers beta hbeta ∈ (G.stage i).hull) →
        (∀ i, numeral beta hbeta 0 ∈ (G.stage i).hull) →
        (∀ i, s ∈ (G.stage i).hull) →
        ∀ (names : Nat → G.Node),
          names 10 = G.labelNode (numbers beta hbeta) →
          names 11 = G.labelNode (numeral beta hbeta 0) →
          names 12 = G.labelNode s →
          (∀ x, (mapFormula names NNOSyntax.law).sat G.auxiliaryMembership x) ∧
            ({x : G.Node | G.auxiliaryMembership 7 x (names 10)} : Set G.Node).Countable := by
  obtain ⟨s,hs⟩ := exists_first_nno beta hbeta hcof
  refine ⟨s,?_⟩
  intro G hn hz hs' names h10 h11 h12
  refine ⟨G.ground_named_nno _ _ _ hn hz hs' hs (numbers_transitive beta hbeta)
    names h10 h11 h12,?_⟩
  rw [h10]
  exact G.label_fiber_countable _ (numbers_fiber_countable beta hbeta)

end LargeSeed
end MLEST.HUInfinity
