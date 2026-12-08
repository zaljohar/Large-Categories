import MLEST.UniformTopos.FMarkerReduct
import MLEST.UniformTopos.FRankGround

/-! Build the Erdős–Rado diagram with moving markers from the start.
The unmarked reduct uses precisely the original auxiliary structure. -/
namespace MLEST.HUInfinity.LargeArrayData

open MLEST.HUInfinity.ER Cardinal

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ) (rank power : I → A)

theorem erase_marked_ground :
    eraseRankMarks (G.withRankMarks rank power) = G.auxiliaryMembership := by
  funext i x y
  apply propext
  by_cases h : i = 14 ∨ i = 15
  · rcases h with rfl | rfl <;> cases x <;> cases y <;>
      simp [eraseRankMarks,auxiliaryMembership]
  · exact (by
      simpa [eraseRankMarks,h] using
        G.withRankMarks_agrees rank power (fun hn => h (Or.inl hn))
          (fun hn => h (Or.inr hn)) x y)

theorem exists_marked_diagram (partition : SingleER I) (names : Nat → G.Node) :
    Nonempty (CountableDiagram (G.withRankMarks rank power) names) :=
  exists_countable_ER_diagram partition _ G.indexNode G.indexNode_inj
    (fun _ => trivial) (fun _ _ h => h) names

/-- Forget the extra markers with no loss of the original elementary
transfer. The underlying stages use the original auxiliary relations. -/
def markedDiagramReduct {names : Nat → G.Node}
    (D : CountableDiagram (G.withRankMarks rank power) names) :
    CountableDiagram G.auxiliaryMembership names :=
  G.erase_marked_ground rank power ▸ D.eraseMarks

end MLEST.HUInfinity.LargeArrayData

#print axioms MLEST.HUInfinity.LargeArrayData.erase_marked_ground
#print axioms MLEST.HUInfinity.LargeArrayData.exists_marked_diagram
#print axioms MLEST.HUInfinity.LargeArrayData.markedDiagramReduct
