import MLEST.InternalCylinderPairFiller
import Mathlib.Tactic.FinCases

/-! Glue a finite family of represented face maps along a common label axis.
All branches are obtained from fixed graph containers, not arbitrary functions. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

set_option maxHeartbeats 8000000 in
theorem assemble_cover_maps {I J K : Type} [Fintype I]
    (ext1 : Ext m 1) (finite : FirstFiniteSets m) (sep : FixedContainerComp m)
    {base dom old cod : A}
    (P : LabelAxis m base dom I) (Q : LabelAxis m base old J)
    (pt : I → A) (qt : J → A)
    (pl : ∀ x i, P.label x i = pairLabel finite x (pt i))
    (ql : ∀ x j, Q.label x j = pairLabel finite x (qt j))
    (face : K → J → I) (g : K → A) (hg : ∀ k, MapOn m (g k) old cod)
    (cover : ∀ i, ∃ k j, face k j = i)
    (agree : ∀ k l i j, face k i = face l j → ∀ x, m 2 x base → ∀ y,
      Graph2 m (g k) (Q.label x i) y ↔ Graph2 m (g l) (Q.label x j) y) :
    ∃ r, MapOn m r dom cod ∧ ∀ k x i y,
      Graph2 m r (P.label x (face k i)) y ↔ Graph2 m (g k) (Q.label x i) y := by
  classical
  have branches : ∀ i : I, ∃ r, MapOn m r base cod ∧ ∀ k j, face k j = i → ∀ x y,
      Graph2 m r x y ↔ Graph2 m (g k) (Q.label x j) y := by
    intro i
    obtain ⟨k,j,hj⟩ := cover i
    obtain ⟨r,hr,hs⟩ := slice_read_map ext1 finite sep Q qt ql j (hg k)
    refine ⟨r,hr,?_⟩
    intro l v hv x y
    rw [hs x y]
    by_cases hx : m 2 x base
    · exact agree k l j v (hj.trans hv.symm) x hx y
    · constructor
      · intro h; exact False.elim (hx ((Q.mem_label x j).mp (graph_endpoints (hg k) h).1))
      · intro h; exact False.elim (hx ((Q.mem_label x v).mp (graph_endpoints (hg l) h).1))
  choose r hr using branches
  obtain ⟨w,hw,hs⟩ := assemble_axis_maps ext1 finite sep P pt pl r (fun i => (hr i).1)
  exact ⟨w,hw,fun k x i y => (hs x (face k i) y).trans ((hr (face k i)).2 k i rfl x y)⟩

namespace CylinderIndex
/-- The three faces 012, 123 and 013 cover all vertices and edges of [3]. -/
def tripleFace (k : Fin 3) : IntervalVertex 2 → IntervalVertex 3 := ![d012,d123,d013] k

theorem tripleFace_mono (k : Fin 3) : Monotone (tripleFace k) := by
  fin_cases k
  · exact d012_mono
  · exact d123_mono
  · exact d013_mono

def tripleEdge (k : Fin 3) := mapEdge (tripleFace k) (tripleFace_mono k)

theorem triple_vertex_cover : ∀ i : IntervalVertex 3, ∃ k : Fin 3, ∃ j, tripleFace k j = i := by decide

theorem triple_arrow_cover : ∀ i : IntervalArrow 3, ∃ k : Fin 3, ∃ j, tripleEdge k j = i := by decide

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxSize 4096 in
/-- Each pairwise intersection is the image of the indicated common edge. -/
theorem overlap_vertices (k l : Fin 3) (i j : IntervalVertex 2)
    (h : tripleFace k i = tripleFace l j) :
    (k = l ∧ i = j) ∨
    (k = 0 ∧ l = 1 ∧ ∃ q, i = e12 q ∧ j = e01 q) ∨
    (k = 1 ∧ l = 0 ∧ ∃ q, i = e01 q ∧ j = e12 q) ∨
    (k = 0 ∧ l = 2 ∧ ∃ q, i = e01 q ∧ j = e01 q) ∨
    (k = 2 ∧ l = 0 ∧ ∃ q, i = e01 q ∧ j = e01 q) ∨
    (k = 1 ∧ l = 2 ∧ ∃ q, i = e02 q ∧ j = e12 q) ∨
    (k = 2 ∧ l = 1 ∧ ∃ q, i = e12 q ∧ j = e02 q) := by
  revert h i j k l
  decide

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxSize 4096 in
theorem overlap_arrows (k l : Fin 3) (i j : IntervalArrow 2)
    (h : tripleEdge k i = tripleEdge l j) :
    (k = l ∧ i = j) ∨
    (k = 0 ∧ l = 1 ∧ ∃ q, i = mapEdge e12 e12_mono q ∧ j = mapEdge e01 e01_mono q) ∨
    (k = 1 ∧ l = 0 ∧ ∃ q, i = mapEdge e01 e01_mono q ∧ j = mapEdge e12 e12_mono q) ∨
    (k = 0 ∧ l = 2 ∧ ∃ q, i = mapEdge e01 e01_mono q ∧ j = mapEdge e01 e01_mono q) ∨
    (k = 2 ∧ l = 0 ∧ ∃ q, i = mapEdge e01 e01_mono q ∧ j = mapEdge e01 e01_mono q) ∨
    (k = 1 ∧ l = 2 ∧ ∃ q, i = mapEdge e02 e02_mono q ∧ j = mapEdge e12 e12_mono q) ∨
    (k = 2 ∧ l = 1 ∧ ∃ q, i = mapEdge e12 e12_mono q ∧ j = mapEdge e02 e02_mono q) := by
  revert h i j k l
  decide

def edge03 : IntervalArrow 3 := edge 0 3 (by decide)
def edge02three : IntervalArrow 3 := edge 0 2 (by decide)
def edge01three : IntervalArrow 3 := edge 0 1 (by decide)
def edge12three : IntervalArrow 3 := edge 1 2 (by decide)
def edge13three : IntervalArrow 3 := edge 1 3 (by decide)
def edge23three : IntervalArrow 3 := edge 2 3 (by decide)

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxSize 4096 in
/-- Of the twenty interval triangles, only 023 is not in one of the three faces. -/
theorem triple_triangle_cover : ∀ g f h : IntervalArrow 3, IntervalComposite g f h →
    (∃ k : Fin 3, ∃ p q r : IntervalArrow 2, tripleEdge k p = g ∧ tripleEdge k q = f ∧
      tripleEdge k r = h ∧ IntervalComposite p q r) ∨
    (g = edge23three ∧ f = edge02three ∧ h = edge03) := by
  unfold IntervalComposite
  decide

end CylinderIndex
end MLEST.CompositionArithmetic.InternalCat
