import MLEST.GroundArithmeticComprehension
import MLEST.LowerArithmeticTransport

/-! A strengthened extraction of the auxiliary stage diagram. Retain
synchronous, finite tuples of stage-dependent names, not just stage indices.
Their simultaneous first-order laws transfer by finite-support Los and
then by elementary restriction. No arithmetic axioms are postulated in
this construction. -/
noncomputable section
namespace MLEST.OrderedCylinder
open FirstOrder FirstOrder.Language Filter
open MLEST.Reference
variable {A : Type} [L.Structure A] [Nonempty A]

/-- All names are sampled at the SAME coordinate. In particular their
joint first-order properties, not just their individual types, transfer. -/
theorem point_tuple_realize {n : Nat} (p : L.Formula (Fin n))
    (q : Fin n → Nat → A) (i : Int) (h : ∀ k, p.Realize (fun a => q a k)) :
    p.Realize (fun a => point (q a) i) := by
  exact (hull_los p (fun a v => q a (v i))
    (fun a => coordinate_support (q a) i)).mpr
      (Filter.Eventually.of_forall (fun v => h (v i)))

/-- The repository's parameter-bearing syntax is transferred without
changing its lexical variable semantics. All unbound variables receive
the designated name `a`. -/
theorem point_tuple_sat {n : Nat} (q : Fin n → Nat → A) (a : Fin n)
    (p : MLEST.Formula (Fin n)) (i : Int)
    (h : ∀ k, (mapFormula (fun b => q b k) p).sat (membershipOf A) (q a k)) :
    (mapFormula (fun b => point (q b) i) p).sat
      (membershipOf (Hull A)) (point (q a) i) := by
  let φ := Reference.translate p (Fin n) (fun _ => a) id
  have hh : ∀ k, φ.Realize (fun b => q b k) := by
    intro k
    apply (translate_realize p (Fin n) (fun _ => a) id (fun b => q b k)).mpr
    simpa [MLEST.Formula.sat,Function.comp_def] using h k
  have ht := point_tuple_realize φ q i hh
  exact (by
    simpa [φ,MLEST.Formula.sat,Function.comp_def] using
      (translate_realize p (Fin n) (fun _ => a) id (fun b => point (q b) i)).mp ht)

end MLEST.OrderedCylinder

namespace MLEST.Reference
open FirstOrder FirstOrder.Language

/-- One diagram and the same tuple of names at each of its stages.
The last field is obtained by construction, not supplied as a premise
of a model-existence theorem. -/
structure NamedStageDiagram (G : GroundArrayData) {n : Nat}
    (q : Fin (n+1) → Nat → G.Node) where
  diagram : CountableStageDiagram G
  names : Int → Fin (n+1) → diagram.B
  stageName : ∀ i, names i 0 = diagram.c i
  shiftName : ∀ i a, diagram.j (names i a) = names (i-1) a
  transferAt : ∀ (p : MLEST.Formula (Fin (n+1))) (bound : Nat), p.belowLevel bound →
    (∀ k, (mapFormula (fun a => q a k) p).sat G.auxiliaryMembership (G.indexNode k)) →
    ∀ i, (mapFormula (names i) p).sat diagram.m (diagram.c i)

namespace GroundArrayData
variable (G : GroundArrayData)

/-- Repeat the countable reduction, now retaining every named point as
well as every integer-indexed stage. This does not assume that the old
countable reduct already contained the desired arithmetic parameters. -/
theorem exists_named_stage_diagram {n : Nat} (q : Fin (n+1) → Nat → G.Node)
    (hq : ∀ k, q 0 k = G.indexNode k) : Nonempty (NamedStageDiagram G q) := by
  classical
  letI : L.Structure G.Node := structureOf G.auxiliaryMembership
  letI : Nonempty G.Node := ⟨G.indexNode 0⟩
  let H := OrderedCylinder.Hull G.Node
  let r : Membership H := membershipOf H
  let j : H ≃ H := OrderedCylinder.shiftEquiv (-1)
  let c : Int → H := OrderedCylinder.point G.indexNode
  let t : Int → Fin (n+1) → H := fun i a => OrderedCylinder.point (q a) i
  have hc : Function.Injective c := OrderedCylinder.point_injective G.indexNode_inj
  have ht0 : ∀ i, t i 0 = c i := by
    intro i
    have he : q 0 = G.indexNode := funext hq
    simp [t,c,he]
  have hts : ∀ i a, j (t i a) = t (i-1) a := by
    intro i a
    simpa [j,t,OrderedCylinder.shiftEquiv,sub_eq_add_neg] using
      OrderedCylinder.translate_point (q a) i (-1)
  have hcs : ∀ i, j (c i) = c (i-1) := by
    intro i
    simpa [ht0] using hts i 0
  have hrel : ∀ k x y, 1 ≤ k → (r k x y ↔ r k (j x) (j y)) := by
    intro k x y _
    simpa [r,j,OrderedCylinder.shiftEquiv,mem_realize,Function.comp_apply] using
      OrderedCylinder.translate_formula (atomMem k (0 : Fin 2) 1) ![x,y] (-1)
  have hsort : ∀ i, r 1 (c i) (c i) := by
    intro i
    have hh := OrderedCylinder.point_unary (atomMem 1 (0 : Fin 1) 0) G.indexNode
      (by intro k; rw [mem_realize,membership_structure]; trivial) i
    exact (mem_realize _ _ _ _).mp hh
  have hord : ∀ i k, i < k → r 4 (c i) (c k) := by
    intro i k hik
    have hh := OrderedCylinder.point_ordered_pair (atomMem 4 (0 : Fin 2) 1) G.indexNode
      (by intro a b hab; simpa [mem_realize,indexNode,auxiliaryMembership] using hab) hik
    simpa [r,c,mem_realize] using hh
  letI : Infinite H := Infinite.of_injective c hc
  let seed : Set H := Set.range c ∪ Set.range (fun a : Int × Fin (n+1) => t a.1 a.2)
  have hs : seed.Countable := (Set.countable_range c).union (Set.countable_range _)
  obtain ⟨C⟩ := exists_countable_shift_reduction r j seed hs
    ⟨c 0,Or.inl ⟨0,rfl⟩⟩
  let c' : Int → ↥C.H := fun i => ⟨c i,C.contains (Or.inl ⟨i,rfl⟩)⟩
  let t' : Int → Fin (n+1) → ↥C.H := fun i a =>
    ⟨t i a,C.contains (Or.inr ⟨(i,a),rfl⟩)⟩
  let D : CountableStageDiagram G := {
    B := ↥C.H
    inhabited := C.nonempty
    countable := C.countable.to_subtype
    m := C.reduct
    j := C.shift
    c := c'
    distinct := fun _ _ h => hc (congrArg Subtype.val h)
    shift := fun i => Subtype.ext ((C.commute _).trans (hcs i))
    preserves := fun n x y hn => C.shift_preserves hrel n hn x y
    sort := hsort
    ordered := hord
    transfer := by
      intro p bound hp
      have h₁ := auxValid_up (OrderedCylinder.groundEmbedding (A := G.Node)) p
      rw [membership_structure] at h₁
      exact h₁.symm.trans (auxValid_down Subtype.val
        (fun f b hb => C.all_iff f b hb) p bound hp) }
  refine ⟨⟨D,t',fun i => Subtype.ext (ht0 i),
    fun i a => Subtype.ext ((C.commute _).trans (hts i a)),?_⟩⟩
  intro p bound hp h i
  have hground : ∀ k, (mapFormula (fun a => q a k) p).sat
      (membershipOf G.Node) (q 0 k) := by
    intro k
    rw [membership_structure,hq]
    exact h k
  have hbig := OrderedCylinder.point_tuple_sat q 0 p i hground
  change (mapFormula (t' i) p).sat C.reduct (c' i)
  apply (C.sat_iff (mapFormula (t' i) p) bound ((map_below _ _ _).mpr hp) (c' i)).mp
  rw [map_comp]
  change (mapFormula (t i) p).sat r (c i)
  rw [← ht0 i]
  exact hbig

end GroundArrayData
end MLEST.Reference
