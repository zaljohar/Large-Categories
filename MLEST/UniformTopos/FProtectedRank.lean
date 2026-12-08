import MLEST.HUInfinity.LargeAuxiliaryTheory

/-! Small first fibers protect both the first subsets of a rank label and the
assigned reservoir codes supported in the fiber. -/
namespace MLEST.HUInfinity

open Cardinal MLEST.Reference

variable {A : Type} {m : Membership A} {κ τ : Cardinal.{0}}

namespace ClosedStage

/-- Every subset of a protected first fiber has an exact ambient first
representative in the stage, whether or not the subset is definable there. -/
theorem protected_subset_repr (S : ClosedStage m κ τ) {d : A}
    (hd : d ∈ S.hull) (small : #{x : A // m 1 x d} < τ)
    {X : Set A} (sub : X ⊆ {x | m 1 x d}) :
    ∃ a : S.hull, Rep m 1 a.val (fun x => x ∈ X) := by
  have inStage : X ⊆ S.hull := fun x hx => S.smallMembers d hd small x (sub hx)
  have smallX : #X < τ := (mk_le_mk_of_subset sub).trans_lt small
  obtain ⟨a,ha,repr⟩ := S.smallRep X inStage smallX
  exact ⟨⟨a,ha⟩,repr⟩

/-- First extensionality forces an already existing first subset label into
every stage containing its protected bound. -/
theorem protected_subset_label (S : ClosedStage m κ τ) (ext : Ext m 1) {d a : A}
    (hd : d ∈ S.hull) (small : #{x : A // m 1 x d} < τ) (sub : Sub m 1 a d) :
    a ∈ S.hull := by
  obtain ⟨b,repr⟩ := S.protected_subset_repr hd small
    (X := {x | m 1 x a}) (fun _ hx => sub _ hx)
  have eq : b.val = a := ext _ _ repr
  exact eq ▸ b.property

/-- The old elementary stages reflect the first-subset test to the
ground, even when the proposed subset label is not yet in a smaller stage. -/
theorem reflects_first_subset (S : ClosedStage m κ τ) (a d : S.hull) :
    Sub (stageMembership S) 1 a d ↔ Sub m 1 a.val d.val := by
  let : Nonempty A := ⟨a.val⟩
  let p : MLEST.Formula S.hull :=
    .all 1 (.impl (.mem 1 (.var 1) (.par a)) (.mem 1 (.var 1) (.par d)))
  simpa [p, Sub, stageMembership, mapFormula, mapTerm, MLEST.Formula.sat,
    MLEST.Formula.eval, MLEST.Term.eval, put] using (S.stage_sat p a).symm

/-- Any first subset of a protected rank seen in an elementary stage
has its original label in the stage protecting that rank. -/
theorem protected_subset_of_stage {δ : Cardinal.{0}}
    (S : ClosedStage m κ τ) (T : ClosedStage m κ δ) (ext : Ext m 1)
    (a d : T.hull) (hd : d.val ∈ S.hull) (small : #{x : A // m 1 x d.val} < τ)
    (sub : Sub (stageMembership T) 1 a d) : a.val ∈ S.hull :=
  S.protected_subset_label ext hd small ((T.reflects_first_subset a d).mp sub)

end ClosedStage

namespace LargeArrayData

variable [Nonempty A] {I : Type} [LinearOrder I] (G : LargeArrayData I m κ τ)

/-- Every reservoir code supported in a protected first fiber is small.
The proof does not bound the cardinality of the whole stage by `τ`. -/
theorem protected_code_small {d : A} (small : #{x : A // m 1 x d} < τ)
    (s : G.Code) (sub : s.val ⊆ {x | m 1 x d}) : #s.val < τ :=
  (mk_le_mk_of_subset sub).trans_lt small

/-- If an upper label's assigned code is supported in a protected lower
first fiber, its original label is in the reserved range. There is an
exact first representative of the assigned code in the lower stage. -/
theorem protected_assigned_reserved {i k : I} (h : i < k) (d : G.Stage i)
    (small : #{x : A // m 1 x d.val} < τ) (a : G.Stage k)
    (sub : (G.assignedCode i k h a).val ⊆ {x | m 1 x d.val}) :
    ∃ b : G.Stage i, (G.link i k h).inc b = a ∧
      Rep m 1 b.val (fun x => x ∈ (G.assignedCode i k h a).val) := by
  let s := G.assignedCode i k h a
  have hs : s.val ⊆ (G.stage i).hull := fun x hx =>
    (G.stage i).smallMembers d.val d.property small x (sub hx)
  obtain ⟨b,hb⟩ := (G.stage i).protected_subset_repr d.property small sub
  have eq : G.firstExtension i b = s :=
    Subtype.ext (G.firstExtension_eq i s.val hs b hb)
  exact ⟨b, G.assigned_injective i k h ((G.assigned_reserved i k h b).trans eq), hb⟩

/-- Protection can come from a larger threshold on the same elementary
stage. Its representatives do not require the array's small-code marker. -/
theorem assigned_reserved_of_protected_card {i k : I} (h : i < k) (a : G.Stage k)
    {σ : Cardinal.{0}} (S : ClosedStage m κ σ)
    (sameHull : (S.hull : Set A) = (G.stage i).hull)
    (small : #(G.assignedCode i k h a).val < σ) :
    ∃ b : G.Stage i, (G.link i k h).inc b = a ∧
      Rep m 1 b.val (fun x => x ∈ (G.assignedCode i k h a).val) := by
  let s := G.assignedCode i k h a
  have supported : s.val ⊆ (G.stage i).hull := by
    intro x hx
    change x ∈ G.labelSet i ((G.b i k h).b a) at hx
    obtain ⟨y,_,rfl⟩ := hx
    exact y.property
  obtain ⟨q,hq,repr⟩ := S.smallRep s.val (by rwa [sameHull]) small
  let b : G.Stage i := ⟨q,by
    change q ∈ (S.hull : Set A) at hq
    change q ∈ ((G.stage i).hull : Set A)
    rwa [sameHull] at hq⟩
  have eq : G.firstExtension i b = s :=
    Subtype.ext (G.firstExtension_eq i s.val supported b repr)
  exact ⟨b,G.assigned_injective i k h ((G.assigned_reserved i k h b).trans eq),repr⟩

/-- In a two-threshold array, every assigned code bounded by a protected
rank has a lower first representative even when it is unmarked. -/
theorem high_protected_assigned_reserved {i k : I} (h : i < k) (a : G.Stage k)
    {σ : Cardinal.{0}} (S : ClosedStage m κ σ)
    (sameHull : (S.hull : Set A) = (G.stage i).hull) (d : A)
    (small : #{x : A // m 1 x d} < σ)
    (sub : (G.assignedCode i k h a).val ⊆ {x | m 1 x d}) :
    ∃ b : G.Stage i, (G.link i k h).inc b = a ∧
      Rep m 1 b.val (fun x => x ∈ (G.assignedCode i k h a).val) :=
    G.assigned_reserved_of_protected_card h a S sameHull
      ((mk_le_mk_of_subset sub).trans_lt small)

end LargeArrayData
end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.ClosedStage.protected_subset_repr
#print axioms MLEST.HUInfinity.ClosedStage.protected_subset_of_stage
#print axioms MLEST.HUInfinity.LargeArrayData.protected_code_small
#print axioms MLEST.HUInfinity.LargeArrayData.protected_assigned_reserved
#print axioms MLEST.HUInfinity.LargeArrayData.assigned_reserved_of_protected_card
#print axioms MLEST.HUInfinity.LargeArrayData.high_protected_assigned_reserved
