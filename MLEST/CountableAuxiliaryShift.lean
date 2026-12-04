import MLEST.AuxiliaryArrays

/-! Reduce the shifted auxiliary structure to a countable elementary
substructure. Relation 0 records the shift only in the auxiliary language.
All positive-relation formulas are preserved in the reduct. This does not
add a shift predicate to MLEST itself. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language

variable {B : Type}

def shiftMarked (m : Membership B) (j : B ≃ B) : Membership B :=
  fun n x y => if n = 0 then j x = y else m n x y

@[simp] theorem shiftMarked_zero (m : Membership B) (j : B ≃ B) (x y : B) :
    shiftMarked m j 0 x y ↔ j x = y := by simp [shiftMarked]

theorem shiftMarked_pos (m : Membership B) (j : B ≃ B) {n : Nat} (hn : 1 ≤ n)
    (x y : B) : shiftMarked m j n x y ↔ m n x y := by
  simp [shiftMarked,show n ≠ 0 by omega]

/-- The graph at relation zero enforces closure under both directions of
an actual bijection, not just preservation of its forward image. -/
theorem shift_hull_closed (m : Membership B) (j : B ≃ B)
    (H : @L.ElementarySubstructure B (structureOf (shiftMarked m j)))
    [Nonempty ↥H] : ∀ x : ↥H, j x.val ∈ H ∧ j.symm x.val ∈ H := by
  letI : L.Structure B := structureOf (shiftMarked m j)
  let e : L.ElementaryEmbedding ↥H B := H.subtype
  have hrel (x y : ↥H) : membershipOf ↥H 0 x y ↔ j x.val = y.val := by
    change membershipOf B 0 x.val y.val ↔ _
    rw [membership_structure]
    exact shiftMarked_zero m j _ _
  intro x
  let p : MLEST.Formula ↥H := .mem 0 (.par x) (.var 0)
  have hp : ∃ b : B, (mapFormula e p).sat (membershipOf B) b := by
    refine ⟨j x.val,?_⟩
    simp [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,
      membership_structure,shiftMarked,e]
  obtain ⟨y,hy⟩ := (elem_exists_sat e p).mp hp
  have hxy : j x.val = y.val := (hrel x y).mp hy
  let q : MLEST.Formula ↥H := .mem 0 (.var 0) (.par x)
  have hq : ∃ b : B, (mapFormula e q).sat (membershipOf B) b := by
    refine ⟨j.symm x.val,?_⟩
    simp [q,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,
      membership_structure,shiftMarked,e]
  obtain ⟨z,hz⟩ := (elem_exists_sat e q).mp hq
  have hzx : j z.val = x.val := (hrel z x).mp hz
  refine ⟨hxy.symm ▸ y.property,?_⟩
  have he : j.symm x.val = z.val := by rw [← hzx,j.symm_apply_apply]
  exact he.symm ▸ z.property

/-- A countable elementary reduction in the positive-index language.
The ambient elementary substructure is retained in the conclusion. -/
structure CountableShiftReduction (m : Membership B) (j : B ≃ B) (seed : Set B) where
  H : @L.ElementarySubstructure B (structureOf (shiftMarked m j))
  contains : seed ⊆ (H : Set B)
  countable : (H : Set B).Countable
  nonempty : Nonempty ↥H
  shift : ↥H ≃ ↥H
  commute : ∀ x : ↥H, (shift x).val = j x.val

namespace CountableShiftReduction
variable {m : Membership B} {j : B ≃ B} {seed : Set B}

def reduct (C : CountableShiftReduction m j seed) : Membership ↥C.H :=
  fun n x y => m n x.val y.val

/-- Every positive formula, including all future finite schemas, is
preserved by inclusion. No uniform finite bound on relation indices is
required across the family of formulas. -/
theorem sat_iff (C : CountableShiftReduction m j seed)
    (p : MLEST.Formula ↥C.H) (n : Nat) (hp : p.belowLevel n) (x : ↥C.H) :
    (mapFormula Subtype.val p).sat m x.val ↔ p.sat C.reduct x := by
  letI : L.Structure B := structureOf (shiftMarked m j)
  letI : Nonempty ↥C.H := C.nonempty
  let e : L.ElementaryEmbedding ↥C.H B := C.H.subtype
  have h₁ : (mapFormula e p).sat (membershipOf B) (e x) ↔
      p.sat (membershipOf ↥C.H) x := elem_sat e p x
  have h₂ : (mapFormula e p).sat (membershipOf B) (e x) ↔
      (mapFormula Subtype.val p).sat m x.val := by
    apply MLEST.Formula.eval_congr (n := n) _ _ _ ((map_below _ _ _).mpr hp)
    intro i hi _ a b
    rw [membership_structure]
    exact shiftMarked_pos m j hi a b
  have h₃ : p.sat (membershipOf ↥C.H) x ↔ p.sat C.reduct x := by
    apply MLEST.Formula.eval_congr (n := n) _ _ _ hp
    intro i hi _ a b
    change membershipOf B i a.val b.val ↔ m i a.val b.val
    rw [membership_structure]
    exact shiftMarked_pos m j hi _ _
  exact h₂.symm.trans (h₁.trans h₃)

theorem all_iff (C : CountableShiftReduction m j seed)
    (p : MLEST.Formula ↥C.H) (n : Nat) (hp : p.belowLevel n) :
    (∀ x : B, (mapFormula Subtype.val p).sat m x) ↔ ∀ x, p.sat C.reduct x := by
  letI : L.Structure B := structureOf (shiftMarked m j)
  letI : Nonempty ↥C.H := C.nonempty
  let e : L.ElementaryEmbedding ↥C.H B := C.H.subtype
  have h₁ := elem_all_sat e p
  have h₂ (x : B) : (mapFormula e p).sat (membershipOf B) x ↔
      (mapFormula Subtype.val p).sat m x := by
    apply MLEST.Formula.eval_congr (n := n) _ _ _ ((map_below _ _ _).mpr hp)
    intro i hi _ a b
    rw [membership_structure]
    exact shiftMarked_pos m j hi a b
  have h₃ (x : ↥C.H) : p.sat (membershipOf ↥C.H) x ↔ p.sat C.reduct x := by
    apply MLEST.Formula.eval_congr (n := n) _ _ _ hp
    intro i hi _ a b
    change membershipOf B i a.val b.val ↔ m i a.val b.val
    rw [membership_structure]
    exact shiftMarked_pos m j hi _ _
  exact (forall_congr' h₂).symm.trans (h₁.trans (forall_congr' h₃))

theorem shift_preserves (C : CountableShiftReduction m j seed)
    (hj : ∀ n x y, 1 ≤ n → (m n x y ↔ m n (j x) (j y)))
    (n : Nat) (hn : 1 ≤ n) (x y : ↥C.H) :
    C.reduct n x y ↔ C.reduct n (C.shift x) (C.shift y) := by
  change m n x.val y.val ↔ m n (C.shift x).val (C.shift y).val
  simp only [C.commute]
  exact hj n _ _ hn

end CountableShiftReduction

theorem exists_countable_shift_reduction [Infinite B] (m : Membership B) (j : B ≃ B)
    (seed : Set B) (hc : seed.Countable) (hne : seed.Nonempty) :
    Nonempty (CountableShiftReduction m j seed) := by
  classical
  letI : L.Structure B := structureOf (shiftMarked m j)
  have hsmall : Cardinal.mk ↥seed ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hc
  obtain ⟨H,hH,hcard⟩ := L.exists_elementarySubstructure_card_eq
    seed (Cardinal.aleph0 : Cardinal.{0}) le_rfl (by simpa using hsmall)
    (by simpa using language_countable) (by simpa using Cardinal.aleph0_le_mk B)
  have hcount : (H : Set B).Countable := by simpa using hcard.le
  obtain ⟨a,ha⟩ := hne
  letI : Nonempty ↥H := ⟨⟨a,hH ha⟩⟩
  let e : ↥H ≃ ↥H := {
    toFun := fun x => ⟨j x.val,(shift_hull_closed m j H x).1⟩
    invFun := fun x => ⟨j.symm x.val,(shift_hull_closed m j H x).2⟩
    left_inv := fun x => Subtype.ext (j.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (j.apply_symm_apply x.val) }
  exact ⟨⟨H,hH,hcount,inferInstance,e,fun _ => rfl⟩⟩

/-- Applied to the actual auxiliary arrays: one countable reduct retaining
all integer-indexed stages and their strict ordering. The ground embedding
is not needed for this reduction; positive first-order truth is retained
by the inclusion, via `all_iff`. -/
theorem GroundArrayData.exists_countable_auxiliary_shift (G : GroundArrayData) :
    ∃ (B : Type) (_ : Nonempty B) (_ : Countable B) (m : Membership B)
      (j : B ≃ B) (c : Int → B),
      Function.Injective c ∧ (∀ i, j (c i) = c (i-1)) ∧
      (∀ n x y, 1 ≤ n → (m n x y ↔ m n (j x) (j y))) ∧
      (∀ i, m 1 (c i) (c i)) ∧ (∀ i k, i < k → m 4 (c i) (c k)) ∧
      ∃ (D : Type) (str : L.Structure D) (e : B → D),
        Function.Injective e ∧
        (∀ p : MLEST.Formula B, ∀ n, p.belowLevel n →
          ((∀ x, (mapFormula e p).sat (@membershipOf D str) x) ↔ ∀ x, p.sat m x)) ∧
        Nonempty (@L.ElementaryEmbedding G.Node D (structureOf G.auxiliaryMembership) str) := by
  classical
  -- The last elementary embedding is in the original (unmarked) language.
  letI : L.Structure G.Node := structureOf G.auxiliaryMembership
  letI : Nonempty G.Node := ⟨G.indexNode 0⟩
  obtain ⟨D,str,f,j,c,hc,hfix,hshift,hform,hsort,horder⟩ := G.exists_auxiliary_shift
  letI : L.Structure D := str
  let r := membershipOf D
  letI : Infinite D := Infinite.of_injective c hc
  let seed : Set D := Set.range c
  obtain ⟨C⟩ := exists_countable_shift_reduction r j seed (Set.countable_range c) ⟨c 0,⟨0,rfl⟩⟩
  let c' : Int → ↥C.H := fun i => ⟨c i,C.contains ⟨i,rfl⟩⟩
  have hrel (n : Nat) (x y : D) : r n x y ↔ r n (j x) (j y) := by
    simpa [mem_realize,Function.comp_apply] using
      hform 2 (atomMem n (0 : Fin 2) 1) ![x,y]
  refine ⟨↥C.H,C.nonempty,C.countable.to_subtype,C.reduct,C.shift,c',?_,?_,?_,?_,?_,?_⟩
  · intro i k h
    exact hc (congrArg Subtype.val h)
  · intro i
    apply Subtype.ext
    exact (C.commute _).trans (hshift i)
  · intro n x y hn
    exact C.shift_preserves (fun n x y _ => hrel n x y) n hn x y
  · intro i
    exact hsort i
  · intro i k hik
    exact horder i k hik
  · exact ⟨D,str,Subtype.val,Subtype.val_injective,fun p n hp => C.all_iff p n hp,⟨f⟩⟩

end MLEST.Reference
