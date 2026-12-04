import MLEST.GroundArithmeticSeeds

/-! Final semantic coding bridge for the designated number domain.
The lower arithmetic data must still be obtained by elementary transfer
of the arithmetic seeds and schemas. This file does not assert that
such data exists on an arbitrary ShiftFrame. -/
noncomputable section
namespace MLEST.CompositionArithmetic
universe u
variable {A B : Type u}

namespace ShiftFrame
variable (F : ShiftFrame A B)

theorem first_mem_iff (x y : A) : F.membership 1 x y ↔ F.firstB 1 (F.j x) (F.j y) :=
  (F.mem1 x y).trans (F.transport x y)

theorem zero_transfer (a : A) : Zero F.membership a ↔ Zero F.firstB (F.j a) := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := F.j.surjective y
    exact h x ((F.first_mem_iff x a).mpr hy)
  · intro h x hx
    exact h (F.j x) ((F.first_mem_iff x a).mp hx)

theorem succ_transfer (a b : A) : Succ F.membership a b ↔ Succ F.firstB (F.j a) (F.j b) := by
  apply F.rep1_transport
  intro x
  exact or_congr (F.first_mem_iff x a) ⟨congrArg F.j,fun h => F.j.injective h⟩

theorem sub_transfer (a b : A) : Sub F.membership 1 a b ↔ Sub F.firstB 1 (F.j a) (F.j b) := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := F.j.surjective y
    exact (F.first_mem_iff x b).mp (h x ((F.first_mem_iff x a).mpr hy))
  · intro h x hx
    exact (F.first_mem_iff x b).mpr (h (F.j x) ((F.first_mem_iff x a).mp hx))

theorem trans_transfer (a : A) : Trans F.membership a ↔ Trans F.firstB (F.j a) := by
  constructor
  · intro h x y hxy hy
    obtain ⟨x',rfl⟩ := F.j.surjective x
    obtain ⟨y',rfl⟩ := F.j.surjective y
    exact (F.first_mem_iff x' a).mp (h x' y' ((F.first_mem_iff x' y').mpr hxy)
      ((F.first_mem_iff y' a).mpr hy))
  · intro h x y hxy hy
    exact (F.first_mem_iff x a).mpr (h (F.j x) (F.j y)
      ((F.first_mem_iff x y).mp hxy) ((F.first_mem_iff y a).mp hy))

/-- Only the downward implication is needed for constructing the
InternalArithmetic record. -/
theorem ord_from_lower (a : A) (h : Ord F.firstB (F.j a)) : Ord F.membership a := by
  rcases h with ⟨ht,hm,hi,hl,hw⟩
  refine ⟨(F.trans_transfer a).mpr ht,?_,?_,?_,?_⟩
  · intro x hx
    exact (F.trans_transfer x).mpr (hm (F.j x) ((F.first_mem_iff x a).mp hx))
  · intro x hx hxx
    exact hi (F.j x) ((F.first_mem_iff x a).mp hx) ((F.first_mem_iff x x).mp hxx)
  · intro x y hx hy
    rcases hl (F.j x) (F.j y) ((F.first_mem_iff x a).mp hx) ((F.first_mem_iff y a).mp hy) with h | h | h
    · exact Or.inl (F.j.injective h)
    · exact Or.inr (Or.inl ((F.first_mem_iff x y).mpr h))
    · exact Or.inr (Or.inr ((F.first_mem_iff y x).mpr h))
  · intro s hs hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨z,hz,hmin⟩ := hw (F.j s) ((F.sub_transfer s a).mp hs)
      ⟨F.j x,(F.first_mem_iff x s).mp hx⟩
    obtain ⟨y,rfl⟩ := F.j.surjective z
    exact ⟨y,(F.first_mem_iff y s).mpr hz,fun t ht hty =>
      hmin (F.j t) ((F.first_mem_iff t s).mp ht) ((F.first_mem_iff t y).mp hty)⟩

theorem zero_or_succ_from_lower (a : A) (h : Zero F.firstB (F.j a) ∨ ∃ b, Succ F.firstB b (F.j a)) :
    Zero F.membership a ∨ ∃ b, Succ F.membership b a := by
  rcases h with h | ⟨b,h⟩
  · exact Or.inl ((F.zero_transfer a).mpr h)
  · obtain ⟨c,rfl⟩ := F.j.surjective b
    exact Or.inr ⟨c,(F.succ_transfer c a).mpr h⟩

theorem nat_from_lower (a : A) (h : NatObj F.firstB (F.j a)) : NatObj F.membership a := by
  exact ⟨F.ord_from_lower a h.1,F.zero_or_succ_from_lower a h.2.1,
    fun x hx => F.zero_or_succ_from_lower x (h.2.2 (F.j x) ((F.first_mem_iff x a).mp hx))⟩

end ShiftFrame

/-- The arithmetic interface on the lower stage. Its sets are ALL
represented subsets of the designated number domain, not a chosen
subcollection. Each operation graph is a literal subset of that stage. -/
structure LowerArithmetic (F : ShiftFrame A B) where
  numbers : Set B
  zero : ↥numbers
  succ : ↥numbers → ↥numbers
  add : ↥numbers → ↥numbers → ↥numbers
  mul : ↥numbers → ↥numbers → ↥numbers
  succGraph : Set B
  addGraph : Set B
  mulGraph : Set B
  numbersIn : numbers ∈ Set.range F.b
  succIn : succGraph ∈ Set.range F.b
  addIn : addGraph ∈ Set.range F.b
  mulIn : mulGraph ∈ Set.range F.b
  natural : ∀ x : ↥numbers, NatObj F.firstB x.val
  zeroFirst : Zero F.firstB zero.val
  succFirst : ∀ x, Succ F.firstB x.val (succ x).val
  succExact : ∀ p, p ∈ succGraph ↔ ∃ x : ↥numbers, Pair1 F.firstB x.val (succ x).val p
  addExact : ∀ p, p ∈ addGraph ↔ ∃ x y : ↥numbers, Triple1 F.firstB x.val y.val (add x y).val p
  mulExact : ∀ p, p ∈ mulGraph ↔ ∃ x y : ↥numbers, Triple1 F.firstB x.val y.val (mul x y).val p

namespace LowerArithmetic
open MLEST.CompositionArithmetic.InternalCat
variable {F : ShiftFrame A B} (C : LowerArithmetic F)

abbrev Sets := {s : Set B // s ∈ Set.range F.b ∧ s ⊆ C.numbers}

def model : ArithModel ↥C.numbers C.Sets :=
  ⟨C.zero,C.succ,C.add,C.mul,fun n s => n.val ∈ s.val⟩

def numberCode : A := Classical.choose C.numbersIn
def successorCode : A := Classical.choose C.succIn
def additionCode : A := Classical.choose C.addIn
def multiplicationCode : A := Classical.choose C.mulIn

theorem numberCode_spec : F.b C.numberCode = C.numbers := Classical.choose_spec C.numbersIn
theorem successorCode_spec : F.b C.successorCode = C.succGraph := Classical.choose_spec C.succIn
theorem additionCode_spec : F.b C.additionCode = C.addGraph := Classical.choose_spec C.addIn
theorem multiplicationCode_spec : F.b C.multiplicationCode = C.mulGraph := Classical.choose_spec C.mulIn

def numEquiv : NumSort F.membership C.numberCode ≃ ↥C.numbers where
  toFun x := ⟨F.j x.val,by simpa only [F.mem2,C.numberCode_spec] using x.property⟩
  invFun x := ⟨F.j.symm x.val,by
    rw [F.mem2,C.numberCode_spec,F.j.apply_symm_apply]; exact x.property⟩
  left_inv x := Subtype.ext (F.j.symm_apply_apply x.val)
  right_inv x := Subtype.ext (F.j.apply_symm_apply x.val)

@[simp] theorem numEquiv_val (x : NumSort F.membership C.numberCode) :
    (C.numEquiv x).val = F.j x.val := rfl
@[simp] theorem numEquiv_symm_val (x : ↥C.numbers) :
    (C.numEquiv.symm x).val = F.j.symm x.val := rfl

theorem subset_iff (a : A) : Sub F.membership 2 a C.numberCode ↔ F.b a ⊆ C.numbers := by
  constructor
  · intro h x hx
    obtain ⟨y,rfl⟩ := F.j.surjective x
    have h' := h y ((F.mem2 y a).mpr hx)
    simpa only [F.mem2,C.numberCode_spec] using h'
  · intro h x hx
    rw [F.mem2,C.numberCode_spec]
    exact h ((F.mem2 x a).mp hx)

def setEquiv : SetSort F.membership C.numberCode ≃ C.Sets :=
  Equiv.ofBijective (fun a => ⟨F.b a.val,⟨a.val,rfl⟩,(C.subset_iff a.val).mp a.property⟩) (by
    constructor
    · intro a b h
      exact Subtype.ext (F.bInj (congrArg Subtype.val h))
    · intro s
      obtain ⟨a,ha⟩ := s.property.1
      refine ⟨⟨a,(C.subset_iff a).mpr (ha.symm ▸ s.property.2)⟩,Subtype.ext ha⟩)

@[simp] theorem setEquiv_val (a : SetSort F.membership C.numberCode) :
    (C.setEquiv a).val = F.b a.val := rfl

theorem successor_graph (finite : FirstFiniteSets F.membership) (x y : A) :
    Graph2 F.membership C.successorCode x y ↔
      ∃ a : NumSort F.membership C.numberCode,
        a.val = x ∧ (C.numEquiv.symm (C.succ (C.numEquiv a))).val = y := by
  rw [F.graph2_transport,C.successorCode_spec]
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨a,ha⟩ := (C.succExact p).mp hm
    obtain ⟨hx,hy⟩ := pair_coordinates ha hp
    let q := C.numEquiv.symm a
    refine ⟨q,?_,?_⟩
    · exact F.j.injective (by simp [q,hx])
    · exact F.j.injective (by simp [q,hy])
  · rintro ⟨a,rfl,rfl⟩
    obtain ⟨p,hp⟩ := exists_pair finite a.val (C.numEquiv.symm (C.succ (C.numEquiv a))).val
    refine ⟨F.j p,(F.pair_transport _ _ _).mp hp,(C.succExact (F.j p)).mpr ⟨C.numEquiv a,?_⟩⟩
    simpa using (F.pair_transport _ _ _).mp hp

/-- The two ternary operation graphs have the same transport proof. -/
theorem binary_graph (finite : FirstFiniteSets F.membership) (g : A)
    (op : ↥C.numbers → ↥C.numbers → ↥C.numbers)
    (hg : ∀ p, p ∈ F.b g ↔ ∃ a b : ↥C.numbers, Triple1 F.firstB a.val b.val (op a b).val p)
    (x y z : A) : Graph3 F.membership g x y z ↔
      ∃ a b : NumSort F.membership C.numberCode, a.val = x ∧ b.val = y ∧
        (C.numEquiv.symm (op (C.numEquiv a) (C.numEquiv b))).val = z := by
  rw [F.graph3_transport]
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨a,b,ha⟩ := (hg p).mp hm
    obtain ⟨hx,hy,hz⟩ := triple_coordinates ha hp
    refine ⟨C.numEquiv.symm a,C.numEquiv.symm b,?_,?_,?_⟩
    · exact F.j.injective (by simp [hx])
    · exact F.j.injective (by simp [hy])
    · exact F.j.injective (by simp [hz])
  · rintro ⟨a,b,rfl,rfl,rfl⟩
    obtain ⟨p,hp⟩ := exists_triple finite a.val b.val (C.numEquiv.symm (op (C.numEquiv a) (C.numEquiv b))).val
    refine ⟨F.j p,(F.triple_transport _ _ _ _).mp hp,(hg (F.j p)).mpr ⟨C.numEquiv a,C.numEquiv b,?_⟩⟩
    simpa using (F.triple_transport _ _ _ _).mp hp

/-- Produce the exact frozen InternalArithmetic record from lower data.
There are no unrepresented arithmetic functions in this record. -/
def internal (finite : FirstFiniteSets F.membership) : InternalArithmetic F.membership where
  numbers := C.numberCode
  zero := C.numEquiv.symm C.zero
  succ x := C.numEquiv.symm (C.succ (C.numEquiv x))
  add x y := C.numEquiv.symm (C.add (C.numEquiv x) (C.numEquiv y))
  mul x y := C.numEquiv.symm (C.mul (C.numEquiv x) (C.numEquiv y))
  succCode := C.successorCode
  addCode := C.additionCode
  mulCode := C.multiplicationCode
  naturalLabels x := F.nat_from_lower x.val (C.natural (C.numEquiv x))
  succExact := C.successor_graph finite
  addExact := C.binary_graph finite C.additionCode C.add (fun p => by rw [C.additionCode_spec]; exact C.addExact p)
  mulExact := C.binary_graph finite C.multiplicationCode C.mul (fun p => by rw [C.multiplicationCode_spec]; exact C.mulExact p)
  zeroFirst := (F.zero_transfer (C.numEquiv.symm C.zero).val).mpr (by simpa using C.zeroFirst)
  succFirst x := (F.succ_transfer x.val (C.numEquiv.symm (C.succ (C.numEquiv x))).val).mpr
    (by simpa using C.succFirst (C.numEquiv x))
  succNoJunk := by
    intro p hp
    have h : F.j p ∈ C.succGraph := by simpa only [F.mem2,C.successorCode_spec] using hp
    obtain ⟨a,ha⟩ := (C.succExact _).mp h
    refine ⟨(C.numEquiv.symm a).val,(C.numEquiv.symm (C.succ a)).val,(F.pair_transport _ _ _).mpr ?_⟩
    simpa using ha
  addNoJunk := by
    intro p hp
    have h : F.j p ∈ C.addGraph := by simpa only [F.mem2,C.additionCode_spec] using hp
    obtain ⟨a,b,ha⟩ := (C.addExact _).mp h
    refine ⟨(C.numEquiv.symm a).val,(C.numEquiv.symm b).val,(C.numEquiv.symm (C.add a b)).val,
      (F.triple_transport _ _ _ _).mpr ?_⟩
    simpa using ha
  mulNoJunk := by
    intro p hp
    have h : F.j p ∈ C.mulGraph := by simpa only [F.mem2,C.multiplicationCode_spec] using hp
    obtain ⟨a,b,ha⟩ := (C.mulExact _).mp h
    refine ⟨(C.numEquiv.symm a).val,(C.numEquiv.symm b).val,(C.numEquiv.symm (C.mul a b)).val,
      (F.triple_transport _ _ _ _).mpr ?_⟩
    simpa using ha

def iso (finite : FirstFiniteSets F.membership) : ArithIso (C.internal finite).asModel C.model where
  num := C.numEquiv
  sets := C.setEquiv
  zero := C.numEquiv.apply_symm_apply C.zero
  succ n := C.numEquiv.apply_symm_apply _
  add n k := C.numEquiv.apply_symm_apply _
  mul n k := C.numEquiv.apply_symm_apply _
  mem n s := F.mem2 n.val s.val

theorem hasZ2 (finite : FirstFiniteSets F.membership) (h : Z2 C.model) : HasZ2 F.membership :=
  ⟨C.internal finite,(C.iso finite).z2_of_iso h⟩

end LowerArithmetic
end MLEST.CompositionArithmetic
