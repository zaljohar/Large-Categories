import MLEST.InternalGraphAlgebra

namespace MLEST.CompositionArithmetic.InternalCat

universe u
variable {A : Type u} {m : Membership A}

noncomputable def pairLabel (finite : FirstFiniteSets m) (x y : A) : A :=
  Classical.choose (exists_pair finite x y)

theorem pairLabel_spec (finite : FirstFiniteSets m) (x y : A) :
    Pair1 m x y (pairLabel finite x y) := Classical.choose_spec (exists_pair finite x y)

theorem pairLabel_eq (ext1 : Ext m 1) (finite : FirstFiniteSets m) {x y p : A}
    (hp : Pair1 m x y p) : p = pairLabel finite x y :=
  pair_code_unique ext1 hp (pairLabel_spec finite x y)

theorem pairLabel_inj (finite : FirstFiniteSets m) {x y z w : A}
    (h : pairLabel finite x y = pairLabel finite z w) : x = z ∧ y = w :=
  pair_coordinates (pairLabel_spec finite x y) (h.symm ▸ pairLabel_spec finite z w)

end MLEST.CompositionArithmetic.InternalCat
