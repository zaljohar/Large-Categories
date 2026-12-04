import MLEST.SetCategory

open MLEST MLEST.CompositionArithmetic
open CategoryTheory

universe u
variable {A : Type u} {m : Membership A}

example (ext1 : Ext m 1) (ext2 : Ext m 2) (finite : FirstFiniteSets m)
    (sep : FixedContainerComp m) (a b : LevelTwoSet m) :
    letI := levelTwoSetCategory ext1 ext2 finite sep
    (a ⟶ b) = {g : A // MapOn m g a.label b.label} :=
  rfl

#print axioms MLEST.CompositionArithmetic.levelTwoSetCategory
