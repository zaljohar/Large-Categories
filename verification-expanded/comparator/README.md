# Expanded model Comparator fixture

The fixture spells out the unchanged uploaded target for `expanded_model_exists`. Its challenge export was generated in a separate Lean load path from the uploaded executable `MLEST/Specification.lean` and `MLEST/CompositionArithmetic.lean`. Its placeholder is confined to the challenge fixture.

Build the challenge with the pinned Lean 4.36.0 and Mathlib in a separate directory on the Lean path. Compile the uploaded `MLEST.Specification` and `MLEST.CompositionArithmetic` into that directory, then compile `ExpandedReference.lean` there. Export its theorem and the primitives below. For the solution, build the corrected project's `MLEST.FinalExpandedSoundnessCore` and export the same theorem and primitives from that module.

```text
MLEST.Reference.FinalExpanded.expanded_model_exists
propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
```

On a host that supports the required Bubblewrap user mapping, run:

```sh
lake comparator --paranoid --config verification-expanded/comparator/config.json \
  --challenge-from-export challenge.ndjson --solution-from-export core-comparator.ndjson
```

The sandboxed command stopped at Bubblewrap's UID map setup in this workspace. A diagnostic using the existing workspace sandbox and disabling only Comparator's additional sandbox accepted the exported model theorem in Lean's default kernel. That diagnostic does not certify Lock 1. Both logs are in `verification-expanded/core/`.
