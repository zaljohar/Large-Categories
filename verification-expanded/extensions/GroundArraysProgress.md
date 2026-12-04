# Expanded MLEST: ground arrays and the order-indiscernible shift

**Status: additional Lean proof drafts, not elaborated or kernel-checked.**
This patch continues the exact forcing-free draft from the preceding archive.
The frozen semantic target and every previous Lean source module are unchanged.
The existing base verification evidence is historical and certifies neither this
patch nor the expanded endpoint. No proof of `ExpandedModelExists` is claimed.

## New work

1. `FiniteUniversalSeed.lean`: modifies the *construction*, not the axioms.
   The first-extension assignment now represents exactly the finite subsets and
   the whole carrier. The old extra representative of the full numeral domain
   is omitted. The finite-ordinal/induction proof is adapted from Base.lean.
   First powerset existence follows because the subsets of a finite first
   extension have only finitely many representatives; the universal case is
   immediate. `seed_exists` packages these properties on one stage.
2. `EnlargementWithRange.lean`: retains the equality of the returned elementary
   copy's image with the marked old carrier. The earlier theorem returning only
   a copy did not expose this equality, so it could not directly discharge the
   fresh-witness law needed for reserved matching.
3. `GroundStageChain.lean`: builds the sequence of first-language stages and
   consecutive elementary copies. The finite-extension stability lemma proves
   equality with the pointwise image, not just membership preservation on old
   labels. A finite set of new witnesses can be avoided at every later stage by
   composing copies and using injectivity. `groundLink_all_pairs` provides the
   required links even for nonconsecutive indices. `ground_powersets` transfers
   the first-powerset assertion through every stage.
4. `GroundReservoirMatching.lean`: constructs a family of nondefinable subsets
   explicitly. Given distinct labels u(n) and an enumeration of definable
   subsets, make each free subset disagree with the n-th definition at u(2n),
   and distinguish the k-th free subset by including just u(2k+1) among odd
   labels. No uncountability/cardinal-arithmetic hypothesis is needed. Using
   the existing back-and-forth theorem, `GroundReservoir.assign` constructs
   a bijective assignment with the old-extension reservations and satisfaction
   of *every* old definition for each unrepresented definable subset.
5. `GroundMixedTable.lean`: introduces a stage-pair table definition whose
   input type does not contain a shift. The earlier mixed-table definitions
   did not read the shift, but were typed using ShiftFrame. The new definition
   can genuinely be used before an automorphism is constructed.
6. `GroundArrays.lean`: retains the genuine elementary hull in the reservoir
   specification. Each row first obtains all its incoming pair assignments,
   then computes all their mixed tables and includes those tables in the
   seed for the later reservoir. The recursion uses earlier rows only.
   `exists_ground_composition_arrays` is the new intermediate target: the
   ground stages, reservoirs and incoming reserved assignments with every
   mixed table present, and first powersets throughout. The row theorem also
   permits arbitrary prescribed countable seed sets (for later arithmetic
   coding). It does not itself prove that the arithmetic seed sets interpret
   Z2. It uses typed stage carriers and canonical paths; a coherent common
   label-sort presentation of the entire chain remains to be constructed.
7. `OrderHullShift.lean`: implements the term-hull part of the shift. Each
   hull element is presented by a finite-arity term applied to a finite tuple
   of integer-indexed indiscernibles. Translation of the indices preserves
   the joint order pattern, including repetitions. Equality indiscernibility
   makes the translated value independent of the choice of presenting term;
   the inverse translation yields a bijection. The same bijection moves a
   generator, fixes nullary terms, and preserves all finite-arity relation
   tests for which the term instances are indiscernible. These are genuine
   conditional shift lemmas, NOT a construction of indiscernibles.

## What is still missing

- Coherent identification of the typed chain with nested labelled stages;
  a common label sort, a common set-code sort with extensional incidence,
  internal finiteness, uniform finite representation/stability, and the
  ordered enumeration of internally infinite sets. These must be encoded in
  the *same* auxiliary first-order structure.
- Construction of the auxiliary elementary model with integer-indexed order
  indiscernibles using Ramsey/compactness and Skolem functions, followed by
  discharge of `Presentation`'s cover and indiscernibility hypotheses.
- First-graph arithmetic proofs for the finite/universal seed, precise
  arithmetic seed codes and translation of the two-sorted Z2 schemes into
  the auxiliary hull language; then transfer of those instances to the
  shifted model. A countable reservoir containing the codes alone is not
  a proof of full second-order comprehension.
- Realization of all ShiftFrame inputs, in particular unrestricted UC2
  (which requires *internal*, not external, finite representation after
  compactness). No new restrictions to the frozen axioms are permitted.
- Full first-order reification of the extended category and arithmetic
  predicates, their satisfaction equivalences, higher-level assembly with
  the same named witnesses, the final model theorem and the syntactic
  consistency theorem. The categorical existence assertions (including
  the self-containing category and all functor categories) are also not yet
  Lean theorems.

## Verification and decisions

The source drafts are written without proof admissions or custom axiom
commands. This is only a static source observation, not a dependency audit.
The local runtime has no `lean`, `lake` or `elan`, and a request to GitHub
failed with DNS resolution error. Consequently elaboration, standard and
independent kernel checks, and all seven expanded semantic audits are pending.
The new proof sources may contain elaboration errors. The prior draft hashes
are checked, the new files are appended to the draft hash manifest, and the
intermediate workflow includes them in dependency order. The final workflow
remains deliberately fail-closed. A green intermediate build would still not
constitute a consistency proof for the expanded theory.

Run `bash scripts/check-expanded-progress.sh` in a Lean v4.36.0 environment
for intermediate elaboration and theorem dependency reports. Do not use
historical base verification as evidence for the expanded endpoint.
