# MLEST: cylinder coherence and filler uniqueness checkpoint (UNVERIFIED)

## Scope

This additive checkpoint starts from `MLEST_Concrete_Cylinders_UNVERIFIED.zip`.
It does not alter the user's supplied corrected category-kernel baseline, the
previous draft sources, the frozen specification, or the target theory.
Internal Z₂ remains an explicit target axiom. All new Lean declarations are
uncompiled proof drafts; the preceding categorical drafts are also uncompiled.
No new axiom declaration is used to stand in for the missing fillers.

## Mathematical argument

Fix a represented category A. Choose one concrete product with each of the
finite categories [1], [2], [3]. Preserve their label presentations so that all
maps sharing a source or target use exactly the same internal record.

For each object or arrow carrier of a product, write L(x,i) for the first-pair
code of a base label x and an interval label i. The carrier has exactly these
members for x in the base carrier; L is injective in both coordinates. For the
base category itself use a one-point external index and L(x,*) = x.

A represented map preserving the base label and applying a fixed index map f
has the exact graph condition

    Graph2(g,u,v) iff exists x,i,
        x belongs to base AND u=L_source(x,i) AND v=L_target(x,f(i)).

Exact MapOn and the carrier coverage equations turn the previous pointwise
specifications into this whole-graph condition. In particular, the condition
includes absence of graph entries with off-domain arguments. The composite of
two such maps applies the composite of the index maps: uniqueness of the
middle label follows from injectivity, and the middle label is available for
the converse direction. Functor graph extensionality therefore identifies
codes of any two such composites with the same object and arrow index maps.

### All structural equations

On vertices choose the following maps:

| Map | Values in source-vertex order |
|---|---|
| e01 | 0,1 |
| e12 | 1,2 |
| e02 | 0,2 |
| d012 | 0,1,2 |
| d123 | 1,2,3 |
| d023 | 0,2,3 |
| d013 | 0,1,3 |
| collapse0 | 0,0,1 |
| collapse1 | 0,1,1 |

Each sends (i,j) to (f(i),f(j)) on interval arrows. Slices select a
vertex and its identity edge; projection forgets the interval coordinate.
Consequently all seventeen vertex, section, collapse and shared-face equations
in `CylinderGeometry` reduce to equalities of finite functions. The independent
Python test checks these finite identities and monotonicity. The Lean draft
then uses the exact graph calculus to lift them to `Comp2`/`FaceAgree` rather
than simply checking equality of external functions.

### Two-simplex uniqueness

Suppose w,v:A×[2]→B have the same restrictions along e01 and e12.
Their object graph fields agree on every vertex, because the two faces cover
all three vertices. Their arrow graph fields agree on the images of the two
faces. These images cover every interval arrow except (0,2).

For any base arrow f:x→y, in the cylinder the long arrow factors as

    (f,0→2) = (f,1→2) ∘ (id_x,0→1).

Both factors are covered by the adjacent faces, so w and v agree on their
images. Functoriality forces the images of the long arrow to coincide by
functionality of the target composition graph. Thus w and v agree on every
object and arrow graph entry, including absence of junk entries, and exact
functor extensionality gives w=v.

This proves at most one pair filler, not existence. In particular it does not
assert `HasCylinderGeometry`, which requires both the unique pair existence
and the triple existence clauses for every target category. The remaining
existence proof must form the graphs using fixed-container comprehension and
verify their functoriality and restrictions. It cannot simply postulate
arbitrary external functions have represented graphs.

## Files and endpoint declarations

- `MLEST/InternalCylinderCoherence.lean`: labelled carriers and exact graph
  composition, pointwise-to-whole-graph transfer, and concrete chart maps.
- `MLEST/InternalCylinderFaces.lean`: finite maps, retained cylinder system,
  `ConcreteCylinderSystem.geometry` and `concrete_face_geometry`.
- `MLEST/InternalCylinderFillerUniqueness.lean`: restriction at a label,
  agreement on the face image, finite coverage, and the proof drafts
  `ConcreteCylinderSystem.two_filler_unique` and `pair_filler_at_most_one`.
- `AuditCylinderCoherence.lean`: explicit theorem and dependency checks.
- `scripts/check-cylinder-index-maps.py`: finite sanity check only.
- `.github/workflows/check-cylinder-coherence.yml`: checkpoint build.
- `cylinder-coherence-source.sha256`: new file integrity manifest.

## Verification and blockers

The 81-entry checked-category baseline manifest and all four subsequent
categorical source manifests pass. All 17 finite map equations, monotonicity,
vertex/edge coverage and membership of the two short edges pass the independent
Python check. New source integrity and shell syntax checks pass. These tests
are not kernel verification.

The original frozen manifest still fails on `MLEST/Specification.lean`.
Neither file has been changed; resolve against a trusted specification before
final certification. `lake` and `lean` are not available in this runtime.
The added Lean proofs may contain elaboration errors, including in their
unverified dependencies. The new workflow only certifies its intermediate
checkpoint if compilation and dependency checks pass. It does not certify
five locks, seven semantic audits, or the final expanded theorem.

Remaining: represented two-/three-simplex filler existence, the resulting
HasCylinderGeometry bridge, internal PA and Z₂, simultaneous higher-level
assembly, the final independent syntax and consistency theorem, and the full
verification protocol. The intended consistency bound remains ZFC alone.
