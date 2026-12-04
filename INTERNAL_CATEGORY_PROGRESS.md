# MLEST: internal category of all categories checkpoint (UNVERIFIED)

## Target and baseline

This incremental draft extends `MLEST_Exact_Composition_Table_UNVERIFIED.zip`.
The corrected set-category baseline and its 81-entry source manifest have been
preserved. The exact-table transfer was itself uncompiled; that dependency is
not upgraded to verified status by the present additions. Internal Z2 remains
an explicit intended axiom of the eventual expanded theory.

## Mathematical argument

Work in one two-level model with both extensionalities, first finite sets,
fixed-container comprehension, and an exact composition table Γ as defined
in the existing `CompositionArithmetic.lean`. Write `Comp2 f g h` for the
composition of f followed by g, with result h. No changes are made to
`Category2`, `Functor2`, `CatLaws`, `FunLaws`, or `ExactTable`.

1. Kuratowski pair and nested triple coordinates are uniquely determined.
   The first record of a category or functor uniquely determines its fields;
   first extensionality gives uniqueness of record codes for given fields.
2. Every category has a represented identity functor. Its object and arrow
   maps are the diagonal graphs over the two fixed field containers.
3. Composable represented functors have a represented composite. Their two
   maps are obtained by ordinary relational composition, using fixed-container
   comprehension with the input graph fields as literal parameters. The
   shared middle category record has unique fields, so the domains and
   codomains of the maps agree. The functor laws follow by applying the laws
   of each functor successively.
4. Two composite functor records with the same inputs have the same endpoints
   and the same pointwise graph relations. Graph exactness (no junk members),
   first-pair uniqueness and second extensionality give equality of both graph
   codes. First record uniqueness then gives equality of the whole functor
   code. Associativity follows by reassociating existential witnesses in
   relational composition and applying the same extensionality argument.
5. Every functor f occurs as the first coordinate of some table triple,
   because it composes with the identity of its codomain. Conversely, every
   first coordinate of a table triple is a functor by the exact table axiom.
   Hence projection from Γ collects precisely all functor records, in a
   single second-extension container Ar.
6. Every category occurs as the domain of its own identity functor, and
   every functor domain is a category. Projecting domain fields from Ar
   gives exactly all categories, in a second-extension container Ob.
   First-record decoding and the test of membership in fixed Ar also yield
   exact source and target graphs, each total on Ar and valued in Ob.
7. The global category's composition graph uses triples (g,f,h), whereas
   Γ uses (f,g,h). Fixed-container comprehension produces the required
   coordinate permutation. The graph has no junk, is defined exactly on
   composable arrows, is functional, preserves endpoints, and is associative.
8. For the identity graph, recognize an identity i at a by first-record
   decoding of a loop (both endpoints a), membership in fixed Ar, and both
   unit conditions:

       for all f,h: Comp2(i,f,h) implies h=f;
       for all f,h: Comp2(f,i,h) implies h=f.

   The canonical identity functor from step 2 meets both conditions, by
   uniqueness of composites. Any loop j with these conditions equals the
   canonical identity i: composing j followed by i gives j by the canonical
   identity law and i by the unit condition on j. Thus the criterion is
   total and unique on Ob. Each occurrence of Comp2 in the *collection*
   formula is replaced by a triple-code test in the fixed container Γ.
   This is crucial: the formula does not quantify over second-container
   positions. Consequently its graph exists at level 2.
9. Package Ob, Ar, source, target, identity and composition by first pairing
   into one CatRecord c. Steps 4–8 give precisely the original CatLaws.
   Since Ob contains every Category2 code, it contains c itself:

       m 2 c d.objects.

This proves the mathematical implication from the exact-table and basic
closure assumptions to internal Cat2 with self-objecthood. It does not use
unrestricted second-language comprehension or claim a universal evaluation
functor. It is distinct from the earlier verified external Lean category of
sets and represented maps.

## Lean declarations

* `MLEST.CompositionArithmetic.InternalCat.identity_functor`
* `MLEST.CompositionArithmetic.InternalCat.composite_functor`
* `MLEST.CompositionArithmetic.InternalCat.comp_unique`
* `MLEST.CompositionArithmetic.InternalCat.comp_associative`
* `MLEST.CompositionArithmetic.InternalCat.category_collections`
* `MLEST.CompositionArithmetic.InternalCat.unit_rep`
* `MLEST.CompositionArithmetic.InternalCat.category_laws`
* `MLEST.CompositionArithmetic.InternalCat.internal_cat`
* `MLEST.Reference.exists_countable_frame_with_internal_cat`

`HasInternalCat m` explicitly demands a category record and CatLaws, exact
object and arrow collections, and membership of its own record in its object
collection. The last theorem is a two-level model existence statement, with
no explicit extra hypotheses, but imports the previous unverified exact-table
proof. All new source is a draft, not a certified Lean theorem. The public
graph helpers are copies of the private checked helpers in `SetCategory.lean`
in a fresh namespace; the old checked module is not modified.

## Verification

Run `lake exe cache get` followed by `bash scripts/check-internal-category.sh`
or the `MLEST internal category of categories checkpoint` GitHub workflow.
It builds the exact-table dependency and the new endpoint, checks their axiom
reports, and invokes the paranoid checker. It issues a checkpoint marker only
if all commands succeed. It is not the full five-lock/seven-audit procedure.
Static scans: new Lean delimiters balanced; no explicit admissions or new
axiom declarations; shell syntax passes. The baseline 81-entry source manifest
and previous table manifest match. Lean is not installed here (`lake: command
not found`), so no new elaboration, kernel or independent checker run occurred.
The inherited original frozen specification checksum mismatch remains; neither
file nor manifest has been changed. No final certification is claimed.

## Remaining tasks

* Compile and repair this draft and its exact-table dependency.
* Construct arbitrary internal functor categories with cylinder-coded natural
  transformations, not just their object collections.
* Complete internal PA and the explicitly postulated internal Z2 in the SAME
  model.
* Reify all expanded axioms, preserve them through every higher membership
  level, complete the independent syntactic consistency bridge.
* Resolve the original frozen-specification hash discrepancy against a trusted
  baseline and run the five locks and seven semantic audits on the final target.
