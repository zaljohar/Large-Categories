# An F-topos on a two-level MLEST model

The public theorem is `MLEST.HUInfinity.f_topos_two_level_from_ER`. Its
sole explicit mathematical hypothesis is the repository's Erdős–Rado
partition statement. The theorem constructs one countable model of the
two-level MLEST theory. The natural numbers object of its hereditarily
uniform category and the F-category both use that model's grade-two
graphs.

## The objects and the size comparison

The interpreted carrier is a protected moving first rank. The exact
first power of its shifted lower rank marks interpreted sethood.
Interpreted membership is grade-two membership guarded by that
sethood. A numbered first-power history starts at the intervening
rank. The union of its standard stages is the partial F-naming
domain. The number object has an internal nonstandard index whose
rank gives a carrier point outside this domain.

Every interpreted set label belongs to the naming domain. An
F-category object is an interpreted set whose members all belong to
the domain. The power of the interpreted universal set is the exact
set of all interpreted sets and is an object of the F-category. The
universal set itself has an unnamed member, so it is outside the
F-category. Its singleton is an object because the universal set
label has a name.

Every ambient hereditarily uniform set has an exact represented
injection into the all-sets object. There is no exact represented
injection in the reverse direction for any such set. These are
internal graph comparisons. The ambient model and its interpreted
carrier are externally countable.

## The naming and category laws

The shifted lower rank serves as the marker for the partial F-names
and the primitive ordered pairs. Those names and pair values are
urelements for the interpreted sethood. The naming laws give
injectivity, existence of a name for each interpreted set, and
closure under primitive pairs of names.

The local graph of the partial name function is an interpreted set
on each admitted object. Each represented subset has exactly one
name in an admitted power-name object. Its membership incidence is
an exact interpreted graph. The translation of typed formulas
proves every stratified comprehension instance on the same
interpreted carrier, with its original membership, sethood, and
primitive pairs. Interpreted sets satisfy extensionality.

The category uses every exact ambient grade-two map between admitted
objects. Re-encoding its arrows with primitive pairs preserves their
edge relations, identities and composition. The ordinary ETCS
conclusion includes finite limits, ordinary exponentials with
unique transposes, a subobject classifier, well-pointedness, splitting
of epimorphisms, and a natural numbers object for all admitted
represented arrows. Each admitted object has a strictly larger
power-name object by the represented Cantor diagonal.

## Scope and replay

The construction is verified on the two-level model. A single
unlimited MLEST model carrying this entire F-interpretation still
requires a preservation argument for the partial naming predicate and
its low-language laws through the higher-grade construction.
The original HU–Erdős–Rado endpoint remains available in this
repository.

With the pinned Lean and Mathlib dependencies installed, replay the
public theorem and the semantic groups from the repository root.

    lake build +MLEST.UniformTopos.FToposEndpoint:olean
    lake env lean --trust=0 MLEST/UniformTopos/FToposEndpoint.lean
    lake env lean --trust=0 AuditFTopos.lean

The new verification directory contains the actual logs, the
independently written specification for the Comparator, the source
manifest and the proof-export hashes.
