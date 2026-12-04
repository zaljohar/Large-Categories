# Adjacent MLEST with global composition and internal arithmetic

**Status: mathematical relative-consistency proof; new Lean files are an uncompiled specification and transport-lemma draft, NOT a formal proof of the new relative-consistency endpoint.** The existing frozen target and proof files are unchanged. The new theorem is about an expansion of the frozen theory, not a claim that the original axioms alone imply the new axioms. No new verification PASS marker is supplied.

## 1. Exact statement

Write T for `MLEST.Theory` in `MLEST/Specification.lean`, with the one-based membership relations, separate extensionalities, comprehension in the entire preceding language, conditional adjacent uniformity, UV, UP, unrestricted UC, and all first-language induction instances. All quantifiers below are over the single carrier unless a domain is explicitly specified. `E_i(a)` is the ith extension of a. `U_i(a)` means `E_{i-1}(a)=E_i(a)`.

Let T* add:

1. First-membership finite-set representation (one sentence for each finite arity), a first universal object, and first powersets for all objects. These are auxiliary closure properties of the new model, not changes to T.
2. Fixed-container comprehension at level 2: comprehension for every formula in the first language augmented by tests `t ∈₂ P` where P is a literal parameter (a fixed object for the instance), never a bound or varying variable. Parameters are arbitrary, not necessarily uniform. The original uniformity scheme is NOT extended to these new formulas.
3. The exact level-2 composition table for the records defined below, including all and only composable triples of graph-coded functors.
4. A named arithmetic number-domain code and named zero, successor, addition and multiplication graph codes, with an interpretation of full second-order arithmetic Z₂ (including full comprehension and induction in its two-sorted language) using the designated number domain and all level-2 subsets of that domain. This means the usual first-order two-sorted axiomatization, not categorical/full external second-order semantics. The natural objects of the first language also interpret PA, using first-membership graph formulas. We may add each of these translated axioms as an axiom of T*.

**Theorem.** Con(ZFC) implies Con(T*). In particular, there is no need for an inaccessible cardinal to obtain this simultaneous extension. The proof below uses ordinary model theory, constructibility and set forcing. It is not a claim that T itself proves the existence of a Z₂ domain. The arithmetic constants can be existentially witnessed in a model or named in the expanded language. The two arithmetic domains need not coincide. The proof does not furnish full two-membership induction on the first natural objects, or a same-level evaluation functor on the category of all functions.

### Coding conventions (fixed throughout)

Use first-membership Kuratowski pairs, and right-nested pairs for tuples of a prescribed length. Finite-set representation and first extensionality guarantee the pair operation is total and injective: in an extensional structure containing the required singletons and doubletons the usual pair equality argument uses only membership and equality, not Foundation. A graph at level 2 is a container whose second extension consists of the pair (or triple) codes for the relevant relation, with no extraneous elements.

A category record is the first tuple `(O,M,s,t,i,c)`, where O and M are second-level object and arrow containers; s,t,i are level-2 graphs of the total source, target and identity maps; c is a level-2 triple graph with exactly one output for each composable ordered pair `(g,f)` and no other inputs. The endpoints, identity laws and associativity are the ordinary category axioms. A functor record `(A,B,F_o,F_m)` consists of category codes A,B and total level-2 graphs on their objects and arrows preserving sources, targets, identities and composition. Denote by `Comp₂(f,g,h)` the predicate that all three are such functor records, the target record of f equals the source record of g, the source and target records of h are the source of f and target of g, and both maps of h are exactly the pointwise composite of the corresponding maps. Thus the table sentence is

    ∃ Γ ∀ z ( z ∈₂ Γ ↔ ∃ f g h (z = ⟨f,g,h⟩₁ ∧ Comp₂(f,g,h)) ).

These are finite first-order formulas in L₂. There are no variable membership levels, no arbitrary external functions in the definition, and no requirement that a record's graph labels equal its own graph-container code. Object/arrow labels may of course be any elements, including record codes. It is this separation of the roles of labels and record fields in the formulas which makes the transport below work.

## 2. The ground stage arrays

For a relative-consistency proof start with a countable model of ZFC+V=L, available by constructibility and completeness from Con(ZFC). All set constructions in this section and the next are INTERNAL to that model or its forcing extensions; they do not assume it is well-founded externally. Equivalently, the ground calculation is a calculation in ZFC+GCH. Take κ_i = aleph_(i+1) of the ground, indexed by its ω, and D_i = κ_i as sets of ordinal labels.

On D_0 build an extensional first-membership structure A_0=(D_0,r_0). Label the natural numeral n by the actual ground ordinal n, with extension `{m : m<n}`. Reserve a different ordinal v as universal with extension D_0. Assign all remaining finite subsets bijectively to the remaining labels; both reservoirs have size κ_0. The range of the first extension map is EXACTLY the finite subsets and D_0. (Unlike the particular witness in the repository's Section 1, we do not include a separate first extension of all naturals.) The natural-object predicate in `MLEST/Specification.lean` identifies exactly the numerals, by the finite-size predecessor argument in the repository's Section 1. In detail, a nonzero natural object is a successor of a member, which inherits the ordinal and zero-or-successor conditions; its finite extension is smaller. The universal object is not an ordinal. Thus the first-language induction schema holds, with arbitrary parameters.

All first powersets exist in A_0: for a finite extension there are finitely many subset representatives (by extensionality and finite-set representation), and for the universal extension the powerset representative is v. All first finite sets exist, including first pairs and tuples. Full PA is interpreted on the natural objects: addition is definable by a first graph bijection from the proposed sum numeral to the tagged disjoint union of the summand extensions, multiplication by a first graph bijection to the product of the factor extensions. In A_0 the required graph is finite, and existence of such a graph is equivalent to the corresponding ordinary natural-number equality. The successor is the frozen `Succ` relation. Every PA axiom, including the induction translations, holds on these natural objects. The graph-bijection predicates are finite L₁ formulas, not metatheoretic set functions in the interpretation.

Construct A_i elementary in A_k for i<k, with D_i⊆D_k and the cardinalities above. At the successor stage k impose the elementary diagram of A_(k-1), and, for every infinite definable unary class with parameters from that stage, demand κ_k pairwise distinct witnesses in that class outside D_(k-1). Require all new witness constants for all these classes to be distinct. Each finite subset of this demand is satisfiable in A_(k-1) because every listed class is infinite and only finitely many constants must be avoided. Compactness and downward Löwenheim–Skolem yield a model of size exactly κ_k; rename its carrier so the old copy is included as D_(k-1). These constructions, including the countable recursion and choices, are available internally in the ground. Every earlier class that is infinite stays infinite by elementarity, so it receives κ_k witnesses at stage k. All first powersets, finite-set sentences, PA translations, universal object and L₁-induction sentences persist.

Record the following INTERNAL first-order statements about the stage arrays, using the set-theoretic satisfaction predicate for set-sized structures:

* For all i<k, A_i≺A_k (for the internally coded first-order formulas).
* Every internally finite subset of D_i has a unique first representative in A_i; every internally finite first extension of an a∈D_i is unchanged at A_k. For the second statement, list the members of the extension and use the sentence that they exhaust it, with those parameters. In the ground this proof works for every finite list, hence the statement is uniform over internal finite sets. It also covers the empty set.
* For all n∈ω, n is a natural object at all stages; its numeral extension and first PA operations agree with ordinary ambient arithmetic on these labels. The first natural objects in later stages may include others. This assertion follows for all n from the base and internal elementarity.
* For every i<k and every infinite definable unary extension over A_i, the corresponding class in A_k has κ_k members outside D_i.

These are statements in the auxiliary set-theoretic language, not additional hypotheses on T. Recording internal finiteness, rather than just a schema over standard finite lengths, is essential once a nonstandard ambient model is taken.

## 3. Nested powerset reservoirs

Force over the ground with Add(ω, sup_i κ_i), taking restrictions G_k to Add(ω,κ_k). In a countable ground model a generic filter for the full internal poset can be chosen externally by meeting its countably many dense sets; the forcing theorem gives the corresponding model of ZFC. All subsequent calculations are internal to that extension. Let W_k be the rank segment V_θ of the intermediate extension by G_k, for a common ground limit ordinal θ chosen sufficiently high (for example above sup_i κ_i + ω by an additional infinite ordinal). Internally these are nested transitive sets, and include the old stage structures and all the maps constructed at stage k. A rank segment here is not asserted to be a model of all ZFC; its subset formation for formulas over the segment follows from Separation in the corresponding forcing extension and the rank bound.

For i<k, in the kth extension

    |P(D_i)| = κ_k.

Lower bound: κ_k distinct Cohen reals, with ω⊆D_i. Upper bound: the ccc and nice-name calculation in the ground. A name for a subset of D_i uses one countable antichain per element; the number of such names is at most `(κ_k^aleph0)^κ_i=κ_k^κ_i=κ_k` by ground GCH and κ_i<κ_k. Cardinals are preserved by ccc. The rank bound ensures P(D_i) as computed in W_k is this full intermediate-extension powerset. The rank bound also accommodates all graphs of functions between the sets used below.

For every i<k choose in the kth extension a bijection

    b_(i,k): D_k → P(D_i)^(W_k).

Prescribe b_(i,k)(a)=E_i(a) for a∈D_i. These assignments are injective by first extensionality. For each first-definable subset S of D_i without a first representative, select a code a∈D_k\D_i satisfying in A_k the defining formula for S with its original parameters, and prescribe b_(i,k)(a)=S. There are at most κ_i such subsets, since there are countably many formula codes and κ_i finite parameter tuples. Such an S is infinite by finite representation. The fresh witness property in §2 gives κ_k possible codes; recursive choice avoids earlier reservations. If two formulas define S in A_i, their equivalence with those parameters transfers to A_k, so the reservation works for every defining formula, not merely the chosen one. Ground definability and satisfaction on the ground set structure are unchanged by forcing. Complete the two partial assignments to a bijection: the complements both have cardinal κ_k. Choose these maps for all pairs in the full extension from the respective nonempty sets of choices in the intermediate extensions. They belong to W_k, and the arrays can be named in the full ambient model.

These statements, the transitivity/nesting of the W_k, and the internal subset-computation facts needed in §§5–8 hold in the ambient model. For instance each W_k contains the internal ω and its entire powerset as computed in that intermediate forcing extension, as well as all finite-arity arithmetic graphs. Each two-sorted standard arithmetic structure `(ω,P(ω)^(W_k))` satisfies every internally coded Z₂ axiom. This follows by Separation in the intermediate extension, applied to satisfaction for its set-sized two-sorted structure, and ordinary induction on ω. The assertion is about the structure internal to that extension, not about arbitrary external subsets of the eventual countable model.

## 4. Indiscernibles and the shift

Expand the ambient structure by names for the arrays, and by Skolem functions for its countable language (external choices suffice). Use compactness and finite Ramsey's theorem to obtain an elementarily equivalent expanded structure with an increasing sequence `(c_i : i∈ℤ)` of order indiscernibles belonging to its internal ω. Finite satisfiability follows by picking an increasing homogeneous sequence of sufficient finite length in the original infinite ω-index set, for the finitely many formulas requested. Take the Skolem hull of these indiscernibles and named constants. It is elementary, is countable externally, and has the automorphism j induced by c_i↦c_(i-1): indiscernibility makes the map on Skolem terms well-defined and preserves the relations, and the reverse shift is its inverse. In particular j moves an internal natural number. No well-founded model of ZFC, or externally well-founded ordinal domain, is being assumed.

Use D_i,A_i,r_i,W_i,b_(i,k) now for the array entries indexed by the indiscernibles, rather than by their old natural indices. All the internal facts in §§2–3 transfer. j(D_i)=D_(i-1), j(A_i)=A_(i-1), j(W_i)=W_(i-1), and j carries b_(i,k) to b_(i-1,k-1). All statements about ambient sets below mean their externalizations in this countable model. An internal set is determined by its externalized elements by ambient extensionality. An internal set-sized structure satisfies a standard formula exactly when its externalization satisfies it (induction on that formula). This allows the internal array facts to be used in the ordinary external proof.

Use the elements of D_0 as the object-theory domain D. Define

    x ∈₁ a ⇔ r_0(x,a)
    x ∈₂ a ⇔ j(x) ∈ b_(-1,0)(a).                         (1)

Here j restricts to a bijection from D_0 onto D_(-1); b = b_(-1,0) is the ambient internal map, interpreted externally. Let E_i^first(a) mean the extension in A_i, to avoid confusion with the new second extension. All r_i relations remain the original first-language structures.

## 5. Verification of every base-level requirement

First extensionality, PA, L₁ induction, first powersets, finite-set representation, and the first universal object follow from the transferred stage assertions. Second extensionality follows from injectivity of b and surjectivity of j onto D_(-1).

### Fixed-container comprehension

Take a standard formula φ using first membership and fixed-container tests against P_1,...,P_l at second membership. Transport all varying arguments by j. A first membership atom is now evaluated with r_(-1), an equality with equality, and a test `t ∈₂ P_l` with membership of the transported term in the FIXED set b(P_l). Quantifiers range over D_(-1). First-language parameters p are transported to j(p); the second-container parameters contribute their b-images. These sets and relations belong to W_0. The entire translated predicate is bounded over the available carrier and graphs. By Separation (in the intermediate rank-segment computation) its unary extension S⊆D_(-1) belongs to W_0. Take a with b(a)=S. Equation (1) gives the required comprehension. No variable second-container position was admitted. Ordinary L₁ comprehension is a special case.

### Exactly which objects are uniform

For a∈D_0,

    U₂(a) ⇔ j(a)=a.                                      (2)

If j(a)=a, then a∈D_(-1) and b(a)=E^first_(-1)(a) by reservation. Since j is an isomorphism between A_0 and A_(-1), (1) gives uniformity. Conversely if a is uniform, (1) and that isomorphism imply b(a)=E^first_(-1)(j(a))=b(j(a)); the last equality uses j(a)∈D_(-1). Injectivity of b gives a=j(a).

### Conditional adjacent uniformity

Suppose a represents a first-language formula φ(x,p) at level 2, with all parameters p uniform. They are fixed by j and belong even to D_(-2). Then b(a) is exactly S={y∈D_(-1): A_(-1)⊨φ(y,p)}. If S has a first representative q in A_(-1), b(q)=S implies a=q. The shifted representative j(q) represents the same formula in A_(-2) because the parameters are fixed. Elementarity A_(-2)≺A_(-1) transfers that representation to A_(-1), so j(q)=q by first extensionality. Thus a is uniform. Otherwise the second reservation in §3 implies A_0⊨φ(a,p); shifting gives A_(-1)⊨φ(j(a),p), so j(a)∈S=b(a), that is, a∈₂a. This proves the original protected uniformity scheme for every standard formula. No uniformity assertion about the expanded comprehension syntax was used.

### UV and UP

The common first universal object is fixed by j, by uniqueness and the elementary-stage property. If a is uniform, a is fixed and lies in D_(-1); choose its unique first powerset representative p there. The powerset formula with parameter a transfers to A_0, so p is also its representative there. Shifting that formula shows j(p) is the representative in A_(-1); hence j(p)=p. Equation (2) gives U₂(p). This is exactly the frozen UP axiom using the preceding membership, not a claim that all subsets exist at level 1.

### Unrestricted UC₂

Assume every second member of a is uniform. Put S=b(a). Every y∈S equals j(x) for some x∈D_0, and that x is uniform by (1); thus y=x and y is fixed by j. Consequently j(S)=S: the elements of j(S) are precisely the j-images of the elements of S, and ambient extensionality applies.

S is internally a set of ordinals, since D_(-1) is an ordinal. If S were internally infinite, there would be a unique increasing enumeration e of its first ω elements (use ordinal order). Since S, ω, and the defining order are fixed, j(e)=e. For every internal n∈ω, e(n) belongs to S and is fixed. Thus e(j(n))=j(e(n))=e(n), and injectivity implies j(n)=n. This contradicts j(c_0)=c_(-1)≠c_0. So S is internally finite.

By the transferred internal finite representation assertion choose q∈D_(-1) with E^first_(-1)(q)=S. Since S is fixed, E^first_(-2)(j(q))=S. The internally finite extension stability assertion of §2 transfers this equality to E^first_(-1)(j(q))=S (ordinary external elementarity for standard finite sentences alone would not suffice here). First extensionality gives j(q)=q. Reservation gives b(q)=S=b(a), hence a=q is fixed. Equation (2) proves UC₂ with its original unrestricted quantifier over all a. No finiteness restriction was inserted into the object-theory axiom.

## 6. Exact global composition table

Decode the category and functor records from §1 using r_0 on D_0. For a graph field a of a record, read it internally as the set b(a)⊆D_(-1). A level-2 binary graph membership for labels x,y is equivalent to membership of the first pair of j(x),j(y), constructed in A_(-1), in b(a). This follows because j preserves the first pair formula and (1) holds. The same applies to triples.

In W_0 define the class C of first triple codes z=⟨f,g,h⟩ in D_0 by the following bounded calculation: decode record fields in A_0; decode graph labels and their pairs/triples in A_(-1); test the ordinary category and functor conditions on the transported object and arrow sets; check equality of source and target record fields in D_0; and check that both maps of h are precisely the composites of the corresponding transported maps of f and g. The graph test includes absence of garbage codes. All quantifiers in this calculation are over D_0, D_(-1), or the available sets. It does NOT ask W_0 to evaluate the external j on individual elements, or to interpret arbitrary full-language formulas. Transport of the label quantifiers along the bijection j and preservation of first pair/triple coding show, externally, that C is exactly `{z∈D_0 : z codes a triple satisfying Comp₂}`. All parameters in the bounded calculation (the two structures and b) lie in W_0. Separation gives C∈W_0.

Now j(C)∈j(W_0)=W_(-1)⊆W_0 and j(C)⊆D_(-1). The bijection b supplies Γ with b(Γ)=j(C). For every z∈D_0,

    z ∈₂ Γ ⇔ j(z) ∈ j(C) ⇔ z ∈ C.

This proves the exact table sentence, not merely the existence of a partial composition operation. Notice that C was computed *after* the assignment b was made; no circular prescription for b is needed. The shifted code j(C) lies in the existing range.

### Categorical scope

For any fixed coded category, identities and pointwise composites of fixed functors exist by fixed-container comprehension: the graph definitions use only the given fixed graph containers. Therefore the projections of Γ collect exactly all functor records and all category records (each functor has an identity partner, and each category an identity functor). Using these collections as fixed containers, the source/target maps are read from the first records. The identity map A↦id_A can be read using Γ by the ordinary two-sided identity law on the collection of arrows with matching endpoints; it does not require reading a variable functor's graph. Its composition graph in the category-record convention is obtained from Γ by swapping the first two coordinates, again by fixed-container comprehension. The resulting category of coded categories and functors is itself a record of the stated kind. Consequently its code is one of its own objects.

For fixed A,B the functor-object collection is obtained by restricting the global functor collection to the two fixed endpoint records. A natural transformation can be represented by a functor A×[1]→B; its endpoints are computed with Γ and the fixed two slice inclusions. Vertical composition is expressed by existence of a functor A×[2]→B with the two prescribed restrictions, and restriction along the fixed 0→2 inclusion. This is a formula using fixed containers (the global table and the fixed slice functors). Existence and uniqueness of the glued functor follow from the usual naturality squares: with fixed input functors, each graph value is defined by the first restriction, the second restriction, or their composite, using only their fixed graph fields and B's fixed composition field. The category axioms for these cylinder arrows are the ordinary natural-transformation laws. All corresponding collections and graphs are formed by fixed-container comprehension. This uses cylinder arrows as the arrow codes, not an assertion of same-level Cartesian closedness with the ordinary evaluation functor.

The familiar diagonal still excludes unrestricted same-level evaluation of all second-graph Boolean-valued functions. For example the third-level graph of x↦1 iff the second extension of x omits the first pair ⟨x,1⟩ cannot have a second-level representative. These results do not erase the distinction between the two membership levels.

## 7. Arithmetic and analysis inside the same model

### 7.1 PA on the first natural objects

The PA interpretation from §2 survives A_0 in the shifted arrays and survives the subsequent elementary extensions. The frozen full L₁-induction schema is also preserved. This gives ordinary first-order arithmetic on the full domain defined by `NatObj`.

### 7.2 A designated full second-order arithmetic universe

Let ω now mean the internal natural-number set of the auxiliary ambient model. It is fixed as a set by j, although not every element is fixed. It is a subset of every D_i and W_0 contains it. The elements of ω are first natural objects by the transferred facts in §2. They form an initial segment of the first natural objects because the first extension of each such label n is exactly the smaller ambient ordinals m<n. In this construction the segment is proper: the infinite definable class of natural objects at A_(-1) acquired fresh natural witnesses in D_0 outside D_(-1), whereas ω⊆D_(-1). This is a designated cut, NOT an assertion of standardness of the eventual external model.

Choose a level-2 container N with b(N)=ω. By (1), its second extension is exactly the elements of ambient ω, since j(ω)=ω. The zero label is 0. In W_0 use r_(-1) to form the pair graph for the usual internal successor on ω and the triple graphs for internal addition and multiplication on ω. They are subsets of D_(-1) in W_0. Choose their b-preimages as second graph codes. Equation (1), and the fact that j preserves the ambient arithmetic operations, give the ordinary internal arithmetic on the labels in E₂(N).

Interpret the set sort by all objects a such that E₂(a)⊆E₂(N); membership in a set is x∈₂a. Define externally the isomorphism of two-sorted structures

    number x ↦ j(x) ∈ ω,
    set code a ↦ b(a) ∈ P(ω)^(W_0).

The number map is bijective; the set map is injective and surjective onto exactly the internal intermediate-extension subsets of ω by the b-bijection. It preserves set membership by (1), zero and successor, and addition/multiplication by the graph construction. The image is the externalization of the two-sorted internal structure `(ω,P(ω)^(W_0),0,S,+,×,∈)`.

That structure satisfies every axiom of full Z₂: in the intermediate forcing extension its natural-number set is ω and its set sort is the full available powerset of ω. For any internally coded formula with number and set parameters, satisfaction on the set-sized two-sorted structure is definable; Separation in the intermediate extension forms its extension on ω, which belongs to the powerset. Ordinary induction on ω supplies induction, including formulas with number and set quantifiers and all parameters. Set extensionality and the arithmetic axioms hold as well. These are internal facts about the arrays, retained after taking the indiscernible hull; for every standard formula internal satisfaction agrees with external satisfaction. Hence the interpretation satisfies every STANDARD instance of the Z₂ schemas. No claim of comprehension for arbitrary external subsets of this countable structure is made.

This is sufficient for classical second-order arithmetic and the usual real-analysis constructions represented in it: reals as coded Cauchy sequences or Dedekind cuts, countable sequences, countably coded metric spaces, continuous functions and the standard comprehension/induction arguments. It does not supply unrestricted full set-theoretic analysis over arbitrary uncountable domains, or ZF Replacement.

### 7.3 Why the restriction matters

U₂ holds of zero and is preserved by the first successor on the first natural objects: a fixed natural object's unique successor is fixed, using first-language elementarity and the shift. But the first natural label c_0 is not fixed. Thus the full L₂-induction instance for U₂ on the FULL first natural-object domain fails in the two-level shift model, and this failure persists in the final model. Z₂-induction on the designated number sort is induction in the arithmetic language; U₂ is not one of its formulas. No conflict arises. We have not silently promoted L₁ induction to L₂ induction, or claimed that the designated cut is first-language definable. The interpretation uses named parameters and can be included by translated axiom schemes in T*.

## 8. All higher levels and preservation of the new structure

The externalized shift model is countably infinite and has first finite-set representation, the first universal object, first induction, and all the frozen level-2 axioms. Level-2 finite-set representation follows from equality comprehension. It therefore meets the precise invariant at the beginning of Section 3 in the repository's `MathematicalProof.md`, with d=2. Name Γ and the designated arithmetic parameters if desired. The repository's elementary enlargement lemma (Section 2) works in any countable language, also with these finitely many named constants. Its proof adds fresh witnesses to every infinite definable class, including classes defined using new parameters. Applying it to the entire L_d structure preserves every prior first-order sentence and all parameterized instances. In particular, all the fixed-container comprehension sentences, the exact table sentence, every arithmetic translation, and the failure of full L₂-induction mentioned above persist.

For n=d+1 use precisely the pool and matching of Sections 3–5 of the repository proof, with D the lower-language definable subsets and uniform pool the old elementary copy's objects having externally finite or universal preceding extensions. For completeness: finite definable sets over the old copy lie in that copy and have representatives there; an infinite definable set receives infinitely many new witnesses outside the copy; thus every definable subset of the uniform pool is finite and represented. The universal is in the pool; its powerset is itself, and the powerset of any finite extension has finitely many representatives by extensionality, so is represented in the pool. Protected extensions not already represented have infinitely many fresh candidates; unprotected singletons of new elements supply the reverse matching reservoir. The countable back-and-forth bijection between unmatched labels and definable extensions avoids unintended equality with the preceding extension and puts each non-reserved protected representative into its own extension. Exactly as in the repository proof, this gives unrestricted UC_n, UV_n, UP_n, conditional uniformity and the whole preceding-language comprehension schema. The higher assignment leaves the previous relations unchanged. No new higher-level condition on uniformity, or on the interpretation of Γ, is necessary.

Repeat for d=2,3,... and take the union of the elementary chain of reducts, as in Section 6 of the repository proof. Each finite-language reduct at a sufficiently late stage is elementary in the limit reduct. Every old or new axiom instance is a first-order sentence of a finite sublanguage (with the named constants if used). It holds in the limit. Hence one single nonempty model satisfies all the axioms of T*, including the exact level-2 table, the level-2 fixed-container comprehension schema, the interpreted PA and Z₂, and every higher adjacent axiom. Ordinary first-order soundness gives the relative consistency implication in §1.

The higher matching step uses external finiteness in the countable enlargement, just as in the existing repository. This is a different use of finiteness from the INTERNAL finite-extension argument in §5 for the shifted second level. They should not be conflated.

## 9. Verification boundary

The repository's pre-existing Lean theorem `MLEST.exists_model` concerns T only, not T*. The original proof and its historical verification evidence do not certify this new theorem. New files in `MLEST/` specify the extra axioms (including the exact coding and two-sorted formula schema) and basic shift transport lemmas. They have not been compiled here. The forcing cardinal arithmetic, internal satisfaction, order-indiscernible hull construction, shift/UC verification, transport of category records, arithmetic transfer and preservation of additional first-order sentences through the higher construction still require full Lean formalization and an independently frozen new endpoint. No custom axiom or `sorry` is used to present that endpoint as a proven Lean theorem. The new mathematical proof is offered for mathematical review; its scope is relative consistency, not exact consistency strength or derivability of the new axioms in T.
