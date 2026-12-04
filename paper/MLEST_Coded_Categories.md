# A Category of All Coded Categories Containing Itself: A New Approach to Unlimited Category Theory

Zuhair Al-Johar  
University of Baghdad  
4 December 2026

## Abstract

We construct a model of Expanded Multi-Level Extension Set Theory on one nonempty domain with relations $\in_i$ for all positive integers $i$. It satisfies separate extensionality, comprehension above level one in the preceding language, and adjacent uniformity with universal-set, powerset and collection clauses. Its first-membership natural objects satisfy Peano arithmetic under relational definitions of the operations. A designated second-membership code supports impredicative second-order arithmetic over all subsets of its number domain represented at that membership level. The same model has an exact table for composition of coded functors. This table and a fixed-container comprehension scheme yield an internal category of all category codes and internal categories of represented functors and cylinder transformations. The construction starts with a countable two-level model obtained from elementary extensions, countable families of subsets and a coordinate shift on a finite-support ultrapower. An ultraproduct assembles the higher levels while retaining the designated arithmetic witnesses. We also prove soundness for an explicit membership-only reference calculus and nonderivability of falsity in that calculus. The construction and the stated endpoints are formalized in Lean.

**Keywords.** Adjacent membership, comprehension, ultrapowers, second-order arithmetic, coded categories, formal verification.

# Introduction

Feferman [8] surveys the programme of unlimited category theory and discusses both the constructions available in enriched NFU and the obstacles that remain. McLarty [10] proves that the categories of sets and small categories in NF are not cartesian closed under his stated conditions on graph-coded functions. Ernst [9] proves that Feferman's proposed requirements are jointly inconsistent. This paper studies a different axiom system with multiple membership relations on one domain. It constructs a self-containing category of category codes and represented functor categories together with internal arithmetic and an exact global composition table.

The adjacent membership theory considered here places every binary membership relation on the same domain. Comprehension controls the language used at the next level, while adjacent uniformity controls when the previous extension is preserved. Collection is unrestricted in its object-language statement. Thus a construction must account for every represented extension contained in the uniform part, even when its description uses parameters outside that part.

The additional exact composition table is also global. Fixed-container comprehension alone permits reading named graphs, but the defining query for this table ranges over functors and their varying graph fields. The countable array below reserves the entire result of the query before passing to the shifted model. The same array reserves the arithmetic interpretations. This permits the global table and the full internal arithmetic schemes to hold simultaneously with collection. Throughout, sets of codes and operations on them are distinguished from the codes and graph representations whose existence is being asserted.

# 1 The axiomatic system of Expanded MLEST

We call the theory studied here *Expanded Multi-Level Extension Set Theory*, and denote it by $\mathsf{MLEST}^{+}$. Its axiom groups are summarized by
$$
\boxed{\begin{aligned}
\mathsf{MLEST}^{+}={}&\mathsf{MLEST}+UV+UP+UC\\
 &+L_1\text{-Induction}\\
 &+\text{First Finite Sets}+\text{First Powersets}\\
 &+\text{Fixed-container Comprehension}\\
 &+\text{Global Composition Table }\Gamma\\
 &+\text{First PA}+\text{Internal }Z_2.
\end{aligned}}
$$
Here $\mathsf{MLEST}$ denotes axioms (1)–(3) below (with adjacent uniformity), and $T$ denotes axioms (1)–(7). Axioms (8)–(13) complete the expanded theory. Axioms (11)–(13) are specified in Sections 1.1 and 1.2 using the indicated graph and arithmetic definitions.

**Language and notation.**
All structures have nonempty domains. For a common domain $A$ write $E_i(a)=\{x\in A:x\in_i a\}$. This is external notation for an extension. The language $L_d$ has equality and the binary symbols $\in_1,\ldots,\in_d$. Terms are variables or literal parameters from $A$. Formulas are finite first-order expressions with lexical binding. In the formal syntax, unary realization at $x$ starts by assigning $x$ to each variable and updates the assignment at each binder. This convention treats every free variable as the distinguished argument. A particular instance with additional free parameters is obtained using literal constants. Thus the schemes below have arbitrary finite parameters. For $n\ge2$ define
$$
U_n(a)\iff E_{n-1}(a)=E_n(a)
\iff \forall x\,(x\in_{n-1}a\leftrightarrow x\in_n a).
$$
Write $x\subseteq_i a$ for $E_i(x)\subseteq E_i(a)$.

**Base axioms.** The following schemes are understood with universal closure over their parameters. A representing variable is chosen fresh.

**(1) Extensionality.** For every $i\ge1$,
$$
\forall a,b\,\bigl(\forall x\,(x\in_i a\leftrightarrow x\in_i b)\to a=b\bigr).
$$
**(2) Comprehension.** For every $n\ge2$ and unary $L_{n-1}$-formula $\phi(x,\vec p)$,
$$
\exists a\,\forall x\,(x\in_n a\leftrightarrow\phi(x,\vec p)).
$$
**(3) Adjacent Uniformity.** For every $n\ge2$ and unary $L_{n-1}$-formula $\phi(x,p_1,\ldots,p_k)$,
$$
\begin{aligned}
\forall a,\vec p\,\bigl[&\bigwedge_{j=1}^{k} U_n(p_j)\land a\notin_n a\\
 &\land\forall x\,(x\in_n a\leftrightarrow\phi(x,\vec p))\ \to\ U_n(a)\bigr].
\end{aligned}
$$
Here the condition on the parameters abbreviates a finite conjunction, which is true when there are no parameters.

**Uniformity extensions.** The next three axioms hold for every $n\ge2$.

**(4) Uniform Universal Set ($UV_n$).**
$$
\exists v\,\bigl(U_n(v)\land \forall x\,x\in_{n-1}v\bigr).
$$
**(5) Uniform Powerset ($UP_n$).**
$$
\forall a\,\bigl[U_n(a)\to\exists p\,(U_n(p)\land
\forall x\,(x\in_{n-1}p\leftrightarrow x\subseteq_{n-1}a))\bigr].
$$
**(6) Uniform Collection ($UC_n$).**
$$
\forall a\,\bigl[\forall x\,(x\in_n a\to U_n(x))\to U_n(a)\bigr].
$$
**(7) First-language Induction.** Write $Z(a)$ if $E_1(a)=\varnothing$, and $S(a,b)$ if $E_1(b)=E_1(a)\cup\{a\}$. An object $a$ is transitive if $y\in_1 a$ implies $E_1(y)\subseteq E_1(a)$. An ordinal in this paper is a transitive $a$ whose members are transitive and irreflexive and comparable under equality or $\in_1$ in one direction or the other. Every nonempty represented first-level subextension of $E_1(a)$ must have a member with no predecessor in that subextension. The predicate $N_1(a)$ requires that $a$ be such an ordinal and that each of $a$ and its members be zero or a successor.

For every unary $L_1$-formula $\phi(x,\vec p)$, with universal closure over $\vec p$,
$$
\begin{aligned}
\forall z\,\bigl[&Z(z)\land\phi(z,\vec p)\\ &\land{}
\forall a,b\,(N_1(a)\land S(a,b)\land\phi(a,\vec p)\to\phi(b,\vec p))\\
&\to\forall a\,(N_1(a)\to\phi(a,\vec p))\bigr].
\end{aligned}
$$

**Further axioms of the expanded theory.**

**(8) First Finite Sets.** The empty first extension exists, $\exists b\,\forall x\,x\notin_1 b$. For every positive integer $k$,
$$
\forall a_1,\ldots,a_k\,\exists b\,\forall x\,
\bigl(x\in_1 b\leftrightarrow (x=a_1\lor\cdots\lor x=a_k)\bigr).
$$
In particular all singletons and unordered pairs are represented.

**(9) First Powersets.**
$$
\forall a\,\exists p\,\forall x\,(x\in_1 p\leftrightarrow x\subseteq_1 a).
$$
This concerns all represented first-level subsets.

**(10) Fixed-container Comprehension.** For every unary formula $\phi(x,\vec p)$ built from equality, arbitrary $\in_1$-atoms and atoms $t\in_2 c$ with $c$ a literal parameter, the following scheme holds:
$$
\exists b\,\forall x\,(x\in_2 b\leftrightarrow\phi(x,\vec p)).
$$
Quantifiers over the common domain are permitted. Every second-membership container position in the defining formula must be occupied by a fixed parameter. The scheme is universally closed over those parameter positions after the admissible defining formula has been specified.

**(11) Global Composition Table.** There is a code $\Gamma$ whose second extension consists exactly of the triples of coded functors $[f,g,h]$ with $h=g\circ f$. Section 1.1 gives the exact predicate and axiom.

**(12) First PA.** The full domain of first natural objects, with zero, successor and the first-language graph definitions of addition and multiplication, satisfies Peano arithmetic with its full arithmetic induction scheme.

**(13) Internal $Z_2$.** A designated second-level number code and exact arithmetic graphs support full second-order arithmetic, with set quantification over all represented second-level subsets of that number domain. Section 1.2 specifies both arithmetic axioms and the shared witnesses for their schemes.

This paper uses classical model theory (Chang and Keisler [1], Łoś [2]).

## 1.1 Coding and the exact table

Let $[x, y]$ denote the first-level Kuratowski pair $\{\{x\}, \{x, y\}\}$, with each brace interpreted by first membership, and let $[x, y, z] = [x, [y, z]]$. Existence and uniqueness follow from first finite sets and first extensionality. The ordinary injectivity proof applies: the intersection of the two entries of the outer pair, counting a singleton twice if necessary, identifies $\{x\}$, and their union identifies $\{x, y\}$. We write $g(x, y)$ for $[x, y] \in_{2} g$ when $g$ is a binary graph code, and use $g(x, y, z)$ for the analogous ternary graph. An exact map graph from $d$ to $c$ contains only pairs with entries in $E_{2}(d)$ and $E_{2}(c)$ respectively, and it has exactly one output for each input in $E_{2}(d)$.

A category code is the record $[O, [M, [s, [t, [e, k]]]]]$. The objects and arrows are $E_{2}(O)$ and $E_{2}(M)$. The category and functor laws have the usual mathematical meaning (Mac Lane [3]). The maps $s, t$ from arrows to objects and $e$ from objects to arrows have exact graphs. The code $k$ has only triples $[g, f, h]$ with $t(f) = s(g)$ and $g, f, h$ arrows. There is exactly one output $h$ for each composable pair. Its source is $s(f)$ and target is $t(g)$. Identities have the two prescribed endpoints and satisfy both unit equations. Associativity identifies the two outputs of the two parenthesizations on a composable triple. These are the laws defining $\operatorname{Cat}_2$. A functor code is $[C, [D, [u, v]]]$ with category codes $C, D$ and exact graphs on their objects and arrows. These maps preserve source, target, identity and composition. Write $\operatorname{Fun}_2$ for this predicate.

For three codes $f, g, h$, write $\operatorname{Comp}_2(f, g, h)$ if each is a functor code, the codomain of $f$ is the domain of $g$, the endpoints of $h$ are those of the composite, and both graph fields of $h$ satisfy the pointwise composite equation. For example its object map sends $x$ to $z$ exactly when there is $y$ such that the object map of $f$ sends $x$ to $y$ and that of $g$ sends $y$ to $z$. Axiom (11) is the following sentence:

$$
\exists\Gamma\,\forall z\,\bigl(z\in_2\Gamma\leftrightarrow\exists f,g,h\,(z=[f,g,h]\land\operatorname{Comp}_2(f,g,h))\bigr).
$$

The order of the arguments of $\operatorname{Comp}_2$ is the order of application. The composition field of a category uses the order $[g, f, h]$ for $h = g \circ f$.

## 1.2 Two arithmetic interpretations

For axiom (12), on the full domain $N_{1}$, addition is the ternary relation saying that $E_{1}(c)$ admits an exact first-level graph bijection onto the disjoint union of $E_{1}(a)$ and $E_{1}(b)$ with tags given by first zero and its successor. Multiplication uses the product coded by first-level pairs. A first-level graph uses $\in_{1}$ where a second-level graph would use $\in_{2}$. Exactness requires graph members to be typed pairs, unique outputs everywhere on the domain, and unique inputs everywhere on the codomain. The required arithmetic record gives a zero in $N_{1}$, operations on $N_{1}$ whose graphs agree exactly with the restricted relations $S$, sum and product, and the arithmetic axioms and induction specified next.

For the usual second-order arithmetic setting see Simpson [4]. The arithmetic language has number terms made from variables, zero, successor, addition and multiplication. Its formulas have number equality, number-to-set membership, negation, conjunction, and quantifiers over each sort. Other connectives are abbreviations. Number and set valuations are updated independently. The base axioms are injectivity of successor, exclusion of zero from its range, existence of a predecessor for each nonzero number, and

$$
a + 0 = a,\quad a + S(b) = S(a + b),\quad a \cdot 0 = 0,\quad a \cdot S(b) = (a \cdot b) + a.
$$

Induction is the formula scheme with arbitrary valuations of the other variables. For the first arithmetic record the Lean evaluator gives the set sort a single element and interprets membership as false. Erasing set quantifiers and replacing these atoms by falsity reduces each instance to a number-language instance. Conversely each number-language instance is already included. This explains the use of the shared evaluator in the first PA requirement.

For axiom (13), the second interpretation has a number code $c_{N}$ with number domain $E_{2}(c_{N})$. Every element of this domain satisfies $N_{1}$. The designated zero is first zero, and the designated successor satisfies $S$ there. Exact second-level pair and triple codes represent successor, addition and multiplication on this domain. There are no non-pair or non-triple members of the respective graph containers. The set domain is

$$
\mathcal{S} = \{a \in A : E_{2}(a) \subseteq E_{2}(c_{N})\},
$$

with its inherited $\in_{2}$ incidence. We require nonemptiness, the arithmetic base axioms, set extensionality on the number domain, induction for every two-sorted formula with arbitrary valuations, and comprehension

$$
\exists c \in \mathcal{S}\;\forall n \in E_2(c_N)\;(n\in_2 c\leftrightarrow\phi(n,\bar a,\bar X))
$$

for every formula including those with bound set variables. This is the internal $Z_{2}$ requirement. One tuple of five witnesses (the number code, zero and the three operation graph codes) is shared by the base axioms and every induction and comprehension instance. The set quantifiers of the arithmetic interpretation range over $\mathcal{S}$. The first PA domain is all of $N_{1}$; the second number domain is specified by a code and is required to be contained in $N_{1}$.

## 1.3 Results

**Theorem 1.** There is a countable nonempty two-level model satisfying the level-one and level-two clauses of $T$, first finite sets, first powersets, fixed-container comprehension, the exact composition table, first PA and internal $Z_{2}$.

**Theorem 2.** There is a nonempty model of $\mathsf{MLEST}^{+}$ satisfying all thirteen axiom groups. On its domain there is a code for a category whose objects and arrows are exactly $\operatorname{Cat}_2$ and $\operatorname{Fun}_2$, respectively. If $K$ is its record and $O$ is its object container, then $K\in_2 O$. For each pair $C, D$ of category codes there is also a category whose objects are exactly the represented functors $C\to D$ and whose arrows are exactly the represented functors $C\times[1]\to D$, using the interval products specified below. The arrow operations are endpoint restriction, projection and triangle composition.

**Theorem 3.** Falsity has no closed derivation from the membership-only expanded reference axiom scheme in the classical calculus of Section 6.

**Relative consistency.** The construction and soundness argument can be carried out in ZFC for the membership-only reference theory $R$ of Section 6. They give the metatheoretic implication that if ZFC is consistent, then $R$ is consistent. The Lean endpoint proves nonderivability of falsity in the specified calculus for $R$. This reference presentation uses existential closures of finite conjunctions of the expanded laws, as explained in Section 6.

# 2 Countable stages and reservoirs

## 2.1 The first-membership seed

Use a disjoint union of two copies of $\mathbb{N}$, with labels $a_{k}$ in the first part and a distinguished universal label $v$ in the second. Prescribe $E_{1}(a_{k}) = \{a_{j} : j < k\}$ and $E_{1}(v) = A$. Assign the remaining labels bijectively to the remaining finite subsets. Both remaining collections are countably infinite, the latter by the singletons of the nonnumeral labels. This defines an injective extension map with range all finite subsets and the universe. For a finite extension the collection of represented subextensions is finite by extensionality, so it has a first representative. The powerset of the universal extension is represented by $v$.

The natural objects are exactly $a_{k}$. Each satisfies the ordinal clauses by the order on the indices, and each predecessor extension is the preceding initial segment. Conversely $v$ fails the ordinal clause since it is among its own members. A nonzero natural object with finite extension is a successor of a member $b$ of that extension. The ordinal clauses and zero-or-successor conditions descend to $b$: its members belong to the original extension by transitivity, and any represented subextension of $E_{1}(b)$ is a represented subextension of the original extension. Irreflexivity of $b$ gives strictly smaller extension size. Induction on that size identifies $b$ as $a_{k}$, and extensionality identifies the successor as $a_{k+1}$. The empty extension identifies $a_{0}$. This proves first-language induction at the seed, including arbitrary parameters.

The finite domain of any candidate graph bijection forces the expected cardinal equality. Conversely, when the cardinal equality holds, the finite graph of a bijection has a first representative. The tagged union has cardinality $k + l$ and the product has cardinality $kl$. Thus the relations on numerals are precisely ordinary addition and multiplication, and all first PA instances hold at the seed.

## 2.2 Enlarging a countable structure

We will use the following strengthened form of countable elementary enlargement. Given a countably infinite structure $M$ in a countable relational language, one can obtain $M \preceq M^{\prime}$ countable such that each externally infinite unary definable subset of $M^{\prime}$, with arbitrary finite parameters from $M^{\prime}$, has infinitely many elements outside the marked copy of $M$.

Choose a nonprincipal ultrafilter $\mathcal{U}$ on $\mathbb{N}$. Mark the diagonal in $M^{\mathbb{N}}/\mathcal{U}$ with a unary predicate and take a countable elementary substructure of this expansion containing the diagonal. Such a substructure can be built by adding witnesses to the countably many existential formulas with parameters from the evolving countable set and iterating the procedure. The diagonal is elementary in the original language by Łoś’s theorem. For the freshness assertion, take parameters in the substructure and use representative sequences in the ultrapower. If the formula defines an infinite set there, each finite lower bound on its number of solutions holds in almost all coordinates. For any given finite list of prohibited ultrapower elements, with fixed representative sequences, choose a witness coordinatewise that avoids that list and the first $k$ elements of a fixed enumeration of $M$ at coordinate $k$ whenever this is possible. More precisely, use at coordinate $k$ the largest bound $j \le k$ for which a witness avoiding the first $j$ old elements and the prohibited list exists. These bounds eventually exceed every fixed bound modulo $\mathcal{U}$. The resulting ultrapower element satisfies the formula, avoids the prohibited list and belongs to no diagonal class. The assertion of such an element is first order in the marked language, so it transfers to the countable substructure. Finite definable sets over the diagonal have no new members, since their exact finite cardinality transfers.

Iterate the enlargement in $L_{1}$ from the seed to form $M_{0} \preceq M_{1} \preceq \cdots$, identifying each stage with its image. First finite sets, first powersets, the universal label and each instance of first-language induction and first PA are preserved. For $i < k$, every infinite $L_{1}$ unary definition over $M_{i}$ has arbitrarily many witnesses in $M_{k} \setminus M_{i}$. All finite first extensions of old labels are stable as subsets under inclusion.

## 2.3 Reservoirs and cross-stage assignments

A reservoir at $M_{i}$ is a countable family $\mathcal{R}_{i} \subseteq \mathcal{P}(M_{i})$. Construct it as the subset sort of a countable elementary substructure of the two-sorted structure

$$
(M_i,\mathcal P(M_i);\in_1,\text{incidence}).
$$

Include every label, every parametrically $L_{1}$-definable subset and any specified countable list of subsets. Include also infinitely many distinct nondefinable subsets. Such subsets exist by countability of the definable family and the diagonal argument on a countably infinite domain. The elementary-substructure construction just given works with these countably many initial parameters. In particular, whenever a formula in $L_{1}$ with finitely many fixed reservoir predicates defines a subset of $M_{i}$, that subset belongs to $\mathcal{R}_{i}$: its existence as a subset-sort witness holds in the full two-sorted structure, and realization of the instance in the substructure uses the same label domain.

For $i < k$ build a bijection $b_{ik} : M_{k} \to \mathcal{R}_{i}$ with the following restrictions. For $a \in M_{i}$, reserve $b_{ik}(a) = E^{M_{i}}_{1} (a)$. For an unreserved $S \in \mathcal{R}_{i}$ which is $L_{1}$-definable over $M_{i}$, the chosen fresh label must satisfy each of its defining formulas in $M_{k}$. All definitions of the same $S$ agree throughout $M_{k}$ by elementarity. A finite definable $S$ is already reserved, by first finite sets, so an unreserved definable $S$ has infinitely many eligible fresh labels. For nondefinable $S$ any fresh label is eligible. Each fresh label has infinitely many eligible nondefinable subsets. An alternating enumeration of unused labels and unused subsets now gives the bijection: at each step choose a neighbor outside the finitely many pairs already entered. This argument extends all prescribed pairs at once because they were removed before beginning the enumeration.

We choose the reservoirs in order. At stage $k$, first construct every $b_{ik}$ for $i < k$ using only the earlier reservoirs. View $M_{k}$ as the upper domain for the mixed coding convention and $M_{i}$ as the lower domain. First membership and first-level pair formation for record fields use $M_{k}$. A second graph container $g \in M_{k}$ is read as $b_{ik}(g)$, with its pairs or triples taken in $M_{i}$. The individual category and functor laws in the mixed query use the indicated sort for each argument: record fields and functor labels are upper, while members and graph arguments are lower. In particular a table entry is an *upper* triple of functor codes. Form the subset $\Gamma_{ik} \subseteq M_{k}$ of these upper triples satisfying the mixed composite query. Require every such subset to belong to $\mathcal{R}_{k}$. The definition of $\Gamma_{ik}$ uses only $b_{ik}$ and the two first-membership structures, so this reservation has no circular dependency on $\mathcal{R}_{k}$.

At stage $k$ also reserve the set of images of the standard numerals of the seed, the exact graphs of their successor, addition and multiplication using first-level pair and triple codes, and the empty subset. The image of zero is already a retained label. This gives one array carrying the table and the arithmetic data. The standard numeral sequence used for these reservoirs is distinct as a specification from the domain of all first natural objects at an elementary extension.

## 2.4 Arithmetic inside each reservoir

In the full two-sorted reservoir structure, interpret arithmetic with the standard numeral labels and with all actual subsets of that sequence. The three reserved graphs read the ordinary arithmetic operations. For any formula, relativize number quantifiers to the named numeral subset and set quantifiers to subset-sort objects supported on that subset. Replace terms by existentially introduced values constrained by the exact operation graphs. An induction on terms proves existence and uniqueness of those values. An induction on formulas then gives the arithmetic satisfaction equivalence. In particular the existential subset witness for a comprehension instance can be expressed as a first-order sentence with the original finite parameters.

The countable elementary substructure contains the numeral labels and all the names for this translation. Its set quantifiers now range over the retained subsets of the numeral set. The translated comprehension instance is true there by elementarity. Standard induction also holds for every realized predicate on the unchanged numeral sequence. The empty subset witnesses nonemptiness. Hence the arithmetic structure read in each reservoir satisfies the full two-sorted scheme over its represented set domain.

# 3 A coordinate shift and the two-level frame

## 3.1 The auxiliary structure and shift

Present the array in one countable auxiliary relational structure. Its three distinguished sorts are natural stage indices, the union of the label domains, and subset codes. A subset code is an actual subset of the union occurring in a reservoir, identified by its incidence. Record index order, stage membership of labels and codes, first membership of labels, and label-to-code incidence. Record also whether a code is externally finite, the assignment relation $(i, k, a, s)$ for $s = b_{ik}(a)$, the exact first-extension relation, the table reservation relation, and an injective enumeration by stage indices of each infinite subset code. A relation of higher finite arity can be recorded by a sort of tuple nodes and coordinate projections. All its assertions below are first-order assertions in this auxiliary language or schemes of finite formulas.

Here is the coordinate construction used to obtain a shift. Let $I = \mathbb{N}^{\mathbb{Z}}$. On a cylinder depending on $i_{1} < \cdots < i_{r}$, decide largeness by the ordered iterated $\mathcal{U}$ quantifiers on those coordinates. Adding unused coordinates leaves the decision unchanged. Intersections are decided using a common finite support, and complementation exchanges the two decisions. The large cylinders have the finite intersection property and extend to an ultrafilter $\mathcal{W}$ on $I$. Integer translation preserves the decisions on cylinders, since it preserves the order. Take the substructure of the auxiliary ultrapower by $\mathcal{W}$ consisting of classes of functions of finite support. It is elementary: for an existential formula with finitely supported parameter functions, choose a witness for each valuation of their joint finite support whenever one exists, and a default otherwise. The witness function has that same support, and Łoś’s theorem verifies the existential witness in the ultrapower. Translation of functions induces a well-defined automorphism on this substructure since equality and truth of formulas on these functions are cylinder predicates. This argument requires translation invariance only on finite supports.

For integer $i$, let $c_{i}$ be the class of the function $u \mapsto u(i)$ into the original index sort. The ordered ultrafilter makes $c_{i} < c_{j}$ for $i < j$: once the first value is chosen, the second is above it on a cofinite set. Translation by $-1$ induces an automorphism $j$ taking $c_{i}$ to $c_{i-1}$. Along with each $c_{i}$ include the coordinate classes for the five arithmetic data at the stage indexed by $u(i)$. They translate in the same way. Mark the graph of $j$ and take a countable elementary substructure containing this collection. The existential graph sentences giving the unique image and preimage imply closure under $j$ and $j^{-1}$. In the reduct to the auxiliary relations, the restricted shift still preserves all the relations, and ground first-order sentences remain valid. For a formula verified at every original stage with the named arithmetic tuple, the coordinate tuple satisfies it by Łoś and the countable reduction.

## 3.2 Reading both memberships

In this reduct let $B$ be the stage of $c_{-1}$ and $A$ the stage of $c_{0}$. The transferred stage-inclusion assertion gives $B \subseteq A$. Write $i : B \hookrightarrow A$ for inclusion and $j : A \to B$ for the restricted shift. This is a bijection respecting the first membership of the two stages. The transferred assignment assertions give a bijection from $A$ onto the reservoir codes of $B$, with incidence sets denoted by $b(a) \subseteq B$. These statements use totality, uniqueness, injectivity and surjectivity of the assignment relation, code extensionality, and containment of each code’s incidence in its stage. For $q \in B$ the reservation condition gives $b(iq) = E^{B}_{1} (q)$. Define on $A$

$$
x\in_1 a\iff x\in^A_1 a,\qquad x\in_2 a\iff jx\in b(a).
$$

First extensionality is a transferred stage assertion. Second extensionality follows from the injectivity of $b$ and surjectivity of $j$. The reservation equation and first-relation transport give

$$
U_{2}(a)\iff a = i(ja).
$$

Indeed the second extension agrees with the first exactly when $b(a) = E^{B}_{1} (ja) = b(i(ja))$. Below we identify $i$ with inclusion whenever speaking of fixed labels.

For fixed-container separation substitute $j$ on the variables and on first-level literal terms, and replace each atom with fixed second container $a$ by the auxiliary test of incidence in the code assigned to $a$. Since $j$ is a bijection, quantifiers become quantifiers over all of $B$. For each finite formula this translation is first order, with variables restricted to the stage and reservoir parameters restricted to its reservoir. The existence of a reservoir code for its unary subset holds in every ground reservoir by elementarity of the hull, for arbitrary choices of the finitely many parameters. Transfer gives the code in the shifted lower reservoir and the cross-stage assignment gives its representing label in $A$. The satisfaction equivalence follows by induction on the translated formula, with the assignment update at a binder transported by $j$. In particular every $L_{1}$ comprehension instance at level two holds.

First finite sets, first powersets and every first-language induction instance transfer as stage-restricted formulas. The common universal label of the two stages agrees under inclusion by preservation of its universal property, and the shift takes the upper universal label to the lower one by uniqueness. This proves the universal clause. If $a$ is fixed, its lower first powerset label $p$ remains a powerset label of the same $a$ at the upper stage: the defining first-order assertion is preserved by stage inclusion, separately from transport under the isomorphism $j$. At ground stages this preservation follows by elementarity, so the corresponding assertion about pairs of stages transfers. Uniqueness then gives $j(p) = p$. This proves the powerset clause for all uniform labels.

For uniformity, let a lower-language definition use fixed parameters. Its lower extension is $S$, evaluated after shifting the variables, and its upper interpretation uses the same parameter labels. If $S$ already has a lower first representative $q$, then its upper definition is still the first extension of $q$, by elementary inclusion for that formula. Transport by the shift and extensionality show $j(q) = q$. The upper label assigned $S$ is $q$, by reservation and injectivity. If $S$ has no lower first representative, the transferred protected matching assertion says that the assigned upper label satisfies the upper definition. Its shifted image therefore lies in $S$, giving self-membership at level two. The protected matching assertion for each formula is first order: it tests exact lower representation by the assigned code, absence of a first representative in the lower stage, and satisfaction by the upper label. It holds at every ground pair by the choice of $b_{ik}$. This proves the required conditional uniformity.

For collection, suppose every second member of $a$ is uniform. Every incidence label of the code $s$ assigned to $a$ is then fixed by the auxiliary shift. Because incidence is preserved and the shift is bijective, $s$ and $j(s)$ have the same incidence and hence $s = j(s)$. If $s$ were not marked finite, its transferred enumeration would associate a member $x$ to $c_{0}$. Applying the shift associates the same $x$ to $c_{-1}$, contradicting injectivity of the enumeration. Within the lower stage, a code marked finite has a first representative. This holds on the ground by first finite sets. The first extension of that representative stays equal to the same code at the upper stage by the transferred finite-extension stability assertion. Shifting the upper equality down, and using $j(s) = s$, shows by first extensionality that the representative is fixed. By the reservation equation and injectivity this representative is $a$. The finite marker is used only in the auxiliary argument. No external finiteness condition is imposed on $a$ or its extension in the collection axiom.

## 3.3 Reading the table and arithmetic

The mixed composition predicate can be written as a first-order query using two variable sorts. Its atoms are equality, first membership in either stage, and incidence of a lower label in the code assigned to an upper label. Expand pair and record definitions locally, guard quantifiers by their sorts, and unfold exactness into existence, uniqueness and typing. Each mixed query then has the same truth value as its auxiliary formula by induction on the query. The first-order ground assertion says that a table code in the upper reservoir has precisely the mixed composite triples as incidence. It transfers to the shifted pair $c_{-1} < c_{0}$, giving a code $s$ in the upper reservoir. Shift the code to $j(s)$ in the lower reservoir and use the assignment for $c_{-1}<c_0$ to choose its upper label $\Gamma$. For upper $z$, $z\in_2\Gamma$ is incidence of $j(z)$ in $j(s)$, which is equivalent by shift invariance to incidence of $z$ in $s$. To read the mixed query on $A$, keep upper record variables and transport single-carrier graph arguments to the lower stage by $j$. First-level pair formation commutes with $j$ because it is defined by first membership. The identity $x \in_{2} a \iff jx \in b(a)$ identifies the lower incidence tests with the single-carrier second membership. This yields the table biconditional on $A$, including the exclusion of all extra members.

First PA transfers from the seed by reifying its operations in $L_{1}$ and relativizing number quantifiers to the whole $N_{1}$ predicate. The same relational definition of pair coding and graph bijection supplies the operation formulas at all stages. Each instance of totality, exactness, the arithmetic equations and induction is preserved by elementarity and stage interpretation. In contrast, internal $Z_{2}$ is transferred with the tuple of names from the reservoirs. Read the lower numeral code and three operation graph codes via their upper assigned labels, and take the preimage under $j$ of the named lower zero. The auxiliary formulas assert graph typing, totality and single-valuedness, exactness and the first-language zero, successor and natural-label conditions. Their ground truth follows from the numeral sequence and finite pair coding. First-order transfer gives the exact graphs, from which the operations are recovered by unique choice. A represented subset of the number code corresponds exactly to a lower reservoir code supported on that code. Thus the guarded number and set quantifiers run over the full specified first-order interpretations, and the reservoir comprehension and induction sentences transfer on the same tuple. This completes Theorem 1.

# 4 From two memberships to all levels

## 4.1 The successive extension

Suppose $M$ is a countable model through level $d \ge 2$ with all finite-set instances at its existing levels. Enlarge it elementarily in $L_{d}$ as above to $H$. Put $E(a) = E^{H}_{d} (a)$ and let $\mathcal{D}$ be the countable family of $L_{d}$-definable unary subsets of $H$ with arbitrary parameters. Define

$$
P=\{a\in M:E(a)\text{ is finite or }E(a)=H\}.
$$

A finite definable set with parameters from $M$ has no new members. Each finite subset of $M$ has a representative in $M$ whose extension in $H$ is exactly that subset, by the finite-set instances and elementarity. The universal label belongs to $P$, since the universal clauses and extensionality propagate the first universal label through the existing levels. For $a \in P$ the represented powerset of $E(a)$ is either the universe or a finite definable set over $M$, the latter by injectivity of $E$. It therefore has an $E$-representative in $P$. Each $D \in \mathcal{D}$ contained in $P$ is finite by freshness outside $M$ and has an $E$-representative in $P$.

Reserve $E_{d+1}(a) = E(a)$ on $P$. Call a set protected if it has a definition with parameters in $P$. Match $H \setminus P$ bijectively to the sets of $\mathcal{D}$ not yet used, requiring any pair $(a, D)$ to have $D\ne E(a)$ and requiring $a \in D$ when $D$ is protected. Each unreserved protected set is infinite and has infinitely many outside-$M$ members. Each unprotected set can use any outside-$M$ label except the at most one forbidden by $E(a) = D$. Conversely the singletons of outside-$M$ labels are unprotected and unused, giving each label infinitely many choices after excluding its own first candidate $E(a)$. Alternating enumeration gives the required matching. Declare $x \in_{d+1} a$ when $x \in E_{d+1}(a)$. Comprehension follows from the range of the matching and extensionality from injectivity. The uniform labels are exactly $P$, and the condition on protected assignments proves uniformity. The witnesses already found in $P$ give the universal-set and powerset clauses. If an extension is contained in $P$, it coincides with the reserved extension of a member of $P$, giving collection by injectivity. Equality-only comprehension supplies finite-set representatives for the next step. The extension leaves all $L_{d}$ interpretations on $H$ unchanged.

## 4.2 Preserving the strengthened laws

We describe the family of first-order formulas used in the final assembly. Each depends only on the first two memberships, and its literal parameters have been closed except for a fixed tuple of five arithmetic names. This family can be infinite; each member is a finite formula.

- First powersets are a single first-order sentence.
- For each fixed-container formula, introduce a representative variable, assert equality of its second extension with the defined unary predicate, and universally close over the finite literal parameters. The literal container positions are identified before abstraction. Fresh variables avoid capture, and disjoint variable namespaces keep bound and parameter variables distinct.
- Flatten the mixed table query to one domain using disjoint namespaces for lower and upper variables. Interpret each first-membership atom by $\in_{1}$ and each incidence atom by $\in_{2}$. Firstorder quantification over both original sorts becomes quantification over the common domain. Expand the exact table sentence and existentially close its table container.
- For first PA use the first-language relations for the operations, with a sentence expressing their totality and uniqueness on $N_{1}$ and translated instances of the arithmetic base and induction. For internal $Z_{2}$ keep the number code, zero and operation graph codes as five names. Include the exact graph laws and all translated arithmetic base, induction and comprehension instances. Guard the set sort by $E_{2}(s) \subseteq E_{2}(c_{N})$ and the number sort by $x \in_{2} c_{N}$.

For clarity, the general guarded translation of a number term introduces a fresh output variable. Variables and zero constrain it by equality, successor uses the successor relation after translating the argument, and addition and multiplication use the ternary relations after translating the two arguments. Terms in atomic formulas are existentially evaluated in this manner. Number and set quantifiers relativize to their domain formulas and use separate index spaces for bound number and set variables. Comprehension becomes the existence of a guarded set witness with its incidence equivalent to the translated formula. Under the graph laws, the translation agrees with satisfaction by induction on terms and formulas. Conversely, the graph laws recover genuine operations by unique choice, and the same equivalence decodes every transferred schema instance. Finite conjunctions and universal parameter closure have their usual semantics, which gives the reification equivalences in both directions.

Start with Theorem 1 and a tuple realizing these low laws. At each new level, send the tuple along the elementary embedding into $H$. Neither the later matching nor the addition of a new relation changes any low law. Choose one such finite stage $A_{r}$ of depth $r + 2$ for each $r \in \mathbb{N}$ together with its tuple. Take their ultraproduct over a nonprincipal ultrafilter on $\mathbb{N}$, filling relations beyond a stage’s depth arbitrarily. For a fixed base axiom instance there is a finite bound on its depth. It therefore holds on a cofinite set of stages, as does each first finite-set instance. Łoś’s theorem proves them on a single nonempty carrier. For each of the five names take the class of the corresponding sequence of component witnesses. Every low law holds at every component for these names, hence in the ultraproduct for that same tuple. Decoding gives first powersets, fixed-container comprehension, the exact table, first PA and internal $Z_{2}$. This proves the all-level model assertion in Theorem 2. The argument asserts countability at the two-level checkpoint; the final endpoint requires nonemptiness.

# 5 The category constructions

We give the representation argument because the ordinary external category of functors alone would not establish the claims on the common carrier.

## 5.1 The internal category of category codes

Fixed-container comprehension applied to pair coding and existing graph fields constructs identities and composites for any specified codes. For an identity, represent the diagonal on each of the object and arrow containers. For a composite, represent the relation $\exists y (f(x, y) \land g(y, z))$ as a container of pairs with those endpoints. All second memberships in these formulas have named containers. Checking uniqueness, typing and preservation is the pointwise proof for functions followed by first record and second graph extensionality, so the resulting functor code is unique. The relation $\operatorname{Comp}_2$ is consequently total for composable arrows and associative wherever the composites in question are defined.

Every functor occurs in a table entry by composing with an identity. Conversely every table entry consists of functor codes. Recover the collection of functors by projecting table triples with a fixed table container. Decode domain and codomain from first records. Every category is a domain of its identity functor, so projecting these domains gives all category codes. The domain and codomain graphs are represented by formulas using the fixed functor container and record decoding. The identity graph can also be represented without quantifying a second-level container position: select a functor with both endpoints the given object and impose its left and right unit conditions on all appropriately typed functors using the fixed table. Testing these against the actual identity forces equality with the identity. Finally interchange the first two entries of each table triple to obtain the exact category composition graph. These six represented fields satisfy the category laws by the pointwise laws just proved. Their first-level record is a category code. Exactness of the object collection then makes that record a member of its own object container.

## 5.2 Represented cylinder functor categories

Choose distinct labels for the vertices and arrows of the finite linearly ordered categories $[n]$, $0\le n\le 3$. There are arbitrarily many labels because first extensionality and existence of every finite extension exclude a finite nonempty domain. Use first pairs for the product of each code with $[n]$. Its object and arrow labels are pairs whose components lie in the corresponding old containers or finite interval lists. The source, target, identity and composition maps use the component operations. The defining formulas reference only the existing graph containers, so fixed-container comprehension represents all the new graphs. Likewise it represents the face inclusions and the projection to $C$. Their exact graph laws reduce to the component laws, injectivity of pair labels and the unique interval arrow for $i \le j$.

Write $F_n$ for the represented functors $C\times[n]\to D$ (at $n=0$ read the functors $C\to D$). The exact table permits represented restriction along each face by precomposition. For $f, g \in F_{1}$ with matching endpoints, define their composite to be the 02 restriction of a functor in $F_2$ with edges $01=f$ and $12=g$. The existence and uniqueness needed for this rule use the following finite construction.

For a functor from a product with an interval, separate the object map into its slices at vertices and the arrow map into its slices at ordered pairs of vertices. A slice is a represented graph on the original object or arrow domain, since it is read against a fixed graph and the first pair labels. Conversely a finite list of such graphs can be assembled by the finite disjunction selecting the slice corresponding to the input interval label. The assembly is again represented. Given the two matching edges, the object slices agree at the common endpoint, and the old arrow slices agree there as well. The missing 02 image of an arrow $u : x \to y$ is the composite of the 12 image of $u$ with the 01 image of $1_{x}$. Here all arrow arguments designate their respective interval slices. Compatibility of endpoints makes this composite defined. The formula uses only the source and identity graphs of $C$, the given edge maps and the composition graph of $D$, so it is an exact represented slice. The formula for this value is forced by factoring $(u, 02)$ through the middle vertex.

For verification of the assembled functor, the equivalent expression for this same value is the 12 image of $1_{y}$ composed with the 01 image of $u$. To see this, write each elementary interval edge image as the composite of its vertical component at the target with its lower-vertex arrow image, or as the upper-vertex arrow image composed with its vertical component at the source. Both identities follow by applying the given functor to the two factorizations of the edge in the product. In particular the vertical components give the two naturality identities. Multiplying them and using associativity in $D$ gives naturality for their composite. For two product arrows $u : x \to y, v : y \to z$ and interval indices $i \le j \le k$, the value on $(u, ij)$ has the form $\eta_{ij}(y)F_{i}(u)$, where $\eta_{ii}$ is the identity. Then

$$
\bigl(\eta_{jk}(z)F_j(v)\bigr)\bigl(\eta_{ij}(y)F_i(u)\bigr)=\eta_{ik}(z)F_i(vu)
$$

by the naturality identity for $\eta_{ij}$, the functor law for $F_{i}$, and the definition of the long edge. This covers compositions with repeated indices too. Source, target and identities follow from the typing and vertex laws. Thus the assembled graph gives an exact represented filler, and uniqueness follows from the forced long edge and extensionality.

For the associativity comparison, take the filled faces 012, 123, and 013, with their common edges identified by the composable triple and the first chosen parenthesization. They cover all vertices and arrows of $[3]$. Their intersections are the edges 12, 01 and 13, in the respective pairwise orders $012/123, 012/013, 123/013$. The finite-slice assembly therefore gives exact maps. Compositions in the listed faces are preserved, and the one remaining nondegenerate triangle 023 is preserved by the calculation

$$
\eta_{23}(z)\eta_{02}(z) = \eta_{23}(z)(\eta_{12}(z)\eta_{01}(z)) = \eta_{13}(z)\eta_{01}(z) = \eta_{03}(z).
$$

Together with the same arrow factorization and naturality equation, this establishes preservation on the missing face, including its mixed product arrows. Restricting to 023 now compares the other parenthesization, and the uniqueness of the $[2]$ filler identifies the resulting 03 edges. For left and right units, precompose the given edge with the two monotone maps $[2]\to[1]$ that repeat one endpoint. This produces the appropriate triangle with identity edge given by projection, and its long edge is the given edge.

Finally use the fixed functor container to represent each $F_{n}$ by its endpoint fields. The exact table represents the source and target restrictions, and the projection gives the identity graph. The composition graph is represented by an existential over the fixed $F_{2}$ container with the three face restrictions tested against the fixed table. The filler arguments give the category laws for precisely those arrows. In this construction all maps being asserted are represented by graphs. The theorem gives the cylinder model for these functor categories and makes no assertion of an evaluation graph.

# 6 Membership-only reference theory and deduction

Let $R$ consist of the universal closures of the base axioms from Section 1, first finite-set sentences for each finite list of variables, and the existential closures of finite conjunctions from the reified family of Section 4. The universal closures of comprehension, uniformity and induction instances quantify all literal parameter positions. If a representative variable is introduced, it is chosen fresh. In the new existential sentences, one tuple of five names is shared across the conjunction, and any remaining free unary variable of the syntax presentation is existentially closed as well. The empty conjunction is truth. The model of Theorem 2 satisfies all of $R$: interpret the shared names by the arithmetic tuple of the model, and use the satisfaction equivalences for each conjunct. The same tuple works across all finite conjunctions. By first-order compactness, the finite-conjunction presentation is equisatisfiable with the presentation using named constants and all the reified laws at once. The soundness proof uses only the direct implication from the constructed model to $R$-satisfaction.

The calculus works with finite lists of formulas as hypotheses and a free-variable set. It admits a hypothesis or any sentence of $R$, implication introduction and elimination, elimination of falsity and classical reductio. Universal introduction adds a fresh variable outside the free-variable set of the hypotheses and binds it; elimination substitutes a variable for that bound variable. An unused fresh variable can be discharged from a derivation, including when the outer free-variable set is empty. Equality rules are reflexivity and substitution into a formula with one designated variable. These rules specify the derivability predicate used for the endpoint.

Soundness follows by induction on a derivation, with the assertion that every valuation satisfying the hypotheses realizes the conclusion. Hypotheses and theory axioms are immediate from their satisfaction. Implication introduction extends the satisfied list by its antecedent, and elimination uses the two induction hypotheses. Falsity elimination is vacuous and reductio uses classical truth. Universal introduction applies the induction hypothesis to each extension of the valuation by a value for the fresh variable. Universal elimination uses the value of the substituting variable. Discharge of an unused variable extends the valuation by any element of the nonempty domain and leaves hypothesis and conclusion values unchanged. Equality substitution gives the same extended valuation because the two terms have equal values. A closed derivation of falsity would then make falsity true in the model of $R$, a contradiction. This proves Theorem 3. The consistency assertion is about this explicit calculus in the classical metatheory used for the construction. The formal endpoint is a nonderivability statement, with no arithmetized consistency implication as a separate endpoint.

# 7 Formal correspondence and verification

The companion development [7] provides a second presentation of the argument. The following map identifies where the definitions, constructions and semantic equivalences are checked in the companion development. Module names below are relative to `MLEST`.

- `Specification` defines first-order lexical syntax, adjacent-level axioms and first-language induction. `CompositionArithmetic` defines the exact graph and arithmetic targets. Their executable copies are the same as in the verified expanded submission.
- `FiniteUniversalSeed`, `FirstFiniteArithmetic`, and `FirstPASeedArrays` implement the seed and its arithmetic. `EnlargementWithRange`, `GroundStageChain`, `GroundReservoirMatching`, `GroundArrays`, and `GroundArithmeticComprehension` implement the elementary extension, reservations and ground arithmetic arguments.
- The auxiliary ultrapower is implemented in `OrderedCylinder` and `FiniteSupportShift`. Countable reduction and named tuple transfer are in `CountableAuxiliaryShift` and `NamedStageShift`.
- `AuxiliaryAssignment`, `AuxiliarySeparation`, `AuxiliaryUC`, `AuxiliaryUniformity`, `AuxiliaryCompositionTable` and `ArithmeticGraphExtractionCore` certify the frame readings.
- `FinalArithmetic` and `FinalZ2` verify the reification and decoding of the operations and arithmetic schemes. `NamedPreservation` proves higher-stage transfer and the named ultraproduct. `FinalExpandedModelCore` connects the two-level and all-level constructions.
- The category of categories is in `InternalCategoryOfCategories`. The final cylinder construction is in `InternalCylinderTripleFiller`. The resulting category assertion appears in `FinalExpandedModel`. `FinalExpandedSoundnessCore` specifies the theory and calculus, proves soundness and derives nonderivability.

The development uses Lean [5] and Mathlib [6]. The four endpoint constants in the namespace `MLEST.Reference.FinalExpanded` are `two_level_exists`, `expanded_model_exists`, `expanded_model_with_categories`, and `expanded_reference_consistent`. They were built with Lean 4.36.0 and the pinned Mathlib manifest. The final trust-zero axiom reports list only propositional extensionality, classical choice and quotient soundness. Paranoid replay and the con-leche, con-ron, NanoDa and lean4lean checks accepted the checked proof exports. A separately compiled statement fixture for `expanded_model_exists` passed the sandboxed Comparator with the same pinned toolchain in GitHub Actions run 47240197435, attempt 1. The comparator scope is that model-existence theorem. The other endpoints have the build and replay evidence just described. The local semantic evidence procedure also reported success. It covers syntax, fidelity, schemas, simultaneous model construction, induction, dependencies and soundness. Independent semantic certification of those seven audit groups remains open.

To reproduce the endpoint build and axiom reports, run the following with the pinned toolchain.

```bash
lake build MLEST.FinalExpandedSoundness
lake env lean --trust=0 AuditExpandedComplete.lean
```

The companion source includes the kernel replay, semantic evidence and export check scripts and the sandboxed Comparator fixture.

# 8 Discussion and Conclusion

The construction presented in this paper provides an alternative approach to the set-theoretic foundations of large category theory. Its distinguishing feature is the coexistence of multiple extensional membership relations on a single universe of objects, with comprehension proceeding between successive membership levels. For example, the formula $x\notin_2 x$ lies outside fixed-container comprehension because its second-level container position is a variable. The self-objecthood assertion concerns the second-level object container of the category record.

The results establish the simultaneous existence of a common universal object, first PA, internal $Z_2$ over represented subsets, an exact global composition table for represented functors, and the coded categories of Theorem 2.

McLarty's obstruction [10] concerns cartesian closedness in NF under his conditions on the coding of functions. Feferman [11] notes that the argument also applies to his enriched system $\mathrm{NFU}_P$. In the present construction, an internal functor category supplies represented functors, cylinder transformations and their category operations. An exponential would require a categorical product and a represented evaluation morphism satisfying the exponential universal property for the specified morphisms. These further claims remain open here.

The results leave open whether evaluation, currying, canonical quotient projections and indexed products can be represented at higher membership levels with the required universal properties. Another question is whether a suitably specified category of hereditarily uniform sets forms an elementary topos, and whether such a result can coexist with the global category constructions in a single model. These questions concern extensions of the present axiom system or additional consequences of it. The theorem claims in this paper are the coded constructions stated above.

# 9 Declaration of AI assistance
OpenAI ChatGPT, acting through Codex, assisted with repairs and mechanical verification of the accompanying Lean development and drafted and typeset this manuscript from the formal source and verification records. The named author is responsible for reviewing the mathematical exposition and any submission.

# 10 References
1. C. C. Chang and H. J. Keisler. *Model Theory*. Third edition. North-Holland, Amsterdam, 1990.
2. J. Łoś. Quelques remarques, théorèmes et problèmes sur les classes définissables d’algèbres. In *Mathematical Interpretation of Formal Systems*, pp. 98–113. North-Holland, Amsterdam, 1955.
3. S. Mac Lane. *Categories for the Working Mathematician*. Second edition. Springer, New York, 1998.
4. S. G. Simpson. *Subsystems of Second Order Arithmetic*. Second edition. Cambridge University Press, Cambridge, 2009.
5. L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction — CADE 28*, LNCS 12699, pp. 625–635. Springer, 2021.
6. The mathlib Community. The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs*, pp. 367–381. ACM, 2020.
7. Z. Al-Johar. Expanded MLEST. Companion Lean 4 development and verification artifacts, 2026.
8. S. Feferman. Foundations of unlimited category theory: What remains to be done. *The Review of Symbolic Logic*, 6(1):6–15, 2013. doi:10.1017/S1755020312000111.
9. M. Ernst. The prospects of unlimited category theory: Doing what remains to be done. *The Review of Symbolic Logic*, 8(2):306–327, 2015. doi:10.1017/S1755020314000495.
10. C. McLarty. Failure of Cartesian closedness in NF. *The Journal of Symbolic Logic*, 57(2):555–556, 1992. doi:10.2307/2275291.
11. S. Feferman. Enriched stratified systems for the foundations of category theory. In G. Sommaruga (ed.), *Foundational Theories of Classical and Constructive Mathematics*, pp. 127–143. Springer, Dordrecht, 2011.
