# An F-Topos and the Category of Categories

Zuhair Al-Johar[^1] · December 8, 2026

## Abstract

Membership-raised elementary set theory separates the membership used for internal category codes from the sethood of an interpreted stratified structure. We construct an F-topos in one countable model of the first two membership levels. Its objects and arrows satisfy the elementary theory of the category of sets, with choice, and the category contains the exact set of all interpreted sets. Every hereditarily uniform set injects into that object by a represented map, and the represented size comparison rules out every reverse injection. The same model contains the ambient category of all grade-two category codes, including its own code. We establish the full embedding of categories internal to the F-topos into that ambient category, the cartesian closure of the internal category of categories, and the size obstruction to a uniformly represented category of all its sets or all its internal categories. The model uses the finite-target, countable-colour Erdős–Rado partition relation. The two-level theorem and its verification records name this combinatorial premise explicitly.

<a id="sec:intro"></a>

## 1. Adherence and the two levels of size

Set–category adherence concerns how far the collections, functions and categories of a foundation can be handled within its own set calculus. An object collection alone gives little adherence if the source, target, composition and evaluation maps cannot be represented in the same calculus. These maps matter as soon as a category is used as the domain or codomain of another construction.

In ZFC, a category is small when its objects and arrows form sets. The category of all sets has a proper class of objects. A set of all small categories would yield a set of all sets by taking the object sets of the discrete categories. Separation then gives the Russell contradiction. A universe supplies a relative notion of smallness, but collecting all objects small relative to it takes place at a larger size. Feferman’s programme asks how far one can develop ordinary category theory while retaining the large categories that those constructions bring into view [2](#ref-feferman2013), [3](#ref-feferman2011).

Here two set calculi act on one carrier. The ambient membership levels give an exact category of grade-two categories. Inside the same model, a selected class of sets and maps forms an ordinary F-topos $\mathcal T$. Hereditarily uniform sets provide a precise size benchmark. The F-topos admits a set strictly above every such size, and no object of the F-topos bounds all its objects. The first comparison supplies categories internal to $\mathcal T$ with large object sets. The second determines which total collections can be represented there. Section [14](#sec:set-category-adherence) compares these forms of adherence with the stratified pseudo-elephant.

### 1.1 Membership-raised elementary set theory

Write $A$ for the nonempty carrier, $x\in_i a$ for membership at grade $i$, and $E_i(a)=\{x\in A:x\in_i a\}$ for its external extension. Write $a\subseteq_i b$ for containment of those extensions. The language $L_{<n}$ has equality and the memberships of positive index below $n$. At each grade $n\geq2$, comprehension gives an exact $n$-representative of each unary $L_{<n}$ predicate with parameters. Extensionality holds at every grade. A label is uniform at $n$ when its extensions at $n-1$ and $n$ agree. Adjacent uniformity applies to an $L_{<n}$ predicate whose parameters are uniform at $n$. If its $n$-representative does not contain itself at that grade, it is uniform there. The following principles augment this theory.

UV  
A universal label at grade $n-1$ is uniform at $n$.

UP  
For each uniform $a$, there is a uniform label whose $(n-1)$-members are exactly the $x\subseteq_{n-1}a$.

UC  
A label all of whose $n$-members are uniform at $n$ is itself uniform at $n$.

First-language induction applies to $L_{<2}$ predicates with parameters. Its natural labels are the first ordinals that are zero or a successor and whose first members are also zero or successors. A first ordinal is first-transitive, has transitive, self-free first members linearly ordered by $\in_1$, and each represented nonempty first subset has a least member. The first successor of $a$ has extension $E_1(a)\cup\{a\}$. We write $\mathrm{MLEST}_{\mathrm{UC}}$ for the membership theory with the indicated uniformity principles. The construction in this article supplies its first two levels, with the first finite sets, first powers, arithmetic, fixed-container comprehension, represented choice and exact composition table specified below.

A first power of $a$ has first extension the labels $x\subseteq_1 a$. First finite sets give the usual first pair 

$$
\langle x,y\rangle_1
       =\bigl\{\{x\}_1,\{x,y\}_1\bigr\}_1 .
$$

 The intersection of the extensions of its members is $\{x\}$, and their union is $\{x,y\}$. Thus equality of pairs gives equality of both coordinates, also when $x=y$. First tuples are fixed nestings of first pairs.

Fixed-container comprehension at grade two allows first-language atoms and $x\in_2 a$ with a literal parameter $a$ in the right-hand position. Boolean connectives and quantifiers are allowed. A represented map $a\to b$ is a label whose second extension consists exactly of first pairs assigning a unique point of $E_2(b)$ to each point of $E_2(a)$. Identities and composites are represented by testing, respectively, equality and existence of a shared intermediate point in the fixed input graphs. Second extensionality makes each resulting graph unique. Represented choice selects a represented functional subrelation of any represented relation of pairs, defined on its entire source domain. A represented injection is a represented map that is injective on points.

At these two levels a label $a$ is hereditarily uniform, or HU, if it is a first member of a first-transitive label $t$ all of whose first members are uniform. Here first transitivity says $z\in_1 x\in_1 t\Rightarrow z\in_1 t$. It follows that $a$ and all points of $E_1(a)=E_2(a)$ are HU. A label $S$ is strictly above the HU sizes if each HU $a$ admits a represented injection $a\to S$ and no represented injection $S\to a$ exists. The comparison is in the represented maps of the model, whose carrier will be countable externally.

<a id="sec:statement"></a>

### 1.2 The result

Let $\Delta$ be the initial ordinal of $(\beth_\omega)^+$. The partition hypothesis says that, for each finite arity and each countable colouring of increasing tuples from $\Delta$, homogeneous increasing sequences exist of each finite length. The ordinary finite-arity Erdős–Rado theorem gives this hypothesis in ZFC [1](#ref-erdosrado). The Lean endpoint takes the hypothesis as an explicit argument.

<div id="thm:main" class="theorem">

**Theorem 1.1** (F-topos on the grade-two carrier). *Under the partition hypothesis there is a countable two-level model with the following properties on one ambient carrier.*

1.  *A specified subdomain $W\subseteq A$ carries an interpreted set and urelement structure $\mathcal W$, with extensionality for sets, a type-level pair, and stratified comprehension. The F-naming construction yields a category $\mathcal T$ of admitted sets and all exact represented maps between them. It satisfies ETCS with choice.*

2.  *The interpreted universal set $V_*$ and the exact set $S_*$ of all interpreted sets exist in $\mathcal W$. The label $S_*$ is the interpreted power of $V_*$ and is an object of $\mathcal T$. The singleton of $V_*$ lies in $\mathcal T$, and $V_*$ lies outside it. The object $S_*$ is strictly above all HU sizes. For every $\mathcal T$-object, there is another admitting a represented injection from it and admitting no reverse represented injection.*

3.  *The ambient category $\operatorname{Cat}_2$ of grade-two categories and functors is represented and contains its own record. The category $\operatorname{Cat}(\mathcal T)$ of internal categories in $\mathcal T$ embeds fully faithfully into $\operatorname{Cat}_2$ by the grade-two record encoding. It is cartesian closed, with represented internal evaluation. In particular, the discrete category on $S_*$ is internal to $\mathcal T$.*

</div>

The ETCS assertion comprises finite limits, ordinary exponentials, a subobject classifier, well-pointedness with $0\ne1$, a natural numbers object, and split epimorphisms. The proof builds a first membership by relabelling an ordinary rank, chooses a diagram of reservoirs and shifts its index, and reads the first two memberships from that diagram. Inside a protected part of the model, a numbered sequence of first powers yields the naming operation. Represented graphs on the admitted sets then give the categorical structures.

<a id="sec:ambient-cat-two"></a>

## 2. The ambient category of categories

For a label $a$, write $E_i(a)=\{x:x\in_i a\}$ in the metatheory. First finite sets and first extensionality give the first Kuratowski pair $[x,y]=\{\{x\}_1,\{x,y\}_1\}_1$ and hence first tuples. The second members of a grade-two map $a\to b$ are pair codes with first coordinate in $E_2(a)$ and second coordinate in $E_2(b)$. Each input has exactly one output. A grade-two category record has fields $(O,M,s,t,e,k)$. Its objects and arrows are the second members of $O$ and $M$. The fields $s,t,e$ give exact maps for the two endpoints and the identity. The second members of $k$ are the triples $[g,f,h]$ for composable $g,f$ and their composite $h=g\circ f$. A functor record has its two endpoint category records and its exact maps on objects and arrows. It preserves endpoints, identities, and composition.

The two-level theory supplies a fixed label $\Gamma$ whose second extension consists exactly of triples $[f,g,h]$ in which $f,g$ are valid composable functors and $h=g\circ f$. Fixed-container comprehension permits arithmetic of first records and tests of the form $z\in_2\Gamma$, in which the right-hand argument is a fixed parameter. In particular the table can be tested on varying triples without varying the right-hand argument. It is a hypothesis of the categorical construction and a conclusion of the model construction.

##### Exact object and arrow collections.

A label $f$ is a valid functor exactly when $[f,g,h]\in_2\Gamma$ for some $g,h$. The forward implication uses the identity functor of the codomain. Such an identity exists because the diagonal graphs on the two fixed object and arrow sets are obtained by fixed-container comprehension. The reverse implication follows from exactness of the table. First triple coding and a test in $\Gamma$ therefore give one grade-two container of all valid functor labels. A label $a$ is a valid category exactly when it is the decoded source of a functor in this container. A valid $a$ is the source of its identity functor, and the source of every valid functor is a category. The second container consequently collects exactly the category labels. Both tests lie in the fixed-container language.

##### The structure graphs and their laws.

Decode the source and target of every valid functor using its first record. Reorder the first two coordinates of the triples in $\Gamma$ to obtain the composition field in the convention $[g,f,h]$. For the identity field, test whether $i$ is a valid endofunctor of $a$ and acts as a unit in every table triple in which it occurs as one of the inputs. The endofunctor condition uses the fixed functor container and first record decoding. The unit condition quantifies over labels but tests the fixed $\Gamma$. The usual identity passes this test. Applying the test with the actual identity of $a$ shows that any endofunctor that passes equals that identity. Thus the identity field is exact as well. Each of these four fields is given by fixed-container comprehension. First extensionality makes record decoding unique. For a composable pair the composite is obtained by composing the two object graphs and the two arrow graphs. These relational compositions are represented, since their input graphs are fixed. They preserve the functor equations by substitution. Exact graph extensionality makes the composite unique. The diagonal graphs give the units, and composing three graphs in either order gives the same pairs, because both readings quantify over the same two intermediate values. These facts establish the category laws on the six fields.

Let $c_2$ be the first record of those fields. Since its laws have just been proved, it belongs to the object collection. This is the exact ambient $\mathrm{Cat}_2$, with its own record as an object. It has all valid grade-two category records and all their valid functors. The proof is the theorem `internal_cat`. Its hypotheses are first and second extensionality, first finite sets, fixed-container comprehension, and the exact table, all fields of the `TwoLevelTheory` in the model used for the F-topos. Thus this coexistence already holds at the two-level endpoint.

##### Ambient functor categories.

Given fixed category records $C,D$, their represented functors are selected by testing their endpoints in the fixed functor container. To collect transformations, form the category $C\times[1]$, where $[1]$ has one nonidentity arrow $0\to1$. The product fields use first pairs and the fixed graph fields of the two factors. A functor $C\times[1]\to D$ gives the two endpoint functors and a component at $x$ from the arrow $(1_x,0\to1)$. Applying the functor to the two factorizations of $(f,0\to1)$ yields the naturality square for each $f:x\to y$. Conversely, given the endpoint functors and an exact represented graph of components satisfying those squares, use the endpoint functors on the two constant levels and use either composite in the naturality square on a crossing arrow. The equations for identities and composites then follow from the endpoint functor laws and naturality. The graphs in this construction use fixed input graphs, so every such family yields an exact cylinder functor, uniquely determined by its endpoints and components.

The source and target of a cylinder are represented by composing with the two fixed inclusions $C\to C\times[1]$ and reading the result in $\Gamma$. The identity transformation is obtained using the fixed projection to $C$. For two composable cylinders use the two adjacent edges of $[2]$. Their endpoint functors and components prescribe the composite components on the long edge. The construction just given defines the functor on all three edges, and functoriality across the two consecutive edges holds by the definition of the composite components. The existence of this filler and the three restrictions are expressible using the fixed functor container and tests in $\Gamma$. Hence they give a represented composition field. Uniqueness of the edge data reduces the units and associativity to the corresponding laws in $D$. The resulting category $[C,D]_2$ is again an object of $\mathrm{Cat}_2$. The checked theorem `internal_functor_categories_of_table` proves exactness of its functor and cylinder collections and all of these structure graphs. A grade-two graph for the global assignment $(C,D)\mapsto[C,D]_2$ would be an additional result.

A general grade-two evaluator with the ordinary exponential property is impossible. Let $V$ be the ambient universal set and let $2$ have two distinct points, false and true. Every represented subset of $V$ has an exact characteristic graph. Suppose a label $P$ and a fixed grade-two evaluation graph on $P\times V$ read every such characteristic graph at some parameter $p\in_2 P$. Write $R(y,x)$ for the test that the evaluator is true at $(y,x)$, which uses only the fixed evaluation graph and first pair codes. Fixed-container comprehension gives the represented subset of $V$ defined by $\neg R(x,x)$. A parameter $p\in_2 P$ naming its characteristic function satisfies $R(p,p)$ if and only if $\neg R(p,p)$. Applying this argument to the discrete categories on $V$ and $2$ gives the obstruction to arbitrary ambient grade-two exponential evaluation. The existence of the ambient functor category only requires the cylinder construction above.

<a id="sec:ambient-feferman"></a>

### 2.1 The unlimited Feferman results

The established unlimited development adds all finite membership grades and their fixed-container comprehension and represented choice schemes. It treats grade-two categories on the unlimited model’s carrier and their finite-grade reinterpretations on that carrier. The following are the relevant conclusions of that development, with the grade bounds understood relative to its chosen operational grade view.

- *Yoneda.* For a represented category $C$, object $c$, and represented presheaf $P$, evaluating a represented transformation out of $C(-,c)$ at $1_c$ gives a bijection with the original fiber $P(c)$. Its inverse takes $p$ to the family $u:a\to c\mapsto P(u)(p)$. Naturality at $u$ verifies the inverse equations. The representable has grade-three graphs, and grade $k$ for the presheaf data gives grade $k+1$ for the component graph associated to each point $p$.

- *Freyd.* The represented adjoint functor theorem uses a represented local-smallness bound, represented solution families with a specified reservoir, and existence and preservation of the specified small limits. The generating limits are represented small products and binary equalizers, with the usual reduction of a diagram limit to the equalizer between two maps of products. A solution-family product gives a weakly initial comma object $p$. Let $e:z\to p$ equalize its represented endomorphisms against the identity. A map $t:p\to z$ obtained by weak initiality has $et$ an endomorphism of $p$, so $ete=e$ and monicity gives $te=1_z$. This makes $z$ weakly initial. If $k:q\to z$ equalizes two outgoing maps, choose $s:p\to q$. Then $ekse=e$ and monicity yields $kse=1_z$, forcing the two outgoing maps to agree. Thus $z$ is initial. Represented choice collects the resulting universal arrows. Their unique-factorization equations give the left adjoint and natural hom correspondence, with the object, arrow, unit, and hom-relation graphs at operational grade four.

- *Kan extensions.* For pointwise left Kan extensions, the hypothesis supplies the requisite represented comma-diagram colimits at every grade $r$ on a common tail. Each chosen colimit gives the object, arrow, and unit graphs at grade $r+2$. Higher-stage universal properties produce the comparison maps. Testing on the canonical cocone legs proves the comparisons compose and that readout on represented transformations commutes with them. Every finite-grade competing transformation is covered at a sufficiently late stage. The external directed-system comparison realizes the corresponding representation-bounded universal property, with the naturality supplied by the same uniqueness equations. The right-handed result uses the dual limit hypothesis and represented opposites.

These results address Feferman’s programme by separating representation of structural collections, representation of the maps that read them, and the existence and preservation hypotheses of their universal properties [2](#ref-feferman2013). The results on represented structures, functor categories, arithmetic, indexed products, and quotients form part of that membership-raised programme. The present F-topos and ambient $\mathrm{Cat}_2$ coexist under the verified two-level theorem. Extending this particular F-interpretation to a model of the full unlimited package is a separate preservation problem. Neither the ordinary ETCS proof nor the proof of ambient self-objecthood requires a solution to it.

<a id="sec:ground"></a>

## 3. The ground membership and its protected ranks

We first construct the common first-membership ground for the Erdős–Rado argument. Ordinary membership and rank in the metatheory are written $\in$ and $\rho$. We write $[a]_1=\{x:m_1(x,a)\}$ for a first extension and $a\subseteq_1 b$ for $[a]_1\subseteq[b]_1$. Kuratowski pairs for $m_1$ are built from its exact singleton and doubleton labels. When referring to ordinary Kuratowski pairs we write $\langle x,y\rangle_{\mathrm K}$.

### 3.1 An extensional bounded-rank ground

Let $\kappa$ be an infinite cardinal, let $\beta$ be the initial ordinal of $\kappa^+$, and take $A=V_\beta$ as the ground carrier. The sequence $c_n=\omega+n$ consists of ordinary von Neumann ordinals in $A$. Define $b$ on ordinary sets by 

$$
b(c_n)=c_{n+1},\qquad b(s)=s\quad\text{if }s\notin\{c_n:n<\omega\}.
$$

 The map restricts to a bijection from $A$ onto $A\setminus\{c_0\}$. Its rank satisfies $\rho(s)\leq \rho(b(s))\leq \rho(s)+1$. Define $m_1$ on $A$ by 

$$
m_1(x,c_0)\quad\text{for every }x\in A,\qquad
 m_1(x,b(s))\ \Longleftrightarrow\ x\in s\quad(s\in A).
$$

 All nonexceptional extensions satisfy strict rank descent along membership. In particular, $c_0$ is the only self-member. Two nonexceptional labels with equal first extensions are $b(s)$ and $b(t)$ for ordinary sets with equal members, so $s=t$ and the labels coincide. The first extension of any nonexceptional label omits that label, whereas $[c_0]_1=A$. This proves first extensionality.

If $X\subseteq A$ and $|X|\leq\kappa$, then 

$$
\rho(X)=\sup_{x\in X}(\rho(x)+1)<\beta.
$$

 Indeed, the successor initial ordinal $\beta$ has cofinality $\kappa^+$. A cofinal family of at most $\kappa$ ordinals below $\beta$ would express $\beta$ as the union of at most $\kappa$ sets of cardinal at most $\kappa$, which is impossible. Thus $b(X)$ is a label in $A$ and 

<a id="eq:ground-representations"></a>

$$
_1=X\qquad
 (X\subseteq A,\ |X|\leq\kappa).
\tag{1}
$$

 The rank already proved for $X$, together with the explicit rule for $b$, justifies the membership $b(X)\in A$. The same observation covers any ordinary $X\subseteq A$ known to have rank below $\beta$. It supplies first finite sets, including all first pair labels. A first pair is the first doubleton of the first singleton of $x$ and the first doubleton of $x,y$. Its coordinates are unique. The common point of all its first members is $x$, and the points that occur in any of its first members are exactly $x$ and $y$. These tests determine $y$, including the case where the latter collection contains $x$ alone. First extensionality also makes the pair label unique for its given coordinates.

There is an exact first power for every label. The first power of $c_0$ is $c_0$. For $a=b(s)$ take 

$$
p=b\bigl(\{b(t):t\subseteq s\}\bigr).
$$

 The inner set has rank at most $\rho(s)+2<\beta$, so this label exists. A first subset of $a$ cannot equal $c_0$, since $m_1(a,a)$ fails. Writing it as $b(t)$ identifies its first-subset condition with $t\subseteq s$. Consequently the points of $p$ are precisely all first subset labels of $a$.

The standard finite ordinals already satisfy $[n]_1=\{0,\ldots,n-1\}$ because the relabeling fixes each finite ordinal. The ground number label is $N=b(\omega)$, with first extension the standard finite ordinals. To see that the native first-language natural objects are exactly these numerals, use the following form of the natural-object test. The object is transitive, its members are transitive and irreflexive, they are linearly ordered by first membership, and every represented nonempty first subset has a first-minimal element. The object and each of its members must also be either empty or a first successor, where a first successor of $d$ has extension $[d]_1\cup\{d\}$. Each finite ordinal passes these tests by the usual finite ordinal order. A first member of a natural object inherits the tests. Transitivity puts its members into the larger object’s extension, so the order, irreflexivity and minimal-element conditions restrict to it, and the empty-or-successor test for it comes from the larger object. A natural object cannot be $c_0$, since its extension would then contain the self-member $c_0$. If it is a first successor of $d$, then $d$ is a natural object of strictly lower ordinary rank. Well-founded induction on ordinary rank now gives a finite ordinal at every step, using first extensionality to identify the successors. It follows that first-language induction holds in the ground. The exact first graph of the successor on $N$ exists by [(1)](#eq:ground-representations), since its pair extension is countable. The standard addition and multiplication graphs have countable triple extensions as well. The first natural numbers recursion property on $N$ follows by ordinary recursion on these finite ordinals. Given a point and an exact first endomap of a first extension, the recursively defined sequence has a countable exact graph, which [(1)](#eq:ground-representations) represents. The point and successor equations determine every row of that graph.

### 3.2 Pure rank labels and their numbered histories

For each ordinary set $s$ define its pure code by well-founded recursion, 

$$
\chi(s)=b\bigl(\{\chi(t):t\in s\}\bigr).
$$

 The code is never $c_0$, and its exact first members are $\{\chi(t):t\in s\}$. It is injective. In fact, if $\chi(s)=\chi(u)$, equality of the first extensions gives equality of the images of the members. Induction on $s$ identifies each $t\in s$ with any ordinary $v$ such that $\chi(t)=\chi(v)$. Applying this to the two image inclusions gives $s=u$.

Induction also shows $\rho(\chi(s))\leq 2\cdot\rho(s)+1$, with ordinal multiplication on the left. For a member $t\in s$, the bound for $\rho(\chi(t))+1$ is at most $2\cdot(\rho(t)+1)\leq 2\cdot\rho(s)$. The ordinary set of member codes has rank at most $2\cdot\rho(s)$, and $b$ adds at most one. Since $\beta$ is an infinite initial ordinal, this bound is below $\beta$ whenever $\rho(s)<\beta$. Thus the pure codes of all ordinary sets used below are labels in $A$.

The pure coding takes ordinary subsets to all first subsets of a pure label. Suppose $a\subseteq_1\chi(s)$. The exceptional label $c_0$ belongs to its own first extension and cannot be a member of $[\chi(s)]_1$. Thus $a=b(q)$ for some ordinary $q\in A$, and every member of $q$ is of the form $\chi(t)$ for $t\in s$. Taking $u=\{t\in s:\chi(t)\in q\}$ gives $a=\chi(u)$. Conversely every $u\subseteq s$ gives such a first subset. This proves 

$$
\chi(\mathcal P(s))\text{ is the exact first power of }\chi(s).
$$

 It also shows that, for any external predicate $Q$ on $A$, $\chi(\{t\in s:Q(\chi(t))\})$ represents $\{x:m_1(x,\chi(s))\text{ and }Q(x)\}$ in first membership. We will use this latter fact in the ground to verify individual bounded separation sentences before transferring them.

Write $R(\alpha)=\chi(V_\alpha)$ whenever $\alpha<\beta$. Its first points are in bijection with $V_\alpha$. It is first-transitive and has no first self-membership, by the exact member rule for $\chi$ and the corresponding facts about $V_\alpha$. If $\alpha$ is a limit ordinal then its first points are closed under $m_1$ Kuratowski pairing. To check this on labels, write the two points as $\chi(x),\chi(y)$ with $x,y\in V_\alpha$. The pure labels of $\{x\}$ and $\{x,y\}$ are the required first singleton and doubleton. The code of their ordinary doubleton is the first pair label and is still in $R(\alpha)$, because its ordinary rank is at most $\max(\rho(x),\rho(y))+2<\alpha$. First extensionality gives the same conclusion for any first pair witness with those coordinates.

Now let $\delta>\aleph_0$ be the cardinal in the Erdős–Rado hypothesis and write $\delta_0$ for its initial ordinal. Take $I$ to be the lexicographic ordered sum of $\omega$ copies of $\delta_0$. This is a well-order of cardinal $\delta$. Each index is in a specified finite block, a feature used in the subsequent shift argument. For $i\in I$ put 

$$
\xi_i=\operatorname{otp}\{j\in I:j<i\},\qquad
 \alpha_i=\delta_0+\omega\cdot(\xi_i+1),\qquad
 \lambda=\operatorname{init}(\delta^+).
$$

 Each $\alpha_i$ is a limit ordinal. These ordinals satisfy $\alpha_i+n<\alpha_i+\omega\leq\alpha_j$ for $i<j$ and $n<\omega$. The second inequality follows from $\xi_i+1\leq\xi_j$ and ordinal distributivity. Also $\alpha_i+\omega<\lambda$, since its cardinality is at most $\delta$ by the bounds $|\xi_i|\leq\delta$ and $\aleph_0\leq\delta$. Make the earlier choice of $\kappa$ by setting 

$$
\tau=\bigl(\max(\delta,|V_\lambda|)\bigr)^+,
 \qquad \kappa=2^\tau,
 \qquad \beta=\operatorname{init}(\kappa^+).
$$

 Then $\lambda<\beta$ and $\kappa^\tau=\kappa$, by $\tau\cdot\tau=\tau$. In particular $R(\lambda)$ and every rank label under discussion exist on the common carrier $V_\beta$.

Define $R_i=R(\alpha_i)$ and $P_i=R(\alpha_i+1)$. The label $P_i$ is the exact first power of $R_i$, and $m_1(R_i,R_j)$ and $m_1(P_i,R_j)$ hold when $i<j$. The first extensions of these two labels have the bounds 

$$
\delta\leq|[R_i]_1|\leq|[P_i]_1|<\tau.
$$

 Indeed, $V_{\alpha_i}$ contains the ordinary ordinals below $\delta_0$, and both ordinary ranks are below $\lambda$. The pure coding gives the corresponding bijections of first extensions. The shared seed includes $[R(\lambda)]_1$, which has cardinal $|V_\lambda|<\tau$, and the three arithmetic labels $N$, $0$ and the first successor graph. In particular, it contains every $R_i$ and $P_i$.

For each $i\in I$ take the actual first-coded graph $G_i$ of the numbered powers. An explicit ordinary source for it is 

$$
B_i=\{\langle n,V_{\alpha_i+n}\rangle_{\mathrm K}:n<\omega\},
 \qquad G_i=\chi(B_i).
$$

 Each pair has ordinary rank below $\alpha_i+\omega$, so $\rho(B_i)\leq\alpha_i+\omega<\lambda$ and $G_i$ belongs to the shared seed. The code $\chi$ fixes every finite ordinal by induction. It also carries the components of a Kuratowski pair to the corresponding first singleton and doubleton labels. Its exact-member rule and the uniqueness of pair coordinates therefore give the graph equation 

<a id="eq:ground-power-history"></a>

$$
\operatorname{Graph}_1(G_i,x,y)
 \quad\Longleftrightarrow\quad
 \exists n<\omega\ (x=n\ \land\ y=R(\alpha_i+n)).
\tag{2}
$$

 Here a first graph edge requires the first pair of its two coordinates to belong in first membership to the graph label. The value at zero is $R_i$. Each successor value is the exact first power of its predecessor, and values are ordered by first inclusion according to membership between their numeral indices. For every $j>i$, every value is a first member of $R_j$ and its first extension is contained in $[R_j]_1$. Each value is first self-free.

In particular, within any elementary stage containing $N$, $0$, $R_i$ and $R_j$ with $i<j$, there exists an exact first graph with these properties relative to that stage. This is elementarity applied to a finite first-language sentence. The sentence states that the graph has only first pairs, has domain exactly $[N]_1$, is total and single-valued there, has initial value $R_i$, takes first successors to exact first powers, respects first inclusion on increasing indices, and has values and their points in $R_j$ with every value first self-free. All the tests in this sentence quantify over first labels, and $\operatorname{Graph}_1$ expands into first pair witnesses and membership. The statement of the sentence therefore makes sense in later models with nonstandard numbers.

### 3.3 Two thresholds on the same elementary stages

The countable first language has the single relation $m_1$. Every seed of cardinal at most $\kappa$ is contained in an elementary substructure $H\preccurlyeq (A,m_1)$ of cardinal exactly $\kappa$ with the following properties: 

<a id="eq:ground-hull-closure"></a>

$$
\begin{aligned}
 &X\subseteq H,\quad |X|<\tau
   &&\Longrightarrow\quad [a]_1=X\text{ for some }a\in H,\\
 &a\in H,\quad |[a]_1|<\tau
   &&\Longrightarrow\quad [a]_1\subseteq H,\\
 &a\in H,\quad \tau\leq |[a]_1|
   &&\Longrightarrow\quad \tau\leq |[a]_1\cap H|.
 \end{aligned}
\tag{3}
$$

 We give the closure argument. For each $a\in A$ choose a $\tau$-indexed sequence sampling all of $[a]_1$ if it is nonempty of cardinal below $\tau$, and sampling $\tau$ distinct points if its cardinal is at least $\tau$. Use an arbitrary default value for the empty extension. Use the individual coordinate functions of these sequences as unary operations. Add a $\tau$-ary operation sending a sequence to the exact first representative of its range given by [(1)](#eq:ground-representations). Add the empty representative as a nullary operation. Finally choose a Skolem operation for every existential first-language formula, with default value where no witness exists. These operations are finite-arity and there are only countably many of them.

Enlarge the seed to cardinal $\kappa$ inside $A$. The closure is the range of evaluation of well-founded operation trees. Each leaf may have a seed label, and an operation node has one child for each input slot of that operation. A nullary operation has no children. Fix, for each operation, an injection of its slots into $\tau$. Each tree is determined by the labels on its node addresses in $\tau^{<\omega}$, recording one extra symbol at absent addresses. As $|\tau^{<\omega}|=\tau$ and there are at most $\kappa$ possible node labels, the trees number at most $\kappa^\tau=\kappa$. Evaluate them by well-founded recursion. The range contains the seed and is closed under the operations: choose one tree for each input and graft them at a new root carrying the operation. The resulting tree is well-founded, since any branch below the root enters one of the chosen trees. Thus the range has cardinal exactly $\kappa$. The Tarski–Vaught witness criterion gives elementarity from closure under the Skolem operations. The sampling operations prove the second and third statements of [(3)](#eq:ground-hull-closure). The range operation proves the first, since a nonempty set of cardinal less than $\tau$ is the range of some $\tau$-indexed sequence. The nullary operation handles the empty set.

The same $H$ satisfies [(3)](#eq:ground-hull-closure) with $\delta$ in place of $\tau$. The first two implications follow from $\delta\leq\tau$. For the third, if the ambient extension has size at least $\tau$, the bound $\tau$ on its trace suffices. If its ambient size lies in $[\delta,\tau)$, the entire extension is in $H$, so the trace itself has size at least $\delta$. Thus the stage can be used with a $\delta$-small size mark while retaining its closure at $\tau$.

These stages can be chosen as a nested chain $H_i$ indexed by $I$, each containing the shared seed, with sufficient fresh labels on every ordered link. To see the freshness assertion, fix an already constructed stage $H$. If a first formula with parameters in $H$ defines an extension in $H$ having no first representative in $H$, its ambient solution set has cardinal greater than $\kappa$. Otherwise [(1)](#eq:ground-representations) would represent the ambient solution set, and elementarity would reflect the first-order existence of such a representative to $H$. Removing $H$ from the ambient solution set therefore leaves at least $\kappa$ witnesses. For each of the at most $\kappa$ formulas of this kind, select $\kappa$ such witnesses. Select also $\kappa$ arbitrary labels outside $H$, possible because $|V_\beta|>\kappa$. The union of these witnesses with $H$ is a link seed of cardinal at most $\kappa$. At index $i$, apply [(3)](#eq:ground-hull-closure) to the shared seed together with all link seeds of stages indexed below $i$. This union still has cardinal at most $\kappa$ because $|I|=\delta$. Well-founded recursion constructs every stage. For $i<j$ the inclusion $H_i\subseteq H_j$ is elementary since both are elementary in the same ground. The construction gives at least $\kappa$ new labels in $H_j$ and at least $\kappa$ new solutions there for each relevant first definition over $H_i$.

There are two consequences of the higher closure that will be used with the ground reservoirs. First, since $R_i$ and $P_i$ belong to $H_i$ and have ambient extensions of size below $\tau$, their entire ambient first extensions are already in $H_i$. The first-subset test for parameters in any one stage agrees with the ambient test by elementarity. Hence $P_i$ is the exact first power in that stage, and the extension of $P_i$ agrees with its ambient extension. Similarly, every subset of $[R_i]_1$ has an exact first representative already in $H_i$. If its representing label exists anywhere in $A$, first extensionality identifies it with that representative in $H_i$.

Second, suppose the assignment for a link $i<j$ sends $a\in H_j$ to a reservoir subset $X\subseteq H_i$ supported on $[R_i]_1$. Let $q\in H_i$ be its exact first representative. The assignment reserves $[q]_1\cap H_i=X$ for the old label $q$, and its injectivity forces $a=q$ as a label of $H_j$. In symbols, 

<a id="eq:ground-reservation"></a>

$$
b_{ij}(a)\subseteq [R_i]_1
 \quad\Longrightarrow\quad
 \exists q\in H_i\ (a=q\ \land\ [q]_1=b_{ij}(a)).
\tag{4}
$$

 This argument uses protection at $\tau$ for bounded supports. The $\delta$-mark still detects that the complete first-power extensions $[P_i]_1$ have cardinal at least $\delta$ in the ground. The existence of the reservoirs, the assignment with reservation, and the composition tables for the links are the next part of the construction.

<a id="sec:reservoir"></a>

## 4. Reservoirs and cross-stage assignments

The ground has nested elementary hulls $H_i$ of cardinality $\kappa$ along its well-ordered index $I$. The hulls are closed at $\tau$, while the auxiliary mark for smallness refers to $\delta=|I|$. In this section $E_i(a)=\{x\in H_i:x\in_1 a\}$ denotes the extension of a label $a\in H_i$ at the ground stage $i$.

Use the two-sorted structure $(H_i,\mathcal P(H_i);\in_1,\varepsilon)$ with point-to-subset incidence $\varepsilon$. Choose an elementary substructure retaining every point, and write $\mathcal R_i$ for its subset sort. One may specify at most $\kappa$ subsets in advance. Retain all first-definable subsets of $H_i$, of which there are at most $\kappa$ by countable syntax and finite parameter lists. Also retain $\kappa$ nondefinable subsets. Cantor’s theorem ensures that removing the definable subsets from $\mathcal P(H_i)$ leaves $2^\kappa$ choices. The elementary substructure can be obtained by iteratively adjoining witnesses to all existential formulas over the current sets of parameters. Each step adds at most $\kappa$ points or subsets. The union over $\omega$ is elementary by Tarski–Vaught and has subset sort of cardinality $\kappa$.

Given a first-order query on the points with parameters from the reservoir structure, its extension is a subset in the full two-sorted structure. Existence of an exact extension is first-order because each incidence can be tested by quantifying over the point sort. Elementarity supplies its code in the reservoir. Since every point was retained, the code has the required extension. The same reflection applies to choice. In the full structure, a given relation of first pairs has a subset selecting one output at every source point. Existence of a selector is first-order with the relation code as parameter, so it has a code in the reservoir.

For $i<k$, construct a bijection $b_{ik}:H_k\to\mathcal R_i$ assigning to each $a\in H_i$ its old extension $E_i(a)$. For a remaining subset defined by $\varphi(x,\vec p)$ with $\vec p\in H_i$, require its assigned fresh label to satisfy $\varphi$ in $H_k$. Whether this condition holds is independent of the choice of definition, since equivalence of two definitions transfers by elementarity. The fresh-link property gives $\kappa$ eligible fresh labels for any definable subset with no old representative. Each nondefinable subset is eligible for every fresh label. There are $\kappa$ fresh labels and $\kappa$ nondefinable subsets in the reservoir, so each vertex of this bipartite graph has $\kappa$ eligible neighbours. Select injectively in each direction by recursion along the initial ordinal of $\kappa$. At each step fewer than $\kappa$ choices have been used, also for singular $\kappa$. The Schröder–Bernstein bijection preserves eligibility. If the injections are $f:X\to Y$ and $g:Y\to X$, use $f$ on $\bigcup_{n<\omega}(gf)^n[X\setminus g[Y]]$ and $g^{-1}$ on the complement. First extensionality makes the reserved part injective. This gives $b_{ik}$.

The mixed composition table for $i<k$ is an external subset of $H_k$, determined by $b_{ik}$. Decode category and functor records using upper first pairs and read each subset field $a$ as $b_{ik}(a)$. Each graph test uses first pairs or triples of lower labels and incidence in those assigned subsets. Require the exact category and functor laws. Include a first triple precisely when its three records are functors with the appropriate endpoints and the last is the pointwise composite of the first two on objects and arrows. At stage $k$, all earlier reservoirs are available. Form the incoming assignments, compute their tables, and choose $\mathcal R_k$ retaining those tables. There are at most $\kappa$ tables to retain. Each table for stage $k$ depends only on a prior reservoir.

<a id="sec:aux-language"></a>

### 4.1 The auxiliary language

The countable language names the index, point and code sorts, the index order, the stage predicates for $H_i$ and $\mathcal R_i$, first membership and incidence. Code identity is equality of subsets of the common ground carrier. Relations record the assignments $b_{ik}$, the old extensions $E_i(a)$ and the mixed tables. Relations of higher arity can be encoded with tuple nodes and coordinate projections. Mark codes of cardinality less than $\delta$. For each unmarked code choose an injection of $I$ into its points and record its graph. Also mark the moving ranks and their first powers.

First-language truth in a stage is expressed by relativizing quantifiers to its point sort. Elementary inclusion then says that the truth of each such formula with lower parameters agrees at the two stages. In particular the extensionality, universe, finite-set, power and induction laws are transferred as relativized sentences or schemata. A marked small code has an exact first representative in its stage by closure at $\delta$. Its incidence at every later stage still agrees with the code because the representative was exact on the common ground. The injection of $I$ into each unmarked code is expressed by totality, injectivity and incidence.

Translate a fixed-container query by using incidence in the assigned code for each membership test in a fixed container. Relativize the quantifiers to the relevant stage. The atomic translation gives adequacy, which then follows for every formula by induction. Hence the separation and selector laws of the reservoirs are expressible. The assignments give first-order laws for the reserved extensions and the lifted truth of lower unrepresented definitions. The same graph tests, with lower and upper stage restrictions, express exactness of each mixed table. Finally, closure at $\tau$ provides first representatives of reservoir codes supported on a protected rank, and preservation of the marked rank and power fibres. This protection and the mark at $\delta$ are different conditions. Each transferred law is a first-order sentence or one instance of a first-order schema in this language.

<a id="sec:block-shift"></a>

## 5. The shifted diagram and its numerical witness

Let $\delta=(\beth_\omega)^+$, let $\Delta$ be its initial ordinal, and set $I=\mathbb N\times_{\mathrm{lex}}\Delta$, ordered with the numerical coordinate first. Write $\pi(i)$ for that coordinate. The order on $I$ is a well-order and its cardinality is $\delta$. The partition hypothesis says that for each finite $r$, each coloring of increasing $r$-tuples of $\Delta$ by natural numbers and each finite $N$, there is an increasing $N$-tuple homogeneous for the coloring. For $r\geq 1$, the Erdős–Rado relation $\beth_{r-1}^+\to(\aleph_1)^r_{\aleph_0}$ gives this finite-target version by restriction. The case $r=0$ is immediate. The Lean theorem takes the stated partition assertion as an explicit hypothesis.

We will use finite simultaneous homogeneity. For a finite list of colorings of arities at most $r$, color each increasing $r$-tuple by the vector of the respective colors of its initial subtuples. Code the vector by a natural number. Find $N+r$ homogeneous points for this one coloring. Any increasing tuple of the prescribed arity in the first $N$ points extends to an increasing $r$-tuple by using the last $r$ points. Homogeneity of the vector therefore gives homogeneity for each individual coloring on the first $N$ points.

Let $\mathfrak A$ be the marked auxiliary ground structure on the array of stages indexed by $I$. The distinct index objects are $q_i$, and the auxiliary stage-order predicate on these objects holds exactly for $i<k$. On the set $I^{\mathbb Z}$ of assignments $v$, require the following sets to belong to a single ultrafilter $\mathcal U$.

1.  For integers $j<k$, require $v(j)<v(k)$.

2.  For every countable coloring of a given finite arity, require the same color on the values of any two prescribed increasing integer tuples of that arity.

3.  For each integer $j$ and standard $n$, require $\pi(v(j))\geq n$.

To verify the finite intersection property, choose one block $\{m\}\times\Delta$ with $m$ at least every numerical bound in the finite family. Restrict its list of colorings to this block. Use finite simultaneous homogeneity to supply an increasing assignment to the listed coordinates in the block. Extend the partial assignment arbitrarily to $\mathbb Z$. It meets every request in the family. The ultrafilter extension theorem yields $\mathcal U$.

Form the substructure of $\mathfrak A^{I^{\mathbb Z}}/\mathcal U$ consisting of classes of functions with finite coordinate support. A function has support $s\subseteq\mathbb Z$ if any two assignments agreeing on $s$ give the same value. This substructure is elementary. For an existential formula with finitely supported parameters, take the union of their supports. On each assignment to this finite union for which a ground witness exists, choose one witness and use it on every extension of that assignment. Use a fixed ground element on the remaining assignments. This gives a witness of finite support on the set where the existential formula holds. By Łoś’s theorem and the Tarski–Vaught criterion the substructure is elementary, and the constant functions give an elementary embedding of $\mathfrak A$ into it.

Define $\sigma$ on a function class by precomposing with the displacement $v\mapsto(j\mapsto v(j-1))$. To see that this is well defined and elementary, take a finite tuple of finitely supported functions and any first-order formula on their values. Its pointwise truth is a two-valued function of the union of their supports. View that function as a coloring of the corresponding increasing tuple of coordinates. The second ultrafilter requirement equates the truth values at the original and displaced coordinates on a set in $\mathcal U$. In particular equality of two function classes is preserved. Displacement by $+1$ supplies the inverse. Writing $d_j=[v\mapsto q_{v(j)}]$, we have 

$$
\sigma d_j=d_{j-1},
   \qquad
   d_j<d_k\quad\text{in the auxiliary stage order whenever }j<k.
$$

 The $d_j$ are distinct, and $\sigma$ fixes every constant ground name.

Every finitely supported function into a countable set is fixed by the same argument, by encoding its values as a countable coloring. More generally, suppose an element of the hull lies in a named definable fiber with countably many ground values. By Łoś’s theorem, a representative of that element is in the ground fiber on a set in $\mathcal U$. Replace the other values by one fixed element of the fiber. This retains finite support when the defining parameters are ground constants and does not change the class. Hence every element of this definable fiber of the hull is fixed, including any new element of the fiber.

Let $\bar n$ be the ground label of the numeral $n$, and let $N$ be the named first set of all such labels. The ground array contains these same numerals at every stage. The function 

$$
v\longmapsto \overline{\pi(v(0))}
$$

 has support $\{0\}$ and countable range. Its class $\nu$ is fixed by $\sigma$. It is a first member of $N$ and a label of the stage at $d_0$, by Łoś’s theorem applied to the corresponding two ground facts. For every standard $n$, the block requirement with bound $n+1$ and distinctness of ground numerals imply $\nu\ne\bar n$. The stage-relativized first-language assertion that all members of $N$ satisfy the natural-label predicate transfers from the ground. The zero and successor laws for the named numerals transfer as well. Thus $\nu$ is an internal natural label distinct from every named standard numeral.

For the countable reduction, start with the $d_j$, the countably many named ground constants and $\nu$. Take a countable elementary substructure containing them. Enlarge it to a countable elementary substructure containing its images under $\sigma$ and $\sigma^{-1}$, and repeat. The union of the resulting elementary chain is elementary and closed under both maps. In the reduction the shift, the numeral witness, and all the named first-order laws hold together. Each rank or power marked at $d_j$ exists by its transferred existential sentence. The marked rank is unique, so the mark follows the shift. Denote the stages of labels by $\mathcal H_j$, their reservoirs by $\mathcal R_j$, and the marked ranks by $M_j$.

<a id="sec:two-step-readout"></a>

## 6. The two memberships and the protected window

For the two-level readout take $A=\mathcal H_0$, $B=\mathcal H_{-2}$, and let $J=\sigma^2$. The stage relations give the inclusion $\iota:B\hookrightarrow A$ and the first-relation isomorphism $J:A\to B$. Use the transferred assignment for the ordered pair $(d_{-2},d_0)$. Denote by $\rho(a)\in\mathcal R_{-2}$ the code assigned to $a\in A$, and write $y\in\rho(a)$ for auxiliary incidence. The assignment is a bijection. If $q\in B$, then $\rho(\iota q)$ has exactly the first extension of $q$ in $B$. On $A$, define 

<a id="eq:shifted-memberships"></a>

$$
\begin{aligned}
  x\in_1 a &\quad\Longleftrightarrow\quad
      x\text{ bears the auxiliary first relation to }a,\\
  x\in_2 a &\quad\Longleftrightarrow\quad Jx\in\rho(a).
  \end{aligned}
\tag{5}
$$

 The notation $\in_1$ also denotes the restricted first relation in other stages. The stage inclusions preserve first-language formulas. Each instance of first-language induction and each finite-set and power witness read from a transferred stage law therefore holds on $A$. Extensionality at degree one is the transferred extensionality law for stages. Extensionality at degree two follows from surjectivity of $J$, extensionality of reservoir codes, and injectivity of $\rho$.

For later use set $\widehat a=\iota(Ja)$ for $a\in A$. Reservation and the first isomorphism give 

<a id="eq:first-extension-hat"></a>

$$
x\in_2\widehat a\quad\Longleftrightarrow\quad x\in_1 a
          \qquad(x,a\in A).
\tag{6}
$$

 Thus a label is uniform at degrees one and two exactly when $\widehat a=a$, equivalently when $Ja=a$ as auxiliary labels. The included lower universal label remains first-universal in the upper stage. Its shift is the lower universal label by extensionality, so it is a uniform universal label. For a fixed label $a$, include the first power of $a$ from $B$ into $A$. Elementarity gives the first-power assertion in $A$. Applying $J$ to this assertion and using extensionality in $B$ shows that the included power is fixed and thus uniform.

To read fixed-container comprehension, replace each variable by its $J$-image and each first-language parameter $a$ by $Ja$. A degree-two membership with literal right-hand side $a$ becomes incidence in $\rho(a)$. Quantifiers range over $B$, since $J$ is bijective. This rewrites every permitted query as a formula on the lower stage and finitely many codes. By reservoir separation its extension has a code in $\mathcal R_{-2}$. The inverse of $\rho$ represents its pullback exactly. This includes degree-two comprehension for first-language formulas. The selector law for reservoir graphs gives represented choice in the same way. First singletons, doubletons and ordered-pair codes commute with $J$, since their defining first-language equivalences and equalities commute with it. Thus pulling the selector back gives a graph contained in the original graph, single-valued on its entire domain.

For conditional uniformity, take a first-language formula with uniform parameters. These parameters are fixed. If its lower extension has a first representative $q$ in $B$, elementary inclusion shows that $\iota q$ represents the upper extension in $\in_1$. Applying $J$ to this assertion and comparing with the lower assertion gives $Jq=q$ as auxiliary labels. Reservation identifies $\iota q$ with the degree-two representative. If the lower extension has no first representative, the transferred matching rule says that the upper label assigned its code satisfies the formula at the upper stage. This makes that label a degree-two member of itself. Consequently every self-free representative of the formula is uniform.

For uniform collection, consider the auxiliary mark for cardinality below $\delta$. Any reservoir code $s$ whose incident labels are all fixed by $J$ is itself fixed by code extensionality. If $s$ lacked the smallness mark, the transferred enumeration law would give an incident point for the index $d_0$, with distinct indices having distinct enumerated points. Applying $J$ gives the same point at the different index $d_{-2}$, a contradiction. Thus $s$ has the mark. The transferred small representation and stability laws give a first representative $q\in B$ of $s$ whose first extension is still exactly $s$ on $A$. Shifting the upper first-extension assertion shows that $Jq$ represents $s$ in $B$, since $s$ is fixed. Extensionality gives $Jq=q$. Now let $a$ have only uniform degree-two members. The incidence of $\rho(a)$ is pointwise fixed by [(5)](#eq:shifted-memberships). The argument gives a fixed lower first representative whose inclusion is $a$ by reservation and injectivity. This proves uniform collection.

The frozen table and arithmetic laws also read on this pair of stages. The composition query decodes category and functor records with the upper first relation. In their laws it tests each graph through the corresponding assigned lower code and constrains each quantified graph point to the lower stage. For each candidate triple of functor labels the record, typing, category and functor clauses therefore agree with their readout versions by [(5)](#eq:shifted-memberships) and transport of first pair and triple codes. This follows through each logical connective and quantifier, including unique existence, by bijectivity of $J$. The mixed query has a code in the upper reservoir by the incoming-table law. Shifting it to the lower reservoir and taking its inverse image under $\rho$ produces one degree-two table of exactly the represented composable triples and their composites.

The first arithmetic sentences are stage-relativized first-language sentences and transfer to the upper stage. For the internal interpretation of second-order arithmetic, the lower arithmetic codes use the named number fiber, zero, and exact graphs for successor, addition and multiplication. In the ground, every subset of the number fiber is small and has a first representative in the stage. Its first extension is a reservoir code. The translated ground arithmetic comprehension and induction sentences therefore hold with the set quantifiers ranging over all reservoir subsets of the number fiber. These are individual first-order auxiliary sentences, one for each arithmetic formula. Transfer gives their truth on the lower diagram. Pulling back by $J$ and $\rho$ identifies the set sort with all represented degree-two subsets of the number label and conjugates the operations to their exact degree-two graphs. Induction on the two-sorted formula verifies truth under both bijections. Together these readouts give the frozen two-level theory and represented choice on $A$.

The named number label and every first member of it are fixed, using countability of the ground fiber for the members. The label is first-transitive. Comprehension gives the collection of the label together with its first members. Its members are uniform, so uniform collection identifies its first and second extensions. Its first transitivity gives a hereditary-uniformity witness for the number label. The ground first recursion sentence transfers under the named number, zero and successor labels. It gives a first recursor into every first target other than the first-universal label, with uniqueness among first graphs. A HU target cannot be first-universal. Such a target would contain the moving rank $M_0$, although $JM_0=M_{-2}\ne M_0$. HU objects have the same points at both degrees. The assertion that a represented collection of HU points is itself HU can be seen directly. Let $a$ be a label with HU second members, so $a$ is uniform by uniform collection. For each $x\in_1 a$, use the first-language predicate of lying in every first-transitive label containing $x$. This defines a transitive collection containing $x$, and each of its points is uniform because one of those labels is a HU witness for $x$. Form the second extension consisting of $a$ and the union of those collections by first-language comprehension. All its points are uniform, so uniform collection gives the same first extension. This extension is transitive because it includes the first members of $a$ and each constituent collection is transitive. It thus witnesses HU for $a$. For a first finite set of HU labels, apply the argument to the degree-two copy of its first extension and use first extensionality to identify the copy with that finite set. This also proves that first pair codes of HU points are HU. For an exact degree-two graph between HU objects, uniform collection applied to its pair points makes the graph uniform. For an exact first graph, form the degree-two copy of its first extension, apply uniform collection to the copy and use first extensionality to identify it with the first graph. The graph typing, totality, functionality and recursion equations coincide at the two degrees. The transferred sentence hence provides the same named natural numbers object for all represented maps among HU objects.

We next construct the window. Write 

$$
u=M_0,\qquad b=M_{-1},\qquad c=M_{-2}=Ju,
     \qquad W=\{x\in A:x\in_1 u\}.
$$

 View $c$ as a label in either stage via $\iota$. Let $p_c\in B$ be its marked first power. The following auxiliary assertions are needed in addition to the lower and upper first-power assertions.

1.  If an upper point belongs to $p_c$ in the first relation, it already lies in $B$.

2.  If $s\in\mathcal R_{-2}$ is supported on the first extension of $c$ in $B$, then some $q\in B$ has exactly its incidence as its first extension in $B$.

3.  In the first relation, $c\in_1 b$, $p_c\in_1 b$, $b\in_1u$, and the three marked ranks are transitive, self-free and closed under first pair codes.

For the first assertion, the high-threshold hull at a marked ground index contains all first members of that marked power because the power’s first extension has cardinality below the protection threshold. For the second, a ground reservoir code supported on the marked rank has the corresponding high-threshold small representation in that same hull. Its extension may be at or above the original marking threshold. For the third, the ground rank and power labels have the stated membership relations by their placement in the chain of pure ranks. Pair closure, transitivity, and the absence of self-membership hold in every ground stage containing the marked parameter by first elementarity. These assertions transfer because the corresponding ground sentences quantify over the stage and code sorts and use the rank and power markers as guards. In particular every first member of $p_c$ belongs to $b$ and to $u$.

The marked ranks and powers also have their exact first extensions on the entire auxiliary label sort, with all their points already in the original marked stage. In the ground the protected hull retains every such point by closure at $\tau$. The global first-power test, first transitivity and closure under first pairs hold for the pure cumulative ranks. Each test is first-order on the appropriate rank, power and label sorts, so it transfers to the full auxiliary readout. We use these global forms when translating stratified formulas.

A label $a\in A$ is an interpreted set when $a\in_1\iota p_c$. This is equivalent to 

<a id="eq:window-support"></a>

$$
\forall x\in A\; (x\in_2 a\ \Longrightarrow\ x\in W).
\tag{7}
$$

 Indeed, if $a\in_1\iota p_c$, the first assertion writes $a=\iota q$ with $q\in_1p_c$ in $B$. The first extension of $q$ in $B$ is a subset of the first extension of $c$. Reservation says that $\rho(a)$ has exactly that extension. Also $Jx\in_1c$ if and only if $x\in_1u$, so the second extension of $a$ is supported on $W$. Conversely, if [(7)](#eq:window-support) holds, $\rho(a)$ is supported on the first extension of $c$ in $B$. The second assertion gives $q\in B$ with that exact first extension. Reservation and injectivity give $a=\iota q$. The lower first-power assertion gives $q\in_1p_c$. This proves the equivalence.

Every interpreted set belongs to $W$ by the third assertion. Interpreted membership is $\in_2$ guarded on the right by interpreted sethood. Each interpreted set also has an exact first representative on $A$. This is $J^{-1}q$ for $a=\iota q$, since the first extension of $J^{-1}q$ consists exactly of the $x$ with $Jx\in\rho(a)$. Define 

$$
V_*=\widehat u,\qquad S_*=\widehat{\iota p_c}.
$$

 Equation [(6)](#eq:first-extension-hat) gives $V_*$ exactly the points in $W$ and gives $S_*$ exactly the interpreted set labels. Both are interpreted sets by [(7)](#eq:window-support). In particular $S_*$ is the exact degree-two power of $V_*$, consisting of every ambient represented degree-two subset of $V_*$. The bounded representation step uses the protected ground closure and supplies all supported represented codes, including codes carrying the large mark.

<a id="sec:strict-hu"></a>

## 7. Strict represented size above the HU sets

Write $\operatorname{Small}(s)$ for the transferred mark of a reservoir code. Its ground meaning is that the extension of $s$ has cardinality below $\delta$. The mark is read by the following formulas about graph incidence.

A graph represented by a degree-two label $g$ transports to the incidence of $\rho(g)$ as a graph in the lower stage. An edge between upper points $x,y$ gives an edge between $Jx,Jy$, by applying $J$ to the first pair code and using [(5)](#eq:shifted-memberships). Conversely, any lower first pair code pulls back via $J^{-1}$. Source and target incidence, exact graph typing, totality, single-valuedness, and injectivity are preserved in both directions. These lower conditions are first-order in the auxiliary language. To define a pair, quantify its singleton and doubleton witnesses over the given stage and test their first extensions against the two coordinates. An edge requires such a pair label incident with the graph code. Exact typing asks that every incident label is such a pair with endpoints incident with the source and target codes. The other conditions quantify over the incident points of those codes.

Two uniform ground laws about these formulas transfer to the countable diagram. First, let $s,t,g$ be reservoir codes in one stage. Suppose the edges of $g$ give a total injective relation from $s$ to $t$. This means that each point of $s$ has an edge into $t$ and that two source points joined to the same point of $t$ are equal. If $\operatorname{Small}(t)$ holds, then $\operatorname{Small}(s)$ holds. In the ground, choosing one target for each source point gives an external injection between the actual extensions, which proves the assertion about their marks.

Second, suppose $\operatorname{Small}(s)$ holds and $\operatorname{Small}(t)$ fails in one ground stage. There is an external injection from the actual extension of $s$, of size below $\delta$, into that of $t$, of size at least $\delta$. Its exact graph of first pair labels is a subset of the stage with cardinality at most that of the source. The ordinary $\delta$-small representative property puts an exact first representative in that very stage. The representative’s extension has a code in the reservoir. Its incidence consists exactly of the pair labels of the chosen injection, so it satisfies exact typing, totality, functionality and injectivity. This proves the first-order existential graph law in the ground. After transfer, applying the inverse of $\rho$ to the resulting lower code and pulling its edges back along $J$ gives an exact represented degree-two injection.

Let $a$ be HU in $A$. A first-transitive witness containing $a$ and consisting of uniform members shows that $a$ and every first member of $a$ are uniform. The extensions of $a$ agree, so its degree-two points are fixed. The code $\rho(a)$ is pointwise fixed and therefore marked small by the enumeration argument of Section [6](#sec:two-step-readout).

To read the mark of $S_*$, let $q=J(\iota p_c)$. It is the shifted marked power at $d_{-4}$ and belongs to the lower stage. By reservation, $\rho(S_*)$ has exactly the first extension of $q$ on the stage at $d_{-2}$. In the ground, any stage containing a marked power retains at least $\delta$ members of its first extension, by the lower cardinal bound for marked powers and the hull’s large-extension bound. A stage reservoir code with that exact first extension therefore lacks the smallness mark. The assertion uses the power mark, stage membership, and universal agreement of incidence with the first relation on the stage. It transfers to $q$ and $\rho(S_*)$. Thus 

$$
\operatorname{Small}(\rho(a))
        \qquad\text{and}\qquad
        \neg\operatorname{Small}(\rho(S_*)).
$$

 The positive graph law gives an exact represented injection $a\to S_*$. If there were an exact represented injection $S_*\to a$, its lower graph and the first graph law would force $\operatorname{Small}(\rho(S_*))$. This proves strict represented size above every HU set, including HU sets outside the admitted object class. The theorem compares represented graphs in the ambient model. Its reduced stages are externally countable.

<a id="nam:cut"></a>

## 8. The numbered cut and the interpretation of sethood

Write $x\in_i a$ for membership of grade $i$, and set $\operatorname{ext}_i(a)=\{x:x\in_i a\}$. This last notation denotes a collection in the metatheory. A represented extension is an actual label of the model whose members at the stated grade are exactly that collection. Write $a\subseteq_i b$ when $\operatorname{ext}_i(a)\subseteq\operatorname{ext}_i(b)$, and write $P_1(a)$ for the first powerset, characterized by 

$$
x\in_1 P_1(a)\quad\Longleftrightarrow\quad x\subseteq_1 a.
$$

 The first pair $\langle x,y\rangle_1$ is the Kuratowski pair formed using first singleton and doubleton labels. First extensionality gives its uniqueness. The common first members of the singleton and doubleton recover exactly the first coordinate. The union of their first extensions then recovers the second coordinate, including the case where the two coordinates coincide.

The protected window in $\mathcal H_0$ has upper label $u$, intervening label $b$, lower label $c$ and lower first power $p_c=P_1(c)$. All four labels can be read in $\mathcal H_0$. Let $W=\operatorname{ext}_1(u)$. The structure $\mathcal W$ on $W$ has the following sethood and membership. 

<a id="nam:sethood"></a>
<a id="nam:membership"></a>

$$
\begin{aligned}
  \operatorname{Set}_{\mathcal W}(a)&\quad\Longleftrightarrow\quad a\in_1 p_c,\qquad\text{(8)}\\
  x\in_{\mathcal W}a&\quad\Longleftrightarrow\quad
     \operatorname{Set}_{\mathcal W}(a)\ \land\ x\in_2 a.
     \qquad\text{(9)}
\end{aligned}
$$

 We use three properties of the protected readout. A label is an interpreted set exactly when its entire grade-two extension lies in $W$. Every such extension has an exact first representative in $\mathcal H_0$. Finally every interpreted set label is a first subset of $c$. The first two properties follow from protection of the reservoir below the lower rank. A supported reservoir code has an exact first representative there, and uniqueness of the assignment identifies its grade-two label with the included first representative label. Transporting the first representative back along the shift gives the exact first extension in the upper stage. The last property follows from the exact first power test on the lower rank and its stability in the upper stage. In particular, every interpreted set label lies in $W$. The ranks $u,b,c$ are first-transitive, $W$ is closed under first pairs, and 

<a id="nam:geometry"></a>

$$
c\in_1 b,\qquad p_c\in_1 b,\qquad c\notin_1 c.
\tag{10}
$$

 Here first transitivity of $d$ means that $x\in_1 y\in_1 d$ implies $x\in_1 d$. These rank facts hold in the pure ground ranks and transfer with the rank and power markers.

<a id="nam:history"></a>

### 8.1 An actual first graph of the power history

The stage bound needed for naming comes from a represented first graph. In the ground, if the moving rank at an index $i$ has height $\alpha_i$, take the graph with rows 

$$
\left\langle \bar n,V_{\alpha_i+n}\right\rangle_1,
  \qquad n<\omega.
$$

 Here the rank labels are the pure copies of the indicated cumulative ranks and $\bar n$ is the first von Neumann numeral. All rows have rank below $\alpha_i+\omega$. This ordinal is below the protected seed height, and it is at most the height of any later marked rank. Thus the graph has a first representative in the ground. Each value belongs to every later marked rank, is a first subset of that rank, and does not contain itself at grade one. The successor identity follows from $V_{\beta+1}=\mathcal P(V_\beta)$. Monotonicity follows from inclusion of the cumulative ranks.

The assertion about the graph is a finite first-language assertion on four parameters. They are the number set, zero, the initial rank, and the later bound. If $H(i,d)$ denotes that the first pair $\langle i,d\rangle_1$ belongs to the graph at grade one, the assertion says that every graph member is a first pair, the rows have exactly the number set as their domain, and each index has exactly one value. It says that the zero row has the specified initial rank, that a successor row is the exact first power of its predecessor, and that 

$$
H(i,d),\ H(j,e),\ i\in_1 j\quad\Longrightarrow\quad d\subseteq_1 e.
$$

 It also says that each value lies in the later bound, is a first subset of that bound, and is first-self-free. All these clauses are first order because first pair, successor and first subset are first-order relations. The parameters lie in the later elementary stage, so the existential graph assertion reflects to that stage. In the auxiliary language one guards the quantifiers by that later stage and uses the rank markers for its two rank parameters. Transfer to the marked diagram gives this same assertion at the intervening and upper ranks. Consequently $\mathcal H_0$ has a single first graph $H$ with base $b$ and bound $u$.

There is an internal natural index $\nu$ in the graph’s domain distinct from every standard numeral. The marked diagram retains this index along with the graph assertion. Concretely, the block index in the ground takes values in $\omega$. Its numeral in the pattern ultrapower represents $\nu$. For each fixed $k$, the condition that the block index exceeds $k$ is in the chosen filter. Hence this numeral label differs from $\bar k$. Membership in the named number set and upper-stage membership hold in the diagram by their auxiliary ground tests. The transferred first-language description of the number set makes its members natural labels. The countable reduction retains the label and the named standard numerals. In particular $\nu$ is an actual stage label.

Write $b_n=H(\bar n)$ for the standard values of the graph, so $b_0=b$ and $b_{n+1}=P_1(b_n)$. Define the external naming domain by 

$$
\mathcal D=\bigcup_{n<\omega}\operatorname{ext}_1(b_n).
$$

 The union uses standard natural numbers in the metatheory. The comprehension proofs below use represented labels as parameters.

<div id="nam:overspill" class="lemma">

**Lemma 8.1**. *Every nonstandard natural label contains every standard numeral at grade one. Moreover, a first-order predicate in grade one with parameters that holds of all standard numerals holds of some nonstandard natural label.*

</div>

<div class="proof">

*Proof.* Fix $k$. The first finite set of the numerals $\bar 0,\ldots,\bar k$ is represented. On natural labels, apply first induction to the predicate that a label is in this finite set or contains $\bar k$ at grade one. The predicate holds at zero. The successor of any $\bar j$ with $j<k$ still belongs to the finite set, the successor of $\bar k$ contains $\bar k$, and successor preserves membership of $\bar k$. Induction proves the predicate. For a nonstandard label only its second disjunct can hold.

For the second assertion, suppose $Q$ holds of all standard numerals and of no nonstandard natural label. Then any natural label satisfying $Q$ is standard. Its successor is standard by uniqueness of the first successor, and hence also satisfies $Q$. Since $Q(\bar 0)$, first induction gives $Q$ at every natural label. The label $\nu$ supplies the contradiction. ◻

</div>

<div id="nam:bound" class="lemma">

**Lemma 8.2**. *The domain $\mathcal D$ is a proper subcollection of $W$, closed under first pairs. Every interpreted set whose members all belong to $\mathcal D$ has its entire extension contained in $\operatorname{ext}_1(b_n)$ for a single standard $n$.*

</div>

<div class="proof">

*Proof.* Put $q=H(\nu)$. The order clause of the graph and Lemma [8.1](#nam:overspill) give $b_n\subseteq_1 q$ for every standard $n$. The bound clause gives $q\in_1 u$, $q\subseteq_1 u$, and $q\notin_1 q$. Hence $\mathcal D\subseteq W$ and $q\in W\setminus\mathcal D$.

Powers of a first-transitive label remain first-transitive. Indeed, if $x\in_1 y\in_1 P_1(d)$, then $x\in_1 d$, so transitivity of $d$ gives $x\subseteq_1 d$. Transitivity also yields $d\subseteq_1 P_1(d)$. Thus the stages $\operatorname{ext}_1(b_n)$ are increasing. If two labels belong to a common standard stage, their singleton and doubleton labels belong to the next power stage and their Kuratowski pair to the stage after that. This proves the claimed closure.

Let $a$ be an interpreted set whose members belong to $\mathcal D$. Choose its exact first representative $a_1$, so $\operatorname{ext}_1(a_1)=\operatorname{ext}_2(a)$. If no standard $b_n$ bounds this extension, the predicate 

$$
Q(i)\quad\Longleftrightarrow\quad
   \exists d\,\exists x\,
      \bigl(H(i,d)\land x\in_1 a_1\land x\notin_1 d\bigr)
$$

 holds of every standard numeral. It uses only grade one, with the graph and $a_1$ as parameters. By Lemma [8.1](#nam:overspill) it holds of a nonstandard index $i$. Its witness $x$ belongs to some $\operatorname{ext}_1(b_k)$, since it belongs to $a$. The order clause of $H$ and $\bar k\in_1 i$ give $b_k\subseteq_1 d$, contrary to $x\notin_1 d$. ◻

</div>

<a id="nam:local"></a>

### 8.2 The partial naming function and its represented graphs

Define the partial function $F$ and the primitive pair operation $\pi$ by 

$$
\begin{aligned}
  F(x)&=\langle c,x\rangle_1 &&(x\in\mathcal D),\\
  \pi(x,y)&=\bigl\langle c,\langle x,y\rangle_1\bigr\rangle_1
        &&(x,y\in W).
\end{aligned}
$$

 These use the actual first pair labels of the model. Both take their values in $W$, by the rank closure and $c\in\mathcal D$. Call an interpreted set *admitted* when all of its members belong to $\mathcal D$. The admitted sets are the objects of $\mathcal T$.

<div id="nam:fclauses" class="proposition">

**Proposition 8.3**. *The interpretation has the four F-naming properties.*

1.  *For named inputs $x,y$, one has $F(x)=F(y)$ if and only if $x=y$.*

2.  *Each value of $F$ is an interpreted urelement, with empty interpreted extension.*

3.  *Every interpreted set label has an F-name.*

4.  *A primitive pair of F-values lies in the domain of $F$.*

*The primitive pair operation itself is injective and takes values among the interpreted urelements.*

</div>

<div class="proof">

*Proof.* First extensionality and the two-coordinate injectivity of the first pair give (F1), and two applications of coordinate injectivity give injectivity of $\pi$. For the atom assertion, suppose $\langle c,z\rangle_1$ is an interpreted set. As a first subset of $c$, it puts its first member $\{c\}_1$ in $c$. Transitivity then gives $c\in_1 c$, contrary to [(10)](#nam:geometry). Both F-values and primitive pair values have this form, so [(9)](#nam:membership) makes their interpreted extensions empty. For (F3), an interpreted set label belongs to $p_c$, and $p_c\in_1 b$. Transitivity of $b=b_0$ gives membership in $\mathcal D$. Finally $c\in_1 b$, and $\mathcal D$ is pair-closed by Lemma [8.2](#nam:bound). It contains each F-value and each primitive pair of F-values, proving (F4). ◻

</div>

<div id="nam:lfpr" class="proposition">

**Proposition 8.4**. *For every admitted object $a$, the following hold.*

1.  *The local F-graph is an interpreted set with members exactly the primitive pairs $\pi(x,F(x))$ for $x\in_{\mathcal W}a$.*

2.  *There are an admitted set $e$ of subset names and an interpreted incidence set $r$. The members of $r$ are exactly the pairs $\pi(n,x)$ with $n\in_{\mathcal W}e$, $x\in_{\mathcal W}a$, and $x\in_1 n$. Every represented subset of $a$ occurs as the row of a unique $n\in_{\mathcal W}e$.*

</div>

<div class="proof">

*Proof.* For (LF), grade-two fixed-container comprehension represents 

$$
\exists x\,\exists y\,
    \bigl(x\in_2 a\land y=\langle c,x\rangle_1
                      \land z=\pi(x,y)\bigr).
$$

 Fixed-container comprehension permits grade-two membership with an already named right-hand label, here $a$, and all the other tests use grade one. Admission of $a$ makes the displayed pair use the actual partial value $F(x)$. The resulting extension lies in $W$, since $x\in W$ and $W$ is first-pair closed. The support test therefore gives sethood in $\mathcal W$.

For (PR), choose $a_1$ with $\operatorname{ext}_1(a_1)=\operatorname{ext}_2(a)$. By Lemma [8.2](#nam:bound), this extension lies in $\operatorname{ext}_1(b_k)$ for some standard $k$. Let $e$ have grade-two extension exactly $\operatorname{ext}_1(P_1(a_1))$. Such a label exists by grade-two comprehension for a first membership test. For every first subset $n$ of $a_1$, the first power identity puts $n$ in $b_{k+1}$. Thus every member of $e$ is in $\mathcal D\subseteq W$, so $e$ is an admitted set.

Grade-two fixed-container comprehension on $a,e$ and first membership gives the exact incidence label $r$. Pair closure puts its extension in $W$, so $r$ is an interpreted set. For a represented subset $s\subseteq_2 a$, support in $W$ gives interpreted sethood and an exact first representative $n$. Its extension is a first subset of $a_1$, whence $n\in_{\mathcal W}e$, and its incidence row is exactly the extension of $s$. A second name with that row has the same first extension, since all first members of a name belong to $a_1$. First extensionality makes the two names equal. Conversely every name has a represented subset as its row, by grade-two comprehension for $x\in_1 n$. Thus each row in the incidence set is indexed by a first subset label, while the local graph records the tagged F-values. ◻

</div>

<a id="nam:comp"></a>

## 9. Stratified comprehension on the same window

The proof uses the full label sort of the auxiliary diagram. Let $R$ denote first membership on that sort and write $J=\sigma^2$ for the square of the auxiliary shift. It is an automorphism for $R$ and takes the upper rank label $u$ to $c$. The restriction of $R$ to the stage readout is $\in_1$. The protected global power law reads $R(a,p_c)$ as the assertion that every global first member of $a$ is in $c$. It also ensures that every member of $p_c$ is a lower-stage label. For such an $a$, reservation in the grade-two assignment gives its relation to the shifted argument. Thus, for points of $W$, 

<a id="nam:shifted-membership"></a>

$$
x\in_{\mathcal W}a
      \quad\Longleftrightarrow\quad
      R(a,p_c)\ \land\ R(Jx,a).
\tag{11}
$$

 Label-sort quantification matters here. The auxiliary indices and reservoir nodes do not serve as labels of interpreted sets.

<div id="nam:separation" class="lemma">

**Lemma 9.1**. *For each $d\in\omega$ and each finite first-membership formula $\psi(x,\vec t)$ over the global label sort, there is a label $s$ whose first extension is exactly 

$$
\{x:R(x,J^d u)\land\psi(x,\vec t)\}.
$$

 The parameters $\vec t$ may be arbitrary labels of the diagram.*

</div>

<div class="proof">

*Proof.* In the ground, each marked rank is a pure copy of an ordinary cumulative rank. The exact first representative of a subset of that rank is the pure label of the corresponding subset in the ground set theory. This holds for any metatheoretically specified subset of the ground rank, in particular the subset selected by a finite query with parameters. For any fixed $\psi$, the assertion that a first representative exists is a finite auxiliary sentence. Universally quantify the parameters and the rank marker, guard the query’s quantifiers by the label sort, and require the first extension of the witness to be equivalent to the conjunction of the rank guard and the query. The preceding ground subset argument proves this sentence in the marked ground. Transfer proves the same sentence in the auxiliary diagram. Each $J^d u$ is a marked rank because the auxiliary shift preserves the marker relation. Instantiating the transferred sentence there proves the claim. ◻

</div>

<div id="nam:full-comprehension" class="theorem">

**Theorem 9.2**. *The structure $\mathcal W$, with sethood and membership as in [(8)](#nam:sethood)–[(9)](#nam:membership) and primitive pairs $\pi$, satisfies every stratified comprehension instance in the language of equality, membership, sethood and primitive pairing.*

</div>

<div class="proof">

*Proof.* A stratification assigns a type to each variable. Pairing uses two terms of the same type and returns that type. Equality requires equal types, and in membership the container is one type higher than its element. Sethood imposes no type equation. For a finite formula, first rename differently typed binders apart, then choose a common upper type $K$. Give a variable of type $t$ depth $d=K-t$. Write its translated coordinate as $J^d x$. Depths are nonnegative, and in a membership atom the element has one greater depth than the container. At depth $d$ the quantifier range is the first extension of $J^d u$, the sethood guard is $J^d p_c$, and the pair tag is $J^d c$.

We describe the translation and its satisfaction proof. A term variable reads its translated coordinate. A pair term is translated by its first-order graph: translate its two subterms at their common depth, form their first pair, and form a second first pair with tag $J^d c$. The equations characterizing first singleton and doubleton use only first membership. They make this graph exact, and first extensionality gives its unique output. Induction on terms now says that the translated value of a term of depth $d$ is $J^d$ of its value in $\mathcal W$. This uses preservation of first pairing by the automorphism $J$.

An equality of depth $d$ is translated as equality of the corresponding coordinates, which is equivalent by injectivity of $J^d$. A sethood atom at depth $d$ is translated as first membership in $J^d p_c$. For membership with element $x$ at depth $d+1$ and container $a$ at depth $d$, use 

$$
R(J^d a,J^d p_c)\ \land\
    R(J^{d+1}x,J^d a).
$$

 These last two tests have the required truth values by automorphism invariance and [(11)](#nam:shifted-membership). Boolean operations commute with the translation. For a bound variable of depth $d$, the bijection $x\mapsto J^d x$ identifies $W$ with the first extension of $J^d u$. Guarding its quantifier by that extension therefore preserves truth. This proves satisfaction for all assignments by induction on formulas. In particular, each instance uses one finite formula with first membership, equality and label parameters.

For comprehension on a variable of depth $d$, apply Lemma [9.1](#nam:separation) to the translated formula on $J^d u$. Let $s$ be the resulting first representative, and put $z=J^{-d}s$. Then $z$ is a global first subset of $u$. Its image $a=J z$ is a global first subset of $c$. By the global power law $R(a,p_c)$, and the exact fixed window readout puts $a$ among the interpreted set labels. For each $x\in W$, 

$$
x\in_{\mathcal W}a
     \quad\Longleftrightarrow\quad R(J x,J z)
     \quad\Longleftrightarrow\quad R(x,z)
     \quad\Longleftrightarrow\quad R(J^d x,s).
$$

 The last predicate is equivalent to the original formula by separation and the satisfaction proof. This supplies a represented interpreted set for the prescribed extension.

Finally, the first pairs used in this translation agree with the first pair codes of $\mathcal H_0$. A global tagged pair in $W$ has its intermediate doubleton, its inner pair, and both constituent singleton and doubleton labels in $W$, by global first transitivity of the upper rank. Rank stability puts these labels in the actual upper stage. The first membership equivalences defining the pairs restrict along the inclusion to that stage and identify the same pair. Thus comprehension uses the primitive operation fixed in Proposition [8.3](#nam:fclauses) on the original interpreted carrier. ◻

</div>

Interpreted membership implies sethood by [(9)](#nam:membership). Two interpreted sets with the same interpreted members have the same grade-two extension, because both extensions lie in $W$. Grade-two extensionality makes their labels equal. Together with Theorem [9.2](#nam:full-comprehension) and the primitive pair facts, this gives the set-and-urelement axioms used in the F-topos construction.

<a id="sec:f-category"></a>

## 10. The ordinary F-topos

Write $x\in_2 A$ for second membership and $\langle x,y\rangle_1$ for the first Kuratowski pair. The naming domain $\mathcal D$ is closed under these pairs. A label is an admitted set precisely when all of its second members lie in $\mathcal D$, by the support criterion in Section [8](#nam:cut). In particular, all represented subsets of an admitted set are admitted. The category $\mathcal T$ has these sets as objects. An arrow $f\colon A\to B$ is an exact grade-two graph. Each member of its graph label is $\langle x,y\rangle_1$ with $x\in_2 A$ and $y\in_2 B$, and each $x\in_2 A$ has a unique such output. We write $f(x)=y$ for the assertion that $\langle x,y\rangle_1\in_2 f$. This convention for graphs uses ambient first pairs. The primitive atomic-pair version is a recoding of the same arrows.

##### Graph operations.

When a formula below defines a relation, its graph is obtained by fixed-container comprehension applied to the predicate that a label is a first pair of related coordinates. This schema permits variables in first-membership tests and requires the right-hand label of every second-membership test to be a fixed parameter. All graph evaluations in such formulas are reads of fixed graph parameters. Extensionality at grade two, and existence and uniqueness of first pairs, identify two exact graphs once their edges agree. The predicate for the identity graph is $x\in_2 A$ and $y=x$, and that for $g\circ f$ is $\exists u\,(f(x)=u\land g(u)=y)$. These graphs satisfy the stated typing and uniqueness of outputs. Evaluating on each input proves the two identity equations and associativity. Since the members of any arrow graph are pairs of named points, its graph label is itself an admitted set. This last assertion concerns each graph separately.

<a id="sec:f-finite-limits"></a>

### 10.1 Finite limits

Choose distinct named points $0_*,1_*$. Such points exist in the model. The naming marker $c$ and its first pair with itself are named. Since $c$ is first-transitive and $c\notin_1 c$, it is distinct from that pair. Equality would put the pair’s singleton constituent, and hence $c$, in $c$ by transitivity. The exact empty, singleton and two-point labels are available by comprehension. The singleton $1=\{0_*\}$ is terminal, since the constant graph into its sole point is the only possible arrow from any object. The empty label is initial by the corresponding empty-graph argument.

For admitted $A,B$ let $A\times B$ have exactly the first pairs with coordinates in $A$ and $B$. It is admitted by pair closure. Coordinate projection graphs are represented by the first-pair predicate and tests in the fixed containers $A,B,A\times B$. For arrows $f\colon Z\to A$ and $g\colon Z\to B$, the graph of the pairing sends $z$ to $\langle f(z),g(z)\rangle_1$. It is definable using the two fixed graphs $f,g$, and its projections give $f,g$. Equality of the two coordinates forces uniqueness.

For parallel arrows $f,g\colon A\to B$, the exact subset of $A$ defined by $\exists b\,(f(a)=b\land g(a)=b)$ is the equalizer. The inclusion is represented. A graph into $A$ equalized by $f,g$ takes its values in this subset, so the same graph gives the lift. Uniqueness holds pointwise because the inclusion is injective. For a pair $f\colon A\to B$, $g\colon C\to B$, take the equalizer of the two composites from $A\times C$ to $B$. A commuting pair of arrows into $A,C$ has a unique pairing into $A\times C$, which factors uniquely through this equalizer. This gives pullbacks and hence finite limits. These proofs also show that products and equalizers of admitted objects have the same universal properties against arbitrary grade-two graph cones in the ambient set category.

<a id="sec:f-exponentials"></a>

### 10.2 Power names and ordinary exponentials

We use the power-name property of Proposition [8.4](#nam:lfpr). For each admitted set $P$ there is an admitted set $Q_P$ and a fixed represented incidence graph $r_P$. Write $r_P(q,p)$ for $\langle q,p\rangle_1\in_2 r_P$. To read the proposition in this pair convention, recode its primitive incidence pairs as first pairs. Fixed-container comprehension represents the recoding, by a first-pair test and a test in the fixed original incidence label. The primitive-pair test itself is a first-language predicate. For each represented subset $S$ of $P$, there is exactly one $q\in_2 Q_P$ such that 

$$
p\in_2 S\quad\Longleftrightarrow\quad r_P(q,p).
$$

 Each row is supported on $P$. In the construction one can use first representatives for the elements of $Q_P$. An incidence row is readable from the single fixed graph $r_P$, including when its index varies.

Fix admitted sets $A,B$. Take $P=A\times B$ and write 

$$
R(q,a,b)\quad\Longleftrightarrow\quad
       r_P(q,\langle a,b\rangle_1).
$$

 Define $E$ as the subset of $Q_P$ whose rows represent total single-valued graphs from $A$ to $B$. Membership of a row’s entries in the indicated product and existence and uniqueness of an output for each input are first-order tests with fixed grade-two containers $Q_P,P,A,B,r_P$. They define an exact admitted subset. Even for empty input or output sets the same tests give the correct graph condition. Each represented arrow $A\to B$ is a represented subset of $P$, so it has exactly one index in $E$. Conversely, a row indexed by $E$ determines an exact graph by separation from the fixed set $P$.

The evaluation arrow $v\colon E\times A\to B$ has the edge predicate 

$$
v(\langle q,a\rangle_1)=b
        \quad\Longleftrightarrow\quad R(q,a,b)
        \qquad(q\in_2 E,\ a\in_2 A).
$$

 It is exact, represented and total single-valued by the definition of $E$. Let $h\colon X\times A\to B$ be a represented arrow. For each $x\in_2 X$, sectioning the fixed graph of $h$ gives the represented subset of $P$ with edges $(a,h(x,a))$. It has a unique name in $E$. The graph of $\widehat h\colon X\to E$ is defined by the predicate 

$$
x\in_2 X\ \land\ q\in_2 E\ \land  \forall a\in_2 A\ \forall b\in_2 B\,
    \bigl(R(q,a,b)\longleftrightarrow
          h(\langle x,a\rangle_1)=b\bigr).
$$

 The row index and the section parameter both vary, but all right-hand grade-two labels in this test are fixed. Thus $\widehat h$ is a represented arrow. The defining equivalence gives $v\circ(\widehat h\times 1_A)=h$. Any proposed transpose satisfying this equation has the same row at every $x$, and uniqueness of names and graph extensionality force equality. Precomposition with a represented map into $X$ restricts the same sections and gives naturality in $X$. This proves the ordinary exponential universal property with the full represented hom-sets. The proof allows every parameter label $X$ in the ambient grade-two set category, including labels outside the admitted objects.

<a id="sec:f-truth"></a>

### 10.3 Truth, well-pointedness and Choice

Every point $a\in_2 A$ gives a represented constant graph $1\to A$, and each arrow $1\to A$ arises in this way. Thus the terminal object separates parallel arrows. The two distinct points of $\Omega=\{0_*,1_*\}$ give two distinct arrows $1\to\Omega$. The initial label receives no arrow from $1$, so the category is nondegenerate. An injective arrow is a monomorphism by cancellation on points. A monomorphism is injective because it cancels the two arrows from $1$ corresponding to any two points with the same image.

Take $\top\colon 1\to\Omega$ to select $1_*$. For a monomorphism $i\colon A\to B$, set 

$$
I(b)\quad\Longleftrightarrow\quad
            \exists a\,i(a)=b .
$$

 The image is represented by this predicate, and the characteristic graph $\chi_i\colon B\to\Omega$ selects $1_*$ when $I(b)$ holds and $0_*$ otherwise. If $h\colon Z\to B$ satisfies $\chi_i h=\top!_Z$, every $h(z)$ has a unique preimage under $i$. The exact graph of the lift into $A$ is defined by $\exists b\,(h(z)=b\land i(a)=b)$, using only the fixed graphs of $h,i$. The lift is unique because $i$ is injective, and the other leg of the pullback cone commutes by terminality. Conversely, if a second characteristic graph has the pullback property, its true points are precisely those in the image of $i$. One implication is commutativity of the square. For the other, apply the pullback to the arrow from $1$ at a true point. Hence that graph equals $\chi_i$, and $\top$ is a subobject classifier.

For a general arrow $f\colon A\to B$ the same formula gives a represented characteristic graph for its image. This graph and the constant-true graph agree after precomposition with $f$. If $f$ is epic, they agree on $B$, so $f$ is surjective. Every surjective graph is epic by cancellation on points. For a represented surjection, the reverse relation with edges $(b,a)$ whenever $f(a)=b$ is represented, since it reads only the fixed graph of $f$. Grade-two Choice supplies an exact single-valued subgraph selecting one preimage for each $b$. It is a represented section and the splitting equation follows by evaluating it on $B$.

<a id="sec:f-nno"></a>

### 10.4 The natural numbers object for arbitrary admitted targets

Let $N$ be the admitted number object furnished by the model construction, with zero point $z$ and successor graph $s$. The inherited recursion theorem quantifies over hereditarily uniform targets and all exact arrows between them. Here we show why this suffices for recursion into every admitted target.

We use two hereditary closure facts. A grade-two member of an HU label is HU, since the label is uniform and its first-transitive witness also witnesses hereditary uniformity of each first member. A represented collection of HU members is HU. To see the latter, grade-two uniform collection first makes the collection label $a$ uniform. For each first member $x$ of $a$, let its first hull predicate consist of all labels lying in every first-transitive container containing $x$. Each such label is uniform, by using any HU witness for $x$ as one of the containers. The hull predicate is downward closed under first membership and includes $x$. Form the grade-two collection consisting of $a$ and all these hull points. The defining predicate is first-language. Its members are uniform, so uniform collection makes the new label uniform as well. By the hull predicate and the inclusion of every first member of $a$, the label is first-transitive and witnesses that $a$ is HU. In particular every represented subset of an HU object is HU. First pairs of HU points are HU too. Their finitely many constituents can be added in succession using the same collection result applied to a grade-two copy of each finite first extension, then first extensionality identifies that uniform copy with the original first label.

The inherited recursion property implies induction for all represented subsets of $N$. If $S\subseteq N$ contains $z$ and is closed under $s$, the restriction of $s$ to $S$ is represented and $S$ is HU. Recursion into $S$ gives an arrow from $N$ whose composite with the inclusion satisfies the same recursion equations as $1_N$. Uniqueness for the HU target $N$ makes this composite the identity. Hence every point of $N$ belongs to $S$.

For the successor laws, form an exact tagged copy $H=1+N$ with a single point $\iota_L(*)$ and points $\iota_R(i)$ indexed by $i\in_2 N$. Use two distinct HU tags, for instance the first empty label and its first singleton. These are HU by the collection facts. The first pairs used for the tags are HU, so the exact copy $H$ is HU. The graph $q\colon H\to N$ defined by $q\iota_L(*)=z$ and $q\iota_R(i)=s(i)$ is represented. Use HU recursion into $H$ with seed $\iota_L(*)$ and step $\iota_R q$, obtaining $g\colon N\to H$. Since $q\iota_R=s$, the composite $qg$ satisfies the same recursion equations as $1_N$, so it is $1_N$. Consequently $g(z)=\iota_L(*)$ and $g(s(i))=\iota_R(i)$. The disjointness of the tags and injectivity of the right injection imply that $s$ is injective and omits $z$. All graphs in this argument are formed from fixed graph labels and the first-pair predicate.

Now let $X$ be any admitted set, $x\in_2 X$ any starting point, and $f\colon X\to X$ any represented arrow. Use the exact incidence on the power-name object of $P=N\times X$. Call a row closed if it contains $(z,x)$ and, when it contains $(i,y)$, it contains $(s(i),f(y))$. This is a formula about the one fixed incidence graph and the fixed graphs of $s,f$. Let $L(i,y)$ hold precisely when $(i,y)$ lies in every closed row, for $i\in_2 N$ and $y\in_2 X$. Fixed-container comprehension represents this relation. It contains the seed and is closed. Every represented closed subset of $P$ has a name, so $L$ is contained in each such subset.

Define a represented relation $L'$ by 

$$
L'(i,y)\quad\Longleftrightarrow\quad
    (i=z\land y=x)\ lor    \exists j,u\,\bigl(s(j)=i\land L(j,u)\land f(u)=y\bigr).
$$

 It is a subset of $L$ by closure. It contains the seed and is closed, since any entry of $L'$ is an entry of $L$ and its successor is therefore in the second disjunct of $L'$. Leastness yields $L=L'$. The subset of $N$ on which $L$ has an output is represented by projecting the fixed graph of $L$. It contains $z$ and is successor-closed, so induction proves totality. Likewise the subset of points with at most one output is represented by a formula about that fixed graph. It contains $z$, since $s$ omits $z$ and $L=L'$. If uniqueness holds at $i$, every output at $s(i)$ must, by the same equality and injectivity of $s$, be $f(u)$ for an output $u$ at $i$. Thus uniqueness holds at $s(i)$ and hence everywhere by induction.

The exact graph of $L$ now defines the arrow $g\colon N\to X$ with $g(z)=x$ and $g s=f g$. The graph of any competing arrow is closed and contains $L$. Totality of $L$ and single-valuedness of the competitor force equality of the graphs. A point $x$ is equivalent to an arrow $1\to X$, so this is the categorical natural numbers universal property on the full admitted category. The proof uses the represented induction and recursion data of this model, without a metatheoretic assertion that its number domain consists only of standard numerals.

Together, finite limits, exponentials, the classifier, separation by terminal points, the natural numbers object and split epimorphisms give ETCS in the stated formulation.

<a id="sec:f-internal-categories"></a>

## 11. Categories internal to the F-topos

### 11.1 Exact records and their ambient reading

An internal category $C$ has admitted objects $C_0,C_1$ of objects and arrows, source and target arrows $C_1\rightrightarrows C_0$, an identity arrow $C_0\to C_1$, and an arrow of composition from the pullback of composable pairs to $C_1$. All these arrows are represented graphs. We use the exact pair pullback from Section [10.1](#sec:f-finite-limits). An internal functor is a pair of represented arrows on the two objects, preserving the category operations. The category of these categories and functors is $\mathrm{Cat}(\mathcal T)$.

For comparison, the ambient $\mathrm{Cat}_2$ uses the two collections of all grade-two category records and all grade-two functor records. A category record is a nested first tuple of the object and arrow labels and the four structural graph labels. The ambient format stores the composition field as triples $\langle g,\langle f,h\rangle_1\rangle_1$ with $h=g\circ f$. If $k$ is internal composition, its field in the ambient format is the exact collection of these triples for which $k(\langle g,f\rangle_1)=h$. The converse is the exact graph on pairs whose edges are read from the fixed triple field. Both relations are represented by applying fixed-container comprehension to the tuple predicate and the fixed graph or triple field. The remaining three structure graphs are read directly. Under this conversion the source, target, unit and associativity equations are the same pointwise equations. First extensionality and uniqueness of pair coordinates give a single record for the six fields.

An internal functor becomes the ambient tuple of its two endpoint records and two graph labels. Conversely, between the images of internal categories an ambient functor has exact maps between the admitted object labels and between the admitted arrow labels. These are precisely the allowed arrows of $\mathcal T$. The functor equations are unchanged. The two readings agree with both identity and composition, which are computed graphwise. Thus the indicated comparison is fully faithful. Its image consists of the ambient records having admitted object and arrow labels. For such a record the three elementary structure fields are admitted graph labels, and the converted composition graph is an arrow from the admitted pullback. An exact ambient record in this image can have object or arrow labels larger than every HU set.

For a fixed pair of internal functors $F,G\colon C\to D$, a transformation is an exact component graph $C_0\to D_1$ with the expected sources, targets and naturality equations. There is also the ambient description as a functor $C\times[1]\to D$ with endpoints $F,G$. Its component at $c$ is the value of the mixed arrow $(1_c,0\to1)$. For $u\colon c\to c'$, the two factorizations of the mixed arrow over $u$ force its value to be $G(u)\alpha_c=\alpha_{c'}F(u)$. Conversely these formulas construct the cylinder from a component graph. On the endpoint arrows the cylinder agrees with the fixed graphs of $F,G$. A mixed arrow with an endpoint arrow on either side respects composition by naturality and functoriality of $F,G$. There is no composable pair of mixed arrows in the interval. The formulas define exact graphs by first-pair decoding and fixed reads of the given graphs. This proves agreement on individual transformations with their component calculus.

<a id="sec:f-functor-categories"></a>

### 11.2 Functor categories, evaluation and currying

Take two internal categories $C,D$. For each set exponential constructed in Section [10.2](#sec:f-exponentials), we use its exact evaluation graph. Begin with the admitted label $D_0^{C_0}\times D_1^{C_1}$. A point represents a pair $(F_0,F_1)$ of object and arrow maps via these evaluations. Separate the sublabel imposing 

$$
s_D F_1=F_0 s_C,\qquad t_D F_1=F_0 t_C,\qquad
 F_1 e_C=e_D F_0 .
$$

 These equalities mean equality at all points of the corresponding fixed input objects. Then, for each composable pair $(u',u)$, impose $F_1(u'\circ u)=F_1(u')\circ F_1(u)$. The first two conditions guarantee composability on the right. Every condition is a fixed-container formula using graph evaluations, so the resulting label $K_0$ is admitted. Each point of $K_0$ determines a functor and each represented functor has exactly one such point, by uniqueness of the two graph names.

Similarly, separate from $K_0\times K_0\times D_1^{C_0}$ the triples $(F,G,\alpha)$ satisfying, for every object $c$ and every arrow $u\colon c\to c'$ in $C$, 

$$
s_D(\alpha_c)=F(c),\qquad t_D(\alpha_c)=G(c),\qquad
 G(u)\circ\alpha_c=\alpha_{c'}\circ F(u).
$$

 This is a represented admitted sublabel $K_1$. Source and target project the first two entries. The identity at $F$ has components $1_{F(c)}$, and the vertical composite of $(F,G,\alpha)$ and $(G,J,\beta)$ has components $\beta_c\circ\alpha_c$. The latter satisfies naturality since 

$$
J(u)\beta_c\alpha_c
   =\beta_{c'}G(u)\alpha_c
   =\beta_{c'}\alpha_{c'}F(u).
$$

 For each input the component relation is defined by reading the fixed exponential evaluation graph, the fixed identity or composition of $D$, and the fixed labels of the candidate inputs and outputs. Quantifying over the points of $C_0$ to specify that relation as a row gives a represented graph of names, by the same argument as for transposition of sets. Hence the identities and composition on $K_1$ are exact arrows. The unit and associativity equations hold at each component and equality of the component names gives equality of the arrows. This constructs the internal category $K=[C,D]$.

Evaluation $K\times C\to D$ is given by $(F,c)\mapsto F(c)$ on objects and by 

$$
(\alpha,u)\longmapsto G(u)\circ\alpha_c
                     =\alpha_{c'}\circ F(u)
$$

 on arrows, with $\alpha\colon F\Rightarrow G$ and $u\colon c\to c'$. This uses the same fixed evaluation graphs, so forms exact graph maps. It has the stated sources and targets and preserves identities. For composable $(\alpha,u)$ and $(\beta,v)$, where $\beta\colon G\Rightarrow J$, naturality gives the composition equation 

$$
(J(v)\beta_{c'})(G(u)\alpha_c)
       =J(v)J(u)\beta_c\alpha_c
       =J(v\circ u)(\beta_c\circ\alpha_c).
$$



For a represented functor $H\colon X\times C\to D$, define its transpose $\widehat H\colon X\to K$ by assigning to an object $x$ the functor $H(x,-)$, with arrow map $u\mapsto H(1_x,u)$. For $h\colon x\to x'$, its component at $c$ is the arrow $H(h,1_c)$. The two factorizations of $(h,u)$ show naturality. The object and arrow maps of $\widehat H$ are represented. More explicitly, curry the object map of $H$ on $X_0\times C_0$ and the arrow map restricted along $(x,u)\mapsto(1_x,u)$ on $X_0\times C_1$. This gives the two names for the object map. For the arrow map curry the restriction along $(h,c)\mapsto(h,1_c)$ on $X_1\times C_0$, and pair the resulting name with the two previously computed functor names at its endpoints. The maps restricting the graph of $H$ are exact, obtained from the fixed identity graphs of $X,C$. The two name maps land in $K_0,K_1$ by the functor and naturality equations. Preserving identities and composition in $X$ follows from the equations of $H$ on $(1_x,1_c)$ and on pairs of arrows of the form $(h,1_c)$.

Evaluating $\widehat H$ recovers $H$ on objects and on arrows by the factorization $(h,u)=(1_{x'},u)\circ(h,1_c)$. In the other direction, evaluation on objects and on $(1_x,u)$ forces each functor slice, and evaluation on $(h,1_c)$ forces every component of the transpose. This proves uniqueness by extensionality and uniqueness of names. Taking these slices commutes with precomposition in $X$, giving the adjunction $-\times C\dashv[C,-]$ in $\mathrm{Cat}(\mathcal T)$. Here the product category is obtained by the products of object and arrow labels with componentwise laws. The product functor universal property holds because a pair of functors pairs componentwise on both labels. The discrete category on the terminal singleton is terminal by uniqueness of the two constant graph maps into it.

Precomposition by $C'\to C$ restricts the functor slices and the component graphs. Postcomposition by $D\to D'$ composes their graphs with the fixed maps of that functor. The exact name maps are obtained by currying these graph operations just as above. The component formulas prove the identities, composition and the commutation of these actions. Thus $[-, -]$ is contravariant in $C$ and covariant in $D$, and $\mathrm{Cat}(\mathcal T)$ is cartesian closed.

The represented construction also tests the same exponential against any ambient parameter category $X$. Ambient category products use the same exact first pairs and componentwise graph operations. The transposes needed for the three graph families use the unrestricted ambient parameter in the set exponential proof above. Pairing their represented graphs and factoring through the indicated sublabels are ambient graph operations as well. Hence the exact record for $K$, with this evaluator, satisfies the exponential law against all ambient grade-two parameter categories. The conclusion concerns this presentation by graph names. Comparing it to an ambient cylinder presentation by raw graph records would require a represented isomorphism of the two presentations.

<a id="sec:ambient-agreement"></a>

## 12. Agreement with the ambient category

Write $\mathcal T$ for the ordinary F-topos and $S_*$ for its all-interpreted-sets object. The comparison in Section [11](#sec:f-internal-categories) keeps the object and arrow sets, and keeps every represented functor and component graph between them. The internal exponential constructed there evaluates and curries using exact names for maps. The ambient cylinder construction instead forms its collection from raw functor records. Agreement on individual maps does not supply a single represented comparison between those collections.

This comparison preserves the terminal category, products and equalizers within its image, including their universal properties against arbitrary ambient parameter categories. Products use the same exact pair fields. For two parallel functors, their equalizer object and arrow labels are the equalizers of the two component graphs. Preservation of endpoints, identities and composition puts the structural restrictions inside these equalizers, so they form a category. A third functor equalizing the original pair has its two component graphs valued in the equalizer labels. It factors uniquely, and its functor equations continue to hold in the restricted fields. The ambient test for this factorization is the same fixed graph test. In addition, the named exponential in Section [11.2](#sec:f-functor-categories) and its evaluation satisfy the ambient exponential law for the admitted inputs. Thus the inclusion preserves finite limits and these chosen exponentials on their actual represented maps.

The discrete category on $S_*$ has both object and arrow sets $S_*$, its three unary structure maps are identities, and composition takes the composable pair $(x,x)$ to $x$. It is internal to $\mathcal T$ and is an ambient $\mathrm{Cat}_2$ object. The size theorem rules out a represented injection of $S_*$ into any hereditarily uniform set. Thus this discrete category is genuinely large relative to HU, even though it is internal to $\mathcal T$.

There is an exact power–diagram comparison on a discrete source. For an admitted $X$, every represented subset of $X$ is admitted. Its characteristic graph into the two-element object is represented, and the set on which that graph is true recovers the subset. Exact graph extensionality proves these are inverse operations. A functor from the discrete category on $X$ into the discrete category on the two-element object is exactly the same graph with the arrow map forced by identities. Thus a represented subset and its two-valued diagram are recoverable from one another at the original grades, using the same point labels. For arbitrary $C,D$, knowing that all ambient functor categories exist and that $\mathcal T$ is cartesian closed on admitted sets does not identify the ambient functor-category code with an internal functor-category object of $\mathcal T$. In particular we do not infer an equivalence between the ambient and F-internal constructions of set-valued presheaves. This separates the agreement on exact maps and discrete diagrams from the wider coherence question about powers and iterated presheaves.

##### Limits on collecting the whole category.

There is no admitted object into which every admitted object admits a represented injection. Indeed, the assumed object would admit the injection from its own represented power-name object, contrary to the Cantor diagonal. This also has a consequence for the representation of the entire category. Suppose a grade-two label $O$ collects exactly all admitted set labels. It is an interpreted set, since it is a second-level subset of $S_*$ and the sethood criterion is that its points lie in the interpreted carrier. Stratified comprehension applied to 

$$
\exists a\,(a\in O\ \land\ x\in a)
$$

 gives an interpreted set whose points are all the named elements. The interpretation of membership in this formula is the restricted grade-two membership. The formula is stratified by giving $x,a,O$ successive types. Every member of an admitted set is named, and every named element has a represented singleton that is admitted. The resulting set therefore has exactly the named elements as its points and is itself admitted. Every admitted object injects into it by the represented inclusion. This contradicts the Cantor conclusion. Hence no ambient grade-two category record can present the entire F-topos by using its literal admitted set labels as the exact object collection. The label $S_*$ instead collects all interpreted sets, including the interpreted universal set, which is outside $\mathcal T$.

The same argument applies to a proposed exact internal collection of all $\mathcal T$-internal category records when the records are written using the interpreted primitive pair. From that collection one projects to the first coordinate of the nested record by a stratified formula. The record and its fields all receive the same type because the primitive pair is type-level. The resulting interpreted set would collect exactly the admitted object-set labels, since every admitted set has a discrete category. This contradicts the preceding result. These conclusions concern the specified exact presentations. They do not rule on a category presented by other names up to equivalence.

There is also a separate obstruction to admitting the exact ambient $\mathrm{Cat}_2$ into $\mathcal T$. Fix the object container of $\mathrm{Cat}_2$. By a fixed-container formula collect the first pairs $[a,c]$ such that $c$ is in that container and its decoded object field is $a$. Each ambient label $a$ occurs as the object field of its discrete grade-two category, obtained with the same diagonal graph construction on $E_2(a)$. Represented choice at level two selects one $c$ per $a$. No two distinct labels $a$ choose the same $c$, since the object field of a first record is unique. The selector is therefore a represented injection from the ambient universal extension into the object set of $\mathrm{Cat}_2$. Every admitted set has an exact inclusion into this universal extension. If that object set of $\mathrm{Cat}_2$ were admitted it would dominate all admitted objects, which has just been excluded. The ambient self-objecthood and these limitations on internality in $\mathcal T$ thus concern different object collections.

<a id="sec:boundary"></a>

## 13. Represented families and set-valued diagrams

A category internal to $\mathcal T$ has an admitted object of objects and an admitted object of arrows, with represented structure maps. Its size can exceed all HU sizes, as happens for the discrete category on $S_*$. Sections [11](#sec:f-internal-categories) and [12](#sec:ambient-agreement) identify its represented functors and transformations with the corresponding maps read in $\operatorname{Cat}_2$. This section considers an additional requirement on a category intended to classify all sets or all internal categories of $\mathcal T$.

### 13.1 Internal set-valued presheaves

Let $C$ be a category internal to $\mathcal T$. A covariant internal set-valued diagram on $C$ is an object $p:E\to C_0$ over the object of objects, with an action 

$$
\alpha:C_1\times_{s,C_0,p}E\longrightarrow E,
   \qquad p\alpha(f,e)=t(f).
$$

 Here $s,t:C_1\to C_0$ are source and target. The equations are $\alpha(1_{p(e)},e)=e$ and $\alpha(g,\alpha(f,e))=\alpha(gf,e)$ on composable inputs. Each term denotes a represented map. Its fiber at a point of $C_0$ is an object of $\mathcal T$ by pullback, and its transport is given by the action. A morphism of such diagrams is a represented map over $C_0$ commuting with transport. The contravariant convention uses the same construction for $C^{\mathrm{op}}$.

<div id="prop:discrete-opfib" class="proposition">

**Proposition 13.1**. *The category of covariant internal set-valued diagrams on $C$ is equivalent to the category of internal discrete opfibrations over $C$ and internal functors over $C$.*

</div>

<div class="proof">

*Proof.* For an action, take total object set $E$ and total arrow set $C_1\times_{s,C_0,p}E$. The arrow $(f,e)$ starts at $e$ and ends at $\alpha(f,e)$. Its identity is $(1_{p(e)},e)$, and $(g,\alpha(f,e))$ composes with $(f,e)$ to give $(gf,e)$. The action equations prove the category laws. The projection sends $(f,e)$ to $f$. The square formed by the source maps and the two projections is a pullback, so each base arrow and lift of its source determines exactly one lifted arrow. This is the internal discrete opfibration law.

Conversely the source pullback of an internal discrete opfibration identifies its arrows with those pairs. Reading the target of the unique lift gives the action. Preservation of identities and composition by the projection, together with the uniqueness of lifts, gives the two action laws. An equivariant map over $C_0$ induces a functor on arrows by sending $(f,e)$ to $(f,h(e))$, and a functor over $C$ must have this form by uniqueness of lifts. The two constructions are inverse up to the canonical source-pullback isomorphism. ◻

</div>

For each fixed internal target category $D$, the functor category $[C,D]$ of Section [11.2](#sec:f-functor-categories) is again internal to $\mathcal T$. In particular, a supplied internal category of named sets yields an internal category of diagrams valued in those names. The diagram description in Proposition [13.1](#prop:discrete-opfib) ranges over arbitrary admitted fibers. Representing this entire collection with uniform fiber data entails a different size condition.

### 13.2 The obstruction to collecting all fibers

Call a family of objects represented if its parameters and total space form a map $q:F\to B$ in $\mathcal T$, and its object at $b$ is the pullback $F_b$. Each $F_b\to F$ is a monomorphism and hence an injection on points. The same bound applies to an isomorphic copy via a represented isomorphism.

<div id="prop:family-bound" class="proposition">

**Proposition 13.2**. *No represented family in $\mathcal T$ contains every object of $\mathcal T$ as a fiber up to represented isomorphism. If $C$ has a point of $C_0$, no represented family over $B\times C_0$ can contain all internal set-valued diagrams on $C$ up to represented isomorphism of diagrams. Also, no represented family of object and arrow sets can decode every category internal to $\mathcal T$.*

</div>

<div class="proof">

*Proof.* If $q:F\to B$ contained all objects, each would admit a represented injection into $F$, contrary to the Cantor bound of Section [10.2](#sec:f-exponentials). For the diagram assertion, fix a point $c$ of $C_0$ and pull back the proposed family along $b\mapsto(b,c)$. For each admitted $X$, the projection $C_0\times X\to C_0$ carries the action $(f,(s(f),x))\mapsto(t(f),x)$. Its fiber at $c$ is $X$. Thus the pulled-back family would contain every $X$. For the last assertion, apply the proposed decoder to the discrete category on each admitted $X$. Its object of objects is $X$, so the represented family of object sets would again contain all objects. ◻

</div>

For the terminal category, the action is forced to be the identity, so its set-valued diagrams give $\mathcal T$ itself. A represented Set with a uniform interpretation of elements would give the family in Proposition [13.2](#prop:family-bound). In the usual categorical presentation, this family is read from the arrows out of the chosen terminal set, by pulling back the source map along that point and restricting the target map. Likewise, a represented $\operatorname{Cat}(\mathcal T)$ with uniform decoding of all object and arrow sets would give the last family in the proposition. Section [12](#sec:ambient-agreement) establishes an additional obstruction for the literal presentations by set labels or their interpreted records. A question about an abstract external equivalence of differently named categories would need its own specification of the decoding maps.

The ambient represented Set of the graded development uses all labels of its chosen grade and that grade’s exact maps. Its diagram and rearrangement results are stated at the indicated grades in Section [2.1](#sec:ambient-feferman). The preceding obstructions locate the difference between those collections and set-valued diagrams with arbitrary $\mathcal T$-fibers. They also explain how the ordinary exponential $[C,D]$, for the category objects $C,D$ of $\mathcal T$, and the ambient cylinder construction can both exist even when there is no represented $[C,\operatorname{Set}]$ with a decoder for all $\mathcal T$-valued diagrams.

<a id="sec:set-category-adherence"></a>

## 14. Set–category adherence and unlimited category theory

### 14.1 What adherence means

The adherence defined in Section [1](#sec:intro) has a precise instance in the parallel between powersets and presheaves. Lewicki traces it through the corresponding singleton and Yoneda maps [6, pp. 6–7, 80–81](#ref-lewicki-thesis). A subset of a set $X$ specifies a truth value at each point. A presheaf on a category $C$ specifies a set at each object and compatible restriction maps along the arrows. The analogy has an exact discrete case. For the discrete category on $X$, a subobject of the terminal presheaf chooses the empty set or a singleton at each point. There are no nonidentity restrictions to check. Such subobjects, ordered by inclusion, give $\mathcal P(X)$. The representable at $x$ chooses a singleton precisely at $x$, so the singleton operation appears as the discrete instance of Yoneda in this comparison.

The closure properties differ in ordinary set theory with its usual size conventions. The power set axiom gives a set $\mathcal P(X)$ for every set $X$, so powerset formation can be iterated. For the one-object category $\mathbf{1}$ with only its identity, 

$$
[\mathbf{1}^{\mathrm{op}},\mathrm{Set}]\simeq\mathrm{Set}.
$$

 A presheaf on $\mathbf{1}$ is a set, and a transformation is a function. Since the isomorphism classes of sets range over all cardinalities, this presheaf category is already outside the small categories. This size change concerns the target of the diagram construction. A functor category between two small categories still has sets of functors and transformations. A Grothendieck universe makes the size change explicit. With values in $\mathcal U$-small sets, $[\mathbf{1}^{\mathrm{op}},\mathrm{Set}_{\mathcal U}]$ is equivalent to $\mathrm{Set}_{\mathcal U}$, which is again large relative to the fixed $\mathcal U$ cutoff.

There are two questions about any proposed mitigation. The first asks whether the collection of represented presheaves and transformations can itself serve as an input to the same construction. The second asks which evaluation and transpose maps exist and which arrows their universal properties quantify over. A represented collection of functors can exist even when an evaluator of the intended kind is unavailable.

### 14.2 The stratified mitigation

Forster, Lewicki and Vidrine develop the Stratified Pseudo-Elephant (SPE) in the setting of stratified set theory. Their category $\mathcal N$ of NF sets includes the universal set. They formulate internal categories and covariant diagrams, distinguish internal presentations from their externalizations, and state an internal full category-of-sets theorem. Lewicki’s thesis places the internal presheaf construction within $\operatorname{cat}(\mathcal N)$, where it can be iterated, and describes its universal structure as relative. The comparison with powersets therefore concerns both closure and the form of the relative operations. For the internal category of sets, see [5, §4, especially Theorem 27](#ref-forster-lewicki-vidrine). For iteration and relative structure, see [6, pp. 6–7, 80–81](#ref-lewicki-thesis).

The singleton functor sends $A$ to $T(A)=\{\{a\}:a\in A\}$ and acts on functions by passing to singleton copies. The stratified relative evaluation for the represented function collection $A\Rightarrow B$ has the form 

$$
T(A)\times(A\Rightarrow B)\longrightarrow T(B),
  \qquad (\{a\},f)\longmapsto\{f(a)\}.
$$

 Its universal property identifies maps $X\to (A\Rightarrow B)$ with maps $T(A)\times X\to T(B)$. Their relative dependent products likewise involve the singleton shift. Their covariant Yoneda correspondence for an NF-internal category has target $T(P(c))$, where $P(c)$ is the value of the diagram at $c$. Here “NF-small” means internal to NF and does not impose strong Cantorianity on every underlying set. A set is strongly Cantorian when the singleton map on it is itself represented. The authors obtain an ordinary topos on the strongly Cantorian sets and develop a distinct notion of small map using strongly Cantorian fibers. In the NF case the stated small-map theorem uses SCU, their axiom for the union of a strongly Cantorian family of strongly Cantorian sets [5, Propositions 12 and 17, Theorem 22, Lemma 26, and Theorem 29](#ref-forster-lewicki-vidrine).

The NFU F-topos with Infinity and Choice is a separate construction. Its partial naming relation sends eligible elements to memberless names and includes every interpreted set in its domain. Local naming graphs and the incidence relation for power names give ordinary universal properties on the admitted objects. The companion NFU development gives ETCS properties for its chosen model and contains an object collecting exactly all the interpreted sets [9](#ref-nfu-f-companion). This is the F-topos architecture used here. The SPE’s endofunctor $T$ has a different role, as its singleton shift occurs explicitly in the relative evaluation formula above.

### 14.3 The membership-level mitigation

The ambient results in Section [2](#sec:ambient-cat-two) imply a closure statement for represented presheaves in the same two-level model. Write $D(a)$ for the discrete category on the grade-two extension of $a$. The canonical discrete records form a represented object collection. To see the fixed-container test, require the object and arrow labels of a candidate to coincide and require its source, target, and identity graphs to equal a single graph $d$. The category laws then imply $d^2=1$. Test, in the fixed functor container, whether the two copies of $d$ give a functor into the discrete category on the ambient universal label. Its identity law gives $d^2=d$, forcing $d=1$. The composition law then has its discrete form. Conversely every canonical discrete record passes the test. Restricting $\mathrm{Cat}_2$ to these records gives the represented full category $\mathrm{Set}_2$ of grade-two sets. For fixed $a$, the existence of an identity-on-points functor $D(b)\to D(a)$ detects the represented subsets $b$ of $a$ in the same fixed functor container. This collects the subset labels at grade two. Applying the functor-category construction to the represented opposite of $C$ and to $\mathrm{Set}_2$ gives $[C^{\mathrm{op}},\mathrm{Set}_2]_2$. Its objects and arrows are represented presheaves and represented transformations, and its category code can serve as the next input.

The universal discrete example in Section [2](#sec:ambient-cat-two) shows that this closure of collections leaves a separate evaluation question. For unrestricted ambient inputs the ordinary evaluator can require a higher membership grade. On the admitted objects of the F-topos, the first-membership names of subset extensions carry an exact grade-two incidence graph. This is the input to the ordinary evaluation and transpose construction. The original grade-two maps and their interpreted pair recodings agree by their edges, as do the functor and component graphs discussed in Section [12](#sec:ambient-agreement). The ambient presheaf closure uses $\mathrm{Set}_2$ as target. A represented category of all F-internal presheaves would require its own collection theorem.

The discrete coherence claim can be made at the level of presheaves. For the discrete category on an admitted $X$, an internal set-valued diagram is an object over $X$ with identity transport, by Proposition [13.1](#prop:discrete-opfib). A subobject of the terminal diagram is therefore an exact represented subset of $X$. Its characteristic map is the same map that underlies the ambient two-valued diagram. The representable at $x$ has a singleton fiber at $x$ and empty fibers elsewhere, so the corresponding subset is the represented singleton. This identification respects inclusion and pullback along represented maps of discrete objects. For admitted category inputs, the finite-limit and exponential comparisons of Section [12](#sec:ambient-agreement) extend agreement to the chosen evaluation maps. Uniformly decoding all set-valued diagrams exceeds that comparison by Proposition [13.2](#prop:family-bound).

The SPE describes relative evaluation on the whole category of NF sets and ordinary topos structure on its strongly Cantorian subcategory. The ordinary F-topos proved here contains the set of all its interpreted sets, $S_*$, which is above every HU size by represented injections. Its interpreted universal set lies outside the F-category. The power-name object for $S_*$ must use some eligible urelements. If all its names were interpreted sets, their represented inclusion into $S_*$ would contradict the power-name diagonal. NF-internal size, strong Cantorianity, and represented HU size are distinct criteria. The comparison concerns the specified constructions and their universal properties.

### 14.4 Relation to Feferman’s programme

Feferman’s four criteria ask for categories of structures, functor categories between arbitrary categories, ordinary mathematics and operations on collections, and a relative consistency argument [2, pp. 9–10](#ref-feferman2013). The first two have represented ambient counterparts in MLEST. The self-containing $\mathrm{Cat}_2$ includes all category records at that grade, and the graded development also constructs represented categories for mixed signatures and represented model data. The third has two parts in this approach. The ordinary set operations and arithmetic of ETCS apply throughout the admitted F-topos, including its genuinely HU-large objects. The wider collection operations retain the graph and grade conditions of the unlimited development. For the fourth, the two-level model theorem has the explicit Erdős–Rado partition premise, and the earlier unlimited core gives a consistency theorem for its first-order reference theory [8](#ref-aljohar-feferman-core).

The represented Yoneda, Freyd, and Kan results in Section [2.1](#sec:ambient-feferman) supply particular tests of these claims. In the Yoneda result the correspondence uses the original presheaf fiber, with finite grades for the representing graphs. This puts the result on a different footing from the SPE’s shifted fiber. The represented Freyd and pointwise Kan statements make the solution-family, local-limit, and representation conditions explicit. The two-level F-topos proof and the earlier unlimited candidate have the scopes stated in their separate endpoints. Feferman’s unrestricted ambition, and the obstruction investigated by Ernst, concern the simultaneous ordinary operations under their original hypotheses. The ambient diagonal gives a concrete restriction within MLEST, while the admitted category supplies ordinary operations with a specified large object [7](#ref-ernst-unlimited).

## 15. Assembly and formal verification

The ground extension and the shifted diagram give one carrier with two extensional memberships and an exact composition table. Its protected window and numbered history give the interpretation of sets, the partial names, and the local and power naming conditions. The stratified separation proof establishes the window’s full stratified comprehension scheme. The categorical constructions then supply ETCS with choice for all admitted objects and represented graphs. The two transferred size tests give the represented injections from HU sets into $S_*$ and exclude every reverse injection. The ambient record construction and the comparison of exact graphs prove self-objecthood for $\operatorname{Cat}_2$ and the full embedding for $\operatorname{Cat}(\mathcal T)$. Together these give Theorem [1.1](#thm:main). The naturality of internal evaluation comes from internal currying on the same objects and arrows.

All steps of this model construction are available in ZFC. For the set-sized frame, ordinary first-order soundness gives consistency of the specified two-level theory relative to ZFC. The F-window and its categorical structure are exhibited on that same frame. The use of the partition theorem and of external ultrafilters here concerns the metatheory of the model construction.

The verified model endpoint in the companion repository is 

$$
\begin{gathered}
  \texttt{MLEST.HUInfinity.f\_topos\_two\_level\_from\_ER},\\[-2pt]
  \texttt{ER.ERPartitionTheorem}\quad\longrightarrow\quad
  \texttt{HasNumberedLargeWindow}.
\end{gathered}
$$

 The existential conclusion specifies the common two-level carrier, the numbered F-window, the interpreted and categorical data and the strict represented size tests. The Erdős–Rado input is a theorem argument. The proof in Section [5](#sec:block-shift) explains why the needed finite-target input follows from the classical partition theorem. The exact ambient category construction is available separately in the same development. The ordinary categorical corollaries about internal categories, families and presheaves are proved in this article.

The proof archive [4](#ref-aljohar-ftopos) records the Lean 4.36.0 trust-zero run and the Comparator against a separate reference declaration. It records acceptance by the paranoid Lean checker, Lean4Lean, Con-Leche, Con-Ron and NanoDa, plus matching hashes of repeated proof exports. The NanoDa log records no typechecking errors and one pretty-printer error when printing the axiom report. The separate endpoint axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The semantic audit file groups its checks as follows.

1.  The interpreted language and stratified comprehension.

2.  The exact all-sets object, universal set and singleton.

3.  Atomic names, tagged pairs, local graphs and power incidence.

4.  All represented maps and the ordinary ETCS laws.

5.  A single numbered history and the admitted HU number object.

6.  Strict HU size and the categorical Cantor bound.

7.  The common carrier and explicit partition hypothesis.

The resulting adherence is between the admitted graphs of the F-topos and the exact ambient category records. This allows an ordinary ETCS category with HU-large objects to coexist with a self-containing category of ambient categories. For the unlimited theory, the graded Yoneda, Freyd and Kan constructions have their own proved representation and existence hypotheses. Preserving this specific F-window in a single model of the unlimited package would require a further model theorem.

## References

<a id="ref-erdosrado"></a>

[1] P. Erdős and R. Rado. A partition calculus in set theory. *Bulletin of the American Mathematical Society*, 62(5), 427–489, 1956. <https://doi.org/10.1090/S0002-9904-1956-10036-0>.

<a id="ref-feferman2013"></a>

[2] S. Feferman. Foundations of unlimited category theory. What remains to be done. *The Review of Symbolic Logic*, 6(1), 6–15, 2013. <https://doi.org/10.1017/S1755020312000111>.

<a id="ref-feferman2011"></a>

[3] S. Feferman. Enriched stratified systems for the foundations of category theory. In G. Sommaruga, editor, *Foundational Theories of Classical and Constructive Mathematics*, pp. 127–143. Springer, Dordrecht, 2011.

<a id="ref-aljohar-ftopos"></a>

[4] Z. Al-Johar. *MLEST F-Topos, Two-Level Verified*. Lean source and verification archive `MLEST-F-Topos-Two-Level-Verified.zip`, 2026.

<a id="ref-forster-lewicki-vidrine"></a>

[5] T. Forster, A. Lewicki, and A. Vidrine. *Category Theory with Stratified Set Theory*. arXiv:1911.04704v2, 2019. <https://arxiv.org/abs/1911.04704v2>.

<a id="ref-lewicki-thesis"></a>

[6] A. Lewicki. *Categories with New Foundations*. PhD thesis, University of Cambridge, 2020. <https://doi.org/10.17863/CAM.58634>.

<a id="ref-ernst-unlimited"></a>

[7] M. Ernst. The prospects of unlimited category theory: Doing what remains to be done. *The Review of Symbolic Logic*, 8(2), 306–327, 2015. <https://doi.org/10.1017/S1755020314000495>.

<a id="ref-aljohar-feferman-core"></a>

[8] Z. Al-Johar. *A membership-raised reformulation of Feferman’s programme*. Companion manuscript and verified MLEST–Feferman Lean development, 2026.

<a id="ref-nfu-f-companion"></a>

[9] *NFU F Topos and ETCS Combined Proof*. Lean 4 companion development, 2026. Entry points `Combined.lean` and `UnifiedProof.lean`.

[^1]: University of Baghdad.
