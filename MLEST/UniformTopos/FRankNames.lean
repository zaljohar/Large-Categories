import MLEST.HUInfinity.Operations

/-! Bounded level-two sets, local F-naming graphs, and separate power names.
The rank and first-representation hypotheses are explicit interfaces for a
shifted model construction. -/
namespace MLEST.UniformTopos.FRankNames

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity (RelCode rel_read)

variable {A : Type} {m : Membership A}

/-- The first and second membership laws needed for supported LF and PR. -/
structure RankGraphLaws (m : Membership A) : Prop where
  ext1 : Ext m 1
  finite : FirstFiniteSets m
  powers : FirstPowersets m
  separate : FixedCompAt m 2

theorem RankGraphLaws.ofTwoLevel (T : TwoLevelTheory m) : RankGraphLaws m :=
  ⟨T.ext1,T.finite1,T.powers1,fun p hp => T.fixedComp p ((fixedAt_two p).mp hp)⟩

theorem RankGraphLaws.ofUnlimited (T : UnlimitedTheory m) : RankGraphLaws m :=
  ⟨T.1.1.ext1,T.1.2.1,T.1.2.2.1,T.2.1 2 le_rfl⟩

/-- The first-language laws used by the numbered history and overspill. -/
structure RankInductionLaws (m : Membership A) : Prop where
  ext1 : Ext m 1
  ind1 : IndL1 m

theorem RankInductionLaws.ofTwoLevel (T : TwoLevelTheory m) : RankInductionLaws m :=
  ⟨T.ext1,T.ind1⟩

theorem RankInductionLaws.ofTheory (T : Theory m) : RankInductionLaws m :=
  ⟨T.ext1,T.induction⟩

/-- A set whose level-two points lie within the upper first rank. -/
def Supported (m : Membership A) (U : A → Prop) (a : A) : Prop :=
  ∀ x, m 2 x a → U x

/-- A supported set whose points all lie in the partial naming domain. -/
def Object (m : Membership A) (U D : A → Prop) (a : A) : Prop :=
  Supported m U a ∧ ∀ x, m 2 x a → D x

/-- Closure of the upper rank under the actual first pair labels. -/
def PairClosed (m : Membership A) (U : A → Prop) : Prop :=
  ∀ x y p, U x → U y → Pair1 m x y p → U p

/-- A partial name function with a fixed first-pair marker. -/
def TaggedF (m : Membership A) (D : A → Prop) (tag x y : A) : Prop :=
  D x ∧ Pair1 m tag x y

/-- An interpreted pair carries a marker independently of the two
coordinates of its underlying first Kuratowski pair. -/
def TaggedPair (m : Membership A) (marker x y p : A) : Prop :=
  ∃ q, Pair1 m x y q ∧ Pair1 m marker q p

theorem tagged_pair_coordinates {marker x y x' y' p : A}
    (H : TaggedPair m marker x y p) (H' : TaggedPair m marker x' y' p) : x = x' ∧ y = y' := by
  obtain ⟨q,hq,hp⟩ := H
  obtain ⟨q',hq',hp'⟩ := H'
  have eq := (pair_coordinates hp hp').2
  subst q'
  exact pair_coordinates hq hq'

theorem tagged_pair_exists (finite : FirstFiniteSets m) (marker x y : A) :
    ∃ p, TaggedPair m marker x y p := by
  obtain ⟨q,hq⟩ := exists_pair finite x y
  obtain ⟨p,hp⟩ := exists_pair finite marker q
  exact ⟨p,q,hq,hp⟩

theorem tagged_pair_in_rank {U : A → Prop} (closed : PairClosed m U)
    {marker x y p : A} (hm : U marker) (hx : U x) (hy : U y)
    (P : TaggedPair m marker x y p) : U p := by
  obtain ⟨q,hq,hp⟩ := P
  exact closed marker q p hm (closed x y q hx hy hq) hp

theorem tagged_f_domain (finite : FirstFiniteSets m) {D : A → Prop} {tag x : A} :
    (∃ y, TaggedF m D tag x y) ↔ D x := by
  constructor
  · rintro ⟨_,h⟩
    exact h.1
  · intro h
    obtain ⟨y,hy⟩ := exists_pair finite tag x
    exact ⟨y,h,hy⟩

/-- F1, the equality of inputs and outputs. -/
theorem tagged_f_equality (ext : Ext m 1) {D : A → Prop} {tag a b x y : A}
    (f : TaggedF m D tag a x) (g : TaggedF m D tag b y) : a = b ↔ x = y := by
  constructor
  · rintro rfl
    exact pair_code_unique ext f.2 g.2
  · rintro rfl
    exact (pair_coordinates f.2 g.2).2

/-- F3, naming every interpreted set once set labels lie in the domain. -/
theorem tagged_f_names_set (finite : FirstFiniteSets m) {isSet D : A → Prop} {tag a : A}
    (included : ∀ x, isSet x → D x) (hs : isSet a) : ∃ y, TaggedF m D tag a y :=
  (tagged_f_domain finite).mpr (included a hs)

/-- F4, a pair of names lies in the domain of names. -/
theorem tagged_f_names_pair (finite : FirstFiniteSets m) {D : A → Prop}
    {tag marker a b x y p : A} (closed : PairClosed m D) (ht : D tag) (hm : D marker)
    (f : TaggedF m D tag a x) (g : TaggedF m D tag b y) (P : TaggedPair m marker x y p) :
    ∃ z, TaggedF m D tag p z :=
  (tagged_f_domain finite).mpr (tagged_pair_in_rank closed hm
    (closed tag a x ht f.1 f.2) (closed tag b y ht g.1 g.2) P)

/-- First support below a transitive lower rank makes a pair with an
outside marker a nonset. -/
theorem marked_first_pair_not_set {isSet : A → Prop} {c marker x p : A}
    (transitive : Trans m c) (lowerSupport : ∀ a, isSet a → Sub m 1 a c)
    (outside : ¬ m 1 marker c) (P : Pair1 m marker x p) : ¬ isSet p := by
  intro hp
  obtain ⟨s,t,Hs,_,Hp⟩ := P
  have hs : m 1 s c := lowerSupport p hp s ((Hp s).mpr (Or.inl rfl))
  exact outside (transitive marker s ((Hs marker).mpr rfl) hs)

/-- Every F-value is memberless after guarding interpreted membership
by sethood, provided its marker lies outside the lower rank. -/
theorem tagged_f_atom {isSet D : A → Prop} {c marker x y : A}
    (transitive : Trans m c) (lowerSupport : ∀ a, isSet a → Sub m 1 a c)
    (outside : ¬ m 1 marker c) (F : TaggedF m D marker x y) :
    ¬ isSet y ∧ ∀ z, ¬ (isSet y ∧ m 2 z y) := by
  have atom := marked_first_pair_not_set transitive lowerSupport outside F.2
  exact ⟨atom,fun _ h => atom h.1⟩

/-- The primitive interpreted pairs can themselves be chosen as atoms. -/
theorem tagged_pair_atom {isSet : A → Prop} {c marker x y p : A}
    (transitive : Trans m c) (lowerSupport : ∀ a, isSet a → Sub m 1 a c)
    (outside : ¬ m 1 marker c) (P : TaggedPair m marker x y p) :
    ¬ isSet p ∧ ∀ z, ¬ (isSet p ∧ m 2 z p) := by
  obtain ⟨_,_,hp⟩ := P
  have atom := marked_first_pair_not_set transitive lowerSupport outside hp
  exact ⟨atom,fun _ h => atom h.1⟩

/-- The exact interpreted graph using a separate pair marker. -/
def TaggedRelCode (m : Membership A) (marker g : A) (R : A → A → Prop) : Prop :=
  Rep m 2 g (fun p => ∃ x y, TaggedPair m marker x y p ∧ R x y)

def TaggedEdge (m : Membership A) (marker g x y : A) : Prop :=
  ∃ p, TaggedPair m marker x y p ∧ m 2 p g

theorem tagged_rel_read (finite : FirstFiniteSets m) {marker g : A} {R : A → A → Prop}
    (G : TaggedRelCode m marker g R) (x y : A) : TaggedEdge m marker g x y ↔ R x y := by
  constructor
  · rintro ⟨p,hp,hmem⟩
    obtain ⟨u,v,hq,h⟩ := (G p).mp hmem
    obtain ⟨rfl,rfl⟩ := tagged_pair_coordinates hp hq
    exact h
  · intro h
    obtain ⟨p,hp⟩ := tagged_pair_exists finite marker x y
    exact ⟨p,hp,(G p).mpr ⟨x,y,hp,h⟩⟩

/-- Every exact raw graph with in-rank points has a supported graph
with the same edges using the interpreted pair operation. -/
theorem supported_tagged_recoding (T : RankGraphLaws m) {U : A → Prop}
    {marker raw : A} {R : A → A → Prop}
    (closed : PairClosed m U) (hm : U marker) (G : RelCode m raw R)
    (ends : ∀ x y, R x y → U x ∧ U y) : ∃ g, Supported m U g ∧ TaggedRelCode m marker g R := by
  obtain ⟨g,H⟩ := fixed_comprehend T.separate
    (P := fun p => ∃ x y, TaggedPair m marker x y p ∧ Graph2 m raw x y) (by fo_fixed)
  have exactGraph : TaggedRelCode m marker g R := by
    intro p
    exact (H p).trans (exists_congr (fun x => exists_congr (fun y =>
      and_congr_right (fun _ => rel_read T.finite G x y))))
  refine ⟨g,?_,exactGraph⟩
  intro p hp
  obtain ⟨x,y,pair,data⟩ := (exactGraph p).mp hp
  obtain ⟨hx,hy⟩ := ends x y data
  exact tagged_pair_in_rank closed hm hx hy pair

/-- Every supported subset of an object is again an object. -/
theorem object_of_subset {U D : A → Prop} {a s : A}
    (ha : Object m U D a) (sub : Sub m 2 s a) : Object m U D s :=
  ⟨fun x hx => ha.1 x (sub x hx),fun x hx => ha.2 x (sub x hx)⟩

/-- The local naming graph is an exact level-two label supported in the
upper rank. The object hypothesis supplies the naming-domain condition
without using the possibly external domain predicate in comprehension. -/
theorem supported_lf (T : RankGraphLaws m) {U D : A → Prop} {tag a : A}
    (pairClosed : PairClosed m U) (tagInRank : U tag) (ha : Object m U D a) :
    ∃ g, Supported m U g ∧
      Rep m 2 g (fun p => ∃ x y, m 2 x a ∧ TaggedF m D tag x y ∧ Pair1 m x y p) := by
  obtain ⟨g,G⟩ := fixed_comprehend T.separate
    (P := fun p => ∃ x y, m 2 x a ∧ Pair1 m tag x y ∧ Pair1 m x y p) (by fo_fixed)
  refine ⟨g,?_,?_⟩
  · intro p hp
    obtain ⟨x,y,hx,hy,hp'⟩ := (G p).mp hp
    have xInRank := ha.1 x hx
    exact pairClosed x y p xInRank (pairClosed tag x y tagInRank xInRank hy) hp'
  · intro p
    apply (G p).trans
    constructor
    · rintro ⟨x,y,hx,hy,hp⟩
      exact ⟨x,y,hx,⟨ha.2 x hx,hy⟩,hp⟩
    · rintro ⟨x,y,hx,hy,hp⟩
      exact ⟨x,y,hx,hy.2,hp⟩

/-- Local F graphs are also supported when represented with atomic
interpreted pair codes. -/
theorem supported_lf_tagged (T : RankGraphLaws m) {U D : A → Prop}
    {tag marker a : A} (closed : PairClosed m U) (ht : U tag) (hm : U marker)
    (ha : Object m U D a) :
    ∃ g, Supported m U g ∧ TaggedRelCode m marker g (fun x y => m 2 x a ∧ TaggedF m D tag x y) := by
  obtain ⟨raw,_,Raw⟩ := supported_lf T closed ht ha
  have rawGraph : RelCode m raw (fun x y => m 2 x a ∧ TaggedF m D tag x y) := by
    intro p
    exact (Raw p).trans (exists_congr (fun x => exists_congr (fun y => by tauto)))
  apply supported_tagged_recoding T closed hm rawGraph
  intro x y h
  have hx := ha.1 x h.1
  exact ⟨hx,closed tag x y ht hx h.2.2⟩

/-- The first membership of a source name reads the subset it represents. -/
def PureName (m : Membership A) (a n : A) : Prop :=
  ∀ x, m 1 x n → m 2 x a

/-- Exact power-name and incidence conditions. Names may be outside the
interpreted sethood. Each raw level-two subset occurs as a unique row. -/
structure PowerIncidence (m : Membership A) (U D : A → Prop) (a e r : A) : Prop where
  object : Object m U D e
  supported : Supported m U r
  power : Rep m 2 e (PureName m a)
  incidence : RelCode m r (fun n x => m 2 n e ∧ m 2 x a ∧ m 1 x n)
  names : ∀ s, Sub m 2 s a → ∃! n, m 2 n e ∧ ∀ x, m 2 x s ↔ Graph2 m r n x

/-- First source extensions and boundedness of their power names give a
represented, supported power-name object and an exact incidence graph. -/
theorem supported_pr (T : RankGraphLaws m) {U D : A → Prop} {a : A}
    (pairClosed : PairClosed m U) (inRank : ∀ x, D x → U x)
    (firstRep : ∀ s, Object m U D s → ∃ n, Rep m 1 n (fun x => m 2 x s))
    (nameBound : ∀ n, PureName m a n → D n) (ha : Object m U D a) :
    ∃ e r, PowerIncidence m U D a e r := by
  obtain ⟨b,B⟩ := firstRep a ha
  obtain ⟨p,P⟩ := T.powers b
  obtain ⟨e,E⟩ := fixed_comprehend T.separate
    (P := fun n => m 1 n p) (by fo_fixed)
  have namesRead : Rep m 2 e (PureName m a) := by
    intro n
    refine (E n).trans ((P n).trans ?_)
    exact ⟨fun h x hx => (B x).mp (h x hx),fun h x hx => (B x).mpr (h x hx)⟩
  have heD (n : A) (hn : m 2 n e) : D n := nameBound n ((namesRead n).mp hn)
  have he : Object m U D e := ⟨fun n hn => inRank n (heD n hn),heD⟩
  obtain ⟨r,R⟩ := fixed_comprehend T.separate
    (P := fun q => ∃ n x, Pair1 m n x q ∧ m 2 n e ∧ m 2 x a ∧ m 1 x n) (by fo_fixed)
  have incidence : RelCode m r (fun n x => m 2 n e ∧ m 2 x a ∧ m 1 x n) := R
  have hr : Supported m U r := by
    intro q hq
    obtain ⟨n,x,h,hne,hxa,_⟩ := (R q).mp hq
    exact pairClosed n x q (he.1 n hne) (ha.1 x hxa) h
  have row (n : A) (hn : m 2 n e) (x : A) : Graph2 m r n x ↔ m 1 x n := by
    refine (rel_read T.finite incidence n x).trans ?_
    exact ⟨fun h => h.2.2,fun h => ⟨hn,((namesRead n).mp hn) x h,h⟩⟩
  refine ⟨e,r,⟨he,hr,namesRead,incidence,?_⟩⟩
  intro s sub
  obtain ⟨n,N⟩ := firstRep s (object_of_subset ha sub)
  have hn := (namesRead n).mpr (fun x h => sub x ((N x).mp h))
  refine ⟨n,⟨hn,fun x => ((N x).symm.trans (row n hn x).symm)⟩,?_⟩
  rintro k ⟨hk,read⟩
  exact T.ext1 k n (fun x => (row k hk x).symm.trans ((read x).symm.trans (N x).symm))

/-- Incidence using interpreted pairs. The represented relation and
its rows are exact. -/
structure TaggedPowerIncidence (m : Membership A) (U D : A → Prop) (marker a e r : A) : Prop where
  object : Object m U D e
  supported : Supported m U r
  power : Rep m 2 e (PureName m a)
  incidence : TaggedRelCode m marker r (fun n x => m 2 n e ∧ m 2 x a ∧ m 1 x n)
  names : ∀ s, Sub m 2 s a → ∃! n, m 2 n e ∧ ∀ x, m 2 x s ↔ TaggedEdge m marker r n x

/-- Power names and transposition data are unchanged by switching to
atomic interpreted pair codes for the incidence graph. -/
theorem power_incidence_tagged (T : RankGraphLaws m) {U D : A → Prop}
    {marker a e r : A} (closed : PairClosed m U) (hm : U marker) (ha : Object m U D a)
    (P : PowerIncidence m U D a e r) : ∃ q, TaggedPowerIncidence m U D marker a e q := by
  obtain ⟨q,hq,Q⟩ := supported_tagged_recoding T closed hm P.incidence
    (fun n x h => ⟨P.object.1 n h.1,ha.1 x h.2.1⟩)
  have read (n x : A) : TaggedEdge m marker q n x ↔ Graph2 m r n x :=
    (tagged_rel_read T.finite Q n x).trans (rel_read T.finite P.incidence n x).symm
  refine ⟨q,⟨P.object,hq,P.power,Q,?_⟩⟩
  intro s hs
  obtain ⟨n,⟨hn,row⟩,unique⟩ := P.names s hs
  exact ⟨n,⟨hn,fun x => (row x).trans (read n x).symm⟩,
    fun k hk => unique k ⟨hk.1,fun x => (hk.2 x).trans (read k x)⟩⟩

/-- The external union of the standard stages is the partial domain. -/
def StageDomain (stage : Nat → A → Prop) (x : A) : Prop := ∃ n, stage n x

/-- An actual sequence of represented first powers. -/
structure FirstPowerHistory (m : Membership A) where
  label : Nat → A
  step : ∀ n, Rep m 1 (label (n + 1)) (fun x => Sub m 1 x (label n))

namespace FirstPowerHistory

variable (history : FirstPowerHistory m)

def stage (n : Nat) (x : A) : Prop := m 1 x (history.label n)

theorem transitive (base : Trans m (history.label 0)) (n : Nat) :
    Trans m (history.label n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    intro x y hxy hy
    have hx := (history.step n y).mp hy x hxy
    exact (history.step n x).mpr (fun z hzx => ih z x hzx hx)

theorem stage_mono (base : Trans m (history.label 0)) {n k : Nat} (le : n ≤ k)
    {x : A} (hx : history.stage n x) : history.stage k x := by
  induction le with
  | refl => exact hx
  | @step j _ ih =>
    exact (history.step j x).mpr (fun y hy => history.transitive base j y x hy ih)

theorem pair_closed (base : Trans m (history.label 0)) :
    PairClosed m (StageDomain history.stage) := by
  intro x y p ⟨i,hi⟩ ⟨j,hj⟩ hpair
  let k := max i j
  have hx : history.stage k x := history.stage_mono base (Nat.le_max_left i j) hi
  have hy : history.stage k y := history.stage_mono base (Nat.le_max_right i j) hj
  obtain ⟨s,t,Hs,Ht,Hp⟩ := hpair
  have hs : history.stage (k + 1) s :=
    (history.step k s).mpr (fun z hz => ((Hs z).mp hz).symm ▸ hx)
  have ht : history.stage (k + 1) t := (history.step k t).mpr (fun z hz => by
    rcases (Ht z).mp hz with rfl | rfl
    · exact hx
    · exact hy)
  refine ⟨k + 2,(history.step (k + 1) p).mpr ?_⟩
  intro z hz
  rcases (Hp z).mp hz with rfl | rfl
  · exact hs
  · exact ht

/-- The next actual first power contains every first subset of this stage. -/
theorem subset_bound (n : Nat) {p : A} (sub : ∀ x, m 1 x p → history.stage n x) :
    history.stage (n + 1) p := (history.step n p).mpr sub

end FirstPowerHistory

/-- The data required of the shifted cut. `objectBound` is the conclusion
of the boundedness argument for internally represented point sets.
`powerBound` asks for a standard-stage bound on all first subset names. -/
structure CutoffData (m : Membership A) (U : A → Prop) (stage : Nat → A → Prop) : Prop where
  pairClosed : PairClosed m U
  inside : ∀ n x, stage n x → U x
  firstRep : ∀ s, Object m U (StageDomain stage) s → ∃ n, Rep m 1 n (fun x => m 2 x s)
  objectBound : ∀ a, Object m U (StageDomain stage) a → ∃ n, ∀ x, m 2 x a → stage n x
  powerBound : ∀ n, ∃ k, ∀ p, (∀ x, m 1 x p → stage n x) → stage k p

/-- Actual first powers supply the name-bound field. The separate
boundedness premise concerns the level-two extensions of admitted objects. -/
theorem cutoff_of_history {U : A → Prop} (history : FirstPowerHistory m)
    (pairClosed : PairClosed m U) (inside : ∀ n x, history.stage n x → U x)
    (firstRep : ∀ s, Object m U (StageDomain history.stage) s → ∃ n, Rep m 1 n (fun x => m 2 x s))
    (bounded : ∀ a, Object m U (StageDomain history.stage) a →
      ∃ n, ∀ x, m 2 x a → history.stage n x) : CutoffData m U history.stage :=
  ⟨pairClosed,inside,firstRep,bounded,fun n => ⟨n + 1,fun _ sub => history.subset_bound n sub⟩⟩

/-- First-language induction gives overspill for a definable predicate
on the natural-object labels. The nonstandard label is an input from
the model construction. -/
theorem first_overspill (T : RankInductionLaws m) {P : A → Prop} (definable : DefAt m 2 P)
    (numeral : Nat → A) (zero : Zero m (numeral 0))
    (successor : ∀ n, Succ m (numeral n) (numeral (n + 1)))
    (nonstandard : ∃ i, NatObj m i ∧ ¬ ∃ n, numeral n = i)
    (standard : ∀ n, P (numeral n)) : ∃ i, NatObj m i ∧ (¬ ∃ n, numeral n = i) ∧ P i := by
  classical
  obtain ⟨formula,low,read⟩ := definable
  by_contra missing
  have toStandard (i : A) (hi : NatObj m i) (h : P i) : ∃ n, numeral n = i := by
    by_contra h'
    exact missing ⟨i,hi,h',h⟩
  have step (a b : A) (ha : NatObj m a) (hs : Succ m a b) (h : formula.sat m a) :
      formula.sat m b := by
    obtain ⟨n,rfl⟩ := toStandard a ha ((read a).mp h)
    have eq : b = numeral (n + 1) := T.ext1 b (numeral (n + 1))
      (fun x => (hs x).trans ((successor n x).symm))
    rw [eq]
    exact (read _).mpr (standard _)
  obtain ⟨i,hi,hnot⟩ := nonstandard
  exact hnot (toStandard i hi ((read i).mp
    (T.ind1 formula low (numeral 0) zero ((read _).mpr (standard 0)) step i hi)))

/-- Every nonstandard natural label contains each standard numeral.
For each fixed k, first-language induction says that a label is one of
the first k+1 numerals or contains numeral k. -/
theorem first_nonstandard_above (T : RankInductionLaws m) (finite : FirstFiniteSets m)
    (numeral : Nat → A) (zero : Zero m (numeral 0))
    (successor : ∀ n, Succ m (numeral n) (numeral (n + 1)))
    {i : A} (hi : NatObj m i) (nonstandard : ¬ ∃ n, numeral n = i) (k : Nat) :
    m 1 (numeral k) i := by
  let early := (List.range (k + 1)).map numeral
  obtain ⟨d,D⟩ := finite early
  let formula : Formula A := .disj (.mem 1 (.var 0) (.par d))
    (.mem 1 (.par (numeral k)) (.var 0))
  have low : formula.belowLevel 2 := by simp [formula,Formula.belowLevel]
  have read (x : A) : formula.sat m x ↔ x ∈ early ∨ m 1 (numeral k) x := by
    change (m 1 x d ∨ m 1 (numeral k) x) ↔ _
    exact or_congr_left (D x)
  have base : formula.sat m (numeral 0) := (read _).mpr
    (Or.inl (List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩))
  have step (a b : A) (_ : NatObj m a) (s : Succ m a b) (h : formula.sat m a) :
      formula.sat m b := by
    apply (read b).mpr
    rcases (read a).mp h with earlyA | memberA
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp earlyA
      have eq : b = numeral (n + 1) := T.ext1 b (numeral (n + 1))
        (fun x => (s x).trans ((successor n x).symm))
      by_cases nLess : n < k
      · exact Or.inl (List.mem_map.mpr ⟨n + 1,List.mem_range.mpr (by omega),eq.symm⟩)
      · have nk : n = k := by
          have := List.mem_range.mp hn
          omega
        exact Or.inr ((s (numeral k)).mpr (Or.inr (congrArg numeral nk).symm))
    · exact Or.inr ((s (numeral k)).mpr (Or.inl memberA))
  rcases (read i).mp (T.ind1 formula low (numeral 0) zero base step i hi) with earlyI | hi'
  · obtain ⟨n,_,eq⟩ := List.mem_map.mp earlyI
    exact False.elim (nonstandard ⟨n,eq⟩)
  · exact hi'

/-- A first-coded rank history extending the standard power stages.
The source rank graph respects first-membership order. The
boundedness argument uses ordinary L1 induction on the exact
first-graph formula. -/
structure FirstIndexedHistory (m : Membership A) (history : FirstPowerHistory m) where
  graph : A
  numeral : Nat → A
  zero : Zero m (numeral 0)
  successor : ∀ n, Succ m (numeral n) (numeral (n + 1))
  nonstandard : ∃ i, NatObj m i ∧ ¬ ∃ n, numeral n = i
  standardRank : ∀ n, FirstGraph2 m graph (numeral n) (history.label n)
  ordered : ∀ i j p q, FirstGraph2 m graph i p → FirstGraph2 m graph j q →
    m 1 i j → Sub m 1 p q

/-- Every standard stage is below the value at a nonstandard index. -/
theorem numbered_stages_below (T : RankInductionLaws m) (finite : FirstFiniteSets m)
    {history : FirstPowerHistory m} (run : FirstIndexedHistory m history) {i p : A}
    (hi : NatObj m i) (nonstandard : ¬ ∃ n, run.numeral n = i)
    (value : FirstGraph2 m run.graph i p) (n : Nat) : Sub m 1 (history.label n) p := by
  have order := first_nonstandard_above T finite run.numeral run.zero run.successor hi nonstandard n
  exact run.ordered _ _ _ _ (run.standardRank n) value order

/-- A self-free nonstandard rank within the upper rank gives a point
omitted by the name domain. Its first extension bounds all standard stages. -/
theorem numbered_domain_proper (T : RankInductionLaws m) (finite : FirstFiniteSets m)
    {U : A → Prop} {history : FirstPowerHistory m} (run : FirstIndexedHistory m history) {i p : A}
    (hi : NatObj m i) (nonstandard : ¬ ∃ n, run.numeral n = i)
    (value : FirstGraph2 m run.graph i p) (pIn : U p) (membersIn : ∀ x, m 1 x p → U x)
    (selfFree : ¬ m 1 p p) : (∀ n x, history.stage n x → U x) ∧ U p ∧ ¬ StageDomain history.stage p := by
  have bound := numbered_stages_below T finite run hi nonstandard value
  exact ⟨fun n x hx => membersIn x (bound n x hx),pIn,
    fun ⟨n,hp⟩ => selfFree (bound n p hp)⟩

/-- Any level-two extension with a first representative and points in
the standard-stage union is already bounded in one standard stage. -/
theorem numbered_history_bounded (T : RankInductionLaws m) (finite : FirstFiniteSets m)
    {history : FirstPowerHistory m}
    (run : FirstIndexedHistory m history) {a b : A}
    (B : Rep m 1 b (fun x => m 2 x a)) (dom : ∀ x, m 2 x a → StageDomain history.stage x) :
    ∃ n, ∀ x, m 2 x a → history.stage n x := by
  classical
  by_contra h
  let P : A → Prop := fun i => ∃ p x, FirstGraph2 m run.graph i p ∧ m 1 x b ∧ ¬ m 1 x p
  have definable : DefAt m 2 P := by
    dsimp [P]
    fo_def
  have standard (n : Nat) : P (run.numeral n) := by
    have missing : ∃ x, m 2 x a ∧ ¬ history.stage n x := by
      by_contra h'
      exact h ⟨n,fun x hx => by
        by_contra hnot
        exact h' ⟨x,hx,hnot⟩⟩
    obtain ⟨x,hx,hnot⟩ := missing
    exact ⟨history.label n,x,run.standardRank n,(B x).mpr hx,hnot⟩
  obtain ⟨i,hi,hnon,p,x,rank,hx,hout⟩ := first_overspill T definable
    run.numeral run.zero run.successor run.nonstandard standard
  obtain ⟨k,hk⟩ := dom x ((B x).mp hx)
  exact hout (numbered_stages_below T finite run hi hnon rank k x hk)

/-- A numbered first power history supplies both standard-stage closure
and the required bound on every admitted object's extension. -/
theorem cutoff_of_numbered_history (T : RankInductionLaws m) (finite : FirstFiniteSets m)
    {U : A → Prop} {history : FirstPowerHistory m}
    (run : FirstIndexedHistory m history) (pairClosed : PairClosed m U)
    (inside : ∀ n x, history.stage n x → U x)
    (firstRep : ∀ s, Object m U (StageDomain history.stage) s → ∃ n, Rep m 1 n (fun x => m 2 x s)) :
    CutoffData m U history.stage := by
  apply cutoff_of_history history pairClosed inside firstRep
  intro a ha
  obtain ⟨b,B⟩ := firstRep a ha
  exact numbered_history_bounded T finite run B ha.2

/-- The stage bounds yield PR on all objects of the partial domain. -/
theorem cutoff_pr (T : RankGraphLaws m) {U : A → Prop} {stage : Nat → A → Prop}
    (cut : CutoffData m U stage) {a : A} (ha : Object m U (StageDomain stage) a) :
    ∃ e r, PowerIncidence m U (StageDomain stage) a e r := by
  obtain ⟨n,hn⟩ := cut.objectBound a ha
  obtain ⟨k,hk⟩ := cut.powerBound n
  apply supported_pr T cut.pairClosed (fun x ⟨i,hx⟩ => cut.inside i x hx) cut.firstRep _ ha
  intro p hp
  exact ⟨k,hk p (fun x hx => hn x (hp x hx))⟩

/-- A rank cut with an in-rank tag has both supported local names and
supported exact incidence for every admitted object. -/
theorem cutoff_lf_pr (T : RankGraphLaws m) {U : A → Prop} {stage : Nat → A → Prop}
    (cut : CutoffData m U stage) {a tag : A} (tagInRank : U tag)
    (ha : Object m U (StageDomain stage) a) :
    (∃ g, Supported m U g ∧
      Rep m 2 g (fun p => ∃ x y, m 2 x a ∧ TaggedF m (StageDomain stage) tag x y ∧ Pair1 m x y p)) ∧
    ∃ e r, PowerIncidence m U (StageDomain stage) a e r :=
  ⟨supported_lf T cut.pairClosed tagInRank ha,cutoff_pr T cut ha⟩

#print axioms tagged_f_equality
#print axioms tagged_f_atom
#print axioms tagged_f_names_set
#print axioms tagged_f_names_pair
#print axioms tagged_pair_atom
#print axioms supported_tagged_recoding
#print axioms supported_lf_tagged
#print axioms power_incidence_tagged
#print axioms supported_lf
#print axioms supported_pr
#print axioms FirstPowerHistory.pair_closed
#print axioms cutoff_of_history
#print axioms first_overspill
#print axioms first_nonstandard_above
#print axioms numbered_history_bounded
#print axioms numbered_domain_proper
#print axioms cutoff_of_numbered_history
#print axioms cutoff_pr
#print axioms cutoff_lf_pr

end MLEST.UniformTopos.FRankNames
