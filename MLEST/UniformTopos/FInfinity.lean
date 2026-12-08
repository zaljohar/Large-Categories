import MLEST.UniformTopos.FClassifier
import MLEST.HUInfinity.NNO

/-! Natural numbers in the full represented category obtained from exact
subset names, with no uniformity condition on the recursion targets. -/
namespace MLEST.UniformTopos.FFiniteLimits

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.HUInfinity
open MLEST.UniformTopos.FExponentials

variable {A : Type} {m : Membership A}

private theorem separation (U : TwoLevelTheory m) : FixedCompAt m 2 :=
  (GraphLaws.ofTwoLevel U).separate

section Recursion

private theorem hu_points_at_two (U : TwoLevelTheory m) : ∃ o one two : A,
    HU m o ∧ HU m one ∧ HU m two ∧ o ≠ one ∧
    Rep m 2 o (fun _ => False) ∧ Rep m 2 one (fun x => x=o) ∧
    Rep m 2 two (fun x => x=o ∨ x=one) := by
  have L := U.at2
  have ext := U.ext1
  obtain ⟨o,ho⟩ := U.finite1 []
  have huO : HU m o := hu_first_collection L.comp L.uc ext (fun x hx => False.elim (by simpa using (ho x).mp hx))
  obtain ⟨one,h1⟩ := U.finite1 [o]
  have hu1 : HU m one := hu_first_collection L.comp L.uc ext (fun x hx => by
    have eq : x=o := by simpa using (h1 x).mp hx
    exact eq.symm ▸ huO)
  obtain ⟨two,h2⟩ := U.finite1 [o,one]
  have hu2 : HU m two := by
    apply hu_first_collection L.comp L.uc ext
    intro x hx
    have h : x=o ∨ x=one := by simpa using (h2 x).mp hx
    rcases h with rfl | rfl
    · exact huO
    · exact hu1
  have ne : o ≠ one := by
    intro h
    have hh : m 1 o one := (h1 o).mpr (by simp)
    have : m 1 o o := h.symm ▸ hh
    simpa using (ho o).mp this
  exact ⟨o,one,two,huO,hu1,hu2,ne,
    fun x => (hu_uniform huO x).symm.trans (by simpa using ho x),
    fun x => (hu_uniform hu1 x).symm.trans (by simpa using h1 x),
    fun x => (hu_uniform hu2 x).symm.trans (by simpa using h2 x)⟩

private theorem represented_map (U : TwoLevelTheory m) {a b : A} {R : A → A → Prop}
    (definable : FixedDefAt m 2 (fun p => ∃ x y, Pair1 m x y p ∧ R x y))
    (typed : ∀ x y, R x y → m 2 x a ∧ m 2 y b)
    (total : ∀ x, m 2 x a → ∃! y, R x y) :
    ∃ g, MapOn m g a b ∧ ∀ x y, Graph2 m g x y ↔ R x y := by
  obtain ⟨g, G⟩ := fixed_comprehend (separation U) definable
  exact ⟨g, map_of_rel U.finite1 G typed total, rel_read U.finite1 G⟩

/-- Induction for every grade-two representable predicate on the HU number object. -/
private theorem hu_induction (U : TwoLevelTheory m) {n z s : A}
    (N : NNOAt m n z s) {P : A → Prop}
    (hdef : FixedDefAt m 2 (fun i => m 2 i n ∧ P i))
    (hz : P z)
    (hs : ∀ i j, Graph2 m s i j → P i → P j) :
    ∀ i, m 2 i n → P i := by
  have L := U.at2
  obtain ⟨d, D⟩ := fixed_comprehend (separation U) hdef
  have Dsub : Sub m 2 d n := fun i hi => ((D i).mp hi).1
  have huD : HU m d := hu_subset L.comp L.uc N.1 Dsub
  have sD (i j : A) (hi : m 2 i d) (hij : Graph2 m s i j) : m 2 j d :=
    (D j).mpr ⟨(graph_endpoints N.2.2.1 hij).2, hs i j hij ((D i).mp hi).2⟩
  obtain ⟨s', SD, SDread⟩ := represented_map U
    (a := d) (b := d) (R := fun i j => m 2 i d ∧ Graph2 m s i j)
    (by fo_fixed)
    (fun i j h => ⟨h.1,sD i j h.1 h.2⟩) (by
      intro i hi
      obtain ⟨j, hj, _⟩ := N.2.2.1.2 i (Dsub i hi)
      exact ⟨j, ⟨hi,hj.2⟩, fun y hy => graph_functional N.2.2.1 hy.2 hj.2⟩)
  obtain ⟨g, G, _⟩ := N.2.2.2 d huD s' SD z ((D z).mpr ⟨N.2.1,hz⟩)
  have G' : RecAt m n z s n s z g := by
    refine ⟨⟨?_,?_⟩,G.2.1,?_⟩
    · intro p hp
      obtain ⟨a,b,hp',ha,hb⟩ := G.1.1 p hp
      exact ⟨a,b,hp',ha,Dsub b hb⟩
    · intro a ha
      obtain ⟨b,hb,_⟩ := G.1.2 a ha
      exact ⟨b,⟨Dsub b hb.1,hb.2⟩,fun b' hb' => graph_functional G.1 hb'.2 hb.2⟩
    · intro i j a b hij hia hab
      exact G.2.2 i j a b hij hia
        ((SDread a b).mpr ⟨(graph_endpoints G.1 hia).2,hab⟩)
  obtain ⟨id, ID, IDread⟩ := represented_map U
    (a := n) (b := n) (R := fun i j => m 2 i n ∧ i = j)
    (by fo_fixed)
    (by rintro i j ⟨hi,rfl⟩; exact ⟨hi,hi⟩)
    (by intro i hi; exact ⟨i,⟨hi,rfl⟩,fun j hj => hj.2.symm⟩)
  have ID' : RecAt m n z s n s z id := by
    refine ⟨ID,(IDread z z).mpr ⟨N.2.1,rfl⟩,?_⟩
    intro i j a b hij hia hab
    have eq := ((IDread i a).mp hia).2
    subst a
    exact (IDread j b).mpr ⟨(graph_endpoints N.2.2.1 hij).2,
      graph_functional N.2.2.1 hij hab⟩
  have same : g = id := by
    obtain ⟨k,_,uniq⟩ := N.2.2.2 n N.1 s N.2.2.1 z N.2.1
    exact (uniq g G').trans (uniq id ID').symm
  intro i hi
  have Gii : Graph2 m g i i := same ▸ (IDread i i).mpr ⟨hi,rfl⟩
  exact ((D i).mp (graph_endpoints G.1 Gii).2).2

/-- A represented tagged copy of 1+N and its shift witness the injectivity
and zero exclusion of the successor of the HU recursion object. -/
private theorem hu_successor (U : TwoLevelTheory m) {n z s : A} (N : NNOAt m n z s) :
    (∀ i, ¬ Graph2 m s i z) ∧
    (∀ i j k, Graph2 m s i k → Graph2 m s j k → i = j) := by
  have L := U.at2
  have fin := U.finite1
  have ext := U.ext1
  obtain ⟨zero,one,_,H0,H1,_,hne,_,_,_⟩ := hu_points_at_two U
  obtain ⟨q,Hq⟩ := exists_pair fin zero z
  let X' : A → Prop := fun x => x = q ∨ ∃ i, m 2 i n ∧ Pair1 m one i x
  obtain ⟨X,Xcode⟩ := fixed_comprehend (separation U) (P := X')
    (by dsimp [X']; fo_fixed)
  have qX : m 2 q X := (Xcode q).mpr (Or.inl rfl)
  have tagX (i v : A) (hi : m 2 i n) (hv : Pair1 m one i v) : m 2 v X :=
    (Xcode v).mpr (Or.inr ⟨i,hi,hv⟩)
  have HuX : HU m X := by
    apply hu_collection L.comp L.uc
    intro x hx
    rcases (Xcode x).mp hx with rfl | ⟨i,hi,hx⟩
    · exact hu_pair L.comp L.uc ext H0 (hu_member2 N.1 N.2.1) Hq
    · exact hu_pair L.comp L.uc ext H1 (hu_member2 N.1 hi) hx
  have disjoint (i : A) (H : Pair1 m one i q) : False :=
    hne (pair_coordinates Hq H).1
  let R : A → A → Prop := fun v w =>
    (v = q ∧ Pair1 m one z w) ∨
      ∃ i j, Pair1 m one i v ∧ Graph2 m s i j ∧ Pair1 m one j w
  obtain ⟨f,F,Fread⟩ := represented_map U (a := X) (b := X)
    (R := R) (by dsimp [R]; fo_fixed) (by
      intro v w hvw
      rcases hvw with ⟨rfl,hw⟩ | ⟨i,j,hv,hij,hw⟩
      · exact ⟨qX,tagX z w N.2.1 hw⟩
      · exact ⟨tagX i v (graph_endpoints N.2.2.1 hij).1 hv,
          tagX j w (graph_endpoints N.2.2.1 hij).2 hw⟩) (by
      intro v hv
      rcases (Xcode v).mp hv with rfl | ⟨i,hi,hvi⟩
      · obtain ⟨w,hw⟩ := exists_pair fin one z
        refine ⟨w,Or.inl ⟨rfl,hw⟩,?_⟩
        rintro w' (⟨_,hw'⟩ | ⟨a,b,ha,_,_⟩)
        · exact pair_code_unique ext hw' hw
        · exact (disjoint a ha).elim
      · obtain ⟨j,hj,_⟩ := N.2.2.1.2 i hi
        obtain ⟨w,hw⟩ := exists_pair fin one j
        refine ⟨w,Or.inr ⟨i,j,hvi,hj.2,hw⟩,?_⟩
        rintro w' (⟨hvq,_⟩ | ⟨a,b,ha,hab,hw'⟩)
        · exact (disjoint i (hvq ▸ hvi)).elim
        · have ea : a = i := (pair_coordinates ha hvi).2
          subst a
          have eb : b = j := graph_functional N.2.2.1 hab hj.2
          subst b
          exact pair_code_unique ext hw' hw)
  obtain ⟨g,G,_⟩ := N.2.2.2 X HuX f F q qX
  let Good : A → Prop := fun i =>
    (i = z ∧ Graph2 m g i q) ∨
      ∃ j v, Graph2 m s j i ∧ Pair1 m one j v ∧ Graph2 m g i v
  have step (i j : A) (hij : Graph2 m s i j) (hi : Good i) :
      ∀ v, Pair1 m one i v → Graph2 m g j v := by
    intro v hv
    rcases hi with ⟨rfl,hi⟩ | ⟨a,u,hai,hu,hi⟩
    · exact G.2.2 i j q v hij hi ((Fread q v).mpr (Or.inl ⟨rfl,hv⟩))
    · exact G.2.2 i j u v hij hi ((Fread u v).mpr (Or.inr ⟨a,i,hu,hai,hv⟩))
  have good : ∀ i, m 2 i n → Good i :=
    hu_induction U N (by dsimp [Good]; fo_fixed) (Or.inl ⟨rfl,G.2.1⟩) (by
      intro i j hij hi
      obtain ⟨v,hv⟩ := exists_pair fin one i
      exact Or.inr ⟨i,v,hij,hv,step i j hij hi v hv⟩)
  have atStep (i j : A) (hij : Graph2 m s i j) (v : A) (hv : Pair1 m one i v) :
      Graph2 m g j v := step i j hij (good i (graph_endpoints N.2.2.1 hij).1) v hv
  constructor
  · intro i hi
    obtain ⟨v,hv⟩ := exists_pair fin one i
    have eq := graph_functional G.1 (atStep i z hi v hv) G.2.1
    exact disjoint i (eq ▸ hv)
  · intro i j k hi hj
    obtain ⟨v,hv⟩ := exists_pair fin one i
    obtain ⟨w,hw⟩ := exists_pair fin one j
    have eq := graph_functional G.1 (atStep i k hi v hv) (atStep j k hj w hw)
    exact (pair_coordinates (eq ▸ hv) hw).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Exact names for all represented subsets of a product let HU recursion
run into the entire target, using every exact grade-two map. -/
theorem recursion_of_subset_names (U : TwoLevelTheory m) {n z s X f x p e r' : A}
    (N : NNOAt m n z s) (F : MapOn m f X X) (hx : m 2 x X)
    (P : ProductOn m p n X) (names : NamesAllSubsets m p e r') :
    ∃! g, RecAt m n z s X f x g := by
  have hs := N.2.2.1
  obtain ⟨zero,injective⟩ := hu_successor U N
  let Closed (q : A) : Prop := NamedEdge m r' q z x ∧
    ∀ i j u v, Graph2 m s i j → NamedEdge m r' q i u →
      Graph2 m f u v → NamedEdge m r' q j v
  let R (i y : A) : Prop := m 2 i n ∧ m 2 y X ∧
    ∀ q, m 2 q e → Closed q → NamedEdge m r' q i y
  obtain ⟨r,HR⟩ := fixed_comprehend (separation U)
    (P := fun t => ∃ i y, Pair1 m i y t ∧ R i y)
    (by dsimp [R,Closed,NamedEdge]; fo_fixed)
  have RR : RelCode m r R := HR
  have read := rel_read U.finite1 RR
  have ends (i y : A) (h : Graph2 m r i y) : m 2 i n ∧ m 2 y X :=
    ⟨((read i y).mp h).1,((read i y).mp h).2.1⟩
  have seed : Graph2 m r z x :=
    (read z x).mpr ⟨N.2.1,hx,fun _ _ h => h.1⟩
  have step (i j u v : A) (hij : Graph2 m s i j) (hiu : Graph2 m r i u)
      (huv : Graph2 m f u v) : Graph2 m r j v :=
    (read j v).mpr ⟨(graph_endpoints hs hij).2,(graph_endpoints F huv).2,
      fun q hq hc => hc.2 i j u v hij (((read i u).mp hiu).2.2 q hq hc) huv⟩
  have least {q : A} (Q : Sub m 2 q p) (qz : Graph2 m q z x)
      (qstep : ∀ i j u v, Graph2 m s i j → Graph2 m q i u →
        Graph2 m f u v → Graph2 m q j v)
      (i y : A) (h : Graph2 m r i y) : Graph2 m q i y := by
    obtain ⟨k,⟨hk,row⟩,_⟩ := names q Q
    have eq (u v : A) : Graph2 m q u v ↔ NamedEdge m r' k u v := by
      constructor
      · rintro ⟨p,pair,hm⟩
        exact ⟨p,pair,(row p).mp hm⟩
      · rintro ⟨p,pair,hm⟩
        exact ⟨p,pair,(row p).mpr hm⟩
    have closed : Closed k :=
      ⟨(eq z x).mp qz,fun a b c d hab hac hcd =>
        (eq b d).mp (qstep a b c d hab ((eq a c).mpr hac) hcd)⟩
    exact (eq i y).mpr (((read i y).mp h).2.2 k hk closed)
  let D (i y : A) : Prop := (i = z ∧ y = x) ∨
    ∃ a b, Graph2 m s a i ∧ Graph2 m r a b ∧ Graph2 m f b y
  obtain ⟨d,HD⟩ := fixed_comprehend (separation U)
    (P := fun t => ∃ i y, Pair1 m i y t ∧ D i y)
    (by dsimp [D]; fo_fixed)
  have DD : RelCode m d D := HD
  have dRead := rel_read U.finite1 DD
  have dToR (i y : A) (h : D i y) : Graph2 m r i y := by
    rcases h with ⟨rfl,rfl⟩ | ⟨a,b,h1,h2,h3⟩
    · exact seed
    · exact step a i b y h1 h2 h3
  have dSub : Sub m 2 d p := by
    intro t ht
    obtain ⟨i,y,hpair,hD⟩ := (DD t).mp ht
    obtain ⟨hi,hy⟩ := ends i y (dToR i y hD)
    exact (P t).mpr ⟨i,y,hpair,hi,hy⟩
  have decompose (i y : A) (h : Graph2 m r i y) : D i y := by
    apply (dRead i y).mp
    apply least dSub ((dRead z x).mpr (Or.inl ⟨rfl,rfl⟩)) _ i y h
    intro a b c e hab hac hce
    exact (dRead b e).mpr (Or.inr ⟨a,c,hab,dToR a c ((dRead a c).mp hac),hce⟩)
  let Total (i : A) : Prop := ∃ y, Graph2 m r i y
  have total : ∀ i, m 2 i n → Total i :=
    hu_induction U N (by dsimp [Total]; fo_fixed) ⟨x,seed⟩ (by
      rintro i j hij ⟨u,hiu⟩
      obtain ⟨v,hv,_⟩ := F.2 u (ends i u hiu).2
      exact ⟨v,step i j u v hij hiu hv.2⟩)
  let Functional (i : A) : Prop :=
    ∀ y y', Graph2 m r i y → Graph2 m r i y' → y = y'
  have atZero (y : A) (h : Graph2 m r z y) : y = x := by
    rcases decompose z y h with ⟨_,hy⟩ | ⟨a,b,haz,_,_⟩
    · exact hy
    · exact (zero a haz).elim
  have atSucc (i j y : A) (hij : Graph2 m s i j) (hjy : Graph2 m r j y) :
      ∃ u, Graph2 m r i u ∧ Graph2 m f u y := by
    rcases decompose j y hjy with ⟨h,_⟩ | ⟨a,u,haj,hau,huy⟩
    · exact (zero i (h ▸ hij)).elim
    · have E := injective a i j haj hij
      exact ⟨u,E ▸ hau,huy⟩
  have functional : ∀ i, m 2 i n → Functional i :=
    hu_induction U N (by dsimp [Functional]; fo_fixed)
      (fun y y' hy hy' => (atZero y hy).trans (atZero y' hy').symm) (by
        intro i j hij H y y' hy hy'
        obtain ⟨u,hu,huy⟩ := atSucc i j y hij hy
        obtain ⟨u',hu',hu'y'⟩ := atSucc i j y' hij hy'
        have E := H u u' hu hu'
        exact graph_functional F huy (E.symm ▸ hu'y'))
  have mapR : MapOn m r n X := by
    apply map_of_rel U.finite1 RR
    · intro i y h
      exact ends i y ((read i y).mpr h)
    · intro i hi
      obtain ⟨y,hy⟩ := total i hi
      exact ⟨y,(read i y).mp hy,fun w hw =>
        functional i hi w y ((read i w).mpr hw) hy⟩
  refine ⟨r,⟨mapR,seed,step⟩,?_⟩
  intro g G
  have gSub : Sub m 2 g p := by
    intro t ht
    obtain ⟨i,y,hpair,hi,hy⟩ := G.1.1 t ht
    exact (P t).mpr ⟨i,y,hpair,hi,hy⟩
  have rToG := least gSub G.2.1 G.2.2
  apply graph_ext U.ext1 U.at2.ext G.1 mapR
  intro i y
  refine ⟨?_,rToG i y⟩
  intro hg
  obtain ⟨u,hu⟩ := total i (graph_endpoints G.1 hg).1
  exact graph_functional G.1 (rToG i u hu) hg ▸ hu

end Recursion

variable {admitted : A → Prop}

/-- The categorical natural numbers universal property for exact represented arrows. -/
def NaturalNumbers (U : GraphLaws m) {T N : Object m admitted}
    (zero : Hom T N) (succ : Hom N N) : Prop :=
  Terminal T ∧ ∀ (X : Object m admitted) (x : Hom T X) (f : Hom X X),
    ∃! g : Hom N X, compose U zero g = x ∧ compose U succ g = compose U g f

theorem categorical_nno (G : TwoLevelTheory m) (closed : LimitClosure m admitted)
    (powers : ∀ p, admitted p → ∃ e r, admitted e ∧ NamesAllSubsets m p e r)
    (H : ∃ n z s, admitted n ∧ NNOAt m n z s) :
    ∃ (T N : Object m admitted) (zero : Hom T N) (succ : Hom N N),
      NaturalNumbers (GraphLaws.ofTwoLevel G) zero succ := by
  let U := GraphLaws.ofTwoLevel G
  obtain ⟨n,z,s,hn,N⟩ := H
  obtain ⟨o,hOne⟩ := closed.singleton
  obtain ⟨one,sOne⟩ := fixed_comprehend U.separate (P := fun y => y = o) (by fo_fixed)
  let T : Object m admitted := ⟨one,hOne one sOne⟩
  let NatObj : Object m admitted := ⟨n,hn⟩
  let pt : Point T := ⟨o,(sOne o).mpr rfl⟩
  let zpt : Point NatObj := ⟨z,N.2.1⟩
  let succ : Hom NatObj NatObj := ⟨s,N.2.2.1⟩
  obtain ⟨zero,hzero⟩ := constant_arrow U T zpt
  refine ⟨T,NatObj,zero,succ,terminal_of_singleton U sOne,?_⟩
  intro X x f
  let start := value x pt
  have recIff (g : Hom NatObj X) :
      RecAt m n z s X.label f.val start.val g.val ↔
        compose U zero g = x ∧ compose U succ g = compose U g f := by
    constructor
    · intro R
      constructor
      · apply hom_ext U
        intro t
        have et : t = pt := Subtype.ext ((sOne t.val).mp t.property)
        rw [et, value_compose, hzero]
        exact (value_iff_graph g zpt start).mpr R.2.1
      · apply hom_ext U
        intro i
        simp only [value_compose]
        exact (value_iff_graph g (value succ i) (value f (value g i))).mpr
          (R.2.2 _ _ _ _ (value_graph succ i) (value_graph g i) (value_graph f (value g i)))
    · rintro ⟨base,step⟩
      refine ⟨g.property,?_,?_⟩
      · apply (value_iff_graph g zpt start).mp
        have eq := congrArg (fun h : Hom T X => value h pt) base
        simpa only [value_compose,hzero] using eq
      · intro i j a b sij gia fab
        let ip : Point NatObj := ⟨i,(graph_endpoints succ.property sij).1⟩
        let jp : Point NatObj := ⟨j,(graph_endpoints succ.property sij).2⟩
        let ap : Point X := ⟨a,(graph_endpoints g.property gia).2⟩
        let bp : Point X := ⟨b,(graph_endpoints f.property fab).2⟩
        have e₁ := (value_iff_graph succ ip jp).mpr sij
        have e₂ := (value_iff_graph g ip ap).mpr gia
        have e₃ := (value_iff_graph f ap bp).mpr fab
        have eq := congrArg (fun h : Hom NatObj X => value h ip) step
        simp only [value_compose,e₁,e₂,e₃] at eq
        exact (value_iff_graph g jp bp).mp eq
  obtain ⟨P,hP⟩ := represented_product U closed NatObj X
  obtain ⟨e,r,_,names⟩ := powers P.label P.isAdmitted
  obtain ⟨g,hg,unique⟩ := recursion_of_subset_names G N f.property start.property hP names
  let G : Hom NatObj X := ⟨g,hg.1⟩
  refine ⟨G,(recIff G).mp hg,?_⟩
  intro h hh
  exact Subtype.ext (unique h.val ((recIff h).mpr hh))


end MLEST.UniformTopos.FFiniteLimits

#print axioms MLEST.UniformTopos.FFiniteLimits.recursion_of_subset_names
#print axioms MLEST.UniformTopos.FFiniteLimits.categorical_nno
