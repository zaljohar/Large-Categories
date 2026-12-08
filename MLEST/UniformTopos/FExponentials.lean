import MLEST.HUInfinity.Operations

/-! Ordinary represented exponentials from exact indexed subset names.
The subset names need not be the underlying subsets themselves, and no
flatness hypothesis is used. -/
namespace MLEST.UniformTopos.FExponentials

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity (ProductOn RelCode map_of_rel rel_read)

variable {A : Type} {m : Membership A}

/-- The level-two graph laws used by the exponential construction. -/
structure GraphLaws (m : Membership A) : Prop where
  ext1 : Ext m 1
  ext2 : Ext m 2
  finite : FirstFiniteSets m
  separate : FixedCompAt m 2

theorem GraphLaws.ofTwoLevel (T : TwoLevelTheory m) : GraphLaws m :=
  ⟨T.ext1,T.at2.ext,T.finite1,fun p hp => T.fixedComp p ((fixedAt_two p).mp hp)⟩

theorem GraphLaws.ofUnlimited (T : UnlimitedTheory m) : GraphLaws m :=
  ⟨T.1.1.ext1,(T.1.1.levels 2 le_rfl).ext,T.1.2.1,T.2.1 2 le_rfl⟩

def NamedEdge (m : Membership A) (r n x y : A) : Prop :=
  ∃ p, Pair1 m x y p ∧ Graph2 m r n p

def NamedFunction (m : Membership A) (r n a b : A) : Prop :=
  (∀ p, Graph2 m r n p → ∃ x y, Pair1 m x y p ∧ m 2 x a ∧ m 2 y b) ∧
    ∀ x, m 2 x a → ∃! y, m 2 y b ∧ NamedEdge m r n x y

/-- Exact incidence rows indexed by a represented object of names. -/
def NamesAllSubsets (m : Membership A) (p names r : A) : Prop :=
  ∀ s, Sub m 2 s p → ∃! n, m 2 n names ∧ ∀ x, m 2 x s ↔ Graph2 m r n x

/-- The ordinary evaluation square on all points of its represented
products, including all competing represented arrows. -/
def TransposeOn (m : Membership A) (a x e ev f h : A) : Prop :=
  MapOn m h x e ∧
    ∀ u n c v w b, Graph2 m h u n → m 2 c a → Pair1 m n c v → Pair1 m u c w →
      (Graph2 m ev v b ↔ Graph2 m f w b)

structure ExponentialOn (m : Membership A) (a b e p ev : A) : Prop where
  product : ProductOn m p e a
  evaluation : MapOn m ev p b
  transpose : ∀ x q, ProductOn m q x a → ∀ f, MapOn m f q b →
    ∃! h, TransposeOn m a x e ev f h

private theorem product_exists (T : GraphLaws m) (a b : A) :
    ∃ p, ProductOn m p a b :=
  fixed_comprehend T.separate
    (P := fun z => ∃ x y, Pair1 m x y z ∧ m 2 x a ∧ m 2 y b) (by fo_fixed)

private theorem namedFunction_iff {r n a b s : A}
    (row : ∀ x, m 2 x s ↔ Graph2 m r n x) :
    NamedFunction m r n a b ↔ MapOn m s a b := by
  simp only [NamedFunction,MapOn,NamedEdge,Graph2] at row ⊢
  simp only [row]

private theorem edge_ends {r n a b x y : A} (H : NamedFunction m r n a b)
    (edge : NamedEdge m r n x y) : m 2 x a ∧ m 2 y b := by
  obtain ⟨p,code,edge⟩ := edge
  obtain ⟨x',y',code',hx,hy⟩ := H.1 p edge
  obtain ⟨rfl,rfl⟩ := pair_coordinates code code'
  exact ⟨hx,hy⟩

private theorem namedEvaluation (T : GraphLaws m) {r a b e p : A}
    (P : ProductOn m p e a) (good : ∀ n, m 2 n e → NamedFunction m r n a b) :
    ∃ ev, MapOn m ev p b ∧
      ∀ n x w y, m 2 n e → m 2 x a → Pair1 m n x w →
        (Graph2 m ev w y ↔ NamedEdge m r n x y) := by
  let R : A → A → Prop := fun w y => m 2 w p ∧
    ∃ n x, m 2 n e ∧ m 2 x a ∧ Pair1 m n x w ∧ NamedEdge m r n x y
  obtain ⟨ev,E⟩ : ∃ ev, RelCode m ev R := by
    apply fixed_comprehend T.separate
    dsimp [R,RelCode,NamedEdge]
    fo_fixed
  have read := rel_read T.finite E
  have ends (w y : A) (h : R w y) : m 2 w p ∧ m 2 y b := by
    obtain ⟨hw,n,x,hn,_,_,hy⟩ := h
    exact ⟨hw,(edge_ends (good n hn) hy).2⟩
  have total (w : A) (hw : m 2 w p) : ∃! y, R w y := by
    obtain ⟨n,x,code,hn,hx⟩ := (P w).mp hw
    obtain ⟨y,hy,uniq⟩ := (good n hn).2 x hx
    refine ⟨y,⟨hw,n,x,hn,hx,code,hy.2⟩,?_⟩
    rintro z ⟨_,n',x',hn',_,code',hz⟩
    have hz' := (edge_ends (good n' hn') hz).2
    obtain ⟨rfl,rfl⟩ := pair_coordinates code' code
    exact uniq z ⟨hz',hz⟩
  refine ⟨ev,map_of_rel T.finite E ends total,?_⟩
  intro n x w y hn hx code
  rw [read]
  constructor
  · rintro ⟨_,n',x',_,_,code',hy⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates code' code
    exact hy
  · intro hy
    exact ⟨(P w).mpr ⟨n,x,code,hn,hx⟩,n,x,hn,hx,code,hy⟩

private def SliceEdge (m : Membership A) (a b f u x y : A) : Prop :=
  m 2 x a ∧ m 2 y b ∧ ∃ w, Pair1 m u x w ∧ Graph2 m f w y

private def SliceRow (m : Membership A) (r n a b f u : A) : Prop :=
  ∀ p, Graph2 m r n p ↔ ∃ x y, Pair1 m x y p ∧ SliceEdge m a b f u x y

private theorem sliceRow_exact (T : GraphLaws m) {r n a b f u : A}
    (row : SliceRow m r n a b f u) (x y : A) :
    NamedEdge m r n x y ↔ SliceEdge m a b f u x y := by
  constructor
  · rintro ⟨p,code,edge⟩
    obtain ⟨x',y',code',h⟩ := (row p).mp edge
    obtain ⟨rfl,rfl⟩ := pair_coordinates code' code
    exact h
  · intro edge
    obtain ⟨p,code⟩ := exists_pair T.finite x y
    exact ⟨p,code,(row p).mpr ⟨x,y,code,edge⟩⟩

private theorem representedSlice (T : GraphLaws m) {a b x q f u : A}
    (Q : ProductOn m q x a) (G : MapOn m f q b) (hu : m 2 u x) :
    ∃ s, RelCode m s (SliceEdge m a b f u) ∧ MapOn m s a b := by
  obtain ⟨s,S⟩ : ∃ s, RelCode m s (SliceEdge m a b f u) := by
    apply fixed_comprehend T.separate
    dsimp [RelCode,SliceEdge]
    fo_fixed
  refine ⟨s,S,map_of_rel T.finite S (fun _ _ h => ⟨h.1,h.2.1⟩) ?_⟩
  intro c hc
  obtain ⟨w,code⟩ := exists_pair T.finite u c
  obtain ⟨y,⟨hy,edge⟩,_⟩ := G.2 w ((Q w).mpr ⟨u,c,code,hu,hc⟩)
  refine ⟨y,⟨hc,hy,w,code,edge⟩,?_⟩
  rintro b' ⟨_,_,w',code',edge'⟩
  have eq := pair_code_unique T.ext1 code' code
  exact graph_functional G (eq ▸ edge') edge

/-- Exact subset names of a represented product yield the ordinary
exponential, as a represented subset of the name object. The statement
tests all grade-two graph maps out of all represented products. -/
theorem exponential_of_subset_names (T : GraphLaws m) {a b p names r : A}
    (P : ProductOn m p a b) (namesAll : NamesAllSubsets m p names r) :
    ∃ e pe ev, Sub m 2 e names ∧ ExponentialOn m a b e pe ev := by
  obtain ⟨e,E⟩ := fixed_comprehend T.separate
    (P := fun n => m 2 n names ∧ NamedFunction m r n a b) (by
      dsimp [NamedFunction,NamedEdge,ExistsUnique]
      fo_fixed)
  obtain ⟨pe,PE⟩ := product_exists T e a
  have good (n : A) (hn : m 2 n e) := ((E n).mp hn).2
  obtain ⟨ev,EV,evRead⟩ := namedEvaluation T PE good
  refine ⟨e,pe,ev,fun n hn => ((E n).mp hn).1,PE,EV,?_⟩
  intro x q Q f G
  let R : A → A → Prop := fun u n => m 2 u x ∧ m 2 n e ∧ SliceRow m r n a b f u
  obtain ⟨h,H⟩ : ∃ h, RelCode m h R := by
    apply fixed_comprehend T.separate
    dsimp [RelCode,R,SliceRow,SliceEdge]
    fo_fixed
  have read := rel_read T.finite H
  have total (u : A) (hu : m 2 u x) : ∃! n, R u n := by
    obtain ⟨s,S,F⟩ := representedSlice T Q G hu
    have sub : Sub m 2 s p := by
      intro t ht
      obtain ⟨c,d,code,hc,hd⟩ := F.1 t ht
      exact (P t).mpr ⟨c,d,code,hc,hd⟩
    obtain ⟨n,⟨hn,row⟩,uniq⟩ := namesAll s sub
    refine ⟨n,⟨hu,(E n).mpr ⟨hn,(namedFunction_iff row).mpr F⟩,
      fun z => (row z).symm.trans (S z)⟩,?_⟩
    rintro k ⟨_,hk,kr⟩
    exact uniq k ⟨((E k).mp hk).1,fun z => (S z).trans (kr z).symm⟩
  have map : MapOn m h x e := map_of_rel T.finite H (fun _ _ t => ⟨t.1,t.2.1⟩) total
  have square : TransposeOn m a x e ev f h := by
    refine ⟨map,?_⟩
    intro u n c v w y edge hc cv cw
    obtain ⟨_,hn,row⟩ := (read u n).mp edge
    rw [evRead n c v y hn hc cv,sliceRow_exact T row]
    constructor
    · rintro ⟨_,_,w',code,edge'⟩
      exact pair_code_unique T.ext1 code cw ▸ edge'
    · exact fun hf => ⟨hc,(graph_endpoints G hf).2,w,cw,hf⟩
  refine ⟨h,square,?_⟩
  rintro k ⟨K,kSquare⟩
  have kRows (u n : A) (hk : Graph2 m k u n) : SliceRow m r n a b f u := by
    have hn := (graph_endpoints K hk).2
    intro p'
    constructor
    · intro edge
      obtain ⟨c,y,code,hc,hy⟩ := (good n hn).1 p' edge
      obtain ⟨v,cv⟩ := exists_pair T.finite n c
      obtain ⟨w,cw⟩ := exists_pair T.finite u c
      have evEdge := (evRead n c v y hn hc cv).mpr ⟨p',code,edge⟩
      exact ⟨c,y,code,hc,hy,w,cw,(kSquare u n c v w y hk hc cv cw).mp evEdge⟩
    · rintro ⟨c,y,code,hc,_,w,cw,hf⟩
      obtain ⟨v,cv⟩ := exists_pair T.finite n c
      have evEdge := (kSquare u n c v w y hk hc cv cw).mpr hf
      obtain ⟨z,code',edge⟩ := (evRead n c v y hn hc cv).mp evEdge
      exact pair_code_unique T.ext1 code' code ▸ edge
  have same (u : A) (hu : m 2 u x) (n k' : A) (hn : R u n) (hk : R u k') : n = k' := by
    obtain ⟨v,_,uniq⟩ := total u hu
    exact (uniq n hn).trans (uniq k' hk).symm
  apply graph_ext T.ext1 T.ext2 K map
  intro u n
  constructor
  · intro edge
    have ends := graph_endpoints K edge
    exact (read u n).mpr ⟨ends.1,ends.2,kRows u n edge⟩
  · intro edge
    have ends := graph_endpoints map edge
    obtain ⟨v,hv,_⟩ := K.2 u ends.1
    have eq := same u ends.1 v n ⟨ends.1,hv.1,kRows u v hv.2⟩ ((read u n).mp edge)
    exact eq ▸ hv.2

/-- Products, exact subset names, and closure under represented subsets
suffice for exponentials in a full represented graph category. -/
theorem admitted_exponential (T : GraphLaws m) {admitted : A → Prop}
    (subClosed : ∀ s t, admitted t → Sub m 2 s t → admitted s)
    (prodClosed : ∀ p a b, admitted a → admitted b → ProductOn m p a b → admitted p)
    (powers : ∀ p, admitted p → ∃ names r, admitted names ∧ NamesAllSubsets m p names r)
    {a b : A} (ha : admitted a) (hb : admitted b) :
    ∃ e p ev, admitted e ∧ admitted p ∧ ExponentialOn m a b e p ev := by
  obtain ⟨p,P⟩ := product_exists T a b
  obtain ⟨names,r,hn,H⟩ := powers p (prodClosed p a b ha hb P)
  obtain ⟨e,pe,ev,sub,E⟩ := exponential_of_subset_names T P H
  have he := subClosed e names hn sub
  exact ⟨e,pe,ev,he,prodClosed pe e a he ha E.product,E⟩

#print axioms exponential_of_subset_names
#print axioms admitted_exponential

end MLEST.UniformTopos.FExponentials
