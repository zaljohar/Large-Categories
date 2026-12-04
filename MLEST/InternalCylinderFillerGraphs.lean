import MLEST.InternalCylinderFillerUniqueness

/-! Exact represented candidate graphs for cylinder gluing. The constructions
    below use only fixed-container comprehension, with explicit finite tags.
    No arbitrary externally specified function is assumed representable. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- Turn a represented relation into a MapOn by proving exact typing and
    unique totality of that very relation. -/
theorem mapOn_of_exact_relation (finite : FirstFiniteSets m) {r a b : A}
    {P : A → A → Prop}
    (hr : Rep m 2 r (fun p => ∃ x y, Pair1 m x y p ∧ P x y))
    (typed : ∀ x y, P x y → m 2 x a ∧ m 2 y b)
    (total : ∀ x, m 2 x a → ∃! y, P x y) : MapOn m r a b := by
  constructor
  · intro p hp
    obtain ⟨x,y,hxy,hP⟩ := (hr p).mp hp
    exact ⟨x,y,hxy,(typed x y hP).1,(typed x y hP).2⟩
  · intro x hx
    obtain ⟨y,hy,hu⟩ := total x hx
    refine ⟨y,⟨(typed x y hy).2,(exact_pair_graph finite hr x y).mpr hy⟩,?_⟩
    intro z hz
    exact hu z ((exact_pair_graph finite hr x z).mp hz.2)

/-- Pull back a fixed graph along one labelled slice, without having to
    quantify over any graph-container position. -/
def sliceReadFormula (tag g : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.conj (cPair (.var 1) (.var 2) (.var 0))
    (.conj (cPair (.var 1) (.par tag) (.var 3))
      (productGraphTest g (.var 3) (.var 2))))))

def SliceReadRel (m : Membership A) (tag g x y : A) : Prop :=
  ∃ z, Pair1 m x tag z ∧ Graph2 m g z y

set_option maxHeartbeats 8000000 in
theorem slice_read_rep (sep : FixedContainerComp m) (tag g : A) :
    ∃ r, Rep m 2 r (fun p => ∃ x y, Pair1 m x y p ∧ SliceReadRel m tag g x y) := by
  obtain ⟨r,hr⟩ := sep (sliceReadFormula tag g) (by
    simp [sliceReadFormula,productGraphTest,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨r,fun p => (hr p).trans ?_⟩
  simp [sliceReadFormula,SliceReadRel,productGraphTest,cPair,cSingle,cDouble,
    Formula.sat,Formula.eval,Term.eval,put,Pair1,Singleton1,Doubleton1,Graph2,Rep]

theorem slice_read_pair (ext1 : Ext m 1) (finite : FirstFiniteSets m) (tag g x y : A) :
    SliceReadRel m tag g x y ↔ Graph2 m g (pairLabel finite x tag) y := by
  constructor
  · rintro ⟨z,hz,hg⟩
    exact (pairLabel_eq ext1 finite hz) ▸ hg
  · intro hg
    exact ⟨_,pairLabel_spec finite x tag,hg⟩

/-- Every slice of a represented graph on a concrete product axis gives
    an exact represented map on the base carrier. -/
theorem slice_read_map {I : Type} (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    (sep : FixedContainerComp m) {base dom cod g : A}
    (P : LabelAxis m base dom I) (tags : I → A)
    (labels : ∀ x i, P.label x i = pairLabel finite x (tags i))
    (i : I) (hg : MapOn m g dom cod) :
    ∃ r, MapOn m r base cod ∧ ∀ x y, Graph2 m r x y ↔ Graph2 m g (P.label x i) y := by
  obtain ⟨r,hr⟩ := slice_read_rep sep (tags i) g
  have spec (x y : A) : SliceReadRel m (tags i) g x y ↔ Graph2 m g (P.label x i) y := by
    rw [labels x i]
    exact slice_read_pair ext1 finite _ _ _ _
  refine ⟨r,mapOn_of_exact_relation finite hr ?_ ?_,?_⟩
  · intro x y h
    obtain ⟨hx,hy⟩ := graph_endpoints hg ((spec x y).mp h)
    exact ⟨(P.mem_label x i).mp hx,hy⟩
  · intro x hx
    obtain ⟨y,⟨hy,hxy⟩,hu⟩ := hg.2 _ ((P.mem_label x i).mpr hx)
    refine ⟨y,(spec x y).mpr hxy,?_⟩
    intro z hz
    exact graph_functional hg ((spec x z).mp hz) hxy
  · intro x y
    exact (exact_pair_graph finite hr x y).trans (spec x y)

/-- Push a graph forward along one tagged input axis. -/
def taggedReadFormula (tag g : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.conj (cPair (.var 1) (.var 2) (.var 0))
    (.conj (cPair (.var 3) (.par tag) (.var 1))
      (productGraphTest g (.var 3) (.var 2))))))

def TaggedReadRel (m : Membership A) (tag g p y : A) : Prop :=
  ∃ x, Pair1 m x tag p ∧ Graph2 m g x y

set_option maxHeartbeats 8000000 in
theorem tagged_read_rep (sep : FixedContainerComp m) (tag g : A) :
    ∃ r, Rep m 2 r (fun p => ∃ x y, Pair1 m x y p ∧ TaggedReadRel m tag g x y) := by
  obtain ⟨r,hr⟩ := sep (taggedReadFormula tag g) (by
    simp [taggedReadFormula,productGraphTest,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨r,fun p => (hr p).trans ?_⟩
  simp [taggedReadFormula,TaggedReadRel,productGraphTest,cPair,cSingle,cDouble,
    Formula.sat,Formula.eval,Term.eval,put,Pair1,Singleton1,Doubleton1,Graph2,Rep]

/-- Finite union of fixed second containers, including the empty union. -/
def fixedUnionFormula (l : List A) : Formula A :=
  l.foldr (fun a p => .disj (.mem 2 (.var 0) (.par a)) p) (.neg (.eq (.var 0) (.var 0)))

theorem fixed_union_rep (sep : FixedContainerComp m) (l : List A) :
    ∃ r, Rep m 2 r (fun p => ∃ a ∈ l, m 2 p a) := by
  have hgood : ∀ l : List A, FixedContainerFormula (fixedUnionFormula l) := by
    intro l; induction l with
    | nil => simp [fixedUnionFormula,FixedContainerFormula]
    | cons x xs ih => simpa [fixedUnionFormula,FixedContainerFormula] using ih
  have hsem : ∀ (l : List A) (p : A), (fixedUnionFormula l).sat m p ↔ ∃ a ∈ l, m 2 p a := by
    intro l
    induction l with
    | nil => intro p; simp [fixedUnionFormula,Formula.sat,Formula.eval,Term.eval]
    | cons a l ih =>
      intro p
      change (m 2 p a ∨ (fixedUnionFormula l).sat m p) ↔ _
      rw [ih p]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨b,hb,hm⟩)
        · exact ⟨a,Or.inl rfl,h⟩
        · exact ⟨b,Or.inr hb,hm⟩
      · rintro ⟨b,hb,hm⟩
        rcases hb with rfl | hb
        · exact Or.inl hm
        · exact Or.inr ⟨b,hb,hm⟩
  obtain ⟨r,hr⟩ := sep (fixedUnionFormula l) (hgood l)
  exact ⟨r,fun p => (hr p).trans (hsem l p)⟩

set_option maxHeartbeats 8000000 in
/-- Assemble finitely many represented base maps along a label axis. This
    is not external function comprehension: each component graph is fixed,
    and the only union is a finite disjunction of fixed-container tests. -/
theorem assemble_axis_maps {I : Type} [Fintype I]
    (ext1 : Ext m 1) (finite : FirstFiniteSets m) (sep : FixedContainerComp m)
    {base dom cod : A} (P : LabelAxis m base dom I) (tags : I → A)
    (labels : ∀ x i, P.label x i = pairLabel finite x (tags i))
    (g : I → A) (hg : ∀ i, MapOn m (g i) base cod) :
    ∃ r, MapOn m r dom cod ∧ ∀ x i y, Graph2 m r (P.label x i) y ↔ Graph2 m (g i) x y := by
  classical
  choose r hr using (fun i : I => tagged_read_rep sep (tags i) (g i))
  obtain ⟨w,hw⟩ := fixed_union_rep sep (Finset.univ.toList.map r)
  have rep : Rep m 2 w (fun p => ∃ x y, Pair1 m x y p ∧
      ∃ z i, x = P.label z i ∧ Graph2 m (g i) z y) := by
    intro p
    constructor
    · intro hp
      obtain ⟨a,ha,hm⟩ := (hw p).mp hp
      have hmem : ∃ i, r i = a := by simpa using ha
      obtain ⟨i,rfl⟩ := hmem
      obtain ⟨x,y,hxy,z,hz,hg'⟩ := (hr i p).mp hm
      exact ⟨x,y,hxy,z,i,(pairLabel_eq ext1 finite hz).trans (labels z i).symm,hg'⟩
    · rintro ⟨x,y,hxy,z,i,rfl,hg'⟩
      have hlabel : Pair1 m z (tags i) (P.label z i) := by
        rw [labels z i]; exact pairLabel_spec finite _ _
      exact (hw p).mpr ⟨r i,by simp,(hr i p).mpr ⟨_,_,hxy,z,hlabel,hg'⟩⟩
  have spec (x i y) : Graph2 m w (P.label x i) y ↔ Graph2 m (g i) x y := by
    rw [exact_pair_graph finite rep]
    constructor
    · rintro ⟨z,j,h,hg'⟩
      obtain ⟨rfl,rfl⟩ := P.injective h
      exact hg'
    · intro h; exact ⟨x,i,rfl,h⟩
  refine ⟨w,mapOn_of_exact_relation finite rep ?_ ?_,spec⟩
  · rintro x y ⟨z,i,rfl,h⟩
    obtain ⟨hx,hy⟩ := graph_endpoints (hg i) h
    exact ⟨(P.mem_label z i).mpr hx,hy⟩
  · intro x hx
    obtain ⟨z,i,hz,rfl⟩ := (P.cover x).mp hx
    obtain ⟨y,⟨_,hy⟩,_⟩ := (hg i).2 z hz
    refine ⟨y,⟨z,i,rfl,hy⟩,?_⟩
    rintro v ⟨t,j,ht,hv⟩
    obtain ⟨rfl,rfl⟩ := P.injective ht
    exact graph_functional (hg i) hv hy

end MLEST.CompositionArithmetic.InternalCat
