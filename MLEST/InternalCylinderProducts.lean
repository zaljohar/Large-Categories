import MLEST.InternalFunctorCategoryRelations

/-! Concrete product carriers and product maps. These are the first
construction lemmas for CylinderGeometry; no geometry hypothesis is used. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

def ProductMember (m : Membership A) (a b p : A) : Prop :=
  ∃ x y, Pair1 m x y p ∧ m 2 x a ∧ m 2 y b

def productFormula (a b : A) : Formula A :=
  .ex 1 (.ex 2 (.conj (cPair (.var 1) (.var 2) (.var 0))
    (.conj (.mem 2 (.var 1) (.par a)) (.mem 2 (.var 2) (.par b)))))

set_option maxHeartbeats 4000000 in
theorem product_rep (sep : FixedContainerComp m) (a b : A) :
    ∃ p, Rep m 2 p (ProductMember m a b) := by
  obtain ⟨p,hp⟩ := sep (productFormula a b) (by
    simp [productFormula,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨p,fun x => (hp x).trans ?_⟩
  simp [productFormula,ProductMember,cPair,cSingle,cDouble,Formula.sat,
    Formula.eval,Term.eval,put,Pair1,Singleton1,Doubleton1,Rep]

theorem product_pair_mem {a b p x y z : A} (hp : Rep m 2 p (ProductMember m a b))
    (hz : Pair1 m x y z) : m 2 z p ↔ m 2 x a ∧ m 2 y b := by
  constructor
  · intro h
    obtain ⟨x',y',hp',hx,hy⟩ := (hp z).mp h
    obtain ⟨rfl,rfl⟩ := pair_coordinates hz hp'
    exact ⟨hx,hy⟩
  · intro h
    exact (hp z).mpr ⟨x,y,hz,h.1,h.2⟩

/-- Product of two represented maps, with paired labels on both sides. -/
def ProductMapRel (m : Membership A) (f g x y : A) : Prop :=
  ∃ a b c d, Pair1 m a b x ∧ Pair1 m c d y ∧ Graph2 m f a c ∧ Graph2 m g b d

/-- The graph query reads only the two fixed input graphs. Slot 8 is a
    local witness for graph pairs, not a second-container variable. -/
def productGraphTest (g : A) (x y : Term A) : Formula A :=
  .ex 8 (.conj (cPair x y (.var 8)) (.mem 2 (.var 8) (.par g)))

def productMapFormula (f g : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6
    (.conj (cPair (.var 1) (.var 2) (.var 0))
      (.conj (cPair (.var 3) (.var 4) (.var 1))
        (.conj (cPair (.var 5) (.var 6) (.var 2))
          (.conj (productGraphTest f (.var 3) (.var 5))
            (productGraphTest g (.var 4) (.var 6)))))))))))

set_option maxHeartbeats 8000000 in
theorem product_map_rep (sep : FixedContainerComp m) (f g : A) :
    ∃ p, Rep m 2 p (fun z => ∃ x y, Pair1 m x y z ∧ ProductMapRel m f g x y) := by
  obtain ⟨p,hp⟩ := sep (productMapFormula f g) (by
    simp [productMapFormula,productGraphTest,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨p,fun z => (hp z).trans ?_⟩
  simp [productMapFormula,productGraphTest,ProductMapRel,cPair,cSingle,cDouble,
    Formula.sat,Formula.eval,Term.eval,put,Pair1,Singleton1,Doubleton1,Graph2,Rep]

/-- Product maps are exact, total, and functional on the product carriers. -/
theorem product_map (ext1 : Ext m 1) (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a b c d dom cod f g : A} (hdom : Rep m 2 dom (ProductMember m a b))
    (hcod : Rep m 2 cod (ProductMember m c d)) (hf : MapOn m f a c) (hg : MapOn m g b d) :
    ∃ p, MapOn m p dom cod ∧ ∀ x y, Graph2 m p x y ↔ ProductMapRel m f g x y := by
  obtain ⟨p,hp⟩ := product_map_rep sep f g
  have spec (x y : A) := exact_pair_graph finite hp x y
  refine ⟨p,⟨?_,?_⟩,spec⟩
  · intro z hz
    obtain ⟨x,y,hxy,r,s,t,u,hx,hy,hr,hs⟩ := (hp z).mp hz
    have hfr := graph_endpoints hf hr
    have hgs := graph_endpoints hg hs
    exact ⟨x,y,hxy,(product_pair_mem hdom hx).mpr ⟨hfr.1,hgs.1⟩,
      (product_pair_mem hcod hy).mpr ⟨hfr.2,hgs.2⟩⟩
  · intro x hx
    obtain ⟨r,s,hpair,hr,hs⟩ := (hdom x).mp hx
    obtain ⟨t,⟨ht,hft⟩,_⟩ := hf.2 r hr
    obtain ⟨u,⟨hu,hgu⟩,_⟩ := hg.2 s hs
    obtain ⟨y,hy⟩ := exists_pair finite t u
    refine ⟨y,⟨(product_pair_mem hcod hy).mpr ⟨ht,hu⟩,
      (spec x y).mpr ⟨r,s,t,u,hpair,hy,hft,hgu⟩⟩,?_⟩
    intro z hz
    obtain ⟨r',s',t',u',hx',hz',hft',hgu'⟩ := (spec x z).mp hz.2
    obtain ⟨rfl,rfl⟩ := pair_coordinates hpair hx'
    have et := graph_functional hf hft' hft
    have eu := graph_functional hg hgu' hgu
    subst t'; subst u'
    exact pair_code_unique ext1 hz' hy

/-- On explicit paired labels the graph is exactly the componentwise graph. -/
theorem product_map_components {f g p x y a b c d : A}
    (hp : ∀ x y, Graph2 m p x y ↔ ProductMapRel m f g x y)
    (hx : Pair1 m a b x) (hy : Pair1 m c d y) :
    Graph2 m p x y ↔ Graph2 m f a c ∧ Graph2 m g b d := by
  constructor
  · intro h
    obtain ⟨a',b',c',d',hx',hy',hf,hg⟩ := (hp x y).mp h
    obtain ⟨rfl,rfl⟩ := pair_coordinates hx hx'
    obtain ⟨rfl,rfl⟩ := pair_coordinates hy hy'
    exact ⟨hf,hg⟩
  · intro h
    exact (hp x y).mpr ⟨a,b,c,d,hx,hy,h.1,h.2⟩

/-- All finite collections of label values also have second-level codes;
    this is used for the object and arrow sets of the finite intervals. -/
theorem second_finite_rep (sep : FixedContainerComp m) (l : List A) :
    ∃ a, Rep m 2 a (fun x => x ∈ l) := by
  let q : List A → Formula A := fun l =>
    l.foldr (fun a p => .disj (.eq (.var 0) (.par a)) p) (.neg (.eq (.var 0) (.var 0)))
  have hgood : ∀ l, FixedContainerFormula (q l) := by
    intro l
    induction l with
    | nil => simp [q,FixedContainerFormula]
    | cons x l ih => simpa [q,FixedContainerFormula] using ih
  have hsem : ∀ l x, (q l).sat m x ↔ x ∈ l := by
    intro l
    induction l with
    | nil => intro x; simp [q,Formula.sat,Formula.eval,Term.eval]
    | cons y l ih =>
      intro x
      change (x = y ∨ (q l).sat m x) ↔ x ∈ y :: l
      rw [ih x]
      simp
  obtain ⟨a,ha⟩ := sep (q l) (hgood l)
  exact ⟨a,fun x => (ha x).trans (hsem l x)⟩

end MLEST.CompositionArithmetic.InternalCat
