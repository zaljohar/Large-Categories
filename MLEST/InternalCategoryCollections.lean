import MLEST.InternalFunctorAlgebra

/-! Collect categories and functors from ONE fixed exact table.  No test
with a variable second-container position occurs in these formulas. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- Pair formula with explicitly reserved slots: callers use only 0..15. -/
def cSingle (x s : Term A) : Formula A :=
  .all 22 (.iff (.mem 1 (.var 22) s) (.eq (.var 22) x))
def cDouble (x y s : Term A) : Formula A :=
  .all 22 (.iff (.mem 1 (.var 22) s) (.disj (.eq (.var 22) x) (.eq (.var 22) y)))
def cPair (x y p : Term A) : Formula A :=
  .ex 20 (.ex 21 (.conj (cSingle x (.var 20))
    (.conj (cDouble x y (.var 21)) (cDouble (.var 20) (.var 21) p))))
def cTriple (x y z p : Term A) : Formula A :=
  .ex 19 (.conj (cPair y z (.var 19)) (cPair x (.var 19) p))
def cFunRecord (f d c o a : Term A) : Formula A :=
  .ex 17 (.ex 18 (.conj (cPair o a (.var 18))
    (.conj (cPair c (.var 18) (.var 17)) (cPair d (.var 17) f))))

/-- Project the first coordinate of the fixed table. -/
def allFunctorsFormula (Γ : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.conj (cTriple (.var 0) (.var 1) (.var 2) (.var 3))
    (.mem 2 (.var 3) (.par Γ)))))

set_option maxHeartbeats 4000000 in
theorem functors_rep (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {Γ : A} (ht : ExactTable m Γ) : ∃ a, Rep m 2 a (Functor2 m) := by
  obtain ⟨a,ha⟩ := sep (allFunctorsFormula Γ) (by
    simp [allFunctorsFormula,cTriple,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨a,?_⟩
  intro f
  have hq : (allFunctorsFormula Γ).sat m f ↔ ∃ g h p, Triple1 m f g h p ∧ m 2 p Γ := by
    simp [allFunctorsFormula,cTriple,cPair,cSingle,cDouble,Formula.sat,Formula.eval,
      Term.eval,put,Triple1,Pair1,Singleton1,Doubleton1,Rep]
  refine (ha f).trans (hq.trans ?_)
  constructor
  · rintro ⟨g,h,p,hp,hm⟩
    obtain ⟨f',g',h',hp',hc⟩ := (ht p).mp hm
    obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hp'
    exact comp_first_functor hc
  · intro hf
    obtain ⟨g,h,hc⟩ := every_functor_composes sep finite hf
    obtain ⟨p,hp⟩ := exists_triple finite f g h
    exact ⟨g,h,p,hp,(ht p).mpr ⟨f,g,h,hp,hc⟩⟩

def allCategoriesFormula (ar : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.conj (.mem 2 (.var 1) (.par ar))
    (cFunRecord (.var 1) (.var 0) (.var 2) (.var 3) (.var 4))))))

set_option maxHeartbeats 4000000 in
theorem categories_rep (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {ar : A} (har : Rep m 2 ar (Functor2 m)) : ∃ ob, Rep m 2 ob (Category2 m) := by
  obtain ⟨ob,ho⟩ := sep (allCategoriesFormula ar) (by
    simp [allCategoriesFormula,cFunRecord,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨ob,?_⟩
  intro a
  have hq : (allCategoriesFormula ar).sat m a ↔
      ∃ f c o r, m 2 f ar ∧ FunRecord m f ⟨a,c,o,r⟩ := by
    simp [allCategoriesFormula,cFunRecord,cPair,cSingle,cDouble,Formula.sat,Formula.eval,
      Term.eval,put,FunRecord,Pair1,Singleton1,Doubleton1,Rep]
  refine (ho a).trans (hq.trans ?_)
  constructor
  · rintro ⟨f,c,o,r,hf,hr⟩
    obtain ⟨d,hd,hl⟩ := (har f).mp hf
    have eq := funRecord_unique hd hr
    subst d
    exact functor_domain_category (f := f) hl
  · intro ha
    obtain ⟨f,d,hr,hl,hd,_⟩ := identity_functor sep finite ha
    cases d with | mk dom cod obj arr =>
      change dom = a at hd
      subst dom
      exact ⟨f,cod,obj,arr,(har f).mpr ⟨_,hr,hl⟩,hr⟩

/-- The first-record source/target field is read with the first membership.
The only second-membership test is against the fixed arrow collection. -/
def endpointFormula (ar : A) (source : Bool) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.conj (cPair (.var 1) (.var 2) (.var 0))
    (.conj (.mem 2 (.var 1) (.par ar))
      (if source then cFunRecord (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
       else cFunRecord (.var 1) (.var 3) (.var 2) (.var 4) (.var 5))))))))

def Endpoint (source : Bool) (d : FunFields A) : A := if source then d.dom else d.cod

def ArrowEndpoint (source : Bool) (ar f a : A) : Prop :=
  m 2 f ar ∧ ∃ d, FunRecord m f d ∧ Endpoint source d = a

private theorem exists_fields (P : FunFields A → Prop) :
    (∃ d, P d) ↔ ∃ a b c e, P ⟨a,b,c,e⟩ := by
  constructor
  · rintro ⟨⟨a,b,c,e⟩,h⟩; exact ⟨a,b,c,e,h⟩
  · rintro ⟨a,b,c,e,h⟩; exact ⟨⟨a,b,c,e⟩,h⟩

set_option maxHeartbeats 4000000 in
theorem endpoint_rep (sep : FixedContainerComp m) (ar : A) (source : Bool) :
    ∃ e, Rep m 2 e (fun p => ∃ f a, Pair1 m f a p ∧ ArrowEndpoint (m := m) source ar f a) := by
  obtain ⟨e,he⟩ := sep (endpointFormula ar source) (by
    cases source <;> simp [endpointFormula,cFunRecord,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨e,?_⟩
  intro p
  refine (he p).trans ?_
  cases source <;>
    simp [endpointFormula,cFunRecord,cPair,cSingle,cDouble,Formula.sat,Formula.eval,Term.eval,
      put,FunRecord,Pair1,Singleton1,Doubleton1,Rep,ArrowEndpoint,Endpoint,exists_fields, and_comm, and_left_comm, and_assoc]

/-- A graph code for a projected endpoint actually has the specified
pointwise relation; all graph codes are exact. -/
theorem endpoint_graph (finite : FirstFiniteSets m) {ar e : A} {source : Bool}
    (he : Rep m 2 e (fun p => ∃ f a, Pair1 m f a p ∧ ArrowEndpoint (m := m) source ar f a))
    (f a : A) : Graph2 m e f a ↔ ArrowEndpoint (m := m) source ar f a := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨g,b,hq,h⟩ := (he p).mp hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hq
    exact h
  · intro h
    obtain ⟨p,hp⟩ := exists_pair finite f a
    exact ⟨p,hp,(he p).mpr ⟨f,a,hp,h⟩⟩

theorem endpoint_map (finite : FirstFiniteSets m) {ar ob e : A} {source : Bool}
    (har : Rep m 2 ar (Functor2 m)) (hob : Rep m 2 ob (Category2 m))
    (he : Rep m 2 e (fun p => ∃ f a, Pair1 m f a p ∧ ArrowEndpoint (m := m) source ar f a)) :
    MapOn m e ar ob := by
  have endpoint_cat {f a : A} (h : ArrowEndpoint (m := m) source ar f a) : m 2 a ob := by
    obtain ⟨hf,d,hr,ha⟩ := h
    obtain ⟨d',hr',hl⟩ := (har f).mp hf
    have eq := funRecord_unique hr' hr
    subst d'
    apply (hob a).mpr
    rw [← ha]
    cases source
    · exact functor_codomain_category hl
    · exact functor_domain_category (f := f) hl
  constructor
  · intro p hp
    obtain ⟨f,a,hp',h⟩ := (he p).mp hp
    exact ⟨f,a,hp',h.1,endpoint_cat h⟩
  · intro f hf
    obtain ⟨d,hr,hl⟩ := (har f).mp hf
    let a := Endpoint source d
    have h : ArrowEndpoint (m := m) source ar f a := ⟨hf,d,hr,rfl⟩
    refine ⟨a,⟨endpoint_cat h,(endpoint_graph finite he f a).mpr h⟩,?_⟩
    intro b hb
    obtain ⟨_,d',hr',heq⟩ := (endpoint_graph finite he f b).mp hb.2
    have eq := funRecord_unique hr hr'
    subst d'
    exact heq.symm

/-- Reorder the triple in the global table: Comp2 f g h means g after f,
whereas the CatLaws field reads triples (g,f,h).  This cannot be omitted. -/
def categoryCompFormula (Γ : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (.conj (cTriple (.var 2) (.var 1) (.var 3) (.var 0))
    (.conj (cTriple (.var 1) (.var 2) (.var 3) (.var 4)) (.mem 2 (.var 4) (.par Γ)))))))

set_option maxHeartbeats 4000000 in
theorem category_comp_rep (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {Γ : A} (ht : ExactTable m Γ) :
    ∃ c, Rep m 2 c (fun p => ∃ g f h, Triple1 m g f h p ∧ Comp2 m f g h) := by
  obtain ⟨c,hc⟩ := sep (categoryCompFormula Γ) (by
    simp [categoryCompFormula,cTriple,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨c,?_⟩
  intro p
  have hq : (categoryCompFormula Γ).sat m p ↔
      ∃ f g h q, Triple1 m g f h p ∧ Triple1 m f g h q ∧ m 2 q Γ := by
    simp [categoryCompFormula,cTriple,cPair,cSingle,cDouble,Formula.sat,Formula.eval,
      Term.eval,put,Triple1,Pair1,Singleton1,Doubleton1,Rep]
  refine (hc p).trans (hq.trans ?_)
  constructor
  · rintro ⟨f,g,h,q,hp,hq,hm⟩
    obtain ⟨f',g',h',hq',hh⟩ := (ht q).mp hm
    obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hq hq'
    exact ⟨g,f,h,hp,hh⟩
  · rintro ⟨g,f,h,hp,hh⟩
    obtain ⟨q,hq⟩ := exists_triple finite f g h
    exact ⟨f,g,h,q,hp,hq,(ht q).mpr ⟨f,g,h,hq,hh⟩⟩

/-- Exact internal object and arrow collections, source and target maps,
and a category-oriented composition graph.  This is deliberately not
`Category2`: the identity graph and the global category laws are the next
obligations. -/
def HasCategoryCollections (m : Membership A) : Prop :=
  ∃ ob ar src tgt cmp,
    Rep m 2 ob (Category2 m) ∧ Rep m 2 ar (Functor2 m) ∧
    Rep m 2 src (fun p => ∃ f a, Pair1 m f a p ∧ ArrowEndpoint (m := m) true ar f a) ∧
    Rep m 2 tgt (fun p => ∃ f a, Pair1 m f a p ∧ ArrowEndpoint (m := m) false ar f a) ∧
    MapOn m src ar ob ∧ MapOn m tgt ar ob ∧
    Rep m 2 cmp (fun p => ∃ g f h, Triple1 m g f h p ∧ Comp2 m f g h)

theorem category_collections (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (table : HasCompositionTable m) : HasCategoryCollections m := by
  obtain ⟨Γ,hΓ⟩ := table
  obtain ⟨ar,har⟩ := functors_rep sep finite hΓ
  obtain ⟨ob,hob⟩ := categories_rep sep finite har
  obtain ⟨src,hs⟩ := endpoint_rep (m := m) sep ar true
  obtain ⟨tgt,ht⟩ := endpoint_rep (m := m) sep ar false
  obtain ⟨cmp,hc⟩ := category_comp_rep sep finite hΓ
  exact ⟨ob,ar,src,tgt,cmp,hob,har,hs,ht,endpoint_map finite har hob hs,
    endpoint_map finite har hob ht,hc⟩

end MLEST.CompositionArithmetic.InternalCat
