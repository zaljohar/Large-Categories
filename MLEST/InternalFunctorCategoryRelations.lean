import MLEST.InternalCategoryOfCategories

/-! Exact collections for the cylinder presentation of a functor category.
All comprehension queries below use only fixed second containers. The
existence and gluing of the cylinders themselves is a separate obligation. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- A represented functor with the indicated domain and codomain. -/
def Between (m : Membership A) (a b f : A) : Prop :=
  ∃ d : FunFields A, FunRecord m f d ∧ FunLaws m d ∧ d.dom = a ∧ d.cod = b

/-- Restriction by a fixed functor (a face inclusion or a projection). -/
def Restrict (m : Membership A) (face f h : A) : Prop := Comp2 m face f h

theorem between_functor {a b f : A} (h : Between m a b f) : Functor2 m f := by
  obtain ⟨d,hr,hl,_,_⟩ := h
  exact ⟨d,hr,hl⟩

theorem between_endpoints {a b c d f : A} (h : Between m a b f)
    (k : Between m c d f) : a = c ∧ b = d := by
  obtain ⟨v,hv,_,ha,hb⟩ := h
  obtain ⟨w,hw,_,hc,hd⟩ := k
  have e := funRecord_unique hv hw
  subst w
  exact ⟨ha.symm.trans hc,hb.symm.trans hd⟩

theorem restrict_between {a b c s f h : A} (hs : Between m a b s)
    (hf : Between m b c f) (hh : Restrict m s f h) : Between m a c h := by
  obtain ⟨d,hd,_,hda,_⟩ := hs
  obtain ⟨e,he,_,_,hec⟩ := hf
  obtain ⟨d',e',k,hd',_,he',_,hk,hkl,_,hkd,hkc,_⟩ := hh
  have e1 := funRecord_unique hd hd'
  have e2 := funRecord_unique he he'
  subst d'; subst e'
  exact ⟨k,hk,hkl,hkd.trans hda,hkc.trans hec⟩

theorem restrict_exists_unique (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a b c s f : A} (hs : Between m a b s) (hf : Between m b c f) :
    ∃! h, Restrict m s f h := by
  obtain ⟨d,hd,hdl,_,hdb⟩ := hs
  obtain ⟨e,he,hel,heb,_⟩ := hf
  obtain ⟨h,hh⟩ := composite_functor sep finite hd hdl he hel (hdb.trans heb.symm)
  exact ⟨h,hh,fun k hk => comp_unique ext1 ext2 hk hh⟩

/-- Associativity of successive restriction, in the orientation of Comp2. -/
theorem restrict_coherent (ext1 : Ext m 1) (ext2 : Ext m 2)
    {s t st f u v w : A} (hst : Comp2 m s t st)
    (htf : Restrict m t f u) (hsu : Restrict m s u v)
    (hstf : Restrict m st f w) : v = w :=
  (comp_associative ext1 ext2 hst htf hstf hsu).symm

/-- Select all functors with fixed endpoints from the fixed global collection. -/
def betweenFormula (allF a b : A) : Formula A :=
  .conj (.mem 2 (.var 0) (.par allF))
    (.ex 1 (.ex 2 (cFunRecord (.var 0) (.par a) (.par b) (.var 1) (.var 2))))

set_option maxHeartbeats 4000000 in
theorem between_rep (sep : FixedContainerComp m) {allF : A}
    (hall : Rep m 2 allF (Functor2 m)) (a b : A) :
    ∃ r, Rep m 2 r (Between m a b) := by
  obtain ⟨r,hr⟩ := sep (betweenFormula allF a b) (by
    simp [betweenFormula,cFunRecord,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨r,?_⟩
  intro f
  have hq : (betweenFormula allF a b).sat m f ↔
      m 2 f allF ∧ ∃ o e, FunRecord m f ⟨a,b,o,e⟩ := by
    simp [betweenFormula,cFunRecord,cPair,cSingle,cDouble,Formula.sat,
      Formula.eval,Term.eval,put,FunRecord,Pair1,Singleton1,Doubleton1,Rep]
  refine (hr f).trans (hq.trans ?_)
  constructor
  · rintro ⟨hf,o,e,hd⟩
    obtain ⟨d,hd',hl⟩ := (hall f).mp hf
    have h := funRecord_unique hd' hd
    subst d
    exact ⟨_,hd,hl,rfl,rfl⟩
  · rintro ⟨d,hd,hl,ha,hb⟩
    cases d with | mk dom cod obj arr =>
      change dom = a at ha
      change cod = b at hb
      subst dom; subst cod
      exact ⟨(hall f).mpr ⟨_,hd,hl⟩,obj,arr,hd⟩

/-- A binary graph read by one restriction against the fixed table. -/
def restrictionFormula (Γ dom cod face : A) : Formula A :=
  .ex 1 (.ex 2 (.conj (cPair (.var 1) (.var 2) (.var 0))
    (.conj (.mem 2 (.var 1) (.par dom))
      (.conj (.mem 2 (.var 2) (.par cod))
        (tableRelFormula Γ (.par face) (.var 1) (.var 2))))))

def Restricted (m : Membership A) (dom cod face x y : A) : Prop :=
  m 2 x dom ∧ m 2 y cod ∧ Restrict m face x y

private theorem tableRel_1_2 (finite : FirstFiniteSets m) {Γ : A} (ht : ExactTable m Γ)
    (v : Nat → A) (face : A) :
    (tableRelFormula Γ (.par face) (.var 1) (.var 2)).eval m v ↔
      Comp2 m face (v 1) (v 2) := by
  refine Iff.trans ?_ (table_relation finite ht _ _ _)
  simp [tableRelFormula, cTriple, cPair, cSingle, cDouble, Formula.eval, Term.eval,
    put, Triple1, Pair1, Singleton1, Doubleton1, Rep]

private theorem tableRel_4_1 (finite : FirstFiniteSets m) {Γ : A} (ht : ExactTable m Γ)
    (v : Nat → A) (face : A) :
    (tableRelFormula Γ (.par face) (.var 4) (.var 1)).eval m v ↔
      Comp2 m face (v 4) (v 1) := by
  refine Iff.trans ?_ (table_relation finite ht _ _ _)
  simp [tableRelFormula, cTriple, cPair, cSingle, cDouble, Formula.eval, Term.eval,
    put, Triple1, Pair1, Singleton1, Doubleton1, Rep]

private theorem tableRel_4_2 (finite : FirstFiniteSets m) {Γ : A} (ht : ExactTable m Γ)
    (v : Nat → A) (face : A) :
    (tableRelFormula Γ (.par face) (.var 4) (.var 2)).eval m v ↔
      Comp2 m face (v 4) (v 2) := by
  refine Iff.trans ?_ (table_relation finite ht _ _ _)
  simp [tableRelFormula, cTriple, cPair, cSingle, cDouble, Formula.eval, Term.eval,
    put, Triple1, Pair1, Singleton1, Doubleton1, Rep]

private theorem tableRel_4_3 (finite : FirstFiniteSets m) {Γ : A} (ht : ExactTable m Γ)
    (v : Nat → A) (face : A) :
    (tableRelFormula Γ (.par face) (.var 4) (.var 3)).eval m v ↔
      Comp2 m face (v 4) (v 3) := by
  refine Iff.trans ?_ (table_relation finite ht _ _ _)
  simp [tableRelFormula, cTriple, cPair, cSingle, cDouble, Formula.eval, Term.eval,
    put, Triple1, Pair1, Singleton1, Doubleton1, Rep]

set_option maxHeartbeats 5000000 in
theorem restriction_rep (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {Γ : A} (ht : ExactTable m Γ) (dom cod face : A) :
    ∃ r, Rep m 2 r (fun p => ∃ x y, Pair1 m x y p ∧ Restricted m dom cod face x y) := by
  obtain ⟨r,hr⟩ := sep (restrictionFormula Γ dom cod face) (by
    simp [restrictionFormula,tableRelFormula,cTriple,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨r,fun p => (hr p).trans ?_⟩
  simp [restrictionFormula,cPair,cSingle,cDouble,Formula.sat,
    Formula.eval,Term.eval,put,Triple1,Pair1,Singleton1,Doubleton1,Rep,Restricted,Restrict,
    tableRel_1_2 finite ht]

theorem exact_pair_graph (finite : FirstFiniteSets m) {r : A} {P : A → A → Prop}
    (hr : Rep m 2 r (fun p => ∃ x y, Pair1 m x y p ∧ P x y)) (x y : A) :
    Graph2 m r x y ↔ P x y := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨a,b,hq,h⟩ := (hr p).mp hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hq
    exact h
  · intro h
    obtain ⟨p,hp⟩ := exists_pair finite x y
    exact ⟨p,hp,(hr p).mpr ⟨x,y,hp,h⟩⟩

theorem exact_triple_graph (finite : FirstFiniteSets m) {r : A} {P : A → A → A → Prop}
    (hr : Rep m 2 r (fun p => ∃ x y z, Triple1 m x y z p ∧ P x y z)) (x y z : A) :
    Graph3 m r x y z ↔ P x y z := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨a,b,c,hq,h⟩ := (hr p).mp hm
    obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hq
    exact h
  · intro h
    obtain ⟨p,hp⟩ := exists_triple finite x y z
    exact ⟨p,hp,(hr p).mpr ⟨x,y,z,hp,h⟩⟩

/-- The exact graph of restriction along a typed face is a represented map. -/
theorem restriction_map (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a b c dom cod face r : A} (hf : Between m a b face)
    (hd : Rep m 2 dom (Between m b c)) (hc : Rep m 2 cod (Between m a c))
    (hr : Rep m 2 r (fun p => ∃ x y, Pair1 m x y p ∧ Restricted m dom cod face x y)) :
    MapOn m r dom cod := by
  constructor
  · intro p hp
    obtain ⟨x,y,hp',hx,hy,_⟩ := (hr p).mp hp
    exact ⟨x,y,hp',hx,hy⟩
  · intro x hx
    obtain ⟨y,hy,huniq⟩ := restrict_exists_unique ext1 ext2 sep finite hf ((hd x).mp hx)
    have hyc := (hc y).mpr (restrict_between hf ((hd x).mp hx) hy)
    refine ⟨y,⟨hyc,(exact_pair_graph finite hr x y).mpr ⟨hx,hyc,hy⟩⟩,?_⟩
    intro z hz
    exact huniq z ((exact_pair_graph finite hr x z).mp hz.2).2.2

/-- A two-simplex filler determines a prospective vertical composite. This
relation is definable with four fixed containers and fixed face labels. -/
def Vertical (m : Membership A) (ar fillers e01 e12 e02 g f h : A) : Prop :=
  m 2 g ar ∧ m 2 f ar ∧ m 2 h ar ∧
  ∃ w, m 2 w fillers ∧ Restrict m e01 w f ∧ Restrict m e12 w g ∧ Restrict m e02 w h

def verticalFormula (Γ ar fillers e01 e12 e02 : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.ex 4
    (.conj (cTriple (.var 1) (.var 2) (.var 3) (.var 0))
      (.conj (.mem 2 (.var 1) (.par ar))
        (.conj (.mem 2 (.var 2) (.par ar))
          (.conj (.mem 2 (.var 3) (.par ar))
            (.conj (.mem 2 (.var 4) (.par fillers))
              (.conj (tableRelFormula Γ (.par e01) (.var 4) (.var 2))
                (.conj (tableRelFormula Γ (.par e12) (.var 4) (.var 1))
                  (tableRelFormula Γ (.par e02) (.var 4) (.var 3))))))))))))

set_option maxHeartbeats 8000000 in
theorem vertical_rep (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {Γ : A} (ht : ExactTable m Γ) (ar fillers e01 e12 e02 : A) :
    ∃ r, Rep m 2 r (fun p => ∃ g f h, Triple1 m g f h p ∧ Vertical m ar fillers e01 e12 e02 g f h) := by
  obtain ⟨r,hr⟩ := sep (verticalFormula Γ ar fillers e01 e12 e02) (by
    simp [verticalFormula,tableRelFormula,cTriple,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨r,fun p => (hr p).trans ?_⟩
  simp [verticalFormula,cTriple,cPair,cSingle,cDouble,Formula.sat,
    Formula.eval,Term.eval,put,Triple1,Pair1,Singleton1,Doubleton1,Rep,Vertical,Restrict,
    tableRel_4_1 finite ht, tableRel_4_2 finite ht, tableRel_4_3 finite ht]

end MLEST.CompositionArithmetic.InternalCat
