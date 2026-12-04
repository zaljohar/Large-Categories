import MLEST.CompositionArithmetic
import Mathlib.CategoryTheory.Category.Basic

/-! The external category of level-2 sets and their graph-coded functions.
The objects are set labels and the hom types consist of exactly the graphs
accepted by the existing `MapOn` predicate. -/
namespace MLEST.CompositionArithmetic

universe u
variable {A : Type u} {m : Membership A}

private theorem pair_coordinates {p x y v w : A}
    (h : Pair1 m x y p) (k : Pair1 m v w p) : x = v ∧ y = w := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  obtain ⟨a, b, ha, hb, hq⟩ := k
  have common (z : A) : (∀ c, m 1 c p → m 1 z c) ↔ z = x := by
    constructor
    · intro hz
      exact (hs z).mp (hz s ((hp s).mpr (Or.inl rfl)))
    · intro hz c hc
      subst z
      rcases (hp c).mp hc with rfl | rfl
      · exact (hs x).mpr rfl
      · exact (ht x).mpr (Or.inl rfl)
  have hx : x = v := by
    symm
    apply (common v).mp
    intro c hc
    rcases (hq c).mp hc with rfl | rfl
    · exact (ha v).mpr rfl
    · exact (hb v).mpr (Or.inl rfl)
  subst v
  have cover (z : A) : z = x ∨ z = y ↔ z = x ∨ z = w := by
    have unionRep (s t : A) (hs : Singleton1 m x s) {y : A}
        (ht : Doubleton1 m x y t) (hp : Doubleton1 m s t p) :
        (∃ c, m 1 c p ∧ m 1 z c) ↔ z = x ∨ z = y := by
      constructor
      · rintro ⟨c, hc, hz⟩
        rcases (hp c).mp hc with rfl | rfl
        · exact Or.inl ((hs z).mp hz)
        · exact (ht z).mp hz
      · intro hz
        exact ⟨t, (hp t).mpr (Or.inr rfl), (ht z).mpr hz⟩
    exact (unionRep s t hs ht hp).symm.trans (unionRep a b ha hb hq)
  refine ⟨rfl, ?_⟩
  rcases (cover y).mp (Or.inr rfl) with hy | hy
  · rcases (cover w).mpr (Or.inr rfl) with hw | hw
    · exact hy.trans hw.symm
    · exact hw.symm
  · exact hy

private theorem exists_pair (finite : FirstFiniteSets m) (x y : A) :
    ∃ p, Pair1 m x y p := by
  obtain ⟨s, hs⟩ := finite [x]
  obtain ⟨t, ht⟩ := finite [x, y]
  obtain ⟨p, hp⟩ := finite [s, t]
  refine ⟨p, s, t, ?_, ?_, ?_⟩
  · intro z
    simpa using hs z
  · intro z
    simpa using ht z
  · intro z
    simpa using hp z

private theorem pair_code_unique (ext : Ext m 1) {p q x y : A}
    (hp : Pair1 m x y p) (hq : Pair1 m x y q) : p = q := by
  obtain ⟨s, t, hs, ht, hp⟩ := hp
  obtain ⟨a, b, ha, hb, hq⟩ := hq
  have hsa : s = a := ext s a fun z => (hs z).trans (ha z).symm
  have htb : t = b := ext t b fun z => (ht z).trans (hb z).symm
  subst a
  subst b
  exact ext p q fun z => (hp z).trans (hq z).symm

private def singletonFormula (x s : Term A) : Formula A :=
  .all 6 (.iff (.mem 1 (.var 6) s) (.eq (.var 6) x))

private def doubletonFormula (x y s : Term A) : Formula A :=
  .all 6 (.iff (.mem 1 (.var 6) s)
    (.disj (.eq (.var 6) x) (.eq (.var 6) y)))

-- The inputs occupy slots 0 through 3. The pair formula binds slots 4 through 6.
private def pairFormula (x y p : Term A) : Formula A :=
  .ex 4 (.ex 5 (.conj (singletonFormula x (.var 4))
    (.conj (doubletonFormula x y (.var 5))
      (doubletonFormula (.var 4) (.var 5) p))))

private def identityFormula (a : A) : Formula A :=
  .ex 1 (.conj (.mem 2 (.var 1) (.par a))
    (pairFormula (.var 1) (.var 1) (.var 0)))

private def compositeFormula (f g : A) : Formula A :=
  .ex 1 (.ex 2 (.ex 3 (.conj (pairFormula (.var 1) (.var 3) (.var 0))
    (.conj (.ex 0 (.conj (.mem 2 (.var 0) (.par f))
                    (pairFormula (.var 1) (.var 2) (.var 0))))
           (.ex 0 (.conj (.mem 2 (.var 0) (.par g))
                    (pairFormula (.var 2) (.var 3) (.var 0))))))))

private theorem identity_rep (sep : FixedContainerComp m) (a : A) :
    ∃ i, Rep m 2 i (fun p => ∃ x, m 2 x a ∧ Pair1 m x x p) := by
  obtain ⟨i, hi⟩ := sep (identityFormula a) (by simp [identityFormula, pairFormula, singletonFormula, doubletonFormula, FixedContainerFormula])
  refine ⟨i, fun p => (hi p).trans ?_⟩
  simp [identityFormula, pairFormula, singletonFormula, doubletonFormula,
    Formula.sat, Formula.eval, Term.eval, put, Pair1, Singleton1, Doubleton1, Rep]

set_option maxHeartbeats 2000000 in
private theorem composite_rep (sep : FixedContainerComp m) (f g : A) :
    ∃ h, Rep m 2 h (fun p => ∃ x y z, Pair1 m x z p ∧
      Graph2 m f x y ∧ Graph2 m g y z) := by
  obtain ⟨h, hh⟩ := sep (compositeFormula f g) (by simp [compositeFormula, pairFormula, singletonFormula, doubletonFormula, FixedContainerFormula])
  refine ⟨h, fun p => (hh p).trans ?_⟩
  simp [compositeFormula, pairFormula, singletonFormula, doubletonFormula,
    Formula.sat, Formula.eval, Term.eval, put, Pair1, Singleton1, Doubleton1, Rep, Graph2,
    and_comm]

private theorem graph_id (r : Rep m 2 i (fun p => ∃ x, m 2 x a ∧ Pair1 m x x p))
    (finite : FirstFiniteSets m) (x y : A) :
    Graph2 m i x y ↔ m 2 x a ∧ x = y := by
  constructor
  · rintro ⟨p, hp, hi⟩
    obtain ⟨z, hz, hzz⟩ := (r p).mp hi
    obtain ⟨hx, hy⟩ := pair_coordinates hp hzz
    exact ⟨hx ▸ hz, hx.trans hy.symm⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨p, hp⟩ := exists_pair finite x x
    exact ⟨p, hp, (r p).mpr ⟨x, hx, hp⟩⟩

private theorem graph_comp {h f g : A}
    (r : Rep m 2 h (fun p => ∃ x y z, Pair1 m x z p ∧ Graph2 m f x y ∧ Graph2 m g y z))
    (finite : FirstFiniteSets m) (x z : A) :
    Graph2 m h x z ↔ ∃ y, Graph2 m f x y ∧ Graph2 m g y z := by
  constructor
  · rintro ⟨p, hp, hh⟩
    obtain ⟨a, b, c, hpair, hf, hg⟩ := (r p).mp hh
    obtain ⟨hx, hz⟩ := pair_coordinates hp hpair
    subst a
    subst c
    exact ⟨b, hf, hg⟩
  · rintro ⟨y, hf, hg⟩
    obtain ⟨p, hp⟩ := exists_pair finite x z
    exact ⟨p, hp, (r p).mpr ⟨x, y, z, hp, hf, hg⟩⟩

private theorem graph_endpoints {g a b x y : A} (hg : MapOn m g a b)
    (h : Graph2 m g x y) : m 2 x a ∧ m 2 y b := by
  obtain ⟨p, hp, hm⟩ := h
  obtain ⟨v, w, hw, hv, hw'⟩ := hg.1 p hm
  obtain ⟨rfl, rfl⟩ := pair_coordinates hp hw
  exact ⟨hv, hw'⟩

private theorem graph_functional {g a b x y z : A} (hg : MapOn m g a b)
    (hy : Graph2 m g x y) (hz : Graph2 m g x z) : y = z := by
  obtain ⟨w, _, hw⟩ := hg.2 x (graph_endpoints hg hy).1
  exact (hw y ⟨(graph_endpoints hg hy).2, hy⟩).trans
    (hw z ⟨(graph_endpoints hg hz).2, hz⟩).symm

private theorem graph_ext (ext1 : Ext m 1) (ext2 : Ext m 2)
    {f g a b : A} (hf : MapOn m f a b) (hg : MapOn m g a b)
    (same : ∀ x y, Graph2 m f x y ↔ Graph2 m g x y) : f = g := by
  apply ext2
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hxy, _, _⟩ := hf.1 p hp
    obtain ⟨q, hq, hmem⟩ := (same x y).mp ⟨p, hxy, hp⟩
    exact pair_code_unique ext1 hq hxy ▸ hmem
  · intro hp
    obtain ⟨x, y, hxy, _, _⟩ := hg.1 p hp
    obtain ⟨q, hq, hmem⟩ := (same x y).mpr ⟨p, hxy, hp⟩
    exact pair_code_unique ext1 hq hxy ▸ hmem

/-- A label read as a set using level-2 membership. -/
structure LevelTwoSet (m : Membership A) where
  label : A

/-- A level-2 set map is a represented, exact, total functional graph. -/
def LevelTwoSet.Hom (a b : LevelTwoSet m) :=
  {g : A // MapOn m g a.label b.label}

private noncomputable def identity (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (a : LevelTwoSet m) : a.Hom a := by
  let i := Classical.choose (identity_rep sep a.label)
  have r := Classical.choose_spec (identity_rep sep a.label)
  refine ⟨i, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, hpair⟩ := (r p).mp hp
    exact ⟨x, x, hpair, hx, hx⟩
  · intro x hx
    refine ⟨x, ⟨hx, (graph_id r finite x x).mpr ⟨hx, rfl⟩⟩, ?_⟩
    intro y hy
    exact ((graph_id r finite x y).mp hy.2).2.symm

private noncomputable def composite (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a b c : LevelTwoSet m} (f : a.Hom b) (g : b.Hom c) : a.Hom c := by
  let h := Classical.choose (composite_rep sep f.val g.val)
  have r := Classical.choose_spec (composite_rep sep f.val g.val)
  refine ⟨h, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, y, z, hpair, hf, hg⟩ := (r p).mp hp
    exact ⟨x, z, hpair, (graph_endpoints f.property hf).1,
      (graph_endpoints g.property hg).2⟩
  · intro x hx
    obtain ⟨y, ⟨hy, hf⟩, _⟩ := f.property.2 x hx
    obtain ⟨z, ⟨hz, hg⟩, _⟩ := g.property.2 y hy
    refine ⟨z, ⟨hz, (graph_comp r finite x z).mpr ⟨y, hf, hg⟩⟩, ?_⟩
    intro w hw
    obtain ⟨v, hv, hw'⟩ := (graph_comp r finite x w).mp hw.2
    have eq := graph_functional f.property hv hf
    subst v
    exact graph_functional g.property hw' hg

private theorem identity_graph (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    (a : LevelTwoSet m) (x y : A) :
    Graph2 m (identity sep finite a).val x y ↔ m 2 x a.label ∧ x = y :=
  graph_id (Classical.choose_spec (identity_rep sep a.label)) finite x y

private theorem composite_graph (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {a b c : LevelTwoSet m} (f : a.Hom b) (g : b.Hom c) (x z : A) :
    Graph2 m (composite sep finite f g).val x z ↔
      ∃ y, Graph2 m f.val x y ∧ Graph2 m g.val y z :=
  graph_comp (Classical.choose_spec (composite_rep sep f.val g.val)) finite x z

/-- Level-2 sets with graph-coded functions form a Lean category. -/
noncomputable def levelTwoSetCategory (ext1 : Ext m 1) (ext2 : Ext m 2)
    (finite : FirstFiniteSets m) (sep : FixedContainerComp m) :
    CategoryTheory.Category (LevelTwoSet m) where
  Hom := LevelTwoSet.Hom
  id := identity sep finite
  comp := composite sep finite
  id_comp := by
    intro a b f
    apply Subtype.ext
    apply graph_ext ext1 ext2 (composite sep finite (identity sep finite a) f).property f.property
    intro x z
    rw [composite_graph]
    constructor
    · rintro ⟨y, hy, hf⟩
      obtain ⟨_, rfl⟩ := (identity_graph sep finite a x y).mp hy
      exact hf
    · intro hf
      exact ⟨x, (identity_graph sep finite a x x).mpr
        ⟨(graph_endpoints f.property hf).1, rfl⟩, hf⟩
  comp_id := by
    intro a b f
    apply Subtype.ext
    apply graph_ext ext1 ext2 (composite sep finite f (identity sep finite b)).property f.property
    intro x z
    rw [composite_graph]
    constructor
    · rintro ⟨y, hf, hy⟩
      obtain ⟨_, rfl⟩ := (identity_graph sep finite b y z).mp hy
      exact hf
    · intro hf
      exact ⟨z, hf, (identity_graph sep finite b z z).mpr
        ⟨(graph_endpoints f.property hf).2, rfl⟩⟩
  assoc := by
    intro a b c d f g h
    apply Subtype.ext
    apply graph_ext ext1 ext2 (composite sep finite (composite sep finite f g) h).property
      (composite sep finite f (composite sep finite g h)).property
    intro x z
    simp only [composite_graph]
    constructor
    · rintro ⟨v, ⟨y, hf, hg⟩, hh⟩
      exact ⟨y, hf, v, hg, hh⟩
    · rintro ⟨y, hf, v, hg, hh⟩
      exact ⟨v, ⟨y, hf, hg⟩, hh⟩

end MLEST.CompositionArithmetic
