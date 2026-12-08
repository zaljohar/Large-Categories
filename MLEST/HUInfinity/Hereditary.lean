import MLEST.Feferman.Operational.RemainingObligations

/-! Hereditary uniformity at the FIRST TWO memberships only.  The witness
is an actual first-transitive label containing the object itself. All
comprehension below is in the frozen syntax. No external subset axiom. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.Feferman.Operational MLEST.MRPPT
variable {A : Type} {m : Membership A}

/-- Equivalent to a uniform object whose extension lies in a transitive
uniform-member collection: adjoin the object itself to that collection. -/
def HU (m : Membership A) (a : A) : Prop :=
  ∃ t, m 1 a t ∧ Trans m t ∧ ∀ x, m 1 x t → U m 2 x

theorem hu_uniform {a : A} (H : HU m a) : U m 2 a := by
  obtain ⟨t,ha,_,h⟩ := H
  exact h a ha

theorem hu_member1 {x a : A} (H : HU m a) (hx : m 1 x a) : HU m x := by
  obtain ⟨t,ha,ht,h⟩ := H
  exact ⟨t,ht x a hx ha,ht,h⟩

theorem hu_member2 {x a : A} (H : HU m a) (hx : m 2 x a) : HU m x :=
  hu_member1 H ((hu_uniform H x).mpr hx)

private theorem comp2 (C : CompAt m 2) {P : A → Prop} (D : DefAt m 2 P) :
    ∃ a, Rep m 2 a P := by
  obtain ⟨p,hp,h⟩ := D
  obtain ⟨a,ha⟩ := C p hp
  exact ⟨a,fun x => (ha x).trans (h x)⟩

/-- Intersection of all first-transitive containers containing x.  This is
an L1 predicate even when the witnesses to HU use both memberships. -/
def HullPoint (m : Membership A) (x y : A) : Prop :=
  ∀ t, Trans m t → m 1 x t → m 1 y t

theorem hu_collection (C : CompAt m 2) (UC : UCAt m 2) {a : A}
    (H : ∀ x, m 2 x a → HU m x) : HU m a := by
  have ua : U m 2 a := UC a (fun x hx => hu_uniform (H x hx))
  let P : A → Prop := fun y => y = a ∨ ∃ x, m 1 x a ∧ HullPoint m x y
  have hpU : ∀ y, P y → U m 2 y := by
    intro y hy
    rcases hy with rfl | ⟨x,hx,hy⟩
    · exact ua
    · obtain ⟨t,ht,trans,uniform⟩ := H x ((ua x).mp hx)
      exact uniform y (hy t trans ht)
  have hrep : ∃ t, Rep m 2 t P := by
    apply comp2 C
    dsimp [P]
    fo_def
  obtain ⟨t,ht⟩ := hrep
  have ut : U m 2 t := UC t (fun y hy => hpU y ((ht y).mp hy))
  have hfirst : Rep m 1 t P := fun y => (ut y).trans (ht y)
  refine ⟨t,(hfirst a).mpr (Or.inl rfl),?_,fun y hy => hpU y ((hfirst y).mp hy)⟩
  intro y z hy hz
  apply (hfirst y).mpr
  rcases (hfirst z).mp hz with rfl | ⟨x,hx,hz'⟩
  · exact Or.inr ⟨y,hy,fun _ _ h => h⟩
  · exact Or.inr ⟨x,hx,fun w hw h => hw y z hy (hz' w hw h)⟩

theorem hu_first_collection (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a : A} (H : ∀ x, m 1 x a → HU m x) : HU m a := by
  obtain ⟨b,hb⟩ := C (.mem 1 (.var 0) (.par a)) (by simp [Formula.belowLevel])
  have he : ∀ x, m 2 x b ↔ m 1 x a := hb
  have hh := hu_collection C UC (fun x hx => H x ((he x).mp hx))
  have eq : b = a := ext b a (fun x => (hu_uniform hh x).trans (he x))
  exact eq ▸ hh

theorem hu_doubleton (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b p : A} (ha : HU m a) (hb : HU m b) (H : Doubleton1 m a b p) : HU m p := by
  apply hu_first_collection C UC ext
  intro x hx
  rcases (H x).mp hx with rfl | rfl
  · exact ha
  · exact hb

theorem hu_pair (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b p : A} (ha : HU m a) (hb : HU m b) (H : Pair1 m a b p) : HU m p := by
  obtain ⟨s,t,hs,ht,hp⟩ := H
  have hsu : HU m s := by
    apply hu_first_collection C UC ext
    intro x hx
    exact ((hs x).mp hx).symm ▸ ha
  exact hu_doubleton C UC ext hsu (hu_doubleton C UC ext ha hb ht) hp

theorem hu_triple (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b c p : A} (ha : HU m a) (hb : HU m b) (hc : HU m c)
    (H : Triple1 m a b c p) : HU m p := by
  obtain ⟨q,hq,hp⟩ := H
  exact hu_pair C UC ext ha (hu_pair C UC ext hb hc hq) hp

theorem hu_subset (C : CompAt m 2) (UC : UCAt m 2) {a b : A}
    (H : HU m a) (S : Sub m 2 b a) : HU m b :=
  hu_collection C UC (fun x hx => hu_member2 H (S x hx))

theorem hu_map (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b g : A} (ha : HU m a) (hb : HU m b) (G : MapOn m g a b) : HU m g := by
  apply hu_collection C UC
  intro p hp
  obtain ⟨x,y,hp',hx,hy⟩ := G.1 p hp
  exact hu_pair C UC ext (hu_member2 ha hx) (hu_member2 hb hy) hp'

/-- Exact graph read entirely with first membership. -/
def FirstMapOn (m : Membership A) (g d c : A) : Prop :=
  (∀ p, m 1 p g → ∃ x y, Pair1 m x y p ∧ m 1 x d ∧ m 1 y c) ∧
    ∀ x, m 1 x d → ∃! y, m 1 y c ∧ FirstGraph2 m g x y

theorem hu_first_map (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b g : A} (ha : HU m a) (hb : HU m b) (G : FirstMapOn m g a b) : HU m g := by
  apply hu_first_collection C UC ext
  intro p hp
  obtain ⟨x,y,hp',hx,hy⟩ := G.1 p hp
  exact hu_pair C UC ext (hu_member1 ha hx) (hu_member1 hb hy) hp'

theorem firstMap_iff_map (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b g : A} (ha : HU m a) (hb : HU m b) :
    FirstMapOn m g a b ↔ MapOn m g a b := by
  have ua : ∀ x, m 1 x a ↔ m 2 x a := hu_uniform ha
  have ub : ∀ x, m 1 x b ↔ m 2 x b := hu_uniform hb
  constructor
  · intro G
    have ug : ∀ x, m 1 x g ↔ m 2 x g := hu_uniform (hu_first_map C UC ext ha hb G)
    simpa only [FirstMapOn,MapOn,FirstGraph2,Graph2,ua,ub,ug] using G
  · intro G
    have ug : ∀ x, m 1 x g ↔ m 2 x g := hu_uniform (hu_map C UC ext ha hb G)
    simpa only [FirstMapOn,MapOn,FirstGraph2,Graph2,ua,ub,ug] using G

theorem graph_first_iff {g : A} (H : HU m g) (x y : A) :
    FirstGraph2 m g x y ↔ Graph2 m g x y := by
  have u : ∀ p, m 1 p g ↔ m 2 p g := hu_uniform H
  simp only [FirstGraph2,Graph2,u]

/-- The universal object cannot have a hereditary-uniform witness. -/
theorem not_all_uniform (C : CompAt m 2) (UC : UCAt m 2) : ¬ ∀ x, U m 2 x := by
  intro H
  obtain ⟨r,hr⟩ := C (.neg (.mem 1 (.var 0) (.var 0))) (by simp [Formula.belowLevel])
  have h : m 2 r r ↔ ¬ m 1 r r := hr r
  have u := H r r
  tauto

theorem hu_nonuniversal (C : CompAt m 2) (UC : UCAt m 2) {a : A} (H : HU m a) :
    ¬ ∀ x, m 1 x a := by
  intro ha
  apply not_all_uniform C UC
  intro x
  exact hu_uniform (hu_member1 H (ha x))

/-- A transitive uniform set with uniform members is HU, including when
its extension is Dedekind-infinite. -/
theorem hu_of_transitive (C : CompAt m 2) (UC : UCAt m 2) {n : A}
    (T : Trans m n) (un : U m 2 n) (um : ∀ x, m 1 x n → U m 2 x) : HU m n := by
  have H : ∃ t, Rep m 2 t (fun x => x = n ∨ m 1 x n) := by
    apply comp2 C
    fo_def
  obtain ⟨t,ht⟩ := H
  have memberU (x : A) (h : m 2 x t) : U m 2 x := by
    rcases (ht x).mp h with rfl | hx
    · exact un
    · exact um x hx
  have ut := UC t memberU
  have h1 : Rep m 1 t (fun x => x = n ∨ m 1 x n) := fun x => (ut x).trans (ht x)
  refine ⟨t,(h1 n).mpr (Or.inl rfl),?_,fun x hx => memberU x ((ut x).mp hx)⟩
  intro x y hxy hy
  apply (h1 x).mpr
  rcases (h1 y).mp hy with rfl | hyn
  · exact Or.inr hxy
  · exact Or.inr (T x y hxy hyn)

end MLEST.HUInfinity
