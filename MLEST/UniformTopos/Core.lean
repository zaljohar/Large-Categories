import MLEST.HUInfinity.Hereditary

/-! Objects for the ordinary level-two category need uniform members.
They need not have an entirely uniform transitive membership hull. -/
namespace MLEST.UniformTopos

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.Feferman.Operational MLEST.MRPPT
open MLEST.HUInfinity (HU FirstMapOn)

variable {A : Type} {m : Membership A}

/-- A represented set whose second-level members are adjacent-uniform. -/
def Flat (m : Membership A) (a : A) : Prop :=
  ∀ x, m 2 x a → U m 2 x

theorem flat_of_hu {a : A} (ha : HU m a) : Flat m a :=
  fun _ hx => HUInfinity.hu_uniform (HUInfinity.hu_member2 ha hx)

theorem flat_uniform (UC : UCAt m 2) {a : A} (ha : Flat m a) : U m 2 a :=
  UC a ha

theorem flat_first_collection (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a : A} (ha : ∀ x, m 1 x a → U m 2 x) : Flat m a := by
  obtain ⟨b,hb⟩ := C (.mem 1 (.var 0) (.par a)) (by simp [Formula.belowLevel])
  have he : ∀ x, m 2 x b ↔ m 1 x a := hb
  have hflat : Flat m b := fun x hx => ha x ((he x).mp hx)
  have eq : b = a := ext b a (fun x => (flat_uniform UC hflat x).trans (he x))
  exact eq ▸ hflat

theorem flat_member1 (UC : UCAt m 2) {x a : A}
    (ha : Flat m a) (hx : m 1 x a) : U m 2 x :=
  ha x ((flat_uniform UC ha x).mp hx)

theorem flat_member2 {x a : A} (ha : Flat m a) (hx : m 2 x a) : U m 2 x :=
  ha x hx

theorem uniform_doubleton (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b p : A} (ha : U m 2 a) (hb : U m 2 b) (H : Doubleton1 m a b p) :
    U m 2 p := by
  apply flat_uniform UC
  apply flat_first_collection C UC ext
  intro x hx
  rcases (H x).mp hx with rfl | rfl
  · exact ha
  · exact hb

theorem uniform_pair (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b p : A} (ha : U m 2 a) (hb : U m 2 b) (H : Pair1 m a b p) : U m 2 p := by
  obtain ⟨s,t,hs,ht,hp⟩ := H
  have hsu : U m 2 s := by
    apply flat_uniform UC
    apply flat_first_collection C UC ext
    intro x hx
    exact ((hs x).mp hx).symm ▸ ha
  exact uniform_doubleton C UC ext hsu (uniform_doubleton C UC ext ha hb ht) hp

theorem uniform_triple (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b c p : A} (ha : U m 2 a) (hb : U m 2 b) (hc : U m 2 c)
    (H : Triple1 m a b c p) : U m 2 p := by
  obtain ⟨q,hq,hp⟩ := H
  exact uniform_pair C UC ext ha (uniform_pair C UC ext hb hc hq) hp

theorem flat_subset {a b : A} (ha : Flat m a) (S : Sub m 2 b a) : Flat m b :=
  fun x hx => ha x (S x hx)

theorem flat_map (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b g : A} (ha : Flat m a) (hb : Flat m b) (G : MapOn m g a b) : Flat m g := by
  intro p hp
  obtain ⟨x,y,hp',hx,hy⟩ := G.1 p hp
  exact uniform_pair C UC ext (ha x hx) (hb y hy) hp'

theorem flat_first_map (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b g : A} (ha : Flat m a) (hb : Flat m b) (G : FirstMapOn m g a b) :
    Flat m g := by
  apply flat_first_collection C UC ext
  intro p hp
  obtain ⟨x,y,hp',hx,hy⟩ := G.1 p hp
  exact uniform_pair C UC ext (flat_member1 UC ha hx) (flat_member1 UC hb hy) hp'

theorem firstMap_iff_map (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {a b g : A} (ha : Flat m a) (hb : Flat m b) :
    FirstMapOn m g a b ↔ MapOn m g a b := by
  have ua : ∀ x, m 1 x a ↔ m 2 x a := flat_uniform UC ha
  have ub : ∀ x, m 1 x b ↔ m 2 x b := flat_uniform UC hb
  constructor
  · intro G
    have ug : ∀ x, m 1 x g ↔ m 2 x g := flat_uniform UC (flat_first_map C UC ext ha hb G)
    simpa only [FirstMapOn,MapOn,FirstGraph2,Graph2,ua,ub,ug] using G
  · intro G
    have ug : ∀ x, m 1 x g ↔ m 2 x g := flat_uniform UC (flat_map C UC ext ha hb G)
    simpa only [FirstMapOn,MapOn,FirstGraph2,Graph2,ua,ub,ug] using G

theorem graph_first_iff (UC : UCAt m 2) {g : A} (H : Flat m g) (x y : A) :
    FirstGraph2 m g x y ↔ Graph2 m g x y := by
  have u : ∀ p, m 1 p g ↔ m 2 p g := flat_uniform UC H
  simp only [FirstGraph2,Graph2,u]

/-- The object class is strictly larger as a collection of labels.
This example is a singleton and witnesses no increase in represented size. -/
theorem non_hereditary_singleton (T : UnlimitedTheory m) :
    ∃ v a, (∀ x, m 1 x v) ∧ Rep m 2 a (fun x => x = v) ∧ Flat m a ∧ ¬ HU m a := by
  have L := T.1.1.levels 2 le_rfl
  obtain ⟨v,hv,uv⟩ := L.uv
  obtain ⟨a,ha⟩ := T.1.2.1 [v]
  have hfirst : Rep m 1 a (fun x => x = v) := fun x => by simpa using ha x
  have hflat : Flat m a := flat_first_collection L.comp L.uc T.1.1.ext1
    (fun x hx => ((hfirst x).mp hx).symm ▸ uv)
  have hsecond : Rep m 2 a (fun x => x = v) :=
    fun x => (flat_uniform L.uc hflat x).symm.trans (hfirst x)
  refine ⟨v,a,hv,hsecond,hflat,?_⟩
  intro h
  have hvHU := HUInfinity.hu_member2 h ((hsecond v).mpr rfl)
  exact HUInfinity.hu_nonuniversal L.comp L.uc hvHU hv


/-- No represented flat object contains every flat label. -/
theorem no_flat_bound (T : UnlimitedTheory m) {a : A} (H : Flat m a) :
    ¬ ∀ x, Flat m x → m 2 x a := by
  intro all
  have L := T.1.1.levels 2 le_rfl
  obtain ⟨d,hd⟩ := fixed_comprehend (T.2.1 2 le_rfl)
    (P := fun x => m 2 x a ∧ ¬ m 1 x x) (by fo_fixed)
  have hdFlat : Flat m d := flat_subset H (fun x hx => ((hd x).mp hx).1)
  have hda : m 2 d a := all d hdFlat
  have hu := flat_uniform L.uc hdFlat d
  have hdiag := hd d
  tauto

/-- The object predicate cannot itself be the exact extension of a
level-two label. -/
theorem no_flat_object_container (T : UnlimitedTheory m) :
    ¬ ∃ a, ∀ x, m 2 x a ↔ Flat m x := by
  rintro ⟨a,ha⟩
  have L := T.1.1.levels 2 le_rfl
  have H : Flat m a := fun x hx => flat_uniform L.uc ((ha x).mp hx)
  exact no_flat_bound T H (fun x hx => (ha x).mpr hx)

end MLEST.UniformTopos
