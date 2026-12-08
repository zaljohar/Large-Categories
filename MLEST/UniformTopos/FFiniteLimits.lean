import MLEST.UniformTopos.FExponentials

/-! Finite limits in full categories of admitted level-two represented
sets. Only the point sets are restricted; all exact maps are retained. -/
namespace MLEST.UniformTopos.FFiniteLimits

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.HUInfinity
open MLEST.UniformTopos.FExponentials (GraphLaws)
variable {A : Type} {m : Membership A} {admitted : A → Prop}

/-- A represented level-two set satisfying the chosen object predicate. -/
structure Object (m : Membership A) (admitted : A → Prop) where
  label : A
  isAdmitted : admitted label

def Object.toSet (X : Object m admitted) : InternalCat.LevelTwoSet m := ⟨X.label⟩

abbrev Point (X : Object m admitted) := {x : A // m 2 x X.label}
abbrev Hom (X Y : Object m admitted) := X.toSet.Hom Y.toSet

/-- The pointwise value of an exact represented graph. -/
noncomputable def value {X Y : Object m admitted} (f : Hom X Y) (x : Point X) : Point Y :=
  let h := f.property.2 x.val x.property
  ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩

theorem value_graph {X Y : Object m admitted} (f : Hom X Y) (x : Point X) :
    Graph2 m f.val x.val (value f x).val :=
  (Classical.choose_spec (f.property.2 x.val x.property)).1.2

theorem value_iff_graph {X Y : Object m admitted} (f : Hom X Y) (x : Point X) (y : Point Y) :
    value f x = y ↔ Graph2 m f.val x.val y.val := by
  constructor
  · rintro rfl
    exact value_graph f x
  · intro h
    exact Subtype.ext (graph_functional f.property (value_graph f x) h)

theorem hom_ext (U : GraphLaws m) {X Y : Object m admitted} {f g : Hom X Y}
    (h : ∀ x, value f x = value g x) : f = g := by
  apply Subtype.ext
  apply graph_ext U.ext1 U.ext2 f.property g.property
  intro u v
  constructor
  · intro hf
    have hends := graph_endpoints f.property hf
    let x : Point X := ⟨u,hends.1⟩
    let y : Point Y := ⟨v,hends.2⟩
    apply (value_iff_graph g x y).mp
    rw [← h x]
    exact (value_iff_graph f x y).mpr hf
  · intro hg
    have hends := graph_endpoints g.property hg
    let x : Point X := ⟨u,hends.1⟩
    let y : Point Y := ⟨v,hends.2⟩
    apply (value_iff_graph f x y).mp
    rw [h x]
    exact (value_iff_graph g x y).mpr hg

private theorem oldSeparation (U : GraphLaws m) : FixedContainerComp m :=
  fun p h => U.separate p ((fixedAt_two p).mpr h)

noncomputable def identity (U : GraphLaws m) (X : Object m admitted) : Hom X X :=
  InternalCat.identity (oldSeparation U) U.finite X.toSet

noncomputable def compose (U : GraphLaws m) {X Y Z : Object m admitted}
    (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  InternalCat.composite (oldSeparation U) U.finite f g

theorem identity_graph (U : GraphLaws m) (X : Object m admitted) (x y : A) :
    Graph2 m (identity U X).val x y ↔ m 2 x X.label ∧ x = y :=
  InternalCat.identity_graph (oldSeparation U) U.finite X.toSet x y

theorem compose_graph (U : GraphLaws m) {X Y Z : Object m admitted}
    (f : Hom X Y) (g : Hom Y Z) (x z : A) :
    Graph2 m (compose U f g).val x z ↔ ∃ y, Graph2 m f.val x y ∧ Graph2 m g.val y z :=
  InternalCat.composite_graph (oldSeparation U) U.finite f g x z

@[simp] theorem value_identity (U : GraphLaws m) (X : Object m admitted) (x : Point X) :
    value (identity U X) x = x :=
  (value_iff_graph (identity U X) x x).mpr ((identity_graph U X x.val x.val).mpr ⟨x.property,rfl⟩)

@[simp] theorem value_compose (U : GraphLaws m) {X Y Z : Object m admitted}
    (f : Hom X Y) (g : Hom Y Z) (x : Point X) :
    value (compose U f g) x = value g (value f x) :=
  (value_iff_graph (compose U f g) x (value g (value f x))).mpr
    ((compose_graph U f g x.val (value g (value f x)).val).mpr
      ⟨(value f x).val, value_graph f x, value_graph g (value f x)⟩)

/-- The actual Lean category on these labels and exact level-two graphs. -/
@[instance_reducible] noncomputable def category (U : GraphLaws m) : CategoryTheory.Category (Object m admitted) where
  Hom := Hom
  id := identity U
  comp := compose U
  id_comp := by intro X Y f; apply hom_ext U; intro x; simp
  comp_id := by intro X Y f; apply hom_ext U; intro x; simp
  assoc := by intro W X Y Z f g h; apply hom_ext U; intro x; simp

/-- The graph of a represented total typed relation gives an arrow with that
exact pointwise readout. -/
theorem rel_hom (U : GraphLaws m) {X Y : Object m admitted} {R : A → A → Prop}
    (H : ∃ g, RelCode m g R)
    (ends : ∀ x y, R x y → m 2 x X.label ∧ m 2 y Y.label)
    (total : ∀ x, m 2 x X.label → ∃! y, R x y) :
    ∃ f : Hom X Y, ∀ x y, Graph2 m f.val x y ↔ R x y := by
  obtain ⟨g,hg⟩ := H
  exact ⟨⟨g,map_of_rel U.finite hg ends total⟩,rel_read U.finite hg⟩

def Terminal (X : Object m admitted) : Prop := ∀ W : Object m admitted, ∃! _f : Hom W X, True

def ProductCone (U : GraphLaws m) {P X Y : Object m admitted}
    (p : Hom P X) (q : Hom P Y) : Prop :=
  ∀ (W : Object m admitted) (f : Hom W X) (g : Hom W Y),
    ∃! h : Hom W P, compose U h p = f ∧ compose U h q = g

def EqualizerCone (U : GraphLaws m) {E X Y : Object m admitted}
    (i : Hom E X) (f g : Hom X Y) : Prop :=
  compose U i f = compose U i g ∧
    ∀ (W : Object m admitted) (h : Hom W X), compose U h f = compose U h g →
      ∃! k : Hom W E, compose U k i = h

theorem constant_arrow (U : GraphLaws m) (X : Object m admitted) {Y : Object m admitted} (y : Point Y) :
    ∃ f : Hom X Y, ∀ x, value f x = y := by
  let R : A → A → Prop := fun x b => m 2 x X.label ∧ b = y.val
  have hR : ∃ g, RelCode m g R := by
    apply fixed_comprehend U.separate
    dsimp [R]
    fo_fixed
  obtain ⟨f,hf⟩ := rel_hom U (X := X) (Y := Y) hR
    (fun x b hb => ⟨hb.1, hb.2.symm ▸ y.property⟩)
    (fun x hx => ⟨y.val,⟨hx,rfl⟩,fun b hb => hb.2⟩)
  exact ⟨f,fun x => (value_iff_graph f x y).mpr ((hf x.val y.val).mpr ⟨x.property,rfl⟩)⟩

theorem terminal_of_singleton (U : GraphLaws m) {X : Object m admitted} {z : A}
    (hX : Rep m 2 X.label (fun y => y = z)) : Terminal X := by
  intro W
  let y : Point X := ⟨z,(hX z).mpr rfl⟩
  obtain ⟨f,_⟩ := constant_arrow U W y
  refine ⟨f,trivial,fun g _ => ?_⟩
  apply hom_ext U
  intro x
  exact Subtype.ext (((hX _).mp (value g x).property).trans
    ((hX _).mp (value f x).property).symm)

/-- Exact point classes closed under Kuratowski pairs provide the object
witnesses for finite limits. -/
structure LimitClosure (m : Membership A) (admitted : A → Prop) : Prop where
  singleton : ∃ z, ∀ a, Rep m 2 a (fun y => y = z) → admitted a
  products : ∀ p a b, admitted a → admitted b → ProductOn m p a b → admitted p
  subsets : ∀ s a, admitted a → Sub m 2 s a → admitted s

theorem limits_of_points (m : Membership A) {P : A → Prop}
    (nonempty : ∃ x, P x)
    (pairClosed : ∀ x y p, P x → P y → Pair1 m x y p → P p) :
    LimitClosure m (fun a => ∀ x, m 2 x a → P x) := by
  constructor
  · obtain ⟨z,hz⟩ := nonempty
    exact ⟨z,fun a ha x hx => ((ha x).mp hx).symm ▸ hz⟩
  · intro p a b ha hb hp x hx
    obtain ⟨u,v,pair,hu,hv⟩ := (hp x).mp hx
    exact pairClosed u v x (ha u hu) (hb v hv) pair
  · exact fun _ _ ha sub x hx => ha x (sub x hx)

theorem has_terminal (U : GraphLaws m) (closed : LimitClosure m admitted) :
    ∃ X : Object m admitted, Terminal X := by
  obtain ⟨z,inz⟩ := closed.singleton
  obtain ⟨a,ha⟩ := fixed_comprehend U.separate (P := fun y => y = z) (by fo_fixed)
  exact ⟨⟨a,inz a ha⟩,terminal_of_singleton U ha⟩

/-- The categorical product projections on a specified exact pair-label product. -/
theorem product_projections (U : GraphLaws m) {P X Y : Object m admitted}
    (hp : ProductOn m P.label X.label Y.label) :
    ∃ (p : Hom P X) (q : Hom P Y), ProductCone U p q ∧
      ∀ (w : Point P), Pair1 m (value p w).val (value q w).val w.val := by
  let left : A → A → Prop := fun w x =>
    m 2 w P.label ∧ m 2 x X.label ∧ ∃ y, m 2 y Y.label ∧ Pair1 m x y w
  let right : A → A → Prop := fun w y =>
    m 2 w P.label ∧ m 2 y Y.label ∧ ∃ x, m 2 x X.label ∧ Pair1 m x y w
  have hleft : ∃ g, RelCode m g left := by
    apply fixed_comprehend U.separate
    dsimp [left]
    fo_fixed
  have hright : ∃ g, RelCode m g right := by
    apply fixed_comprehend U.separate
    dsimp [right]
    fo_fixed
  have leftTotal (w : A) (hw : m 2 w P.label) : ∃! x, left w x := by
    obtain ⟨x,y,hp',hx,hy⟩ := (hp w).mp hw
    exact ⟨x,⟨hw,hx,y,hy,hp'⟩,fun a ha => (pair_coordinates ha.2.2.choose_spec.2 hp').1⟩
  have rightTotal (w : A) (hw : m 2 w P.label) : ∃! y, right w y := by
    obtain ⟨x,y,hp',hx,hy⟩ := (hp w).mp hw
    exact ⟨y,⟨hw,hy,x,hx,hp'⟩,fun b hb => (pair_coordinates hb.2.2.choose_spec.2 hp').2⟩
  obtain ⟨p,hpGraph⟩ := rel_hom U hleft (fun _ _ h => ⟨h.1,h.2.1⟩) leftTotal
  obtain ⟨q,hqGraph⟩ := rel_hom U hright (fun _ _ h => ⟨h.1,h.2.1⟩) rightTotal
  have pair (w : Point P) : Pair1 m (value p w).val (value q w).val w.val := by
    obtain ⟨_,_,y,_,hy⟩ := (hpGraph _ _).mp (value_graph p w)
    obtain ⟨_,_,x,_,hx⟩ := (hqGraph _ _).mp (value_graph q w)
    have he := (pair_coordinates hy hx).2
    rwa [he] at hy
  refine ⟨p,q,?_,pair⟩
  intro W f g
  let R : A → A → Prop := fun x w => m 2 x W.label ∧ m 2 w P.label ∧
    ∃ y z, Graph2 m f.val x y ∧ Graph2 m g.val x z ∧ Pair1 m y z w
  have hR : ∃ t, RelCode m t R := by
    apply fixed_comprehend U.separate
    dsimp [R]
    fo_fixed
  have total (x : A) (hx : m 2 x W.label) : ∃! w, R x w := by
    let a : Point W := ⟨x,hx⟩
    obtain ⟨w,hw⟩ := exists_pair U.finite (value f a).val (value g a).val
    refine ⟨w,⟨hx,(hp w).mpr ⟨_,_,hw,(value f a).property,(value g a).property⟩,
      _,_,value_graph f a,value_graph g a,hw⟩,?_⟩
    rintro v ⟨_,_,y,z,hy,hz,ha⟩
    have ey := graph_functional f.property hy (value_graph f a)
    have ez := graph_functional g.property hz (value_graph g a)
    exact pair_code_unique U.ext1 (ey ▸ ez ▸ ha) hw
  obtain ⟨h,hh⟩ := rel_hom U hR (fun _ _ t => ⟨t.1,t.2.1⟩) total
  have fact (a : Point W) :
      value p (value h a) = value f a ∧ value q (value h a) = value g a := by
    obtain ⟨_,_,y,z,hy,hz,hw⟩ := (hh _ _).mp (value_graph h a)
    obtain ⟨ey,ez⟩ := pair_coordinates (pair (value h a)) hw
    exact ⟨Subtype.ext (ey.trans (graph_functional f.property hy (value_graph f a))),
      Subtype.ext (ez.trans (graph_functional g.property hz (value_graph g a)))⟩
  refine ⟨h,⟨hom_ext U (fun a => (value_compose U h p a).trans (fact a).1),
    hom_ext U (fun a => (value_compose U h q a).trans (fact a).2)⟩,?_⟩
  rintro k ⟨ep,eq⟩
  apply hom_ext U
  intro a
  have e₁ : value p (value k a) = value p (value h a) := by
    rw [← value_compose U,ep,(fact a).1]
  have e₂ : value q (value k a) = value q (value h a) := by
    rw [← value_compose U,eq,(fact a).2]
  apply Subtype.ext
  exact pair_code_unique U.ext1 (congrArg Subtype.val e₁ ▸ congrArg Subtype.val e₂ ▸ pair (value k a))
    (pair (value h a))

theorem represented_product (U : GraphLaws m) (closed : LimitClosure m admitted)
    (X Y : Object m admitted) : ∃ P : Object m admitted, ProductOn m P.label X.label Y.label := by
  obtain ⟨p,hp⟩ := fixed_comprehend U.separate
    (P := fun z => ∃ x y, Pair1 m x y z ∧ m 2 x X.label ∧ m 2 y Y.label) (by fo_fixed)
  exact ⟨⟨p,closed.products p X.label Y.label X.isAdmitted Y.isAdmitted hp⟩,hp⟩

theorem has_products (U : GraphLaws m) (closed : LimitClosure m admitted) (X Y : Object m admitted) :
    ∃ (P : Object m admitted) (p : Hom P X) (q : Hom P Y), ProductCone U p q := by
  obtain ⟨P,hp⟩ := represented_product U closed X Y
  obtain ⟨p,q,h,_⟩ := product_projections U (P := P) hp
  exact ⟨P,p,q,h⟩

theorem has_equalizers (U : GraphLaws m) (closed : LimitClosure m admitted) {X Y : Object m admitted} (f g : Hom X Y) :
    ∃ (E : Object m admitted) (i : Hom E X), EqualizerCone U i f g := by
  obtain ⟨label,hE⟩ := fixed_comprehend U.separate
    (P := fun x => m 2 x X.label ∧ ∃ y, Graph2 m f.val x y ∧ Graph2 m g.val x y) (by fo_fixed)
  let E : Object m admitted := ⟨label,closed.subsets label X.label X.isAdmitted
    (fun x hx => ((hE x).mp hx).1)⟩
  let R : A → A → Prop := fun x y => m 2 x label ∧ y = x
  have hR : ∃ t, RelCode m t R := by
    apply fixed_comprehend U.separate
    dsimp [R]
    fo_fixed
  obtain ⟨i,hi⟩ := rel_hom U (X := E) (Y := X) hR
    (fun _ _ h => ⟨h.1,h.2.symm ▸ ((hE _).mp h.1).1⟩)
    (fun x hx => ⟨x,⟨hx,rfl⟩,fun y hy => hy.2⟩)
  have incl (x : Point E) : (value i x).val = x.val :=
    ((hi _ _).mp (value_graph i x)).2
  refine ⟨E,i,?_,?_⟩
  · apply hom_ext U
    intro x
    simp only [value_compose]
    obtain ⟨y,hf,hg⟩ := ((hE x.val).mp x.property).2
    have ef := graph_functional f.property (value_graph f (value i x)) ((incl x).symm ▸ hf)
    have eg := graph_functional g.property (value_graph g (value i x)) ((incl x).symm ▸ hg)
    exact Subtype.ext (ef.trans eg.symm)
  · intro W h hh
    have mem (a : Point W) : m 2 (value h a).val label := by
      have heq := congrArg (fun k : Hom W Y => value k a) hh
      simp only [value_compose] at heq
      exact (hE _).mpr ⟨(value h a).property,_,value_graph f (value h a),heq.symm ▸ value_graph g (value h a)⟩
    let S : A → A → Prop := fun x y => Graph2 m h.val x y
    have hS : ∃ t, RelCode m t S := by
      apply fixed_comprehend U.separate
      dsimp [S]
      fo_fixed
    have ends (x y : A) (hy : S x y) : m 2 x W.label ∧ m 2 y label := by
      have hx := (graph_endpoints h.property hy).1
      let a : Point W := ⟨x,hx⟩
      exact ⟨hx,graph_functional h.property (value_graph h a) hy ▸ mem a⟩
    obtain ⟨k,hk⟩ := rel_hom U (X := W) (Y := E) hS ends
      (fun x hx => by
        obtain ⟨y,hy,_⟩ := h.property.2 x hx
        exact ⟨y,hy.2,fun z hz => graph_functional h.property hz hy.2⟩)
    have eqk : compose U k i = h := by
      apply hom_ext U
      intro a
      simp only [value_compose]
      exact Subtype.ext ((incl (value k a)).trans
        (graph_functional h.property ((hk _ _).mp (value_graph k a)) (value_graph h a)))
    refine ⟨k,eqk,?_⟩
    intro j ej
    have e := congrArg (fun t : Hom W X => fun a => value t a) (ej.trans eqk.symm)
    apply hom_ext U
    intro a
    have ea := congrFun e a
    simp only [value_compose] at ea
    exact Subtype.ext ((incl (value j a)).symm.trans
      ((congrArg Subtype.val ea).trans (incl (value k a))))

/-- Terminal, binary products, and equalizers for the represented category. -/
structure FiniteLimits (U : GraphLaws m) (admitted : A → Prop) : Prop where
  terminal : ∃ X : Object m admitted, Terminal X
  products : ∀ X Y : Object m admitted, ∃ (P : Object m admitted) (p : Hom P X) (q : Hom P Y), ProductCone U p q
  equalizers : ∀ {X Y : Object m admitted} (f g : Hom X Y), ∃ (E : Object m admitted) (i : Hom E X), EqualizerCone U i f g

theorem finite_limits (U : GraphLaws m) (closed : LimitClosure m admitted) : FiniteLimits U admitted :=
  ⟨has_terminal U closed,has_products U closed,fun f g => has_equalizers U closed f g⟩

end MLEST.UniformTopos.FFiniteLimits

#print axioms MLEST.UniformTopos.FFiniteLimits.category
#print axioms MLEST.UniformTopos.FFiniteLimits.finite_limits
