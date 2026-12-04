import MLEST.InternalFiniteIntervals

/-! Maps for finite intervals and represented category products.
The conclusions give graph equations on the actual first-pair labels. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- The induced arrow map of an order-preserving map of finite ordinals. -/
def mapEdge {n k : Nat} (f : IntervalVertex n → IntervalVertex k) (hf : Monotone f)
    (p : IntervalArrow n) : IntervalArrow k := edge (f (edgeSource p)) (f (edgeTarget p)) (hf p.property)

theorem mapEdge_ident {n k : Nat} (f : IntervalVertex n → IntervalVertex k) (hf : Monotone f)
    (i : IntervalVertex n) : mapEdge f hf (edgeIdent i) = edgeIdent (f i) := edge_eq rfl rfl

theorem mapEdge_comp {n k : Nat} (f : IntervalVertex n → IntervalVertex k) (hf : Monotone f)
    {g h j : IntervalArrow n} (hc : IntervalComposite g h j) :
    IntervalComposite (mapEdge f hf g) (mapEdge f hf h) (mapEdge f hf j) :=
  ⟨congrArg f hc.1,congrArg f hc.2.1,congrArg f hc.2.2⟩

/-- Exact represented functor for every monotone finite-interval map. This
covers every non-degenerate face and both collapse maps, on the interval
factor. The product with the identity is dealt with below. -/
theorem interval_functor (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {n k : Nat} {a b : A} {d e : CatFields A}
    {l : IntervalVertex n → A} {r : IntervalArrow n → A}
    {l' : IntervalVertex k → A} {r' : IntervalArrow k → A}
    (P : IntervalPresentation m n l r d) (Q : IntervalPresentation m k l' r' e)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (hl' : Function.Injective l') (hr' : Function.Injective r')
    (ha : CatRecord m a d) (hb : CatRecord m b e)
    (f : IntervalVertex n → IntervalVertex k) (hf : Monotone f) :
    ∃ (h : A) (v : FunFields A), FunRecord m h v ∧ FunLaws m v ∧ v.dom = a ∧ v.cod = b ∧
      (∀ x y, Graph2 m v.objMap x y ↔ ∃ i, l i = x ∧ l' (f i) = y) ∧
      (∀ x y, Graph2 m v.arrMap x y ↔ ∃ p, r p = x ∧ r' (mapEdge f hf p) = y) := by
  classical
  obtain ⟨o,ho,hos⟩ := finite_map sep finite f l l' hl P.objects Q.objects
  obtain ⟨s,hs,hss⟩ := finite_map sep finite (mapEdge f hf) r r' hr P.arrows Q.arrows
  let v : FunFields A := ⟨a,b,o,s⟩
  have hL : FunLaws m v := by
    refine ⟨d,e,ha,P.laws hl hr finite,hb,Q.laws hl' hr' finite,ho,hs,?_,?_,?_,?_⟩
    · intro g g' x x' hg hx hsrc
      obtain ⟨p,rfl,rfl⟩ := (hss g g').mp hg
      obtain ⟨i,rfl,rfl⟩ := (hos x x').mp hx
      have eq := hl ((P.src_spec hr p _).mp hsrc)
      exact (Q.src_spec hr' _ _).mpr (congrArg (l' ∘ f) eq)
    · intro g g' x x' hg hx htgt
      obtain ⟨p,rfl,rfl⟩ := (hss g g').mp hg
      obtain ⟨i,rfl,rfl⟩ := (hos x x').mp hx
      have eq := hl ((P.tgt_spec hr p _).mp htgt)
      exact (Q.tgt_spec hr' _ _).mpr (congrArg (l' ∘ f) eq)
    · intro x x' i i' hx hi hii
      obtain ⟨j,rfl,rfl⟩ := (hos x x').mp hx
      obtain ⟨p,rfl,rfl⟩ := (hss i i').mp hii
      have eq := hr ((P.id_spec hl j _).mp hi)
      exact (Q.id_spec hl' (f j) _).mpr (congrArg r' ((mapEdge_ident f hf j).symm.trans (congrArg (mapEdge f hf) eq)))
    · intro g h j g' h' j' hc hg hh hj
      obtain ⟨pg,rfl,rfl⟩ := (hss g g').mp hg
      obtain ⟨ph,rfl,rfl⟩ := (hss h h').mp hh
      obtain ⟨pj,rfl,rfl⟩ := (hss j j').mp hj
      exact (Q.comp_spec hr' finite _ _ _).mpr (mapEdge_comp f hf ((P.comp_spec hr finite _ _ _).mp hc))
  obtain ⟨h,hh⟩ := funRecord_exists finite v
  exact ⟨h,v,hh,hL,rfl,rfl,hos,hss⟩

/-- Decode a product-map entry into two pairs of canonical labels. -/
theorem product_map_decode (ext1 : Ext m 1) (finite : FirstFiniteSets m)
    {f g p x y : A} (hp : ∀ x y, Graph2 m p x y ↔ ProductMapRel m f g x y)
    (h : Graph2 m p x y) : ∃ a b c d, x = pairLabel finite a b ∧ y = pairLabel finite c d ∧
      Graph2 m f a c ∧ Graph2 m g b d := by
  obtain ⟨a,b,c,d,hx,hy,hf,hg⟩ := (hp x y).mp h
  exact ⟨a,b,c,d,pairLabel_eq ext1 finite hx,pairLabel_eq ext1 finite hy,hf,hg⟩

/-- Exact product functor. No global evaluation or geometry assumption. -/
theorem represented_product_functor (ext1 : Ext m 1) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) {a b : A} {c d c' d' p q : CatFields A}
    {f g : FunFields A}
    (hfc : CatRecord m f.dom c) (hfc' : CatRecord m f.cod c')
    (hgd : CatRecord m g.dom d) (hgd' : CatRecord m g.cod d')
    (hf : FunLaws m f) (hg : FunLaws m g)
    (ha : CatRecord m a p) (hb : CatRecord m b q)
    (P : ProductPresentation m c d p) (Q : ProductPresentation m c' d' q) :
    ∃ (h : A) (v : FunFields A), FunRecord m h v ∧ FunLaws m v ∧ v.dom = a ∧ v.cod = b ∧
      (∀ x y, Graph2 m v.objMap x y ↔ ProductMapRel m f.objMap g.objMap x y) ∧
      (∀ x y, Graph2 m v.arrMap x y ↔ ProductMapRel m f.arrMap g.arrMap x y) := by
  obtain ⟨c₀,c₁,hc₀,hcl,hc₁,hcl',hfo,hfa,hfs,hft,hfi,hfcmp⟩ := hf
  obtain ⟨d₀,d₁,hd₀,hdl,hd₁,hdl',hgo,hga,hgs,hgt,hgi,hgcmp⟩ := hg
  have ec₀ := catRecord_unique hfc hc₀
  have ec₁ := catRecord_unique hfc' hc₁
  have ed₀ := catRecord_unique hgd hd₀
  have ed₁ := catRecord_unique hgd' hd₁
  subst c₀; subst c₁; subst d₀; subst d₁
  obtain ⟨o,ho,hos⟩ := product_map ext1 sep finite P.objects Q.objects hfo hgo
  obtain ⟨r,hr,hrs⟩ := product_map ext1 sep finite P.arrows Q.arrows hfa hga
  let v : FunFields A := ⟨a,b,o,r⟩
  have hL : FunLaws m v := by
    refine ⟨p,q,ha,P.laws ext1 finite hcl hdl,hb,Q.laws ext1 finite hcl' hdl',ho,hr,?_,?_,?_,?_⟩
    · intro e e' x x' he hx hs
      obtain ⟨e₁,e₂,e₁',e₂',rfl,rfl,he₁,he₂⟩ := product_map_decode ext1 finite hrs he
      obtain ⟨x₁,x₂,x₁',x₂',rfl,rfl,hx₁,hx₂⟩ := product_map_decode ext1 finite hos hx
      obtain ⟨hs₁,hs₂⟩ := (P.src_pair finite _ _ _ _).mp hs
      exact (Q.src_pair finite _ _ _ _).mpr ⟨hfs _ _ _ _ he₁ hx₁ hs₁,hgs _ _ _ _ he₂ hx₂ hs₂⟩
    · intro e e' x x' he hx ht
      obtain ⟨e₁,e₂,e₁',e₂',rfl,rfl,he₁,he₂⟩ := product_map_decode ext1 finite hrs he
      obtain ⟨x₁,x₂,x₁',x₂',rfl,rfl,hx₁,hx₂⟩ := product_map_decode ext1 finite hos hx
      obtain ⟨ht₁,ht₂⟩ := (P.tgt_pair finite _ _ _ _).mp ht
      exact (Q.tgt_pair finite _ _ _ _).mpr ⟨hft _ _ _ _ he₁ hx₁ ht₁,hgt _ _ _ _ he₂ hx₂ ht₂⟩
    · intro x x' i i' hx hi hii
      obtain ⟨x₁,x₂,x₁',x₂',rfl,rfl,hx₁,hx₂⟩ := product_map_decode ext1 finite hos hx
      obtain ⟨i₁,i₂,i₁',i₂',rfl,rfl,hi₁,hi₂⟩ := product_map_decode ext1 finite hrs hii
      obtain ⟨hc₁,hc₂⟩ := (P.id_pair finite _ _ _ _).mp hi
      exact (Q.id_pair finite _ _ _ _).mpr ⟨hfi _ _ _ _ hx₁ hc₁ hi₁,hgi _ _ _ _ hx₂ hc₂ hi₂⟩
    · intro i j k i' j' k' hc hi hj hk
      obtain ⟨i₁,i₂,i₁',i₂',rfl,rfl,hi₁,hi₂⟩ := product_map_decode ext1 finite hrs hi
      obtain ⟨j₁,j₂,j₁',j₂',rfl,rfl,hj₁,hj₂⟩ := product_map_decode ext1 finite hrs hj
      obtain ⟨k₁,k₂,k₁',k₂',rfl,rfl,hk₁,hk₂⟩ := product_map_decode ext1 finite hrs hk
      obtain ⟨hc₁,hc₂⟩ := (P.comp_pair finite _ _ _ _ _ _).mp hc
      exact (Q.comp_pair finite _ _ _ _ _ _).mpr
        ⟨hfcmp _ _ _ _ _ _ hc₁ hi₁ hj₁ hk₁,hgcmp _ _ _ _ _ _ hc₂ hi₂ hj₂ hk₂⟩
  obtain ⟨h,hh⟩ := funRecord_exists finite v
  exact ⟨h,v,hh,hL,rfl,rfl,hos,hrs⟩

/-- Concrete finite interval records, with the labelled presentation retained. -/
theorem represented_interval_category (ext1 : Ext m 1) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) (n : Nat) :
    ∃ (a : A) (d : CatFields A) (l : IntervalVertex n → A) (r : IntervalArrow n → A),
      Function.Injective l ∧ Function.Injective r ∧ CatRecord m a d ∧ CatLaws m d ∧
      IntervalPresentation m n l r d := by
  obtain ⟨l,hl⟩ := exists_fin_labels finite (n+1)
  obtain ⟨d,r,hr,P,hL⟩ := interval_category_fields ext1 sep finite n l hl
  obtain ⟨a,ha⟩ := catRecord_exists finite d
  exact ⟨a,d,l,r,hl,hr,ha,hL,P⟩

/-- Construct the actual cylinder A×[n], not merely an external product. -/
theorem represented_cylinder (ext1 : Ext m 1) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) {a : A} (ha : Category2 m a) (n : Nat) :
    ∃ (c : CatFields A) (i : A) (d : CatFields A) (p : A) (e : CatFields A) (l : IntervalVertex n → A) (r : IntervalArrow n → A),
      CatRecord m a c ∧ CatLaws m c ∧ CatRecord m i d ∧ CatLaws m d ∧
      CatRecord m p e ∧ CatLaws m e ∧ Function.Injective l ∧ Function.Injective r ∧
      IntervalPresentation m n l r d ∧ ProductPresentation m c d e := by
  obtain ⟨c,hc,hcl⟩ := ha
  obtain ⟨i,d,l,r,hl,hr,hi,hdl,Q⟩ := represented_interval_category ext1 sep finite n
  obtain ⟨p,e,hp,hel,P⟩ := represented_category_product ext1 sep finite hcl hdl
  exact ⟨c,i,d,p,e,l,r,hc,hcl,hi,hdl,hp,hel,hl,hr,Q,P⟩

/-- Decode a finite map on its injective source and target label spaces. -/
theorem finite_map_on_labels {I J : Type} {l : I → A} {r : J → A} {f : I → J}
    {g : A} (hl : Function.Injective l) (hr : Function.Injective r)
    (h : ∀ x y, Graph2 m g x y ↔ ∃ i, l i = x ∧ r (f i) = y) (i : I) (j : J) :
    Graph2 m g (l i) (r j) ↔ f i = j := by
  rw [h]
  constructor
  · rintro ⟨k,hk,hj⟩
    have eq := hl hk
    subst k
    exact hr hj
  · intro e; exact ⟨i,rfl,congrArg r e⟩

/-- A monotone interval map induces an actual functor between the two
concrete cylinders over the same first factor. All equations on labels
are retained, so this theorem can be used to prove the face identities. -/
theorem represented_cylinder_map (ext1 : Ext m 1) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) {n k : Nat} {a i j p q : A}
    {c d e d' e' : CatFields A}
    {l : IntervalVertex n → A} {r : IntervalArrow n → A}
    {l' : IntervalVertex k → A} {r' : IntervalArrow k → A}
    (hc : CatRecord m a c) (hcl : CatLaws m c)
    (hi : CatRecord m i d) (hj : CatRecord m j d')
    (hp : CatRecord m p e) (hq : CatRecord m q e')
    (D : IntervalPresentation m n l r d) (D' : IntervalPresentation m k l' r' d')
    (hl : Function.Injective l) (hr : Function.Injective r)
    (hl' : Function.Injective l') (hr' : Function.Injective r')
    (P : ProductPresentation m c d e) (Q : ProductPresentation m c d' e')
    (f : IntervalVertex n → IntervalVertex k) (hf : Monotone f) :
    ∃ (H : A) (v : FunFields A), FunRecord m H v ∧ FunLaws m v ∧ v.dom = p ∧ v.cod = q ∧
      (∀ x y u w, Graph2 m v.objMap (pairLabel finite x (l u)) (pairLabel finite y (l' w)) ↔
        (m 2 x c.objects ∧ x = y) ∧ f u = w) ∧
      (∀ x y u w, Graph2 m v.arrMap (pairLabel finite x (r u)) (pairLabel finite y (r' w)) ↔
        (m 2 x c.arrows ∧ x = y) ∧ mapEdge f hf u = w) := by
  obtain ⟨F,g,_,hg,hgd,hgc,hgo,hgr⟩ := interval_functor sep finite D D' hl hr hl' hr' hi hj f hf
  have hdom : CatRecord m g.dom d := hgd.symm ▸ hi
  have hcod : CatRecord m g.cod d' := hgc.symm ▸ hj
  obtain ⟨H,v,hv,hvL,hvd,hvc,hvo,hvr⟩ := represented_product_functor ext1 sep finite
    (show CatRecord m (idFields sep finite a c).dom c from hc)
    (show CatRecord m (idFields sep finite a c).cod c from hc) hdom hcod
    (idFields_laws sep finite hc hcl) hg hp hq P Q
  refine ⟨H,v,hv,hvL,hvd,hvc,?_,?_⟩
  · intro x y u w
    exact (product_map_components hvo (pairLabel_spec finite _ _) (pairLabel_spec finite _ _)).trans
      (and_congr (identity_graph sep finite ⟨c.objects⟩ x y) (finite_map_on_labels hl hl' hgo u w))
  · intro x y u w
    exact (product_map_components hvr (pairLabel_spec finite _ _) (pairLabel_spec finite _ _)).trans
      (and_congr (identity_graph sep finite ⟨c.arrows⟩ x y) (finite_map_on_labels hr hr' hgr u w))

end MLEST.CompositionArithmetic.InternalCat
