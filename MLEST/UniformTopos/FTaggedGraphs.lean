import MLEST.UniformTopos.FRankNames
import MLEST.UniformTopos.FWindow
import MLEST.UniformTopos.FFiniteLimits
import Mathlib.CategoryTheory.Equivalence

/-! The ordinary represented graph category and the interpreted
primitive-pair graph category have exactly the same arrows up to
unique edge-preserving recoding. -/

namespace MLEST.UniformTopos.FTaggedGraphs

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity (RelCode rel_read map_of_rel)
open MLEST.UniformTopos.FRankNames
open MLEST.UniformTopos.FExponentials (GraphLaws)

variable {A : Type} {m : Membership A}

/-- A represented graph for the interpreted primitive pairing has
only exact typed pair labels and has one output at each input. -/
def TaggedMapOn (m : Membership A) (marker g a b : A) : Prop :=
  (∀ p, m 2 p g → ∃ x y, TaggedPair m marker x y p ∧ m 2 x a ∧ m 2 y b) ∧
    ∀ x, m 2 x a → ∃! y, m 2 y b ∧ TaggedEdge m marker g x y

theorem tagged_pair_label_unique (ext : Ext m 1) {marker x y p q : A}
    (P : TaggedPair m marker x y p) (Q : TaggedPair m marker x y q) : p = q := by
  obtain ⟨r,pr,tr⟩ := P
  obtain ⟨s,ps,ts⟩ := Q
  have eq := pair_code_unique ext pr ps
  subst s
  exact pair_code_unique ext tr ts

theorem tagged_graph_endpoints {marker g a b x y : A} (G : TaggedMapOn m marker g a b)
    (edge : TaggedEdge m marker g x y) : m 2 x a ∧ m 2 y b := by
  obtain ⟨p,pair,hp⟩ := edge
  obtain ⟨u,v,coords,hu,hv⟩ := G.1 p hp
  obtain ⟨rfl,rfl⟩ := tagged_pair_coordinates pair coords
  exact ⟨hu,hv⟩

theorem tagged_graph_ext (ext1 : Ext m 1) (ext2 : Ext m 2) {marker a b f g : A}
    (F : TaggedMapOn m marker f a b) (G : TaggedMapOn m marker g a b)
    (read : ∀ x y, TaggedEdge m marker f x y ↔ TaggedEdge m marker g x y) : f = g := by
  apply ext2
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,pair,_,_⟩ := F.1 p hp
    obtain ⟨q,hq,hg⟩ := (read x y).mp ⟨p,pair,hp⟩
    exact tagged_pair_label_unique ext1 hq pair ▸ hg
  · intro hp
    obtain ⟨x,y,pair,_,_⟩ := G.1 p hp
    obtain ⟨q,hq,hf⟩ := (read x y).mpr ⟨p,pair,hp⟩
    exact tagged_pair_label_unique ext1 hq pair ▸ hf

theorem tagged_map_of_relation (finite : FirstFiniteSets m) {marker g a b : A} {R : A → A → Prop}
    (code : TaggedRelCode m marker g R)
    (ends : ∀ x y, R x y → m 2 x a ∧ m 2 y b)
    (total : ∀ x, m 2 x a → ∃! y, R x y) : TaggedMapOn m marker g a b := by
  constructor
  · intro p hp
    obtain ⟨x,y,pair,edge⟩ := (code p).mp hp
    exact ⟨x,y,pair,(ends x y edge).1,(ends x y edge).2⟩
  · intro x hx
    obtain ⟨y,hy,unique⟩ := total x hx
    exact ⟨y,⟨(ends x y hy).2,(tagged_rel_read finite code x y).mpr hy⟩,
      fun z hz => unique z ((tagged_rel_read finite code x z).mp hz.2)⟩

private theorem relation_of_map (ext : Ext m 1) {g a b : A} (G : MapOn m g a b) :
    RelCode m g (Graph2 m g) := by
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,pair,_,_⟩ := G.1 p hp
    exact ⟨x,y,pair,p,pair,hp⟩
  · rintro ⟨x,y,pair,q,hq,hg⟩
    exact pair_code_unique ext hq pair ▸ hg

/-- Every exact represented arrow has a supported primitive-pair code
that reads exactly the same edges. -/
theorem encode_graph (T : TwoLevelTheory m) {U : A → Prop} (closed : PairClosed m U)
    {marker raw a b : A} (markerIn : U marker) (ha : Supported m U a) (hb : Supported m U b)
    (G : MapOn m raw a b) :
    ∃ g, TaggedMapOn m marker g a b ∧ Supported m U g ∧
      ∀ x y, TaggedEdge m marker g x y ↔ Graph2 m raw x y := by
  obtain ⟨g,hg,code⟩ := supported_tagged_recoding (RankGraphLaws.ofTwoLevel T) closed markerIn
    (relation_of_map T.ext1 G) (fun _ _ edge => by
      have ends := graph_endpoints G edge
      exact ⟨ha _ ends.1,hb _ ends.2⟩)
  have total (x : A) (hx : m 2 x a) : ∃! y, Graph2 m raw x y := by
    obtain ⟨y,hy,unique⟩ := G.2 x hx
    exact ⟨y,hy.2,fun z hz => unique z ⟨(graph_endpoints G hz).2,hz⟩⟩
  exact ⟨g,tagged_map_of_relation T.finite1 code (fun _ _ => graph_endpoints G) total,
    hg,tagged_rel_read T.finite1 code⟩

/-- Every exact interpreted primitive-pair arrow has a represented
ordinary graph with exactly the same edges. -/
theorem decode_graph (T : TwoLevelTheory m) {marker g a b : A} (G : TaggedMapOn m marker g a b) :
    ∃ raw, MapOn m raw a b ∧ ∀ x y, Graph2 m raw x y ↔ TaggedEdge m marker g x y := by
  let U := RankGraphLaws.ofTwoLevel T
  obtain ⟨raw,code⟩ : ∃ raw, RelCode m raw (TaggedEdge m marker g) := by
    apply fixed_comprehend U.separate
    change FixedDefAt m 2 (fun p => ∃ x y, Pair1 m x y p ∧
      ∃ q, TaggedPair m marker x y q ∧ m 2 q g)
    fo_fixed
  have total (x : A) (hx : m 2 x a) : ∃! y, TaggedEdge m marker g x y := by
    obtain ⟨y,hy,unique⟩ := G.2 x hx
    exact ⟨y,hy.2,fun z hz => unique z ⟨(tagged_graph_endpoints G hz).2,hz⟩⟩
  exact ⟨raw,map_of_rel T.finite1 code (fun _ _ => tagged_graph_endpoints G) total,
    rel_read T.finite1 code⟩

abbrev TaggedHom (m : Membership A) (marker a b : A) :=
  {g : A // TaggedMapOn m marker g a b}

section Homs

variable (T : TwoLevelTheory m) {U : A → Prop} (closed : PairClosed m U)
variable {marker a b : A} (markerIn : U marker) (ha : Supported m U a) (hb : Supported m U b)

noncomputable def encodeHom (f : {g : A // MapOn m g a b}) : TaggedHom m marker a b :=
  let E := encode_graph T closed markerIn ha hb f.property
  ⟨Classical.choose E,(Classical.choose_spec E).1⟩

theorem encodeHom_edges (f : {g : A // MapOn m g a b}) (x y : A) :
    TaggedEdge m marker (encodeHom T closed markerIn ha hb f).val x y ↔ Graph2 m f.val x y :=
  (Classical.choose_spec (encode_graph T closed markerIn ha hb f.property)).2.2 x y

noncomputable def decodeHom (T : TwoLevelTheory m) (g : TaggedHom m marker a b) :
    {f : A // MapOn m f a b} :=
  ⟨Classical.choose (decode_graph T g.property),(Classical.choose_spec (decode_graph T g.property)).1⟩

theorem decodeHom_edges (T : TwoLevelTheory m) (g : TaggedHom m marker a b) (x y : A) :
    Graph2 m (decodeHom T g).val x y ↔ TaggedEdge m marker g.val x y :=
  (Classical.choose_spec (decode_graph T g.property)).2 x y

/-- Both recodings are mutually inverse because all graph elements
have exactly the prescribed pair coordinates. -/
noncomputable def graphEquiv : {g : A // MapOn m g a b} ≃ TaggedHom m marker a b where
  toFun := encodeHom T closed markerIn ha hb
  invFun := decodeHom T
  left_inv f := by
    apply Subtype.ext
    apply graph_ext T.ext1 T.at2.ext (decodeHom T (encodeHom T closed markerIn ha hb f)).property
      f.property
    intro x y
    exact (decodeHom_edges T _ x y).trans (encodeHom_edges T closed markerIn ha hb f x y)
  right_inv g := by
    apply Subtype.ext
    apply tagged_graph_ext T.ext1 T.at2.ext (encodeHom T closed markerIn ha hb (decodeHom T g)).property
      g.property
    intro x y
    exact (encodeHom_edges T closed markerIn ha hb (decodeHom T g) x y).trans
      (decodeHom_edges T g x y)

theorem graphEquiv_edges (f : {g : A // MapOn m g a b}) (x y : A) :
    TaggedEdge m marker ((graphEquiv T closed markerIn ha hb) f).val x y ↔ Graph2 m f.val x y :=
  encodeHom_edges T closed markerIn ha hb f x y

end Homs

theorem tagged_graph_supported {U : A → Prop} (closed : PairClosed m U)
    {marker a b g : A} (markerIn : U marker) (ha : Supported m U a) (hb : Supported m U b)
    (G : TaggedMapOn m marker g a b) : Supported m U g := by
  intro p hp
  obtain ⟨x,y,pair,hx,hy⟩ := G.1 p hp
  exact tagged_pair_in_rank closed markerIn (ha x hx) (hb y hy) pair

/-- Every primitive-pair arrow over interpreted sets is itself an
interpreted set. -/
theorem tagged_graph_interpreted {B : Type} {F : ShiftFrame A B} (W : FWindow.RankWindow F)
    (closed : PairClosed F.membership W.Carrier) {marker a b g : A} (markerIn : W.Carrier marker)
    (ha : W.IsSet a) (hb : W.IsSet b) (G : TaggedMapOn F.membership marker g a b) : W.IsSet g :=
  (W.sethood_iff_support g).mpr (tagged_graph_supported closed markerIn
    ((W.sethood_iff_support a).mp ha) ((W.sethood_iff_support b).mp hb) G)

section Category

open MLEST.UniformTopos.FFiniteLimits

variable (T : TwoLevelTheory m) {U admitted : A → Prop} (closed : PairClosed m U)
variable {marker : A} (markerIn : U marker)
variable (supported : ∀ a, admitted a → Supported m U a)

noncomputable def admittedGraphEquiv (X Y : Object m admitted) :
    Hom X Y ≃ TaggedHom m marker X.label Y.label :=
  graphEquiv T closed markerIn (supported X.label X.isAdmitted) (supported Y.label Y.isAdmitted)

theorem admittedGraphEquiv_edges {X Y : Object m admitted} (f : Hom X Y) (x y : A) :
    TaggedEdge m marker ((admittedGraphEquiv T closed markerIn supported X Y) f).val x y ↔
      Graph2 m f.val x y :=
  graphEquiv_edges T closed markerIn (supported X.label X.isAdmitted)
    (supported Y.label Y.isAdmitted) f x y

noncomputable def taggedIdentity (X : Object m admitted) : TaggedHom m marker X.label X.label :=
  admittedGraphEquiv T closed markerIn supported X X (identity (GraphLaws.ofTwoLevel T) X)

noncomputable def taggedCompose {X Y Z : Object m admitted}
    (f : TaggedHom m marker X.label Y.label) (g : TaggedHom m marker Y.label Z.label) :
    TaggedHom m marker X.label Z.label :=
  admittedGraphEquiv T closed markerIn supported X Z
    (compose (GraphLaws.ofTwoLevel T) ((admittedGraphEquiv T closed markerIn supported X Y).symm f)
      ((admittedGraphEquiv T closed markerIn supported Y Z).symm g))

theorem taggedIdentity_edges (X : Object m admitted) (x y : A) :
    TaggedEdge m marker (taggedIdentity T closed markerIn supported X).val x y ↔
      m 2 x X.label ∧ x = y :=
  (admittedGraphEquiv_edges T closed markerIn supported _ x y).trans
    (identity_graph (GraphLaws.ofTwoLevel T) X x y)

theorem taggedCompose_edges {X Y Z : Object m admitted}
    (f : TaggedHom m marker X.label Y.label) (g : TaggedHom m marker Y.label Z.label) (x z : A) :
    TaggedEdge m marker (taggedCompose T closed markerIn supported f g).val x z ↔
      ∃ y, TaggedEdge m marker f.val x y ∧ TaggedEdge m marker g.val y z := by
  apply (admittedGraphEquiv_edges T closed markerIn supported _ x z).trans
  apply (compose_graph (GraphLaws.ofTwoLevel T) _ _ x z).trans
  exact exists_congr (fun y => and_congr (decodeHom_edges T f x y) (decodeHom_edges T g y z))

/-- The identity and composition above give an actual category on
every admitted object with exactly its primitive-pair arrows. -/
@[instance_reducible] noncomputable def taggedCategory :
    CategoryTheory.Category (Object m admitted) where
  Hom X Y := TaggedHom m marker X.label Y.label
  id := taggedIdentity T closed markerIn supported
  comp := taggedCompose T closed markerIn supported
  id_comp := by
    intro X Y f
    unfold taggedCompose taggedIdentity
    rw [Equiv.symm_apply_apply]
    apply (admittedGraphEquiv T closed markerIn supported X Y).symm.injective
    rw [Equiv.symm_apply_apply]
    apply hom_ext (GraphLaws.ofTwoLevel T)
    intro x
    simp
  comp_id := by
    intro X Y f
    unfold taggedCompose taggedIdentity
    rw [Equiv.symm_apply_apply]
    apply (admittedGraphEquiv T closed markerIn supported X Y).symm.injective
    rw [Equiv.symm_apply_apply]
    apply hom_ext (GraphLaws.ofTwoLevel T)
    intro x
    simp
  assoc := by
    intro W X Y Z f g h
    unfold taggedCompose
    simp only [Equiv.symm_apply_apply]
    apply congrArg (admittedGraphEquiv T closed markerIn supported W Z)
    apply hom_ext (GraphLaws.ofTwoLevel T)
    intro x
    simp

/-- Recoding is the identity on objects and sends each exact ordinary
graph to its unique interpreted primitive-pair graph. -/
noncomputable def ordinaryToTagged :
    @CategoryTheory.Functor (Object m admitted) (category (GraphLaws.ofTwoLevel T))
      (Object m admitted) (taggedCategory T closed markerIn supported) := by
  refine @CategoryTheory.Functor.mk _ (category (GraphLaws.ofTwoLevel T)) _
    (taggedCategory T closed markerIn supported) id
    (fun {X Y} => admittedGraphEquiv T closed markerIn supported X Y) ?_ ?_
  · intro X
    rfl
  · intro X Y Z f g
    change admittedGraphEquiv T closed markerIn supported X Z (compose (GraphLaws.ofTwoLevel T) f g) =
      taggedCompose T closed markerIn supported
        (admittedGraphEquiv T closed markerIn supported X Y f)
        (admittedGraphEquiv T closed markerIn supported Y Z g)
    simp only [taggedCompose,Equiv.symm_apply_apply]

/-- Decoding is the inverse recoding and keeps the object labels. -/
noncomputable def taggedToOrdinary :
    @CategoryTheory.Functor (Object m admitted) (taggedCategory T closed markerIn supported)
      (Object m admitted) (category (GraphLaws.ofTwoLevel T)) := by
  refine @CategoryTheory.Functor.mk _ (taggedCategory T closed markerIn supported) _
    (category (GraphLaws.ofTwoLevel T)) id
    (fun {X Y} => (admittedGraphEquiv T closed markerIn supported X Y).symm) ?_ ?_
  · intro X
    exact Equiv.symm_apply_apply _ _
  · intro X Y Z f g
    change (admittedGraphEquiv T closed markerIn supported X Z).symm
        (taggedCompose T closed markerIn supported f g) =
      compose (GraphLaws.ofTwoLevel T)
        ((admittedGraphEquiv T closed markerIn supported X Y).symm f)
        ((admittedGraphEquiv T closed markerIn supported Y Z).symm g)
    exact Equiv.symm_apply_apply _ _

/-- The two graph categories are equivalent with identity unit and
counit at every object. -/
noncomputable def exactGraphCategoryEquivalence :
    @CategoryTheory.Equivalence (Object m admitted) (Object m admitted)
      (category (GraphLaws.ofTwoLevel T)) (taggedCategory T closed markerIn supported) := by
  let G := GraphLaws.ofTwoLevel T
  let ordinary := category (admitted := admitted) G
  let tagged := taggedCategory T closed markerIn supported
  let enc := ordinaryToTagged T closed markerIn supported
  let dec := taggedToOrdinary T closed markerIn supported
  refine @CategoryTheory.Equivalence.mk' _ _ ordinary tagged enc dec ?_ ?_ ?_
  · refine @CategoryTheory.NatIso.ofComponents _ ordinary _ ordinary _ _
      (fun X => @CategoryTheory.Iso.refl _ ordinary X) ?_
    intro X Y f
    change compose G f (identity G Y) = compose G (identity G X)
      ((admittedGraphEquiv T closed markerIn supported X Y).symm
        ((admittedGraphEquiv T closed markerIn supported X Y) f))
    rw [Equiv.symm_apply_apply]
    exact (@CategoryTheory.Category.comp_id _ ordinary X Y f).trans
      (@CategoryTheory.Category.id_comp _ ordinary X Y f).symm
  · refine @CategoryTheory.NatIso.ofComponents _ tagged _ tagged _ _
      (fun X => @CategoryTheory.Iso.refl _ tagged X) ?_
    intro X Y f
    change taggedCompose T closed markerIn supported
      ((admittedGraphEquiv T closed markerIn supported X Y)
        ((admittedGraphEquiv T closed markerIn supported X Y).symm f))
      (taggedIdentity T closed markerIn supported Y) =
        taggedCompose T closed markerIn supported (taggedIdentity T closed markerIn supported X) f
    rw [Equiv.apply_symm_apply]
    exact (@CategoryTheory.Category.comp_id _ tagged X Y f).trans
      (@CategoryTheory.Category.id_comp _ tagged X Y f).symm
  · intro X
    exact @CategoryTheory.Category.comp_id _ tagged X X (taggedIdentity T closed markerIn supported X)

end Category
end MLEST.UniformTopos.FTaggedGraphs

#print axioms MLEST.UniformTopos.FTaggedGraphs.encode_graph
#print axioms MLEST.UniformTopos.FTaggedGraphs.decode_graph
#print axioms MLEST.UniformTopos.FTaggedGraphs.graphEquiv
#print axioms MLEST.UniformTopos.FTaggedGraphs.graphEquiv_edges
#print axioms MLEST.UniformTopos.FTaggedGraphs.tagged_graph_interpreted
#print axioms MLEST.UniformTopos.FTaggedGraphs.taggedIdentity_edges
#print axioms MLEST.UniformTopos.FTaggedGraphs.taggedCompose_edges
#print axioms MLEST.UniformTopos.FTaggedGraphs.taggedCategory
#print axioms MLEST.UniformTopos.FTaggedGraphs.exactGraphCategoryEquivalence
