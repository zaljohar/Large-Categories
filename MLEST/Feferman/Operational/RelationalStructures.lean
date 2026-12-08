import MLEST.Feferman.Operational.FreydCheckpoint

/-! A relational signature is a fixed graph taking each symbol to its
coordinate-set code. A tuple is an exact represented graph from that
coordinate set to the carrier of a structure. This also works for the
empty coordinate set (nullary relations). In particular every finite
relational signature can be presented in this format; the construction
itself does not impose finiteness of the signature.

A structure is a first pair (carrier, relation table). A morphism is a
first triple (source structure, target structure, exact carrier map).
No tuple-image operation is assumed as a new axiom: it is the composite
of two represented maps at level two. All six category fields will be
collected at level three. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def RelValid (m : Membership A) (sig X R : A) : Prop :=
  ∀ z, m 2 z R → ∃ s p I, Pair1 m s p z ∧ Graph2 m sig s I ∧ MapOn m p I X

def RelObject (m : Membership A) (sig a : A) : Prop :=
  ∃ X R, Pair1 m X R a ∧ RelValid m sig X R

-- Preserve every actual tuple of every named relation, using exact maps
-- on the coordinate set. Both graph codes may vary in the predicate.
def RelPreserves (m : Membership A) (sig X R Y T f : A) : Prop :=
  ∀ s I p q, Graph2 m sig s I → MapOn m p I X → MapOn m q I Y →
    Graph2 m R s p → PointwiseComposite m p f q → Graph2 m T s q

def RelMap (m : Membership A) (sig a b f : A) : Prop :=
  ∃ X R Y T, Pair1 m X R a ∧ Pair1 m Y T b ∧
    RelValid m sig X R ∧ RelValid m sig Y T ∧ MapOn m f X Y ∧ RelPreserves m sig X R Y T f

def RelMor (m : Membership A) (sig a b h : A) : Prop :=
  ∃ f, Triple1 m a b f h ∧ RelMap m sig a b f

def RelArrow (m : Membership A) (sig h : A) : Prop := ∃ a b, RelMor m sig a b h

def RelSource (m : Membership A) (sig h a : A) : Prop := ∃ b, RelMor m sig a b h

def RelTarget (m : Membership A) (sig h b : A) : Prop := ∃ a, RelMor m sig a b h

def RelIdentity (m : Membership A) (sig a h : A) : Prop :=
  ∃ X R f, Pair1 m X R a ∧ RelValid m sig X R ∧ Triple1 m a a f h ∧
    MapOn m f X X ∧ ∀ x y, Graph2 m f x y ↔ m 2 x X ∧ x=y

def RelComposition (m : Membership A) (sig g f h : A) : Prop :=
  ∃ a b c u v w, Triple1 m a b u f ∧ Triple1 m b c v g ∧ Triple1 m a c w h ∧
    RelMap m sig a b u ∧ RelMap m sig b c v ∧ RelMap m sig a c w ∧ PointwiseComposite m u v w

theorem relmap_objects {sig a b f : A} (H : RelMap m sig a b f) :
    RelObject m sig a ∧ RelObject m sig b := by
  obtain ⟨X,R,Y,T,hX,hY,hR,hT,_,_⟩ := H
  exact ⟨⟨X,R,hX,hR⟩,⟨Y,T,hY,hT⟩⟩

theorem relmor_endpoints {sig a b a' b' h : A} (H : RelMor m sig a b h)
    (K : RelMor m sig a' b' h) : a=a' ∧ b=b' := by
  obtain ⟨f,hf,_⟩ := H
  obtain ⟨g,hg,_⟩ := K
  exact ⟨(triple_coordinates hf hg).1,(triple_coordinates hf hg).2.1⟩

theorem rel_triple_unique (E : Ext m 1) {a b c p q : A}
    (H : Triple1 m a b c p) (K : Triple1 m a b c q) : p=q := by
  obtain ⟨x,hx,hp⟩ := H
  obtain ⟨y,hy,hq⟩ := K
  have e := pair_code_unique E hx hy
  subst y
  exact pair_code_unique E hp hq

theorem rel_map_unique (U : GraphModel m) {sig a b f g : A}
    (H : RelMap m sig a b f) (K : RelMap m sig a b g)
    (E : ∀ x y, Graph2 m f x y ↔ Graph2 m g x y) : f=g := by
  obtain ⟨X,R,Y,T,hX,hY,_,_,hf,_⟩ := H
  obtain ⟨X',R',Y',T',hX',hY',_,_,hg,_⟩ := K
  obtain ⟨rfl,rfl⟩ := pair_coordinates hX hX'
  obtain ⟨rfl,rfl⟩ := pair_coordinates hY hY'
  exact graph_ext U.core.ext1 (U.core.ext 2 le_rfl) hf hg E

theorem rel_identity_mor (U : GraphModel m) {sig a h : A}
    (H : RelIdentity m sig a h) : RelMor m sig a a h := by
  obtain ⟨X,R,f,hX,hR,hf,F,E⟩ := H
  refine ⟨f,hf,X,R,X,R,hX,hX,hR,hR,F,?_⟩
  intro s I p q _ hp hq hr C
  have eq : p=q := by
    apply graph_ext U.core.ext1 (U.core.ext 2 le_rfl) hp hq
    intro i x
    rw [C i x]
    constructor
    · intro h
      exact ⟨x,h,(E x x).mpr ⟨(graph_endpoints hp h).2,rfl⟩⟩
    · rintro ⟨y,hy,hf'⟩
      have e := ((E y x).mp hf').2
      exact e ▸ hy
  exact eq ▸ hr

theorem rel_identity_exists (U : GraphModel m) {sig a : A}
    (H : RelObject m sig a) : ∃ h, RelIdentity m sig a h := by
  obtain ⟨X,R,hX,hR⟩ := H
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  let f := identity sep U.finite ⟨X⟩
  obtain ⟨h,hh⟩ := exists_triple U.finite a a f.val
  exact ⟨h,X,R,f.val,hX,hR,hh,f.property,identity_graph sep U.finite ⟨X⟩⟩

theorem rel_identity_unique (U : GraphModel m) {sig a h k : A}
    (H : RelIdentity m sig a h) (K : RelIdentity m sig a k) : h=k := by
  obtain ⟨X,R,f,hX,_,hh,F,E⟩ := H
  obtain ⟨Y,T,g,hY,_,hk,G,E'⟩ := K
  obtain ⟨rfl,rfl⟩ := pair_coordinates hX hY
  have eq : f=g := graph_ext U.core.ext1 (U.core.ext 2 le_rfl) F G
    (fun x y => (E x y).trans (E' x y).symm)
  subst g
  exact rel_triple_unique U.core.ext1 hh hk

-- Tuple images exist at the same grade by the already proved graph
-- composition theorem. This is the critical preservation step.
theorem relmap_compose (U : GraphModel m) {sig a b c f g : A}
    (F : RelMap m sig a b f) (G : RelMap m sig b c g) :
    ∃ h, RelMap m sig a c h ∧ PointwiseComposite m f g h := by
  obtain ⟨X,R,Y,T,hX,hY,hR,hT,hF,pF⟩ := F
  obtain ⟨Y',T',Z,V,hY',hZ,hT',hV,hG,pG⟩ := G
  obtain ⟨rfl,rfl⟩ := pair_coordinates hY hY'
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  let h := composite sep U.finite (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩) ⟨f,hF⟩ ⟨g,hG⟩
  have hh : PointwiseComposite m f g h.val := composite_graph sep U.finite ⟨f,hF⟩ ⟨g,hG⟩
  refine ⟨h.val,⟨X,R,Z,V,hX,hZ,hR,hV,h.property,?_⟩,hh⟩
  intro s I p q hs hp hq hr C
  let mid := composite sep U.finite (a := ⟨I⟩) (b := ⟨X⟩) (c := ⟨Y⟩) ⟨p,hp⟩ ⟨f,hF⟩
  have E : PointwiseComposite m p f mid.val := composite_graph sep U.finite ⟨p,hp⟩ ⟨f,hF⟩
  have hr' := pF s I p mid.val hs hp mid.property hr E
  apply pG s I mid.val q hs mid.property hq hr'
  intro i z
  rw [C i z]
  constructor
  · rintro ⟨x,hx,hxz⟩
    obtain ⟨y,hxy,hyz⟩ := (hh x z).mp hxz
    exact ⟨y,(E i y).mpr ⟨x,hx,hxy⟩,hyz⟩
  · rintro ⟨y,hy,hyz⟩
    obtain ⟨x,hx,hxy⟩ := (E i y).mp hy
    exact ⟨x,hx,(hh x z).mpr ⟨y,hxy,hyz⟩⟩

theorem relcomp_exists (U : GraphModel m) {sig a b c f g : A}
    (F : RelMor m sig a b f) (G : RelMor m sig b c g) : ∃ h, RelComposition m sig g f h := by
  obtain ⟨u,hu,F⟩ := F
  obtain ⟨v,hv,G⟩ := G
  obtain ⟨w,W,E⟩ := relmap_compose U F G
  obtain ⟨h,hh⟩ := exists_triple U.finite a c w
  exact ⟨h,a,b,c,u,v,w,hu,hv,hh,F,G,W,E⟩

theorem relcomp_mors {sig g f h : A} (H : RelComposition m sig g f h) :
    ∃ a b c, RelMor m sig a b f ∧ RelMor m sig b c g ∧ RelMor m sig a c h := by
  obtain ⟨a,b,c,u,v,w,hu,hv,hw,F,G,W,_⟩ := H
  exact ⟨a,b,c,⟨u,hu,F⟩,⟨v,hv,G⟩,⟨w,hw,W⟩⟩

theorem relcomp_unique (U : GraphModel m) {sig g f h k : A}
    (H : RelComposition m sig g f h) (K : RelComposition m sig g f k) : h=k := by
  obtain ⟨a,b,c,u,v,w,hu,hv,hw,F,G,W,E⟩ := H
  obtain ⟨a',b',c',u',v',w',hu',hv',hw',F',G',W',E'⟩ := K
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hu hu'
  obtain ⟨_,rfl,rfl⟩ := triple_coordinates hv hv'
  have eq := rel_map_unique U W W' (fun x y => (E x y).trans (E' x y).symm)
  subst w'
  exact rel_triple_unique U.core.ext1 hw hw'

theorem relcomp_left_unit (U : GraphModel m) {sig a b f i : A}
    (F : RelMor m sig a b f) (I : RelIdentity m sig b i) : RelComposition m sig i f f := by
  have IM := rel_identity_mor U I
  obtain ⟨u,hu,HM⟩ := F
  obtain ⟨Y,T,v,hY,_,hv,_,V⟩ := I
  have HMcopy := HM
  obtain ⟨X,R,Y',T',hX,hY',_,_,M,_⟩ := HMcopy
  obtain ⟨rfl,rfl⟩ := pair_coordinates hY hY'
  refine ⟨a,b,b,u,v,u,hu,hv,hu,HM,?_,HM,?_⟩
  · obtain ⟨v',hv',hmap⟩ := IM
    have eq := (triple_coordinates hv hv').2.2
    exact eq.symm ▸ hmap
  · intro x z
    constructor
    · intro h; exact ⟨z,h,(V z z).mpr ⟨(graph_endpoints M h).2,rfl⟩⟩
    · rintro ⟨y,h,hy⟩; exact ((V y z).mp hy).2 ▸ h

theorem relcomp_right_unit (U : GraphModel m) {sig a b f i : A}
    (F : RelMor m sig a b f) (I : RelIdentity m sig a i) : RelComposition m sig f i f := by
  have IM := rel_identity_mor U I
  obtain ⟨u,hu,HM⟩ := F
  obtain ⟨X,R,v,hX,_,hv,_,V⟩ := I
  have HMcopy := HM
  obtain ⟨X',R',Y,T,hX',hY,_,_,M,_⟩ := HMcopy
  obtain ⟨rfl,rfl⟩ := pair_coordinates hX hX'
  refine ⟨a,a,b,v,u,u,hv,hu,hu,?_,HM,HM,?_⟩
  · obtain ⟨v',hv',hmap⟩ := IM
    have eq := (triple_coordinates hv hv').2.2
    exact eq.symm ▸ hmap
  · intro x z
    constructor
    · intro h; exact ⟨x,(V x x).mpr ⟨(graph_endpoints M h).1,rfl⟩,h⟩
    · rintro ⟨y,hy,h⟩; exact ((V x y).mp hy).2.symm ▸ h

theorem relcomp_assoc (U : GraphModel m) {sig k g f u v w z : A}
    (H1 : RelComposition m sig g f u) (H2 : RelComposition m sig k g v)
    (H3 : RelComposition m sig k u w) (H4 : RelComposition m sig v f z) : w=z := by
  obtain ⟨a,b,c,ff,gg,uu,hf,hg,hu,F,G,Umap,E1⟩ := H1
  obtain ⟨b',c',d,gg',kk,vv,hg',hk,hv,_,K,Vmap,E2⟩ := H2
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hg hg'
  obtain ⟨a',c',d',uu',kk',ww,hu',hk',hw,_,_,Wmap,E3⟩ := H3
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hu hu'
  obtain ⟨_,rfl,rfl⟩ := triple_coordinates hk hk'
  obtain ⟨a',b',d',ff',vv',zz,hf',hv',hz,_,_,Zmap,E4⟩ := H4
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hf hf'
  obtain ⟨_,rfl,rfl⟩ := triple_coordinates hv hv'
  have eq : ww=zz := by
    apply rel_map_unique U Wmap Zmap
    intro x y
    rw [E3 x y,E4 x y]
    constructor
    · rintro ⟨t,ht,hk'⟩
      obtain ⟨s,hs,hg'⟩ := (E1 x t).mp ht
      exact ⟨s,hs,(E2 s y).mpr ⟨t,hg',hk'⟩⟩
    · rintro ⟨s,hs,hv'⟩
      obtain ⟨t,ht,hk'⟩ := (E2 s y).mp hv'
      exact ⟨t,(E1 x t).mpr ⟨s,hs,ht⟩,hk'⟩
  subst zz
  exact rel_triple_unique U.core.ext1 hw hz

end MLEST.Feferman.Operational
