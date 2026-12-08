import MLEST.Feferman.Operational.AlgebraicSignature

/-! General represented small products (with arbitrary tags for repeated
objects) and binary equalizers, together with their preservation, imply
the special limit hypotheses in FreydSmallness. In particular a joint
fixed-point equalizer is derived, not separately assumed. All testing
cones below are exact finite membership codes. The interface does not
postulate a collection of all diagrams across unbounded grades. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D B : CatFields A} {G : FunFields A}

def TaggedFamily (m : Membership A) (D : CatFields A) (r : Nat) (s : A) : Prop :=
  ∀ z, m r z s → ∃ a u, Pair1 m a u z ∧ Ob m D a

def SmallProductComplete (m : Membership A) (D : CatFields A) (t : Nat) (S : A) : Prop :=
  ∀ r s, 2 ≤ r → TaggedFamily m D r s → IndexSmall m r s t S →
    ∃ k p l, 2 ≤ k ∧ ProductOf m D r k s p l

def BinaryEqualizerComplete (m : Membership A) (D : CatFields A) : Prop :=
  ∀ a c f g, Hom m D a c f → Hom m D a c g → ∃ q k, ParallelEqualizer m D a c f g q k

def SmallProductContinuous (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (t : Nat) (S : A) : Prop :=
  ∀ r k s p l, 2 ≤ r → 2 ≤ k → TaggedFamily m D r s → IndexSmall m r s t S →
    ProductOf m D r k s p l → PreservesProductOf m B G r k s p l

def BinaryEqualizerContinuous (m : Membership A) (D B : CatFields A) (G : FunFields A) : Prop :=
  ∀ a c f g q k, Hom m D a c f → Hom m D a c g → ParallelEqualizer m D a c f g q k →
    ImageParallelEqualizer m B G a c f g q k

theorem continuous_parallel (C : BinaryEqualizerComplete m D)
    (P : BinaryEqualizerContinuous m D B G) : PreservedParallelEqualizers m D B G := by
  intro a c f g hf hg
  obtain ⟨q,k,E⟩ := C a c f g hf hg
  exact ⟨q,k,E,P a c f g q k hf hg E⟩

-- Tagging an arbitrary represented index collection by one object does
-- not alter its smallness; transport the actual injection graph.
theorem constant_tag_small (U : GraphModel m) {r t : Nat} {s S p v : A}
    (hr : 2 ≤ r) (H : IndexSmall m r s t S)
    (V : ExactBin m (r+1) v (fun a h => a=p ∧ m r h s)) : IndexSmall m (r+1) v t S := by
  obtain ⟨k,f,hk,F⟩ := H
  have hh : ∃ g, ExactBin m (max k r+1) g (fun z y =>
      ∃ h, Pair1 m p h z ∧ m r h s ∧ Bin m k f h y) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨g,hg⟩ := hh
  have R := bin_read U.finite hg
  refine ⟨max k r+1,g,by omega,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,hp,h,hph,hs,hf⟩ := (hg z).mp hz
    obtain ⟨w,hw,hm⟩ := hf
    obtain ⟨a,b,hw',_,hy⟩ := F.1 w hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hw hw'
    exact ⟨x,y,hp,(V x).mpr ⟨p,h,hph,rfl,hs⟩,hy⟩
  · intro z hz
    obtain ⟨a,h,hp,rfl,hs⟩ := (V z).mp hz
    obtain ⟨y,hy,hu⟩ := F.2.1 h hs
    refine ⟨y,(R z y).mpr ⟨h,hp,hs,hy⟩,?_⟩
    intro y' hy'
    obtain ⟨h',hp',_,hf'⟩ := (R z y').mp hy'
    have eq := (pair_coordinates hp hp').2
    subst h'
    exact hu y' hf'
  · intro x x' y hx hx'
    obtain ⟨h,hp,_,hf⟩ := (R x y).mp hx
    obtain ⟨h',hp',_,hf'⟩ := (R x' y).mp hx'
    have eq := F.2.2 h h' y hf hf'
    subst h'
    exact pair_code_unique U.core.ext1 hp hp'

theorem constant_tag_family (U : GraphModel m) {r : Nat} (hr : 2 ≤ r)
    {p s : A} (hp : Ob m D p) :
    ∃ v, ExactBin m (r+1) v (fun a h => a=p ∧ m r h s) ∧ TaggedFamily m D (r+1) v := by
  have H : ∃ v, ExactBin m (r+1) v (fun a h => a=p ∧ m r h s) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨v,V⟩ := H
  refine ⟨v,V,?_⟩
  intro z hz
  obtain ⟨a,h,hp',eq,_⟩ := (V z).mp hz
  subst a
  exact ⟨p,h,hp',hp⟩

theorem projection_typed {r k : Nat} {s p l a u f : A}
    (P : FamilyCone m D r k s p l) (h : Ter m k l a u f) :
    Bin m r s a u ∧ Hom m D p a f := by
  obtain ⟨z,hz,hm⟩ := h
  obtain ⟨a',u',f',hz',hs,hf⟩ := P.2.1 z hm
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hz hz'
  exact ⟨hs,hf⟩

-- Constant components, represented by an exact finite code, supply
-- comparison cones for arbitrary represented families at one object.
theorem constant_component_cone (U : GraphModel m) (LD : CatLaws m D)
    {r : Nat} (hr : 2 ≤ r) {s p x j : A} (hj : Hom m D x p j)
    (T : ∀ a u, Bin m r s a u → a=p) :
    ∃ l, ExactTer m (r+1) l (fun a u f => Bin m r s a u ∧ f=j) ∧
      FamilyCone m D r (r+1) s x l := by
  have H : ∃ l, ExactTer m (r+1) l (fun a u f => Bin m r s a u ∧ f=j) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨l,L⟩ := H
  refine ⟨l,L,(hom_objs LD hj).1,?_,?_⟩
  · intro z hz
    obtain ⟨a,u,f,hz',hs,eqF⟩ := (L z).mp hz
    subst f
    have eq := T a u hs
    subst a
    exact ⟨p,u,j,hz',hs,hj⟩
  · intro a u hs
    exact ⟨j,(ter_read U.finite L a u j).mpr ⟨hs,rfl⟩,
      fun f hf => ((ter_read U.finite L a u f).mp hf).2⟩

theorem endo_component_cone (U : GraphModel m) {r : Nat} (hr : 2 ≤ r)
    {s p : A} (hp : Ob m D p)
    (T : ∀ a u, Bin m r s a u → a=p ∧ Hom m D p p u) :
    ∃ l, ExactTer m (r+1) l (fun a u f => Bin m r s a u ∧ f=u) ∧
      FamilyCone m D r (r+1) s p l := by
  have H : ∃ l, ExactTer m (r+1) l (fun a u f => Bin m r s a u ∧ f=u) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨l,L⟩ := H
  refine ⟨l,L,hp,?_,?_⟩
  · intro z hz
    obtain ⟨a,u,f,hz',hs,eqF⟩ := (L z).mp hz
    subst f
    obtain ⟨eqA,hu⟩ := T a u hs
    subst a
    exact ⟨p,u,u,hz',hs,hu⟩
  · intro a u hs
    exact ⟨u,(ter_read U.finite L a u u).mpr ⟨hs,rfl⟩,
      fun f hf => ((ter_read U.finite L a u f).mp hf).2⟩

theorem constant_image_cone (U : GraphModel m) (LB : CatLaws m B)
    {r : Nat} (hr : 2 ≤ r) {s p gp x j : A} (hj : Hom m B x gp j)
    (hg : Graph2 m G.objMap p gp) (T : ∀ a u, Bin m r s a u → a=p) :
    ∃ l, ExactTer m (r+1) l (fun a u f => Bin m r s a u ∧ f=j) ∧
      ImageFamilyCone m B G r (r+1) s x l := by
  have H : ∃ l, ExactTer m (r+1) l (fun a u f => Bin m r s a u ∧ f=j) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨l,L⟩ := H
  refine ⟨l,L,(hom_objs LB hj).1,?_,?_⟩
  · intro z hz
    obtain ⟨a,u,f,hz',hs,eqF⟩ := (L z).mp hz
    subst f
    have eq := T a u hs
    subst a
    exact ⟨p,u,j,gp,hz',hs,hg,hj⟩
  · intro a u hs
    exact ⟨j,(ter_read U.finite L a u j).mpr ⟨hs,rfl⟩,
      fun f hf => ((ter_read U.finite L a u f).mp hf).2⟩

-- The two maps into the product have components h and 1 respectively.
-- If a map equalizes them, it is fixed by h.
theorem equalized_test_fixed (L : CatLaws m D) {p P x f g l j h i w : A}
    (hf : Hom m D p P f) (hl : Hom m D x p l)
    (hj : Hom m D P p j) (hi : Id m D p i)
    (F : Co m D j f h) (G' : Co m D j g i)
    (W : Co m D f l w) (W' : Co m D g l w) : Co m D h l l := by
  obtain ⟨v,hv,_⟩ := co_exists L (co_hom L hl hf W) hj
  obtain ⟨z,hz,_⟩ := co_exists L hl (co_hom L hf hj F)
  have eq1 := co_assoc L W F hv hz
  have eq2 := co_assoc L W' G' hv (co_leftId L hl hi)
  exact (eq1.symm.trans eq2) ▸ hz

-- Conversely, a fixed map gives the same component of the two
-- composites, using associativity, independently of graph labels.
theorem fixed_test_components (L : CatLaws m D) {p P x f g l j h i w w' : A}
    (hf : Hom m D p P f) (hg : Hom m D p P g) (hl : Hom m D x p l)
    (hj : Hom m D P p j) (hi : Id m D p i)
    (F : Co m D j f h) (G' : Co m D j g i)
    (W : Co m D f l w) (W' : Co m D g l w') (H : Co m D h l l) :
    Co m D j w l ∧ Co m D j w' l := by
  obtain ⟨v,hv,_⟩ := co_exists L (co_hom L hl hf W) hj
  obtain ⟨v',hv',_⟩ := co_exists L (co_hom L hl hg W') hj
  exact ⟨co_assoc L W F hv H ▸ hv,co_assoc L W' G' hv' (co_leftId L hl hi) ▸ hv'⟩

-- Main joint equalizer derivation, including preservation. The index
-- family is arbitrary and need not have a fixed grade over different
-- applications. Only the two component cones used here need codes.
set_option maxHeartbeats 32000000 in
theorem preserved_joint_from_products (U : GraphModel m) (LD : CatLaws m D) (LB : CatLaws m B)
    (HG : FunOn m D B G) {t r : Nat} (hr : 2 ≤ r) {S s p : A}
    (CP : SmallProductComplete m D t S) (PP : SmallProductContinuous m D B G t S)
    (CE : BinaryEqualizerComplete m D) (PE : BinaryEqualizerContinuous m D B G)
    (hp : Ob m D p) (HS : IndexSmall m r s t S) (HT : ∀ h, m r h s → Hom m D p p h) :
    ∃ z e, JointEqualizer m D r s p z e ∧ ImageJointEqualizer m B G r s p z e := by
  obtain ⟨i,hi,hih⟩ := ident_exists LD hp
  obtain ⟨v,V,VT⟩ := constant_tag_family (D := D) U hr hp (s := s)
  have VS := constant_tag_small U hr HS V
  have vr : 2 ≤ r+1 := by omega
  have readV : ∀ a h, Bin m (r+1) v a h ↔ a=p ∧ m r h s := bin_read U.finite V
  have tag : ∀ a h, Bin m (r+1) v a h → a=p := fun a h H => ((readV a h).mp H).1
  obtain ⟨k,P,l,hk,PL⟩ := CP (r+1) v vr VT VS
  have PL' := PP (r+1) k v P l vr hk VT VS PL
  obtain ⟨lf,LF,LCF⟩ := endo_component_cone U vr hp (fun a h H =>
    ⟨tag a h H,HT h ((readV a h).mp H).2⟩)
  obtain ⟨lg,LG,LCG⟩ := constant_component_cone U LD vr hih tag
  obtain ⟨f,hf,_⟩ := PL.2 (r+1+1) p lf (by omega) LCF
  obtain ⟨g,hg,_⟩ := PL.2 (r+1+1) p lg (by omega) LCG
  have tests : ∀ a h j, Ter m k l a h j →
      a=p ∧ m r h s ∧ Hom m D P a j ∧ Co m D j f h ∧ Co m D j g i := by
    intro a h j hj
    obtain ⟨hv,hjt⟩ := projection_typed PL.1 hj
    obtain ⟨eq,hs⟩ := (readV a h).mp hv
    exact ⟨eq,hs,hjt,hf.2 a h j h hj ((ter_read U.finite LF a h h).mpr ⟨hv,rfl⟩),
      hg.2 a h j i hj ((ter_read U.finite LG a h i).mpr ⟨hv,rfl⟩)⟩
  obtain ⟨z,e,E⟩ := CE p P f g hf.1 hg.1
  have EP := PE p P f g z e hf.1 hg.1 E
  have fixes_of_equalizes : ∀ x w, Hom m D x p w →
      (∃ u, Co m D f w u ∧ Co m D g w u) → ∀ h, m r h s → Co m D h w w := by
    rintro x w hw ⟨u,hu,hu'⟩ h hs
    obtain ⟨j,hj,_⟩ := PL.1.2.2 p h ((readV p h).mpr ⟨rfl,hs⟩)
    obtain ⟨_,_,hjt,hjf,hjg⟩ := tests p h j hj
    exact equalized_test_fixed LD hf.1 hw hjt hi hjf hjg hu hu'
  have equalizes_of_fixes : ∀ x w, Hom m D x p w →
      (∀ h, m r h s → Co m D h w w) → ∃ u, Co m D f w u ∧ Co m D g w u := by
    intro x w hw H
    obtain ⟨u,hu,htu⟩ := co_exists LD hw hf.1
    obtain ⟨u',hu',htu'⟩ := co_exists LD hw hg.1
    obtain ⟨c,C,CC⟩ := constant_component_cone U LD vr hw tag
    obtain ⟨_,_,uniq⟩ := PL.2 (r+1+1) x c (by omega) CC
    have compTest : ∀ a h j y, Ter m k l a h j → Ter m (r+1+1) c a h y →
        Co m D j u y ∧ Co m D j u' y := by
      intro a h j y hj hy
      obtain ⟨eqA,hs,hjt,hjf,hjg⟩ := tests a h j hj
      subst a
      have eq := ((ter_read U.finite C p h y).mp hy).2
      subst y
      exact fixed_test_components LD hf.1 hg.1 hw hjt hi hjf hjg hu hu' (H h hs)
    have eq := (uniq u ⟨htu,fun a h j y hj hy => (compTest a h j y hj hy).1⟩).trans
      (uniq u' ⟨htu',fun a h j y hj hy => (compTest a h j y hj hy).2⟩).symm
    exact ⟨u,hu,eq.symm ▸ hu'⟩
  have J : JointEqualizer m D r s p z e :=
    ⟨E.1,fixes_of_equalizes z e E.1 E.2.1,
      fun x w hw H => E.2.2 x w hw (equalizes_of_fixes x w hw H)⟩
  refine ⟨z,e,J,?_⟩
  -- Preservation: use the very same product and binary equalizer, now
  -- through their image universal properties. No image joint equalizer
  -- is assumed separately.
  intro gp gz ge hgp hgz hge x w hw H
  obtain ⟨gP,hgP,_⟩ := HG.objects.2 P PL.1.1
  obtain ⟨gf,hgf⟩ := mapped_exists LD HG hf.1
  obtain ⟨gg,hgg⟩ := mapped_exists LD HG hg.1
  obtain ⟨gi,hgi⟩ := mapped_exists LD HG hih
  have hgiId := HG.ident p gp i gi hgp hi hgi
  have hgfT := mapped_hom HG hgp hgP.2 hf.1 hgf
  have hggT := mapped_hom HG hgp hgP.2 hg.1 hgg
  obtain ⟨u,hu,htu⟩ := co_exists LB hw hgfT
  obtain ⟨u',hu',htu'⟩ := co_exists LB hw hggT
  obtain ⟨c,C,CC⟩ := constant_image_cone U LB vr hw hgp tag
  obtain ⟨_,_,uniq⟩ := PL' gP hgP.2 (r+1+1) x c (by omega) CC
  have compTest : ∀ a h j gj y, Ter m k l a h j → Graph2 m G.arrMap j gj →
      Ter m (r+1+1) c a h y → Co m B gj u y ∧ Co m B gj u' y := by
    intro a h j gj y hj hgj hy
    obtain ⟨eqA,hs,hjt,hjf,hjg⟩ := tests a h j hj
    subst a
    have eq := ((ter_read U.finite C p h y).mp hy).2
    subst y
    obtain ⟨gh,hgh⟩ := mapped_exists LD HG (HT h hs)
    have hgjT := mapped_hom HG hgP.2 hgp hjt hgj
    have hF := HG.comp j f h gj gf gh hjf hgj hgf hgh
    have hG := HG.comp j g i gj gg gi hjg hgj hgg hgi
    exact fixed_test_components LB hgfT hggT hw hgjT hgiId hF hG hu hu' (H h gh hs hgh)
  have eq := (uniq u ⟨htu,fun a h j gj y hj hgj hy => (compTest a h j gj y hj hgj hy).1⟩).trans
    (uniq u' ⟨htu',fun a h j gj y hj hgj hy => (compTest a h j gj y hj hgj hy).2⟩).symm
  exact EP gp gP gz gf gg ge hgp hgP.2 hgz hgf hgg hge x w hw ⟨u,hu,eq.symm ▸ hu'⟩

-- The ordinary generating limit conditions are independent of the
-- solution-family data and of the weakly initial comma object.
theorem small_freyd_of_products_equalizers (U : GraphModel m) (LD : CatLaws m D)
    (LB : CatLaws m B) (HG : FunOn m D B G) {t : Nat} {S : A}
    (LS : LocallyIndexSmall m D t S)
    (Sol : ∀ b, Ob m B b → ∃ r s, 2 ≤ r ∧ SolutionAt m D B G r b s ∧ IndexSmall m r s t S)
    (CP : SmallProductComplete m D t S) (PP : SmallProductContinuous m D B G t S)
    (CE : BinaryEqualizerComplete m D) (PE : BinaryEqualizerContinuous m D B G) :
    SmallFreydHypotheses m D B G t S := by
  refine ⟨LS,Sol,?_,?_,continuous_parallel CE PE⟩
  · intro b r s hr F H
    have T : TaggedFamily m D r s := by
      intro z hz
      obtain ⟨a,u,hp,ha⟩ := F.1 z hz
      exact ⟨a,u,hp,ha.1⟩
    obtain ⟨k,p,l,hk,P⟩ := CP r s hr T H
    exact ⟨k,p,l,hk,P,PP r k s p l hr hk T H P⟩
  · intro b p v s W E H
    exact preserved_joint_from_products U LD LB HG (by decide : 2 ≤ 3) CP PP CE PE W.1.1 H
      (fun h hh => ((E h).mp hh).1)

end MLEST.Feferman.Operational
