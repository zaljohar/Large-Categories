import MLEST.Feferman.Operational.DiscreteLimitBridge

/-! The walking parallel pair is small whenever the chosen reservoir
contains four distinct labels. This finite nontriviality condition is
explicit; it is not an axiom of the underlying membership theory. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {C B : CatFields A} {G : FunFields A}

structure ParallelLabels (A : Type) where
  zero : A
  one : A
  left : A
  right : A

def ParallelLabels.distinct (P : ParallelLabels A) : Prop :=
  P.zero ≠ P.one ∧ P.zero ≠ P.left ∧ P.zero ≠ P.right ∧
    P.one ≠ P.left ∧ P.one ≠ P.right ∧ P.left ≠ P.right

def ParallelLabels.inReservoir (m : Membership A) (t : Nat) (S : A) (P : ParallelLabels A) : Prop :=
  m t P.zero S ∧ m t P.one S ∧ m t P.left S ∧ m t P.right S

def ParallelShapeSmall (m : Membership A) (t : Nat) (S : A) : Prop :=
  ∃ P : ParallelLabels A, P.distinct ∧ P.inReservoir m t S

-- All arrow labels are distinct, even if the images of the parallel
-- arrows in the target category happen to coincide.
structure ParallelReadout (m : Membership A) (C : CatFields A) (D : DiagramCode A)
    (P : ParallelLabels A) (a c f g : A) : Prop where
  jTwo : D.j = 2
  kTwo : D.k = 2
  objects : ∀ x, m D.j x D.shape.objects ↔ x=P.zero ∨ x=P.one
  arrows : ∀ x, m D.j x D.shape.arrows ↔ x=P.zero ∨ x=P.one ∨ x=P.left ∨ x=P.right
  source : ∀ x y, Bin m D.j D.shape.source x y ↔
    (x=P.zero ∧ y=P.zero) ∨ (x=P.one ∧ y=P.one) ∨
    (x=P.left ∧ y=P.zero) ∨ (x=P.right ∧ y=P.zero)
  target : ∀ x y, Bin m D.j D.shape.target x y ↔
    (x=P.zero ∧ y=P.zero) ∨ (x=P.one ∧ y=P.one) ∨
    (x=P.left ∧ y=P.one) ∨ (x=P.right ∧ y=P.one)
  objMap : ∀ x y, Bin m D.k D.objMap x y ↔ (x=P.zero ∧ y=a) ∨ (x=P.one ∧ y=c)
  arrMap : ∃ ia ic, Id m C a ia ∧ Id m C c ic ∧ ∀ x y,
    Bin m D.k D.arrMap x y ↔ (x=P.zero ∧ y=ia) ∨ (x=P.one ∧ y=ic) ∨
      (x=P.left ∧ y=f) ∨ (x=P.right ∧ y=g)

set_option maxHeartbeats 32000000 in
theorem parallel_diagram (U : GraphModel m) (LC : CatLaws m C) (P : ParallelLabels A)
    (N : P.distinct) {a c f g : A} (hf : Hom m C a c f) (hg : Hom m C a c g) :
    ∃ D : DiagramCode A, DiagramValid m C D ∧ ParallelReadout m C D P a c f g := by
  obtain ⟨n01,n0l,n0r,n1l,n1r,nlr⟩ := N
  let z := P.zero; let w := P.one; let p := P.left; let q := P.right
  have nz : z ≠ w := n01
  have npz : z ≠ p := n0l
  have nqz : z ≠ q := n0r
  have npw : w ≠ p := n1l
  have nqw : w ≠ q := n1r
  have npq : p ≠ q := nlr
  obtain ⟨o,O⟩ := finite_second_rep U [z,w]
  obtain ⟨h,H⟩ := finite_second_rep U [z,w,p,q]
  obtain ⟨s,S⟩ := finite_signature_pair_table U [(z,z),(w,w),(p,z),(q,z)]
  obtain ⟨t,T⟩ := finite_signature_pair_table U [(z,z),(w,w),(p,w),(q,w)]
  obtain ⟨i,I⟩ := finite_signature_pair_table U [(z,z),(w,w)]
  obtain ⟨b,K⟩ := finite_signature_operation_table U [(z,z,z),(w,w,w),(p,z,p),(q,z,q),(w,p,p),(w,q,q)]
  let J : CatFields A := ⟨o,h,s,t,i,b⟩
  have O' (x : A) : m 2 x o ↔ x=z ∨ x=w := by simpa using O x
  have H' (x : A) : m 2 x h ↔ x=z ∨ x=w ∨ x=p ∨ x=q := by simpa using H x
  have S' (x y : A) : Graph2 m s x y ↔ (x=z ∧ y=z) ∨ (x=w ∧ y=w) ∨ (x=p ∧ y=z) ∨ (x=q ∧ y=z) := by
    change Bin m 2 s x y ↔ _
    simpa using bin_read U.finite S x y
  have T' (x y : A) : Graph2 m t x y ↔ (x=z ∧ y=z) ∨ (x=w ∧ y=w) ∨ (x=p ∧ y=w) ∨ (x=q ∧ y=w) := by
    change Bin m 2 t x y ↔ _
    simpa using bin_read U.finite T x y
  have I' (x y : A) : Graph2 m i x y ↔ (x=z ∧ y=z) ∨ (x=w ∧ y=w) := by
    change Bin m 2 i x y ↔ _
    simpa using bin_read U.finite I x y
  have K' (x y v : A) : Graph3 m b x y v ↔ (x=z ∧ y=z ∧ v=z) ∨ (x=w ∧ y=w ∧ v=w) ∨
      (x=p ∧ y=z ∧ v=p) ∨ (x=q ∧ y=z ∧ v=q) ∨ (x=w ∧ y=p ∧ v=p) ∨ (x=w ∧ y=q ∧ v=q) := by
    change Ter m 2 b x y v ↔ _
    simpa using ter_read U.finite K x y v
  have MS : MapOn m s h o := by
    apply map_of_exact_relation U S
    · intro x y hxy
      have hxy' := (S' x y).mp ((bin_read U.finite S x y).mpr hxy)
      rw [H',O']; grind
    · intro x hx
      have hx' := (H' x).mp hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases hx' with rfl|rfl|rfl|rfl
      · exact ⟨z,by grind,by grind⟩
      · exact ⟨w,by grind,by grind⟩
      · exact ⟨z,by grind,by grind⟩
      · exact ⟨z,by grind,by grind⟩
  have MT : MapOn m t h o := by
    apply map_of_exact_relation U T
    · intro x y hxy
      have hxy' := (T' x y).mp ((bin_read U.finite T x y).mpr hxy)
      rw [H',O']; grind
    · intro x hx
      have hx' := (H' x).mp hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases hx' with rfl|rfl|rfl|rfl
      · exact ⟨z,by grind,by grind⟩
      · exact ⟨w,by grind,by grind⟩
      · exact ⟨w,by grind,by grind⟩
      · exact ⟨w,by grind,by grind⟩
  have MI : MapOn m i o h := by
    apply map_of_exact_relation U I
    · intro x y hxy
      have hxy' := (I' x y).mp ((bin_read U.finite I x y).mpr hxy)
      rw [O',H']; grind
    · intro x hx
      have hx' := (O' x).mp hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases hx' with rfl|rfl
      · exact ⟨z,by grind,by grind⟩
      · exact ⟨w,by grind,by grind⟩
  have compCase (x y : A) : Composable m J x y ↔
      (x=z ∧ y=z) ∨ (x=w ∧ y=w) ∨ (x=p ∧ y=z) ∨
      (x=q ∧ y=z) ∨ (x=w ∧ y=p) ∨ (x=w ∧ y=q) := by
    change (m 2 x h ∧ m 2 y h ∧ ∃ u, Graph2 m t y u ∧ Graph2 m s x u) ↔ _
    simp only [H',S',T']; constructor
    · rintro ⟨_,_,u,hu,hv⟩; grind
    · intro Hc
      rcases Hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals first | exact ⟨by grind,by grind,z,by grind,by grind⟩ | exact ⟨by grind,by grind,w,by grind,by grind⟩
  have LJ : CatLaws m J := by
    refine ⟨MS,MT,MI,?_,?_,?_,?_,?_,?_,?_⟩
    · intro v hv
      obtain ⟨x,y,u,hv',hu⟩ := (K v).mp hv
      have hu' := (K' x y u).mp ((ter_read U.finite K x y u).mpr hu)
      exact ⟨x,y,u,hv',(compCase x y).mpr (by grind),(H' u).mpr (by grind)⟩
    · intro x y hc
      have hc' := (compCase x y).mp hc
      change ∃! v, m 2 v h ∧ Graph3 m b x y v
      simp only [H',K']
      rcases hc' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨z,by grind,by grind⟩
      · exact ⟨w,by grind,by grind⟩
      · exact ⟨p,by grind,by grind⟩
      · exact ⟨q,by grind,by grind⟩
      · exact ⟨p,by grind,by grind⟩
      · exact ⟨q,by grind,by grind⟩
    · intro g f v x hc
      change Graph3 m b g f v at hc
      change (Graph2 m s v x ↔ Graph2 m s f x) ∧ (Graph2 m t v x ↔ Graph2 m t g x)
      simp only [S',T']; have hc' := (K' g f v).mp hc; grind
    · intro x v hi
      change Graph2 m i x v at hi
      change Graph2 m s v x ∧ Graph2 m t v x
      simp only [S',T']; have hi' := (I' x v).mp hi; grind
    · intro f x v ht hi
      change Graph2 m t f x at ht; change Graph2 m i x v at hi
      change Graph3 m b v f f
      exact (K' v f f).mpr (by have ht' := (T' f x).mp ht; have hi' := (I' x v).mp hi; grind)
    · intro f x v hs hi
      change Graph2 m s f x at hs; change Graph2 m i x v at hi
      change Graph3 m b f v f
      exact (K' f v f).mpr (by have hs' := (S' f x).mp hs; have hi' := (I' x v).mp hi; grind)
    · intro k g f u v w' z' H I W Z
      change Graph3 m b g f u at H; change Graph3 m b k g v at I
      change Graph3 m b k u w' at W; change Graph3 m b v f z' at Z
      have H' := (K' g f u).mp H; have I' := (K' k g v).mp I
      have W' := (K' k u w').mp W; have Z' := (K' v f z').mp Z
      grind
  obtain ⟨ia,hia,hiah⟩ := ident_exists LC (hom_objs LC hf).1
  obtain ⟨ic,hic,hich⟩ := ident_exists LC (hom_objs LC hf).2
  obtain ⟨om,OM⟩ := finite_signature_pair_table U [(z,a),(w,c)]
  obtain ⟨am,AM⟩ := finite_signature_pair_table U [(z,ia),(w,ic),(p,f),(q,g)]
  have OM' (x y : A) : Graph2 m om x y ↔ (x=z ∧ y=a) ∨ (x=w ∧ y=c) := by
    change Bin m 2 om x y ↔ _
    simpa using bin_read U.finite OM x y
  have AM' (x y : A) : Graph2 m am x y ↔ (x=z ∧ y=ia) ∨ (x=w ∧ y=ic) ∨ (x=p ∧ y=f) ∨ (x=q ∧ y=g) := by
    change Bin m 2 am x y ↔ _
    simpa using bin_read U.finite AM x y
  have MO : MapBetween m 2 2 om o C.objects := by
    change MapOn m om o C.objects
    apply map_of_exact_relation U OM
    · intro x y hy
      have hv := (OM' x y).mp ((bin_read U.finite OM x y).mpr hy)
      rw [O']; have ha := hom_objs LC hf; grind
    · intro x hx
      have Hx := (O' x).mp hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases Hx with rfl|rfl
      · exact ⟨a,by grind,by grind⟩
      · exact ⟨c,by grind,by grind⟩
  have MA : MapBetween m 2 2 am h C.arrows := by
    change MapOn m am h C.arrows
    apply map_of_exact_relation U AM
    · intro x y hy
      have hv := (AM' x y).mp ((bin_read U.finite AM x y).mpr hy)
      rw [H']
      have hia' := (graph_endpoints LC.1 hiah.1).1
      have hic' := (graph_endpoints LC.1 hich.1).1
      have hf' := (graph_endpoints LC.1 hf.1).1
      have hg' := (graph_endpoints LC.1 hg.1).1
      grind
    · intro x hx
      have Hx := (H' x).mp hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases Hx with rfl|rfl|rfl|rfl
      · exact ⟨ia,by grind,by grind⟩
      · exact ⟨ic,by grind,by grind⟩
      · exact ⟨f,by grind,by grind⟩
      · exact ⟨g,by grind,by grind⟩
  let D : DiagramCode A := ⟨2,2,J,om,am⟩
  refine ⟨D,⟨by change 2 ≤ 2; exact le_rfl,by change 2 ≤ 2; exact le_rfl,LJ,MO,MA,?_,?_,?_,?_⟩,⟨rfl,rfl,O',H',S',T',OM',ia,ic,hia,hic,AM'⟩⟩
  · intro k k' x x' hk hx hs
    have hk' := (AM' k k').mp hk; have hx' := (OM' x x').mp hx; have hs' := (S' k x).mp hs
    have h0 := hiah.1; have h1 := hich.1; have h2 := hf.1; have h3 := hg.1
    grind
  · intro k k' x x' hk hx ht
    have hk' := (AM' k k').mp hk; have hx' := (OM' x x').mp hx; have ht' := (T' k x).mp ht
    have h0 := hiah.2; have h1 := hich.2; have h2 := hf.2; have h3 := hg.2
    grind
  · intro x x' k k' hx hi hk
    have hx' := (OM' x x').mp hx; have hi' := (I' x k).mp hi; have hk' := (AM' k k').mp hk
    grind
  · intro k l n k' l' n' hc hk hl hn
    have hc' := (K' k l n).mp hc
    have hk' := (AM' k k').mp hk; have hl' := (AM' l l').mp hl; have hn' := (AM' n n').mp hn
    have h0 := co_leftId LC hiah hia; have h1 := co_leftId LC hich hic
    have h2 := co_rightId LC hf hia; have h3 := co_rightId LC hg hia
    have h4 := co_leftId LC hf hic; have h5 := co_leftId LC hg hic
    grind

-- Both shape collections are literally subsets of the reservoir. Their
-- inclusion injections are represented by a finite-language formula.
theorem reservoir_subset_small (U : GraphModel m) {r t : Nat} (hr : 2 ≤ r)
    {s S : A} (H : ∀ x, m r x s → m t x S) : IndexSmall m r s t S := by
  have E : ∃ g, ExactBin m (r+1) g (fun x y => m r x s ∧ x=y) := by
    apply graph_comprehend U.core (by omega); fo_def
  obtain ⟨g,E⟩ := E
  have R := bin_read U.finite E
  refine ⟨r+1,g,by omega,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,hp,hx,rfl⟩ := (E z).mp hz
    exact ⟨x,x,hp,hx,H x hx⟩
  · intro x hx
    exact ⟨x,(R x x).mpr ⟨hx,rfl⟩,fun y hy => ((R x y).mp hy).2.symm⟩
  · intro x y z hx hy
    exact ((R x z).mp hx).2.trans ((R y z).mp hy).2.symm


-- Extract the two components of an arbitrary represented cone. The
-- component at the target is forced by either parallel arrow.
theorem parallel_cone_components {D : DiagramCode A} {P : ParallelLabels A}
    {a c f g x h : A} {k : Nat} (R : ParallelReadout m C D P a c f g)
    (N : P.distinct) (H : GenuineConeAt m C D k x h) :
    ∃ l w, Bin m k h P.zero l ∧ Bin m k h P.one w ∧ Hom m C x a l ∧ Hom m C x c w ∧
      Co m C f l w ∧ Co m C g l w ∧
      (∀ z v, Bin m k h z v → (z=P.zero ∧ v=l) ∨ (z=P.one ∧ v=w)) := by
  have hz := (R.objects P.zero).mpr (Or.inl rfl)
  have hw := (R.objects P.one).mpr (Or.inr rfl)
  obtain ⟨l,hl,ul⟩ := H.2.2.1 P.zero hz
  obtain ⟨w,hw',uw⟩ := H.2.2.1 P.one hw
  have typed : ∀ z v, Bin m k h z v → m D.j z D.shape.objects ∧ ConeLeg m C D z x v := by
    rintro z v ⟨p,hp,hm⟩
    obtain ⟨z',v',hp',hz',hv'⟩ := H.2.1 p hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
    exact ⟨hz',hv'⟩
  obtain ⟨_,a',ha',hl'⟩ := typed P.zero l hl
  obtain ⟨_,c',hc',hw''⟩ := typed P.one w hw'
  have ea : a'=a := by have e := (R.objMap P.zero a').mp ha'; have nn := N.1; grind
  have ec : c'=c := by have e := (R.objMap P.one c').mp hc'; have nn := N.1; grind
  subst a'; subst c'
  obtain ⟨ia,ic,hia,hic,AR⟩ := R.arrMap
  have lf : Hom (shapeMem m D.j) D.shape P.zero P.one P.left :=
    ⟨(R.source _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),
      (R.target _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
  have rg : Hom (shapeMem m D.j) D.shape P.zero P.one P.right :=
    ⟨(R.source _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))),
      (R.target _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))⟩
  refine ⟨l,w,hl,hw',hl',hw'',H.2.2.2 _ _ _ _ _ _ lf
    ((AR _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) hl hw',
    H.2.2.2 _ _ _ _ _ _ rg ((AR _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))) hl hw',?_⟩
  intro z v hv
  rcases (R.objects z).mp (typed z v hv).1 with rfl | rfl
  · exact Or.inl ⟨rfl,ul v hv⟩
  · exact Or.inr ⟨rfl,uw v hv⟩

-- Conversely an equalizing map gives a genuine cone with two finite
-- graph entries. This construction is independent of any large grade.
theorem equalizing_cone (U : GraphModel m) (LC : CatLaws m C)
    {D : DiagramCode A} {P : ParallelLabels A} {a c f g x l w : A}
    (R : ParallelReadout m C D P a c f g) (N : P.distinct)
    (hf : Hom m C a c f) (hl : Hom m C x a l)
    (Hf : Co m C f l w) (Hg : Co m C g l w) :
    ∃ h, GenuineConeAt m C D 2 x h ∧
      (∀ z v, Bin m 2 h z v ↔ (z=P.zero ∧ v=l) ∨ (z=P.one ∧ v=w)) := by
  obtain ⟨h,E⟩ := finite_signature_pair_table U [(P.zero,l),(P.one,w)]
  have V (z v : A) : Bin m 2 h z v ↔ (z=P.zero ∧ v=l) ∨ (z=P.one ∧ v=w) := by
    simpa using bin_read U.finite E z v
  have hw := co_hom LC hl hf Hf
  have n := N.1
  refine ⟨h,⟨(hom_objs LC hl).1,?_,?_,?_⟩,V⟩
  · intro z hz
    obtain ⟨y,v,hp,hy⟩ := (E z).mp hz
    have H := (V y v).mp ((bin_read U.finite E y v).mpr hy)
    rcases H with ⟨ey,ev⟩ | ⟨ey,ev⟩
    · subst y; subst v
      exact ⟨P.zero,l,hp,(R.objects _).mpr (Or.inl rfl),a,(R.objMap _ _).mpr (Or.inl ⟨rfl,rfl⟩),hl⟩
    · subst y; subst v
      exact ⟨P.one,w,hp,(R.objects _).mpr (Or.inr rfl),c,(R.objMap _ _).mpr (Or.inr ⟨rfl,rfl⟩),hw⟩
  · intro z hz
    rcases (R.objects z).mp hz with rfl | rfl
    · exact ⟨l,(V _ _).mpr (Or.inl ⟨rfl,rfl⟩),fun v hv => by have H := (V _ _).mp hv; grind⟩
    · exact ⟨w,(V _ _).mpr (Or.inr ⟨rfl,rfl⟩),fun v hv => by have H := (V _ _).mp hv; grind⟩
  · intro y z p p' v v' hp hp' hv hv'
    obtain ⟨ia,ic,hia,hic,AR⟩ := R.arrMap
    have hs := (R.source p y).mp hp.1; have ht := (R.target p z).mp hp.2
    have ha := (AR p p').mp hp'; have h1 := (V y v).mp hv; have h2 := (V z v').mp hv'
    obtain ⟨n01,n0l,n0r,n1l,n1r,nlr⟩ := N
    have h0 := co_leftId LC hl hia; have h1' := co_leftId LC hw hic
    grind

-- The second component of a factor is forced by its first component.
theorem parallel_factor_second (LC : CatLaws m C) {a c p x f k w l w' v : A}
    (hk : Hom m C p a k) (hf : Hom m C a c f) (hv : Hom m C x p v)
    (H : Co m C f k w) (H' : Co m C f l w') (F : Co m C k v l) : Co m C w v w' := by
  obtain ⟨y,hy,_⟩ := co_exists LC hv (co_hom LC hk hf H)
  have eq := co_assoc LC F H H' hy
  exact eq.symm ▸ hy

theorem general_limits_to_equalizers (U : GraphModel m) (LC : CatLaws m C) {t : Nat} {S : A}
    (Size : ParallelShapeSmall m t S) (H : GenuineSmallComplete m C t S) : BinaryEqualizerComplete m C := by
  intro a c f g hf hg
  obtain ⟨P,N,M⟩ := Size
  obtain ⟨D,HD,R⟩ := parallel_diagram U LC P N hf hg
  have O : IndexSmall m D.j D.shape.objects t S := reservoir_subset_small U HD.shapeGrade (fun x hx => by
    rcases (R.objects x).mp hx with rfl|rfl
    · exact M.1
    · exact M.2.1)
  have A' : IndexSmall m D.j D.shape.arrows t S := reservoir_subset_small U HD.shapeGrade (fun x hx => by
    rcases (R.arrows x).mp hx with rfl|rfl|rfl|rfl
    · exact M.1
    · exact M.2.1
    · exact M.2.2.1
    · exact M.2.2.2)
  obtain ⟨r,p,h,hr,L⟩ := H D HD O A'
  obtain ⟨k,w,hk,hw,hkt,hwt,hf',hg',V⟩ := parallel_cone_components R N L.1
  refine ⟨p,k,hkt,⟨w,hf',hg'⟩,?_⟩
  rintro x l hl ⟨w',hf'',hg''⟩
  obtain ⟨h',H',V'⟩ := equalizing_cone U LC R N hf hl hf'' hg''
  obtain ⟨v,hv,hu⟩ := L.2 2 x h' (by decide) H'
  refine ⟨v,⟨hv.1,hv.2 P.zero k l hk ((V' _ _).mpr (Or.inl ⟨rfl,rfl⟩))⟩,?_⟩
  intro v' hv'
  apply hu v'
  refine ⟨hv'.1,?_⟩
  intro z i j hi hj
  have H1 := V z i hi; have H2 := (V' z j).mp hj
  have sec := parallel_factor_second LC hkt hf hv'.1 hf' hf'' hv'.2
  have n := N.1
  grind

theorem equalizer_to_genuine_limit (U : GraphModel m) (LC : CatLaws m C)
    {D : DiagramCode A} {P : ParallelLabels A} {a c f g p k : A}
    (R : ParallelReadout m C D P a c f g) (N : P.distinct)
    (hf : Hom m C a c f) (E : ParallelEqualizer m C a c f g p k) :
    ∃ h w, GenuineLimit m C D 2 p h ∧ Co m C f k w ∧
      (∀ z v, Bin m 2 h z v ↔ (z=P.zero ∧ v=k) ∨ (z=P.one ∧ v=w)) := by
  obtain ⟨w,Hf,Hg⟩ := E.2.1
  obtain ⟨h,H,V⟩ := equalizing_cone U LC R N hf E.1 Hf Hg
  refine ⟨h,w,⟨H,?_⟩,Hf,V⟩
  intro r x h' hr H'
  obtain ⟨l,w',hl,hw,hlt,hwt,hf',hg',V'⟩ := parallel_cone_components R N H'
  obtain ⟨v,hv,hu⟩ := E.2.2 x l hlt ⟨w',hf',hg'⟩
  refine ⟨v,⟨hv.1,?_⟩,?_⟩
  · intro z i j hi hj
    have H1 := (V z i).mp hi; have H2 := V' z j hj
    have sec := parallel_factor_second LC E.1 hf hv.1 Hf hf' hv.2
    have n := N.1
    grind
  · intro u hu'
    exact hu u ⟨hu'.1,hu'.2 P.zero k l ((V _ _).mpr (Or.inl ⟨rfl,rfl⟩)) hl⟩

-- A two-entry cone on the image diagram is still represented at level
-- two. Its typing and naturality use the functor G's actual graph.
theorem image_equalizing_cone (U : GraphModel m) (LC : CatLaws m C) (LB : CatLaws m B)
    (HG : FunOn m C B G) {D : DiagramCode A} {P : ParallelLabels A}
    {a c f g ga gc gf gg x l w : A} (R : ParallelReadout m C D P a c f g) (N : P.distinct)
    (hf : Hom m C a c f) (ha : Graph2 m G.objMap a ga) (hc : Graph2 m G.objMap c gc)
    (hgf : Graph2 m G.arrMap f gf) (hgg : Graph2 m G.arrMap g gg)
    (hl : Hom m B x ga l) (Hf : Co m B gf l w) (Hg : Co m B gg l w) :
    ∃ h, ImageGenuineConeAt m B G D 2 x h ∧
      (∀ z v, Bin m 2 h z v ↔ (z=P.zero ∧ v=l) ∨ (z=P.one ∧ v=w)) := by
  obtain ⟨h,E⟩ := finite_signature_pair_table U [(P.zero,l),(P.one,w)]
  have V (z v : A) : Bin m 2 h z v ↔ (z=P.zero ∧ v=l) ∨ (z=P.one ∧ v=w) := by
    simpa using bin_read U.finite E z v
  have hw := co_hom LB hl (mapped_hom HG ha hc hf hgf) Hf
  have n := N.1
  refine ⟨h,⟨(hom_objs LB hl).1,?_,?_,?_⟩,V⟩
  · intro z hz
    obtain ⟨y,v,hp,hy⟩ := (E z).mp hz
    have H := (V y v).mp ((bin_read U.finite E y v).mpr hy)
    rcases H with ⟨ey,ev⟩ | ⟨ey,ev⟩
    · subst y; subst v
      exact ⟨P.zero,l,a,ga,hp,(R.objects _).mpr (Or.inl rfl),(R.objMap _ _).mpr (Or.inl ⟨rfl,rfl⟩),ha,hl⟩
    · subst y; subst v
      exact ⟨P.one,w,c,gc,hp,(R.objects _).mpr (Or.inr rfl),(R.objMap _ _).mpr (Or.inr ⟨rfl,rfl⟩),hc,hw⟩
  · intro z hz
    rcases (R.objects z).mp hz with rfl | rfl
    · exact ⟨l,(V _ _).mpr (Or.inl ⟨rfl,rfl⟩),fun v hv => by have H := (V _ _).mp hv; grind⟩
    · exact ⟨w,(V _ _).mpr (Or.inr ⟨rfl,rfl⟩),fun v hv => by have H := (V _ _).mp hv; grind⟩
  · intro y z p p' q' v v' hp hp' hq' hv hv'
    obtain ⟨ia,ic,hia,hic,AR⟩ := R.arrMap
    have hs := (R.source p y).mp hp.1; have ht := (R.target p z).mp hp.2
    have ha' := (AR p p').mp hp'; have h1 := (V y v).mp hv; have h2 := (V z v').mp hv'
    obtain ⟨n01,n0l,n0r,n1l,n1r,nlr⟩ := N
    rcases ha' with ⟨eq,eq'⟩ | ⟨eq,eq'⟩ | ⟨eq,eq'⟩ | ⟨eq,eq'⟩
    · subst p; subst p'
      have h0 := co_leftId LB hl (HG.ident a ga ia q' ha hia hq'); grind
    · subst p; subst p'
      have h0 := co_leftId LB hw (HG.ident c gc ic q' hc hic hq'); grind
    · subst p; subst p'
      have eq := graph_functional HG.arrows hq' hgf
      grind
    · subst p; subst p'
      have eq := graph_functional HG.arrows hq' hgg
      grind

theorem general_continuity_to_equalizers (U : GraphModel m) (LC : CatLaws m C) (LB : CatLaws m B)
    (HG : FunOn m C B G) {t : Nat} {S : A}
    (Size : ParallelShapeSmall m t S) (H : GenuineSmallContinuous m C B G t S) : BinaryEqualizerContinuous m C B G := by
  intro a c f g p k hf hg E
  obtain ⟨P,N,M⟩ := Size
  obtain ⟨D,HD,R⟩ := parallel_diagram U LC P N hf hg
  have O : IndexSmall m D.j D.shape.objects t S := reservoir_subset_small U HD.shapeGrade (fun x hx => by
    rcases (R.objects x).mp hx with rfl|rfl
    · exact M.1
    · exact M.2.1)
  have A' : IndexSmall m D.j D.shape.arrows t S := reservoir_subset_small U HD.shapeGrade (fun x hx => by
    rcases (R.arrows x).mp hx with rfl|rfl|rfl|rfl
    · exact M.1
    · exact M.2.1
    · exact M.2.2.1
    · exact M.2.2.2)
  obtain ⟨h,w,L,Hf,V⟩ := equalizer_to_genuine_limit U LC R N hf E
  have HP := H D 2 p h HD O A' (by decide) L
  rintro ga gc gp gf gg gk ha hc hp hgf hgg hgk x l hl ⟨w',hf',hg'⟩
  obtain ⟨h',H',V'⟩ := image_equalizing_cone U LC LB HG R N hf ha hc hgf hgg hl hf' hg'
  obtain ⟨v,hv,hu⟩ := HP gp hp 2 x h' (by decide) H'
  refine ⟨v,⟨hv.1,hv.2 P.zero k gk l ((V _ _).mpr (Or.inl ⟨rfl,rfl⟩)) hgk
    ((V' _ _).mpr (Or.inl ⟨rfl,rfl⟩))⟩,?_⟩
  intro v' hv'
  apply hu v'
  refine ⟨hv'.1,?_⟩
  intro z i gi j hi hgi hj
  have H1 := (V z i).mp hi; have H2 := (V' z j).mp hj
  have nn := N.1
  rcases H1 with ⟨ez,ei⟩ | ⟨ez,ei⟩
  · subst z; subst i
    have e := graph_functional HG.arrows hgi hgk
    have e' : j=l := by grind
    subst gi; subst j; exact hv'.2
  · subst z; subst i
    have Hj : j=w' := by grind
    subst j
    have K := HG.comp f k w gf gk gi Hf hgf hgk hgi
    exact parallel_factor_second LB (mapped_hom HG hp ha E.1 hgk)
      (mapped_hom HG ha hc hf hgf) hv'.1 K hf' hv'.2

-- Freyd's existing verified proof is now fed by general represented
-- completeness and preservation of genuine limits, not bespoke comma
-- limit hypotheses.
theorem general_small_limits_to_freyd (U : GraphModel m) (LC : CatLaws m C)
    (LB : CatLaws m B) (HG : FunOn m C B G) {t : Nat} {S : A}
    (Size : ParallelShapeSmall m t S) (Complete : GenuineSmallComplete m C t S)
    (Continuous : GenuineSmallContinuous m C B G t S)
    (LS : LocallyIndexSmall m C t S)
    (Sol : ∀ b, Ob m B b → ∃ r s, 2 ≤ r ∧ SolutionAt m C B G r b s ∧ IndexSmall m r s t S) :
    SmallFreydHypotheses m C B G t S :=
  small_freyd_of_products_equalizers U LC LB HG LS Sol
    (general_limits_to_products U LC Complete) (general_continuity_to_products U LC LB HG Continuous)
    (general_limits_to_equalizers U LC Size Complete) (general_continuity_to_equalizers U LC LB HG Size Continuous)

end MLEST.Feferman.Operational
