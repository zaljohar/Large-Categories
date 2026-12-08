import MLEST.Feferman.Operational.GeneralLimitInterface

/-! Products are genuine limits of represented discrete diagrams, even
when the tagged index collection is initially above level two. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {C B : CatFields A} {G : FunFields A}

-- Read the first coordinate of an index pair. All functions are actual
-- finite-level graph codes; the source collection stays at grade r.
structure DiscreteFamilyReadout (m : Membership A) (C : CatFields A) (r : Nat)
    (s : A) (D : DiagramCode A) : Prop where
  grade : D.j = r
  objs : D.shape.objects = s
  arrs : D.shape.arrows = s
  src : ∀ f x, Bin m D.j D.shape.source f x ↔ m r f s ∧ f=x
  tgt : ∀ f x, Bin m D.j D.shape.target f x ↔ m r f s ∧ f=x
  obj : ∀ z a, Bin m D.k D.objMap z a ↔ m r z s ∧ ∃ u, Pair1 m a u z
  arr : ∀ z i, Bin m D.k D.arrMap z i ↔ m r z s ∧ ∃ a u, Pair1 m a u z ∧ Id m C a i

set_option maxHeartbeats 32000000 in
theorem discrete_family_diagram (U : GraphModel m) (LC : CatLaws m C)
    {r : Nat} (hr : 2 ≤ r) {s : A} (H : TaggedFamily m C r s) :
    ∃ D : DiagramCode A, DiagramValid m C D ∧ DiscreteFamilyReadout m C r s D := by
  obtain ⟨J,LJ,JO,JA,JS,JT,JI⟩ := discrete_shape U hr s
  have HO : ∃ o, ExactBin m r o (fun z a => m r z s ∧ ∃ u, Pair1 m a u z) := by
    apply fixed_comprehend (U.fcc r hr); fo_fixed
  have HA : ∃ f, ExactBin m r f (fun z i => m r z s ∧ ∃ a u, Pair1 m a u z ∧ Id m C a i) := by
    apply fixed_comprehend (U.fcc r hr); fo_fixed
  obtain ⟨o,O⟩ := HO
  obtain ⟨f,F⟩ := HA
  let D : DiagramCode A := ⟨r,r,J,o,f⟩
  have OR := bin_read U.finite O
  have AR := bin_read U.finite F
  have typed : ∀ z a u, m r z s → Pair1 m a u z → Ob m C a := by
    intro z a u hz hp
    obtain ⟨a',u',hp',ha⟩ := H z hz
    exact (pair_coordinates hp hp').1.symm ▸ ha
  have MO : MapBetween m r r o J.objects C.objects := by
    constructor
    · intro p hp
      obtain ⟨z,a,hp',hz,u,hu⟩ := (O p).mp hp
      exact ⟨z,a,hp',JO.symm ▸ hz,typed z a u hz hu⟩
    · intro z hz
      rw [JO] at hz
      obtain ⟨a,u,hp,ha⟩ := H z hz
      refine ⟨a,⟨ha,(OR z a).mpr ⟨hz,u,hp⟩⟩,?_⟩
      intro a' ha'
      obtain ⟨_,u',hp'⟩ := (OR z a').mp ha'.2
      exact (pair_coordinates hp' hp).1
  have MA : MapBetween m r r f J.arrows C.arrows := by
    constructor
    · intro p hp
      obtain ⟨z,i,hp',hz,a,u,hu,hi⟩ := (F p).mp hp
      exact ⟨z,i,hp',JA.symm ▸ hz,(graph_endpoints LC.2.2.1 hi).2⟩
    · intro z hz
      rw [JA] at hz
      obtain ⟨a,u,hp,ha⟩ := H z hz
      obtain ⟨i,hi,_⟩ := ident_exists LC ha
      refine ⟨i,⟨(graph_endpoints LC.2.2.1 hi).2,(AR z i).mpr ⟨hz,a,u,hp,hi⟩⟩,?_⟩
      intro j hj
      obtain ⟨_,a',u',hp',hi'⟩ := (AR z j).mp hj.2
      obtain ⟨ea,eu⟩ := pair_coordinates hp hp'
      subst a'; subst u'
      exact ident_unique LC hi' hi
  have identity_image : ∀ z a i, Bin m r o z a → Bin m r f z i → Id m C a i := by
    intro z a i hz hi
    obtain ⟨_,u,hp⟩ := (OR z a).mp hz
    obtain ⟨_,a',u',hp',hi'⟩ := (AR z i).mp hi
    obtain ⟨ea,eu⟩ := pair_coordinates hp hp'
    subst a'; exact hi'
  refine ⟨D,⟨hr,hr,LJ,MO,MA,?_,?_,?_,?_⟩,⟨rfl,JO,JA,JS,JT,OR,AR⟩⟩
  · intro g g' x x' hg hx hs
    have eq := ((JS g x).mp hs).2
    subst x
    exact (ident_hom LC (identity_image g x' g' hx hg)).1
  · intro g g' x x' hg hx ht
    have eq := ((JT g x).mp ht).2
    subst x
    exact (ident_hom LC (identity_image g x' g' hx hg)).2
  · intro x x' i i' hx hi hi'
    have eq := ((JI x i).mp hi).2
    subst i
    exact identity_image x x' i' hx hi'
  · intro g h p g' h' p' hc hg hh hp
    have hc' : Co (shapeMem m r) J g h p := hc
    obtain ⟨_,hf,x,hx,hy⟩ := (co_exact LJ hc').1
    have eq : g=h := ((JS g x).mp hy).2.trans ((JT h x).mp hx).2.symm
    subst h
    have hs : Bin m r J.ident g g := (JI g g).mpr ⟨JA ▸ hf,rfl⟩
    have hm : Hom (shapeMem m r) J g g g := ⟨(JS g g).mpr ⟨JA ▸ hf,rfl⟩,(JT g g).mpr ⟨JA ▸ hf,rfl⟩⟩
    have ep := co_unique LJ hc' (co_leftId LJ hm hs)
    subst p
    have e1 := between_functional MA hg hh
    have e2 := between_functional MA hg hp
    subst h'; subst p'
    obtain ⟨_,a,u,_,hi⟩ := (AR g g').mp hg
    exact co_leftId LC (ident_hom LC hi) hi

-- Conversion of the ternary product components to binary components
-- on the actual discrete object labels preserves both grade and values.
theorem family_to_discrete_cone (U : GraphModel m) (LC : CatLaws m C)
    {r k : Nat} (hk : 2 ≤ k) {s p l : A} {D : DiagramCode A}
    (R : DiscreteFamilyReadout m C r s D) (Tag : TaggedFamily m C r s) (H : FamilyCone m C r k s p l) :
    ∃ h, GenuineConeAt m C D k p h ∧ CommaLegCorrespondence m k l h := by
  obtain ⟨h,E,T⟩ := unflatten_comma_legs U hk l
  refine ⟨h,⟨H.1,?_,?_,?_⟩,T⟩
  · intro z hz
    obtain ⟨x,v,hz',a,u,hp,hv⟩ := (E z).mp hz
    obtain ⟨w,hw,hm⟩ := hv
    obtain ⟨a',u',v',hw',hs,hh⟩ := H.2.1 w hm
    obtain ⟨ea,eu,ev⟩ := triple_coordinates hw hw'
    subst a'; subst u'; subst v'
    obtain ⟨y,hy,hym⟩ := hs
    have eq := pair_code_unique U.core.ext1 hp hy
    subst y
    exact ⟨x,v,hz',by rw [R.grade,R.objs]; exact hym,
      a,(R.obj x a).mpr ⟨hym,u,hp⟩,hh⟩
  · intro x hx
    rw [R.grade,R.objs] at hx
    obtain ⟨a,u,hp,_⟩ := Tag x hx
    obtain ⟨v,hv,hu⟩ := H.2.2 a u ⟨x,hp,hx⟩
    exact ⟨v,(T a u x v hp).mp hv,fun w hw => hu w ((T a u x w hp).mpr hw)⟩
  · intro x y f f' v w hf hff hv hw
    have ex := ((R.src f x).mp hf.1).2
    have ey := ((R.tgt f y).mp hf.2).2
    subst x; subst y
    obtain ⟨hfS,a,u,hp,hi⟩ := (R.arr f f').mp hff
    have hv' := (T a u f v hp).mpr hv
    have hw' := (T a u f w hp).mpr hw
    obtain ⟨z,_,hu⟩ := H.2.2 a u ⟨f,hp,hfS⟩
    have eq := (hu v hv').trans (hu w hw').symm
    subst w
    obtain ⟨z,hz,hm⟩ := hv'
    obtain ⟨a',u',v',hz',_,hh⟩ := H.2.1 z hm
    obtain ⟨ea,eu,ev⟩ := triple_coordinates hz hz'
    subst a'; subst u'; subst v'
    exact co_leftId LC hh hi

theorem discrete_to_family_cone (U : GraphModel m) {r k : Nat} (hk : 2 ≤ k)
    {s p h : A} {D : DiagramCode A} (R : DiscreteFamilyReadout m C r s D)
    (H : GenuineConeAt m C D k p h) :
    ∃ l, FamilyCone m C r k s p l ∧ CommaLegCorrespondence m k l h := by
  obtain ⟨l,E,T⟩ := flatten_comma_legs U hk h
  refine ⟨l,⟨H.1,?_,?_⟩,T⟩
  · intro z hz
    obtain ⟨a,u,v,hz',x,px,hv⟩ := (E z).mp hz
    obtain ⟨w,pw,hm⟩ := hv
    obtain ⟨x',v',pw',hx,b,hb,hh⟩ := H.2.1 w hm
    obtain ⟨ex,ev⟩ := pair_coordinates pw pw'
    subst x'; subst v'
    obtain ⟨_,u',px'⟩ := (R.obj x b).mp hb
    have eq := (pair_coordinates px px').1
    subst b
    rw [R.grade,R.objs] at hx
    exact ⟨a,u,v,hz',⟨x,px,hx⟩,hh⟩
  · intro a u hs
    obtain ⟨x,px,hx⟩ := hs
    obtain ⟨v,hv,hu⟩ := H.2.2.1 x (by rw [R.grade,R.objs]; exact hx)
    exact ⟨v,(T a u x v px).mpr hv,fun w hw => hu w ((T a u x w px).mp hw)⟩

-- Componentwise factorization is independent of using pair or triple
-- readouts, including when the two cones have different finite grades.
theorem discrete_factor_iff (U : GraphModel m) {k j : Nat} {l h l' h' f : A}
    (E : CommaLegCorrespondence m k l h) (F : CommaLegCorrespondence m j l' h')
    (L : ∀ x v, Bin m k h x v → ∃ a u, Pair1 m a u x) :
    (∀ a u i v, Ter m k l a u i → Ter m j l' a u v → Co m C i f v) ↔
    (∀ x i v, Bin m k h x i → Bin m j h' x v → Co m C i f v) := by
  constructor
  · intro H x i v hi hv
    obtain ⟨a,u,hp⟩ := L x i hi
    exact H a u i v ((E a u x i hp).mpr hi) ((F a u x v hp).mpr hv)
  · intro H a u i v hi hv
    obtain ⟨x,hp⟩ := exists_pair U.finite a u
    exact H x i v ((E a u x i hp).mp hi) ((F a u x v hp).mp hv)

theorem discrete_cone_pairs {r k : Nat} {s p h : A} {D : DiagramCode A}
    (R : DiscreteFamilyReadout m C r s D) (H : GenuineConeAt m C D k p h) :
    ∀ x v, Bin m k h x v → ∃ a u, Pair1 m a u x := by
  rintro x v ⟨z,hz,hm⟩
  obtain ⟨x',v',hz',_,a,ha,_⟩ := H.2.1 z hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hz hz'
  obtain ⟨_,u,hu⟩ := (R.obj x a).mp ha
  exact ⟨a,u,hu⟩

theorem genuine_limit_to_product (U : GraphModel m) (LC : CatLaws m C)
    {r k : Nat} (hk : 2 ≤ k) {s p h : A} {D : DiagramCode A}
    (R : DiscreteFamilyReadout m C r s D) (Tag : TaggedFamily m C r s)
    (H : GenuineLimit m C D k p h) : ∃ l, ProductOf m C r k s p l := by
  obtain ⟨l,L,E⟩ := discrete_to_family_cone U hk R H.1
  refine ⟨l,L,?_⟩
  intro j x l' hj L'
  obtain ⟨h',H',F⟩ := family_to_discrete_cone U LC hj R Tag L'
  obtain ⟨f,hf,hu⟩ := H.2 j x h' hj H'
  have T := fun v => discrete_factor_iff (C := C) U (f := v) E F (discrete_cone_pairs R H.1)
  exact ⟨f,⟨hf.1,(T f).mpr hf.2⟩,fun v hv => hu v ⟨hv.1,(T v).mp hv.2⟩⟩

theorem product_to_genuine_limit (U : GraphModel m) (LC : CatLaws m C)
    {r k : Nat} (hk : 2 ≤ k) {s p l : A} {D : DiagramCode A}
    (R : DiscreteFamilyReadout m C r s D) (Tag : TaggedFamily m C r s)
    (L : ProductOf m C r k s p l) : ∃ h, GenuineLimit m C D k p h ∧ CommaLegCorrespondence m k l h := by
  obtain ⟨h,H,E⟩ := family_to_discrete_cone U LC hk R Tag L.1
  refine ⟨h,⟨H,?_⟩,E⟩
  intro j x h' hj H'
  obtain ⟨l',L',F⟩ := discrete_to_family_cone U hj R H'
  obtain ⟨f,hf,hu⟩ := L.2 j x l' hj L'
  have T := fun v => discrete_factor_iff (C := C) U (f := v) E F (discrete_cone_pairs R H)
  exact ⟨f,⟨hf.1,(T f).mp hf.2⟩,fun v hv => hu v ⟨hv.1,(T v).mpr hv.2⟩⟩

theorem general_limits_to_products (U : GraphModel m) (LC : CatLaws m C) {t : Nat} {S : A}
    (H : GenuineSmallComplete m C t S) : SmallProductComplete m C t S := by
  intro r s hr Tag Small
  obtain ⟨D,HD,R⟩ := discrete_family_diagram U LC hr Tag
  have O : IndexSmall m D.j D.shape.objects t S := by rw [R.grade,R.objs]; exact Small
  have A' : IndexSmall m D.j D.shape.arrows t S := by rw [R.grade,R.arrs]; exact Small
  obtain ⟨k,p,h,hk,L⟩ := H D HD O A'
  obtain ⟨l,hl⟩ := genuine_limit_to_product U LC hk R Tag L
  exact ⟨k,p,l,hk,hl⟩

-- The image diagram has exactly the same index labels. Image cones
-- translate by the same readout, with an extra named G-object graph.
theorem image_family_to_discrete (U : GraphModel m) (LB : CatLaws m B)
    (HG : FunOn m C B G) {r k : Nat} (hk : 2 ≤ k) {s p l : A} {D : DiagramCode A}
    (R : DiscreteFamilyReadout m C r s D) (Tag : TaggedFamily m C r s)
    (H : ImageFamilyCone m B G r k s p l) :
    ∃ h, ImageGenuineConeAt m B G D k p h ∧ CommaLegCorrespondence m k l h := by
  obtain ⟨h,E,T⟩ := unflatten_comma_legs U hk l
  refine ⟨h,⟨H.1,?_,?_,?_⟩,T⟩
  · intro z hz
    obtain ⟨x,v,hz',a,u,hp,hv⟩ := (E z).mp hz
    obtain ⟨w,hw,hm⟩ := hv
    obtain ⟨a',u',v',ga,hw',hs,hga,hh⟩ := H.2.1 w hm
    obtain ⟨ea,eu,ev⟩ := triple_coordinates hw hw'
    subst a'; subst u'; subst v'
    obtain ⟨y,hy,hym⟩ := hs
    have eq := pair_code_unique U.core.ext1 hp hy
    subst y
    exact ⟨x,v,a,ga,hz',by rw [R.grade,R.objs]; exact hym,
      (R.obj x a).mpr ⟨hym,u,hp⟩,hga,hh⟩
  · intro x hx
    rw [R.grade,R.objs] at hx
    obtain ⟨a,u,hp,_⟩ := Tag x hx
    obtain ⟨v,hv,hu⟩ := H.2.2 a u ⟨x,hp,hx⟩
    exact ⟨v,(T a u x v hp).mp hv,fun w hw => hu w ((T a u x w hp).mpr hw)⟩
  · intro x y f f' gf v w hf hff hgf hv hw
    have ex := ((R.src f x).mp hf.1).2
    have ey := ((R.tgt f y).mp hf.2).2
    subst x; subst y
    obtain ⟨hfS,a,u,hp,hi⟩ := (R.arr f f').mp hff
    have hv' := (T a u f v hp).mpr hv
    have hw' := (T a u f w hp).mpr hw
    obtain ⟨z,_,hu⟩ := H.2.2 a u ⟨f,hp,hfS⟩
    have eq := (hu v hv').trans (hu w hw').symm
    subst w
    obtain ⟨z,hz,hm⟩ := hv'
    obtain ⟨a',u',v',ga,hz',_,hga,hh⟩ := H.2.1 z hm
    obtain ⟨ea,eu,ev⟩ := triple_coordinates hz hz'
    subst a'; subst u'; subst v'
    exact co_leftId LB hh (HG.ident a ga f' gf hga hi hgf)

theorem general_continuity_to_products (U : GraphModel m) (LC : CatLaws m C)
    (LB : CatLaws m B) (HG : FunOn m C B G) {t : Nat} {S : A}
    (H : GenuineSmallContinuous m C B G t S) : SmallProductContinuous m C B G t S := by
  intro r k s p l hr hk Tag Small L
  obtain ⟨D,HD,R⟩ := discrete_family_diagram U LC hr Tag
  have O : IndexSmall m D.j D.shape.objects t S := by rw [R.grade,R.objs]; exact Small
  have A' : IndexSmall m D.j D.shape.arrows t S := by rw [R.grade,R.arrs]; exact Small
  obtain ⟨h,Hl,E⟩ := product_to_genuine_limit U LC hk R Tag L
  have P := H D k p h HD O A' hk Hl
  intro gp hgp j x l' hj H'
  obtain ⟨h',H'',F⟩ := image_family_to_discrete U LB HG hj R Tag H'
  obtain ⟨v,hv,hu⟩ := P gp hgp j x h' hj H''
  refine ⟨v,⟨hv.1,?_⟩,?_⟩
  · intro a u f gf y hf hgf hy
    obtain ⟨z,hz⟩ := exists_pair U.finite a u
    exact hv.2 z f gf y ((E a u z f hz).mp hf) hgf ((F a u z y hz).mp hy)
  · intro w hw
    apply hu w
    refine ⟨hw.1,?_⟩
    intro z f gf y hf hgf hy
    obtain ⟨a,u,hz⟩ := discrete_cone_pairs R Hl.1 z f hf
    exact hw.2 a u f gf y ((E a u z f hz).mpr hf) hgf ((F a u z y hz).mpr hy)

end MLEST.Feferman.Operational
