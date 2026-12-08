import MLEST.Feferman.Operational.AlgebraicValueSemantics

/-! Genuine represented diagram limits: a source category and functor
may be coded at arbitrary finite grades, while the target is read at
level two. Universality quantifies over all finite cone grades. This is
stronger than the grade-relative colimit condition used for Kan. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

-- Only the source shape is reinterpreted. No adjacent uniformity is
-- asserted for this reduct, and level-one ordered pairs are unchanged.
def shapeMem (m : Membership A) (j : Nat) : Membership A :=
  fun i => if i=2 then m j else m i

structure DiagramCode (A : Type) where
  j : Nat
  k : Nat
  shape : CatFields A
  objMap : A
  arrMap : A

def MapBetween (m : Membership A) (j k : Nat) (g d c : A) : Prop :=
  (∀ p, m k p g → ∃ x y, Pair1 m x y p ∧ m j x d ∧ m 2 y c) ∧
  ∀ x, m j x d → ∃! y, m 2 y c ∧ Bin m k g x y

theorem between_endpoints {j k : Nat} {g d c x y : A} (H : MapBetween m j k g d c)
    (h : Bin m k g x y) : m j x d ∧ m 2 y c := by
  obtain ⟨p,hp,hm⟩ := h
  obtain ⟨x',y',hq,hx,hy⟩ := H.1 p hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hp hq
  exact ⟨hx,hy⟩

theorem between_functional {j k : Nat} {g d c x y z : A} (H : MapBetween m j k g d c)
    (hy : Bin m k g x y) (hz : Bin m k g x z) : y=z := by
  obtain ⟨w,_,h⟩ := H.2 x (between_endpoints H hy).1
  exact (h y ⟨(between_endpoints H hy).2,hy⟩).trans (h z ⟨(between_endpoints H hz).2,hz⟩).symm

structure DiagramValid (m : Membership A) (C : CatFields A) (D : DiagramCode A) : Prop where
  shapeGrade : 2 ≤ D.j
  mapGrade : 2 ≤ D.k
  category : CatLaws (shapeMem m D.j) D.shape
  objects : MapBetween m D.j D.k D.objMap D.shape.objects C.objects
  arrows : MapBetween m D.j D.k D.arrMap D.shape.arrows C.arrows
  source : ∀ f f' x x', Bin m D.k D.arrMap f f' → Bin m D.k D.objMap x x' →
    Bin m D.j D.shape.source f x → Graph2 m C.source f' x'
  target : ∀ f f' x x', Bin m D.k D.arrMap f f' → Bin m D.k D.objMap x x' →
    Bin m D.j D.shape.target f x → Graph2 m C.target f' x'
  ident : ∀ x x' f f', Bin m D.k D.objMap x x' → Bin m D.j D.shape.ident x f →
    Bin m D.k D.arrMap f f' → Id m C x' f'
  comp : ∀ g f h g' f' h', Ter m D.j D.shape.comp g f h → Bin m D.k D.arrMap g g' →
    Bin m D.k D.arrMap f f' → Bin m D.k D.arrMap h h' → Co m C g' f' h'

def ConeLeg (m : Membership A) (C : CatFields A) (D : DiagramCode A) (x p v : A) : Prop :=
  ∃ a, Bin m D.k D.objMap x a ∧ Hom m C p a v

def GenuineConeAt (m : Membership A) (C : CatFields A) (D : DiagramCode A)
    (r : Nat) (p l : A) : Prop :=
  Ob m C p ∧
  (∀ z, m r z l → ∃ x v, Pair1 m x v z ∧ m D.j x D.shape.objects ∧ ConeLeg m C D x p v) ∧
  (∀ x, m D.j x D.shape.objects → ∃! v, Bin m r l x v) ∧
  ∀ x y f f' v w, Hom (shapeMem m D.j) D.shape x y f → Bin m D.k D.arrMap f f' →
    Bin m r l x v → Bin m r l y w → Co m C f' v w

def GenuineLimit (m : Membership A) (C : CatFields A) (D : DiagramCode A)
    (r : Nat) (p l : A) : Prop :=
  GenuineConeAt m C D r p l ∧ ∀ k x h, 2 ≤ k → GenuineConeAt m C D k x h → ∃! f,
    Hom m C x p f ∧ ∀ z i v, Bin m r l z i → Bin m k h z v → Co m C i f v

-- Image cones read G on the diagram's object and arrow values. No
-- same-grade composite representation is presumed in this predicate.
def ImageGenuineConeAt (m : Membership A) (B : CatFields A) (G : FunFields A) (D : DiagramCode A)
    (r : Nat) (p l : A) : Prop :=
  Ob m B p ∧
  (∀ z, m r z l → ∃ x v a ga, Pair1 m x v z ∧ m D.j x D.shape.objects ∧
    Bin m D.k D.objMap x a ∧ Graph2 m G.objMap a ga ∧ Hom m B p ga v) ∧
  (∀ x, m D.j x D.shape.objects → ∃! v, Bin m r l x v) ∧
  ∀ x y f f' gf v w, Hom (shapeMem m D.j) D.shape x y f → Bin m D.k D.arrMap f f' →
    Graph2 m G.arrMap f' gf → Bin m r l x v → Bin m r l y w → Co m B gf v w

def PreservesGenuineLimit (m : Membership A) (B : CatFields A) (G : FunFields A)
    (D : DiagramCode A) (r : Nat) (p l : A) : Prop :=
  ∀ gp, Graph2 m G.objMap p gp → ∀ k x h, 2 ≤ k → ImageGenuineConeAt m B G D k x h → ∃! v,
    Hom m B x gp v ∧ ∀ z f gf j, Bin m r l z f → Graph2 m G.arrMap f gf →
      Bin m k h z j → Co m B gf v j

def GenuineSmallComplete (m : Membership A) (C : CatFields A) (t : Nat) (S : A) : Prop :=
  ∀ D : DiagramCode A, DiagramValid m C D → IndexSmall m D.j D.shape.objects t S →
    IndexSmall m D.j D.shape.arrows t S → ∃ r p l, 2 ≤ r ∧ GenuineLimit m C D r p l

def GenuineSmallContinuous (m : Membership A) (C B : CatFields A) (G : FunFields A)
    (t : Nat) (S : A) : Prop :=
  ∀ (D : DiagramCode A) r p l, DiagramValid m C D → IndexSmall m D.j D.shape.objects t S →
    IndexSmall m D.j D.shape.arrows t S → 2 ≤ r → GenuineLimit m C D r p l →
      PreservesGenuineLimit m B G D r p l

-- Exact representation of the discrete shape on the arbitrary finite
-- grade s, rather than an assumption that it already has a grade-2 code.
theorem discrete_shape (U : GraphModel m) {r : Nat} (hr : 2 ≤ r) (s : A) :
    ∃ J : CatFields A, CatLaws (shapeMem m r) J ∧ J.objects=s ∧ J.arrows=s ∧
      (∀ f x, Bin m r J.source f x ↔ m r f s ∧ f=x) ∧
      (∀ f x, Bin m r J.target f x ↔ m r f s ∧ f=x) ∧
      (∀ x f, Bin m r J.ident x f ↔ m r x s ∧ x=f) := by
  have H : ∃ d, ExactBin m r d (fun x y => m r x s ∧ x=y) := by
    apply fixed_comprehend (U.fcc r hr); fo_fixed
  have K : ∃ c, ExactTer m r c (fun g f h => m r g s ∧ g=f ∧ f=h) := by
    apply fixed_comprehend (U.fcc r hr); fo_fixed
  obtain ⟨d,H⟩ := H
  obtain ⟨c,K⟩ := K
  let J : CatFields A := ⟨s,s,d,d,d,c⟩
  have R (x y : A) : Graph2 (shapeMem m r) d x y ↔ m r x s ∧ x=y := bin_read U.finite H x y
  have T (g f h : A) : Graph3 (shapeMem m r) c g f h ↔ m r g s ∧ g=f ∧ f=h := ter_read U.finite K g f h
  have M : MapOn (shapeMem m r) d s s := by
    constructor
    · intro z hz
      change m r z d at hz
      obtain ⟨x,y,hp,hx,rfl⟩ := (H z).mp hz
      exact ⟨x,x,hp,hx,hx⟩
    · intro x hx
      change m r x s at hx
      exact ⟨x,⟨hx,(R x x).mpr ⟨hx,rfl⟩⟩,fun y hy => ((R x y).mp hy.2).2.symm⟩
  refine ⟨J,⟨M,M,M,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,?_,?_,?_⟩
  · intro p hp
    change m r p c at hp
    obtain ⟨g,f,h,hp,hg,rfl,rfl⟩ := (K p).mp hp
    exact ⟨g,g,g,hp,⟨hg,hg,g,(R g g).mpr ⟨hg,rfl⟩,(R g g).mpr ⟨hg,rfl⟩⟩,hg⟩
  · rintro g f ⟨hg,hf,x,hx,hy⟩
    have e := ((R g x).mp hy).2.trans ((R f x).mp hx).2.symm
    subst f
    exact ⟨g,⟨hg,(T g g g).mpr ⟨hg,rfl,rfl⟩⟩,fun h hh => ((T g g h).mp hh.2).2.2.symm⟩
  · intro g f h x H
    obtain ⟨_,rfl,rfl⟩ := (T g f h).mp H
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro x i H
    obtain ⟨hx,rfl⟩ := (R x i).mp H
    exact ⟨(R x x).mpr ⟨hx,rfl⟩,(R x x).mpr ⟨hx,rfl⟩⟩
  · intro f x i H I
    obtain ⟨hf,rfl⟩ := (R f x).mp H
    obtain ⟨_,rfl⟩ := (R f i).mp I
    exact (T f f f).mpr ⟨hf,rfl,rfl⟩
  · intro f x i H I
    obtain ⟨hf,rfl⟩ := (R f x).mp H
    obtain ⟨_,rfl⟩ := (R f i).mp I
    exact (T f f f).mpr ⟨hf,rfl,rfl⟩
  · intro k g f u v w z H I W Z
    obtain ⟨_,rfl,rfl⟩ := (T g f u).mp H
    obtain ⟨_,rfl,rfl⟩ := (T k g v).mp I
    exact ((T k k w).mp W).2.2.symm.trans ((T k k z).mp Z).2.2
  · exact fun x y => R x y
  · exact fun x y => R x y
  · exact fun x y => R x y

end MLEST.Feferman.Operational
