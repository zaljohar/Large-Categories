import MLEST.Feferman.Kan

namespace MLESTFeferman
noncomputable section
universe u

/- Yoneda at the decoded categorical layer. A presheaf takes values in
   decoded collections; the membership-code bridge is still separate. -/
structure Presheaf (C : Cat.{u}) where
  obj : C.Obj → Type u
  map : ∀ {a b}, C.Hom a b → obj b → obj a
  map_id : ∀ a (x : obj a), map (C.id a) x = x
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c) (x : obj c),
    map (C.comp f g) x = map f (map g x)

structure YonedaTrans {C : Cat.{u}} (c : C.Obj) (P : Presheaf C) where
  app : ∀ a, C.Hom a c → P.obj a
  natural : ∀ {a b} (f : C.Hom a b) (g : C.Hom b c),
    app a (C.comp f g) = P.map f (app b g)

namespace YonedaTrans
variable {C : Cat.{u}} {c : C.Obj} {P : Presheaf C}

def read (α : YonedaTrans c P) : P.obj c := α.app c (C.id c)

def make (x : P.obj c) : YonedaTrans c P where
  app a f := P.map f x
  natural f g := P.map_comp f g x

theorem read_make (x : P.obj c) : (make (c := c) (P := P) x).read = x := P.map_id c x

theorem ext (α β : YonedaTrans c P) (h : ∀ a f, α.app a f = β.app a f) : α = β := by
  cases α with
  | mk aa an =>
    cases β with
    | mk ba bn =>
      have e : aa = ba := by funext a f; exact h a f
      cases e
      rfl

theorem make_read (α : YonedaTrans c P) : make α.read = α := by
  apply ext
  intro a f
  have e := α.natural f (C.id c)
  rw [C.comp_id] at e
  exact e.symm

theorem yoneda_bijection : (∀ a b : YonedaTrans c P, a.read = b.read → a = b) ∧
    (∀ x : P.obj c, ∃ a : YonedaTrans c P, a.read = x) := by
  constructor
  · intro a b h
    rw [← make_read a, ← make_read b, h]
  · intro x
    exact ⟨make x, read_make x⟩
end YonedaTrans

/- Freyd's final assembly from universally chosen arrows. The earlier
   solution-family / completeness construction of universal arrows is not
   imported or claimed formalized here. -/
section Freyd
variable {A B : Cat.{u}} (G : Functor A B)
structure UniversalArrow (b : B.Obj) where
  vertex : A.Obj
  unit : B.Hom b (G.obj vertex)
  universal : ∀ (a : A.Obj) (f : B.Hom b (G.obj a)),
    ∃ g : A.Hom vertex a, B.comp unit (G.map g) = f ∧
      ∀ h : A.Hom vertex a, B.comp unit (G.map h) = f → h = g

variable {G}
namespace UniversalArrow
variable {b : B.Obj} (q : UniversalArrow G b)

def desc {a : A.Obj} (f : B.Hom b (G.obj a)) : A.Hom q.vertex a :=
  Classical.choose (q.universal a f)

theorem desc_fac {a : A.Obj} (f : B.Hom b (G.obj a)) :
    B.comp q.unit (G.map (q.desc f)) = f :=
  (Classical.choose_spec (q.universal a f)).1

theorem desc_unique {a : A.Obj} (f : B.Hom b (G.obj a)) (h : A.Hom q.vertex a)
    (hh : B.comp q.unit (G.map h) = f) : h = q.desc f :=
  (Classical.choose_spec (q.universal a f)).2 h hh

theorem hom_bijection (a : A.Obj) :
    (∀ f g : A.Hom q.vertex a, B.comp q.unit (G.map f) =
      B.comp q.unit (G.map g) → f = g) ∧
    (∀ f : B.Hom b (G.obj a), ∃ g : A.Hom q.vertex a,
      B.comp q.unit (G.map g) = f) := by
  constructor
  · intro f g he
    exact (q.desc_unique _ f he).trans (q.desc_unique _ g rfl).symm
  · intro f
    exact ⟨q.desc f, q.desc_fac f⟩
end UniversalArrow

variable (Q : ∀ b, UniversalArrow G b)

def adjointMap {b b' : B.Obj} (f : B.Hom b b') : A.Hom (Q b).vertex (Q b').vertex :=
  (Q b).desc (B.comp f (Q b').unit)

theorem adjointMap_fac {b b' : B.Obj} (f : B.Hom b b') :
    B.comp (Q b).unit (G.map (adjointMap Q f)) = B.comp f (Q b').unit :=
  (Q b).desc_fac _

def leftAdjoint : Functor B A where
  obj b := (Q b).vertex
  map f := adjointMap Q f
  map_id b := by
    symm
    apply (Q b).desc_unique
    rw [G.map_id, B.comp_id, B.id_comp]
  map_comp {b b' b''} f g := by
    symm
    apply (Q b).desc_unique
    change B.comp (Q b).unit (G.map (A.comp (adjointMap Q f) (adjointMap Q g))) =
      B.comp (B.comp f g) (Q b'').unit
    rw [G.map_comp, ← B.assoc, adjointMap_fac, B.assoc, adjointMap_fac, ← B.assoc]

def identityFunctor (C : Cat.{u}) : Functor C C where
  obj a := a
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def adjunctionUnit : NatTrans (identityFunctor B) ((leftAdjoint Q).comp G) where
  app b := (Q b).unit
  natural f := (adjointMap_fac Q f).symm

end Freyd

/- The standard weak-initial-object lemma used by Freyd. The assumptions
   mention an actual equalizing arrow and actual equalizers, not an
   unrestricted internal collection of arbitrary Lean morphisms. -/
section Initial
variable (C : Cat.{u})

def WeakInitial (w : C.Obj) : Prop := ∀ a, Nonempty (C.Hom w a)

def Initial (z : C.Obj) : Prop := ∀ a, ∃ f : C.Hom z a,
  ∀ g : C.Hom z a, g = f

def Monic {a b : C.Obj} (e : C.Hom a b) : Prop :=
  ∀ (x : C.Obj) (f g : C.Hom x a), C.comp f e = C.comp g e → f = g

theorem weak_initial_equalizer_initial {w z : C.Obj}
    (hw : WeakInitial C w) (e : C.Hom z w) (hm : Monic C e)
    (he : ∀ f : C.Hom w w, C.comp e f = e)
    (heq : ∀ (a : C.Obj) (f g : C.Hom z a),
      ∃ q : C.Obj, ∃ k : C.Hom q z, C.comp k f = C.comp k g) :
    Initial C z := by
  obtain ⟨r⟩ := hw z
  have hr : C.comp e r = C.id z := by
    apply hm z
    rw [C.id_comp, C.assoc]
    exact he (C.comp r e)
  have hend (f : C.Hom z z) : f = C.id z := by
    apply hm z
    rw [C.id_comp]
    calc
      C.comp f e = C.comp (C.id z) (C.comp f e) := (C.id_comp _).symm
      _ = C.comp (C.comp e r) (C.comp f e) := by rw [hr]
      _ = C.comp e (C.comp r (C.comp f e)) := C.assoc _ _ _
      _ = e := he _
  intro a
  obtain ⟨f⟩ := hw a
  refine ⟨C.comp e f, ?_⟩
  intro g
  obtain ⟨q,k,hk⟩ := heq a g (C.comp e f)
  obtain ⟨v⟩ := hw q
  let t := C.comp e v
  have ht : C.comp t k = C.id z := hend _
  calc
    g = C.comp (C.id z) g := (C.id_comp _).symm
    _ = C.comp (C.comp t k) g := by rw [ht]
    _ = C.comp t (C.comp k g) := C.assoc _ _ _
    _ = C.comp t (C.comp k (C.comp e f)) := congrArg (C.comp t) hk
    _ = C.comp (C.comp t k) (C.comp e f) := (C.assoc _ _ _).symm
    _ = C.comp e f := by rw [ht, C.id_comp]

end Initial

/- Duality at the decoded layer. No claim that the original code bridge
   for the graded right Kan theorem is already proved. -/
def Cat.op (C : Cat.{u}) : Cat.{u} where
  Obj := C.Obj
  Hom a b := C.Hom b a
  id := C.id
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := (C.assoc h g f).symm

def Functor.op {A B : Cat.{u}} (F : Functor A B) : Functor A.op B.op where
  obj := F.obj
  map f := F.map f
  map_id := F.map_id
  map_comp f g := F.map_comp g f

def NatTrans.op {A B : Cat.{u}} {F G : Functor A B} (α : NatTrans F G) :
    NatTrans G.op F.op where
  app := α.app
  natural f := (α.natural f).symm

end
end MLESTFeferman
