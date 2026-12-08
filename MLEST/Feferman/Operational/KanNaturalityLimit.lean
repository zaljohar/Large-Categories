import MLEST.Feferman.Operational.KanNaturality

/-! Maps of the external directed limits, with exact represented stage
behaviour. No internal collection of infinitely many membership symbols
or selection of an arbitrary external graph is asserted. -/
namespace MLESTFeferman
universe u v w z j k
variable {X : Nat → Type u} {Y : Type v} {X' : Nat → Type w} {Y' : Type z}
variable {X'' : Nat → Type j} {Y'' : Type k}

noncomputable def GradedSystem.mapRead (D : GradedSystem X Y) (E : GradedSystem X' Y')
    (f : Y → Y') (x : D.DirectLimit) : E.DirectLimit :=
  Classical.choose (E.desc_surjective (f (D.desc x)))

theorem GradedSystem.desc_mapRead (D : GradedSystem X Y) (E : GradedSystem X' Y')
    (f : Y → Y') (x : D.DirectLimit) : E.desc (D.mapRead E f x) = f (D.desc x) :=
  Classical.choose_spec (E.desc_surjective (f (D.desc x)))

theorem GradedSystem.mapRead_stage (D : GradedSystem X Y) (E : GradedSystem X' Y')
    (f : Y → Y') (r s : Nat) (x : X r) (y : X' s)
    (h : E.read s y = f (D.read r x)) :
    D.mapRead E f (Quotient.mk D.eventualSetoid ⟨r,x⟩) = Quotient.mk E.eventualSetoid ⟨s,y⟩ := by
  apply E.desc_injective
  exact (D.desc_mapRead E f (Quotient.mk D.eventualSetoid ⟨r,x⟩)).trans h.symm

theorem GradedSystem.mapRead_unique (D : GradedSystem X Y) (E : GradedSystem X' Y')
    (f : Y → Y') (g : D.DirectLimit → E.DirectLimit)
    (h : ∀ x, E.desc (g x) = f (D.desc x)) : g = D.mapRead E f := by
  funext x
  apply E.desc_injective
  rw [D.desc_mapRead E]
  exact h x

theorem GradedSystem.mapRead_id (D : GradedSystem X Y) : D.mapRead D id = id := by
  funext x
  apply D.desc_injective
  rw [D.desc_mapRead D] <;> rfl

theorem GradedSystem.mapRead_comp (D : GradedSystem X Y) (E : GradedSystem X' Y')
    (G : GradedSystem X'' Y'') (f : Y → Y') (g : Y' → Y'') :
    (E.mapRead G g) ∘ (D.mapRead E f) = D.mapRead G (g ∘ f) := by
  funext x
  apply G.desc_injective
  change G.desc (E.mapRead G g (D.mapRead E f x)) = G.desc (D.mapRead G (g ∘ f) x)
  rw [E.desc_mapRead G,D.desc_mapRead E,D.desc_mapRead G] <;> rfl

end MLESTFeferman

namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F F' : FunFields A}

-- Naturality in the target H is induced by actual postcomposition at
-- every stage. The displayed unit equation specifies the map uniquely.
theorem kan_post_direct (U : GraphModel m) {base t t' : Nat} (hb : 2 ≤ base)
    (ht : 2 ≤ t) (ht' : 2 ≤ t') (LS : CatLaws m S) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) {o h o' h' : A}
    (H : FunGrade m B C t o h) (H' : FunGrade m B C t' o' h')
    {q : Nat → A} (Q : ∀ r, base ≤ r → ValidSelection m S B C K F r (q r))
    {T : BinaryRel A} (Tfin : FiniteBinary m T)
    (TN : NatRead m B C (Bin m t o) (Bin m t h) (Bin m t' o') (Bin m t' h') T) :
    let D := directed_kan_system U hb ht LB LC HK HF H Q
    let E := directed_kan_system U hb ht' LB LC HK HF H' Q
    ∃ g : D.DirectLimit → E.DirectLimit,
      (∀ x, (E.desc (g x)).1 = VerticalRead m C (D.desc x).1 (WhiskerRead (Graph2 m K.objMap) T)) ∧
      (∀ i (x : StageValue m B C (base+i) t (q (base+i)) o h),
        ∃ y : StageValue m B C (base+i) t' (q (base+i)) o' h',
          y.1 = VerticalRead m C x.1 T ∧
          g (Quotient.mk D.eventualSetoid ⟨i,x⟩) = Quotient.mk E.eventualSetoid ⟨i,y⟩) := by
  classical
  let D := directed_kan_system U hb ht LB LC HK HF H Q
  let E := directed_kan_system U hb ht' LB LC HK HF H' Q
  let f : {P : BinaryRel A // RepresentedAlong m S B C K F t o h P} →
      {P : BinaryRel A // RepresentedAlong m S B C K F t' o' h' P} := fun x =>
    ⟨VerticalRead m C x.1 (WhiskerRead (Graph2 m K.objMap) T),
      postcompose_along U ht ht' LS LB LC HK HF H H' x.2 Tfin TN⟩
  change ∃ g : D.DirectLimit → E.DirectLimit, _
  refine ⟨D.mapRead E f,?_,?_⟩
  · intro x
    exact congrArg Subtype.val (D.desc_mapRead E f x)
  · intro i x
    let y : StageValue m B C (base+i) t' (q (base+i)) o' h' :=
      ⟨VerticalRead m C x.1 T,postcompose_stage U (by omega) LB LC (Q _ (by omega)) H H' x.2 Tfin TN⟩
    refine ⟨y,rfl,D.mapRead_stage E f i i x y ?_⟩
    apply Subtype.ext
    exact read_postcompose_eq LC HK (Q _ (by omega)) H x.2 TN

-- Naturality in F is contravariant. One stage of the F'-extension
-- induces a stage of the F-extension, which may require further raising.
-- The factor theorem provides that stage with its genuine code witness.
theorem kan_pre_direct (U : GraphModel m) {base base' t : Nat} (hb : 2 ≤ base)
    (hb' : 2 ≤ base') (ht : 2 ≤ t) (LS : CatLaws m S) (LB : CatLaws m B) (LC : CatLaws m C)
    (HK : FunOn m S B K) (HF : FunOn m S C F) (HF' : FunOn m S C F')
    {o h : A} (H : FunGrade m B C t o h) {q q' : Nat → A}
    (Q : ∀ r, base ≤ r → ValidSelection m S B C K F r (q r))
    (Q' : ∀ r, base' ≤ r → ValidSelection m S B C K F' r (q' r))
    {T : BinaryRel A} (Tfin : FiniteBinary m T)
    (TN : NatRead m S C (Graph2 m F.objMap) (Graph2 m F.arrMap)
      (Graph2 m F'.objMap) (Graph2 m F'.arrMap) T) :
    let D := directed_kan_system U hb' ht LB LC HK HF' H Q'
    let E := directed_kan_system U hb ht LB LC HK HF H Q
    ∃ g : D.DirectLimit → E.DirectLimit,
      (∀ x, (E.desc (g x)).1 = VerticalRead m C T (D.desc x).1) ∧
      (∀ i (x : StageValue m B C (base'+i) t (q' (base'+i)) o h),
        ∃ (j : Nat) (y : StageValue m B C (base+j) t (q (base+j)) o h),
          (E.read j y).1 = VerticalRead m C T (D.read i x).1 ∧
          g (Quotient.mk D.eventualSetoid ⟨i,x⟩) = Quotient.mk E.eventualSetoid ⟨j,y⟩) := by
  classical
  let D := directed_kan_system U hb' ht LB LC HK HF' H Q'
  let E := directed_kan_system U hb ht LB LC HK HF H Q
  let f : {P : BinaryRel A // RepresentedAlong m S B C K F' t o h P} →
      {P : BinaryRel A // RepresentedAlong m S B C K F t o h P} := fun x =>
    ⟨VerticalRead m C T x.1,precompose_along U ht LS LB LC HK HF HF' H x.2 Tfin TN⟩
  change ∃ g : D.DirectLimit → E.DirectLimit, _
  refine ⟨D.mapRead E f,?_,?_⟩
  · intro x
    exact congrArg Subtype.val (D.desc_mapRead E f x)
  · intro i x
    obtain ⟨j,y,hy⟩ := E.factor (f (D.read i x))
    exact ⟨j,y,congrArg Subtype.val hy,D.mapRead_stage E f i j x y hy⟩

end MLEST.Feferman.Operational
