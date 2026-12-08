import MLEST.Feferman.Operational.FullSubcategory

/-! Relationalization of one operation symbol of arbitrary represented
arity. Its input-coordinate set I and output coordinate o are disjoint;
J is exactly I extended by o. Constants use an empty I. A tuple on J is
the graph of the operation precisely when the input determines a unique
output. This file proves the forward homomorphism law for such a symbol.
The converse and simultaneous arbitrary finite-signature translation
are deliberately not claimed here. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def OutputAt (m : Membership A) (X R s I J o p y : A) : Prop :=
  m 2 y X ∧ ∃ q, MapOn m q J X ∧ Graph2 m R s q ∧ Graph2 m q o y ∧
    ∀ i x, Graph2 m p i x → Graph2 m q i x

def FunctionalSymbol (m : Membership A) (X R s I J o : A) : Prop :=
  ∀ p, MapOn m p I X → ∃! y, OutputAt m X R s I J o p y

def OutputCoordinates (m : Membership A) (I J o : A) : Prop :=
  ¬ m 2 o I ∧ ∀ i, m 2 i J ↔ m 2 i I ∨ i=o

-- The complete graph of an operation symbol can be selected by a finite
-- formula, not by a metatheoretic predicate oracle.
theorem functional_objects_rep (U : GraphModel m) (sig s I J o : A) :
    ∃ V, Rep m 3 V (fun a => ∃ X R, Pair1 m X R a ∧ RelValid m sig X R ∧
      FunctionalSymbol m X R s I J o) := by
  apply graph_comprehend U.core (by decide)
  fo_def

-- If f preserves the relational table, applying f after the operation
-- has the same value as applying the operation after transporting inputs.
theorem functional_symbol_hom (U : GraphModel m) {sig X R Y T f s I J o p p' y y' : A}
    (F : MapOn m f X Y) (P : RelPreserves m sig X R Y T f)
    (Hsig : Graph2 m sig s J) (hp : MapOn m p I X) (hp' : MapOn m p' I Y)
    (E : PointwiseComposite m p f p') (HY : FunctionalSymbol m Y T s I J o)
    (hy : OutputAt m X R s I J o p y) (hf : Graph2 m f y y') :
    OutputAt m Y T s I J o p' y' ∧
    ∀ z, OutputAt m Y T s I J o p' z → z=y' := by
  obtain ⟨_,q,hq,hR,ho,hres⟩ := hy
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  let q' := composite sep U.finite (a := ⟨J⟩) (b := ⟨X⟩) (c := ⟨Y⟩) ⟨q,hq⟩ ⟨f,F⟩
  have C : PointwiseComposite m q f q'.val := composite_graph sep U.finite ⟨q,hq⟩ ⟨f,F⟩
  have ht := P s J q q'.val Hsig hq q'.property hR C
  have H : OutputAt m Y T s I J o p' y' := by
    refine ⟨(graph_endpoints F hf).2,q'.val,q'.property,ht,(C o y').mpr ⟨y,ho,hf⟩,?_⟩
    intro i z hz
    obtain ⟨x,hx,hxz⟩ := (E i z).mp hz
    exact (C i z).mpr ⟨x,hres i x hx,hxz⟩
  obtain ⟨z,_,huniq⟩ := HY p' hp'
  exact ⟨H,fun w hw => (huniq w hw).trans (huniq y' H).symm⟩

-- At a fixed grade the category of relational structures satisfying the
-- single functional-symbol condition is a represented full subcategory.
theorem category_with_functional_symbol (U : GraphModel m) (sig s I J o : A)
    (H : SignatureAtTwo m sig) :
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun a => ∃ X R, Pair1 m X R a ∧ RelValid m sig X R ∧
        FunctionalSymbol m X R s I J o) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ RelMor m sig x y f ∧
        (∃ X R, Pair1 m X R x ∧ RelValid m sig X R ∧ FunctionalSymbol m X R s I J o) ∧
        (∃ X R, Pair1 m X R y ∧ RelValid m sig X R ∧ FunctionalSymbol m X R s I J o)) := by
  let P := fun a => ∃ X R, Pair1 m X R a ∧ RelValid m sig X R ∧ FunctionalSymbol m X R s I J o
  have hP : DefAt m 3 P := by unfold P; fo_def
  obtain ⟨p,hp,he⟩ := hP
  obtain ⟨a,d,hd,L,O,M⟩ := relational_models_of_formula U sig H p hp
  have valid (x : A) : P x → RelObject m sig x := by
    rintro ⟨X,R,hX,hR,_⟩
    exact ⟨X,R,hX,hR⟩
  refine ⟨a,d,hd,L,?_,?_⟩
  · intro x
    exact (O x).trans ⟨fun h => (he x).mp h.2,fun h => ⟨valid x h,(he x).mpr h⟩⟩
  · intro x y f
    exact (M x y f).trans (and_congr Iff.rfl (and_congr (he x) (he y)))

end MLEST.Feferman.Operational
