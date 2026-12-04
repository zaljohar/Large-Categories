import MLEST.ShiftCertification

/-! The composition predicate can be evaluated using the two stage
structures and the reservoir assignment b, without the shift j as a
parameter. The final transport proof uses j externally. This is the
bounded-predicate component of the paper construction; it does NOT
prove that the relevant internal sets belong to W₀ or W₋₁. -/
namespace MLEST.CompositionArithmetic
universe u
variable {A B : Type u}

namespace ShiftFrame

def mixedGraph2 (F : ShiftFrame A B) (g : A) (x y : B) : Prop :=
  ∃ p : B, Pair1 F.firstB x y p ∧ p ∈ F.b g

def mixedGraph3 (F : ShiftFrame A B) (g : A) (x y z : B) : Prop :=
  ∃ p : B, Triple1 F.firstB x y z p ∧ p ∈ F.b g

def mixedMapOn (F : ShiftFrame A B) (g d c : A) : Prop :=
  (∀ p : B, p ∈ F.b g → ∃ x y : B, Pair1 F.firstB x y p ∧ x ∈ F.b d ∧ y ∈ F.b c) ∧
  ∀ x : B, x ∈ F.b d → ∃! y : B, y ∈ F.b c ∧ F.mixedGraph2 g x y

def mixedComposable (F : ShiftFrame A B) (d : CatFields A) (g f : B) : Prop :=
  g ∈ F.b d.arrows ∧ f ∈ F.b d.arrows ∧
    ∃ x : B, F.mixedGraph2 d.target f x ∧ F.mixedGraph2 d.source g x

def mixedCatLaws (F : ShiftFrame A B) (d : CatFields A) : Prop :=
  F.mixedMapOn d.source d.arrows d.objects ∧
  F.mixedMapOn d.target d.arrows d.objects ∧
  F.mixedMapOn d.ident d.objects d.arrows ∧
  (∀ p : B, p ∈ F.b d.comp → ∃ g f h : B,
    Triple1 F.firstB g f h p ∧ F.mixedComposable d g f ∧ h ∈ F.b d.arrows) ∧
  (∀ g f : B, F.mixedComposable d g f → ∃! h : B,
    h ∈ F.b d.arrows ∧ F.mixedGraph3 d.comp g f h) ∧
  (∀ g f h x : B, F.mixedGraph3 d.comp g f h →
    (F.mixedGraph2 d.source h x ↔ F.mixedGraph2 d.source f x) ∧
    (F.mixedGraph2 d.target h x ↔ F.mixedGraph2 d.target g x)) ∧
  (∀ x i : B, F.mixedGraph2 d.ident x i →
    F.mixedGraph2 d.source i x ∧ F.mixedGraph2 d.target i x) ∧
  (∀ f x i : B, F.mixedGraph2 d.target f x → F.mixedGraph2 d.ident x i →
    F.mixedGraph3 d.comp i f f) ∧
  (∀ f x i : B, F.mixedGraph2 d.source f x → F.mixedGraph2 d.ident x i →
    F.mixedGraph3 d.comp f i f) ∧
  (∀ k g f u v w z : B,
    F.mixedGraph3 d.comp g f u → F.mixedGraph3 d.comp k g v →
    F.mixedGraph3 d.comp k u w → F.mixedGraph3 d.comp v f z → w = z)

def mixedFunLaws (F : ShiftFrame A B) (d : FunFields A) : Prop :=
  ∃ c e : CatFields A,
    CatRecord F.firstA d.dom c ∧ F.mixedCatLaws c ∧
    CatRecord F.firstA d.cod e ∧ F.mixedCatLaws e ∧
    F.mixedMapOn d.objMap c.objects e.objects ∧
    F.mixedMapOn d.arrMap c.arrows e.arrows ∧
    (∀ f f' x x' : B, F.mixedGraph2 d.arrMap f f' → F.mixedGraph2 d.objMap x x' →
      F.mixedGraph2 c.source f x → F.mixedGraph2 e.source f' x') ∧
    (∀ f f' x x' : B, F.mixedGraph2 d.arrMap f f' → F.mixedGraph2 d.objMap x x' →
      F.mixedGraph2 c.target f x → F.mixedGraph2 e.target f' x') ∧
    (∀ x x' i i' : B, F.mixedGraph2 d.objMap x x' → F.mixedGraph2 c.ident x i →
      F.mixedGraph2 d.arrMap i i' → F.mixedGraph2 e.ident x' i') ∧
    (∀ g f h g' f' h' : B, F.mixedGraph3 c.comp g f h →
      F.mixedGraph2 d.arrMap g g' → F.mixedGraph2 d.arrMap f f' →
      F.mixedGraph2 d.arrMap h h' → F.mixedGraph3 e.comp g' f' h')

def mixedPointwiseComposite (F : ShiftFrame A B) (f g h : A) : Prop :=
  ∀ x z : B, F.mixedGraph2 h x z ↔ ∃ y : B, F.mixedGraph2 f x y ∧ F.mixedGraph2 g y z

def mixedComp (F : ShiftFrame A B) (f g h : A) : Prop :=
  ∃ d e k : FunFields A,
    FunRecord F.firstA f d ∧ F.mixedFunLaws d ∧
    FunRecord F.firstA g e ∧ F.mixedFunLaws e ∧
    FunRecord F.firstA h k ∧ F.mixedFunLaws k ∧ d.cod = e.dom ∧
    k.dom = d.dom ∧ k.cod = e.cod ∧
    F.mixedPointwiseComposite d.objMap e.objMap k.objMap ∧
    F.mixedPointwiseComposite d.arrMap e.arrMap k.arrMap

/-- Notice that neither the defining formula of this set nor the predicates
above refer to j. The parameters actually read are firstA, firstB and b. -/
def mixedTable (F : ShiftFrame A B) : Set A :=
  {z | ∃ f g h : A, Triple1 F.firstA f g h z ∧ F.mixedComp f g h}

-- Explicit quantifier transport including unique existence. These lemmas
-- are specialized to F to keep simplification on the B-side only.
theorem all_labels (F : ShiftFrame A B) (P : B → Prop) :
    (∀ y, P y) ↔ ∀ x : A, P (F.j x) := by
  constructor
  · intro H x; exact H (F.j x)
  · intro H y
    obtain ⟨x,rfl⟩ := F.j.surjective y
    exact H x

theorem ex_labels (F : ShiftFrame A B) (P : B → Prop) :
    (∃ y, P y) ↔ ∃ x : A, P (F.j x) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := F.j.surjective y
    exact ⟨x,hy⟩
  · rintro ⟨x,hx⟩; exact ⟨F.j x,hx⟩

theorem unique_labels (F : ShiftFrame A B) (P : B → Prop) :
    (∃! y, P y) ↔ ∃! x : A, P (F.j x) := by
  constructor
  · rintro ⟨y,hy,hu⟩
    obtain ⟨x,rfl⟩ := F.j.surjective y
    exact ⟨x,hy,fun a ha => F.j.injective (hu (F.j a) ha)⟩
  · rintro ⟨x,hx,hu⟩
    refine ⟨F.j x,hx,?_⟩
    intro y hy
    obtain ⟨a,rfl⟩ := F.j.surjective y
    exact congrArg F.j (hu a hy)

theorem first_pair (F : ShiftFrame A B) (x y p : A) :
    Pair1 F.firstA x y p ↔ Pair1 F.membership x y p := by
  simp only [Pair1, Singleton1, Doubleton1, Rep, F.mem1]

theorem first_triple (F : ShiftFrame A B) (x y z p : A) :
    Triple1 F.firstA x y z p ↔ Triple1 F.membership x y z p := by
  simp only [Triple1, F.first_pair]

theorem mixedGraph2_correct (F : ShiftFrame A B) (g x y : A) :
    F.mixedGraph2 g (F.j x) (F.j y) ↔ Graph2 F.membership g x y :=
  (F.graph2_transport g x y).symm

theorem mixedGraph3_correct (F : ShiftFrame A B) (g x y z : A) :
    F.mixedGraph3 g (F.j x) (F.j y) (F.j z) ↔ Graph3 F.membership g x y z :=
  (F.graph3_transport g x y z).symm

theorem mixedMapOn_correct (F : ShiftFrame A B) (g d c : A) :
    F.mixedMapOn g d c ↔ MapOn F.membership g d c := by
  simp only [mixedMapOn, MapOn, F.all_labels, F.ex_labels, F.unique_labels,
    ← F.mem2, ← F.pair_transport, F.mixedGraph2_correct]

theorem mixedComposable_correct (F : ShiftFrame A B) (d : CatFields A) (g f : A) :
    F.mixedComposable d (F.j g) (F.j f) ↔ Composable F.membership d g f := by
  simp only [mixedComposable, Composable, F.ex_labels, ← F.mem2, F.mixedGraph2_correct]

theorem mixedCatLaws_correct (F : ShiftFrame A B) (d : CatFields A) :
    F.mixedCatLaws d ↔ CatLaws F.membership d := by
  have he (x y : A) : F.j x = F.j y ↔ x = y := ⟨fun h => F.j.injective h,congrArg F.j⟩
  simp only [mixedCatLaws, CatLaws, F.mixedMapOn_correct, F.all_labels, F.ex_labels,
    F.unique_labels, ← F.mem2, ← F.triple_transport, F.mixedComposable_correct,
    F.mixedGraph2_correct, F.mixedGraph3_correct, he]

theorem mixedFunLaws_correct (F : ShiftFrame A B) (d : FunFields A) :
    F.mixedFunLaws d ↔ FunLaws F.membership d := by
  simp only [mixedFunLaws, FunLaws, CatRecord, F.first_pair, F.mixedCatLaws_correct,
    F.mixedMapOn_correct, F.all_labels, F.mixedGraph2_correct, F.mixedGraph3_correct]

theorem mixedPointwiseComposite_correct (F : ShiftFrame A B) (f g h : A) :
    F.mixedPointwiseComposite f g h ↔ PointwiseComposite F.membership f g h := by
  simp only [mixedPointwiseComposite, PointwiseComposite, F.all_labels, F.ex_labels,
    F.mixedGraph2_correct]

theorem mixedComp_correct (F : ShiftFrame A B) (f g h : A) :
    F.mixedComp f g h ↔ Comp2 F.membership f g h := by
  simp only [mixedComp, Comp2, FunRecord, F.first_pair, F.mixedFunLaws_correct,
    F.mixedPointwiseComposite_correct]

theorem mixedTable_correct (F : ShiftFrame A B) (z : A) :
    z ∈ F.mixedTable ↔ ∃ f g h, Triple1 F.membership f g h z ∧ Comp2 F.membership f g h := by
  change (∃ f g h, Triple1 F.firstA f g h z ∧ F.mixedComp f g h) ↔ _
  simp only [F.first_triple, F.mixedComp_correct]

/-- Once internal separation and shifting of the auxiliary set are proved,
its image belongs to the reservoir. No exact-table semantic hypothesis is
required here; only membership of the computed subset in the range. -/
theorem table_from_mixed_range (F : ShiftFrame A B)
    (h : F.j '' F.mixedTable ∈ Set.range F.b) : HasCompositionTable F.membership := by
  apply F.table_from_pullback (F.j '' F.mixedTable) _ h
  intro z
  have hz : F.j z ∈ F.j '' F.mixedTable ↔ z ∈ F.mixedTable := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact F.j.injective he ▸ hw
    · intro hz; exact ⟨z,hz,rfl⟩
  exact hz.trans (F.mixedTable_correct z)

end ShiftFrame
end MLEST.CompositionArithmetic
