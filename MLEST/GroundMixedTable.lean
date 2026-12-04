import MLEST.MixedTable

/-! The actual ground table definition has NO shift-equivalence field.
It can be formed from any two carriers and an incoming assignment.
The existing mixedTable on a ShiftFrame is definitionally the same set. -/
namespace MLEST.CompositionArithmetic
universe u
variable {A B : Type u}

structure StageTableData (A B : Type u) where
  firstA : Membership A
  firstB : Membership B
  b : A → Set B

namespace StageTableData

def mixedGraph2 (F : StageTableData A B) (g : A) (x y : B) : Prop :=
  ∃ p : B, Pair1 F.firstB x y p ∧ p ∈ F.b g

def mixedGraph3 (F : StageTableData A B) (g : A) (x y z : B) : Prop :=
  ∃ p : B, Triple1 F.firstB x y z p ∧ p ∈ F.b g

def mixedMapOn (F : StageTableData A B) (g d c : A) : Prop :=
  (∀ p : B, p ∈ F.b g → ∃ x y : B, Pair1 F.firstB x y p ∧ x ∈ F.b d ∧ y ∈ F.b c) ∧
  ∀ x : B, x ∈ F.b d → ∃! y : B, y ∈ F.b c ∧ F.mixedGraph2 g x y

def mixedComposable (F : StageTableData A B) (d : CatFields A) (g f : B) : Prop :=
  g ∈ F.b d.arrows ∧ f ∈ F.b d.arrows ∧
    ∃ x : B, F.mixedGraph2 d.target f x ∧ F.mixedGraph2 d.source g x

def mixedCatLaws (F : StageTableData A B) (d : CatFields A) : Prop :=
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

def mixedFunLaws (F : StageTableData A B) (d : FunFields A) : Prop :=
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

def mixedPointwiseComposite (F : StageTableData A B) (f g h : A) : Prop :=
  ∀ x z : B, F.mixedGraph2 h x z ↔ ∃ y : B, F.mixedGraph2 f x y ∧ F.mixedGraph2 g y z

def mixedComp (F : StageTableData A B) (f g h : A) : Prop :=
  ∃ d e k : FunFields A,
    FunRecord F.firstA f d ∧ F.mixedFunLaws d ∧
    FunRecord F.firstA g e ∧ F.mixedFunLaws e ∧
    FunRecord F.firstA h k ∧ F.mixedFunLaws k ∧ d.cod = e.dom ∧
    k.dom = d.dom ∧ k.cod = e.cod ∧
    F.mixedPointwiseComposite d.objMap e.objMap k.objMap ∧
    F.mixedPointwiseComposite d.arrMap e.arrMap k.arrMap

/-- Notice that neither the defining formula of this set nor the predicates
above refer to j. The parameters actually read are firstA, firstB and b. -/
def mixedTable (F : StageTableData A B) : Set A :=
  {z | ∃ f g h : A, Triple1 F.firstA f g h z ∧ F.mixedComp f g h}


end StageTableData

def ShiftFrame.toStageTableData (F : ShiftFrame A B) : StageTableData A B :=
  ⟨F.firstA,F.firstB,F.b⟩

theorem ShiftFrame.groundTable_eq (F : ShiftFrame A B) :
    F.toStageTableData.mixedTable = F.mixedTable := rfl

end MLEST.CompositionArithmetic
