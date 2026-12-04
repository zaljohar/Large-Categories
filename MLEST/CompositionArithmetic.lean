import MLEST.Specification

/-! New endpoint specification (not part of the original frozen target).
    All graph fields are read at membership 2; records use membership 1.
    The arithmetic schema is reified, not a quantification over arbitrary
    external predicates. This file is a draft pending Lean elaboration. -/
namespace MLEST.CompositionArithmetic

universe u v
variable {A : Type u}

/-- A second-container position is permitted only for a literal parameter. -/
def FixedContainerFormula : Formula A → Prop
  | .eq _ _ => True
  | .mem i _ t => i = 1 ∨ (i = 2 ∧ (match t with
      | .par _ => True
      | .var _ => False))
  | .neg p => FixedContainerFormula p
  | .conj p q | .disj p q | .impl p q | .iff p q =>
      FixedContainerFormula p ∧ FixedContainerFormula q
  | .all _ p | .ex _ p => FixedContainerFormula p

def FixedContainerComp (m : Membership A) : Prop :=
  ∀ p : Formula A, FixedContainerFormula p → ∃ a, Rep m 2 a (p.sat m)

def Singleton1 (m : Membership A) (x s : A) : Prop :=
  Rep m 1 s (fun z => z = x)

def Doubleton1 (m : Membership A) (x y s : A) : Prop :=
  Rep m 1 s (fun z => z = x ∨ z = y)

def Pair1 (m : Membership A) (x y p : A) : Prop :=
  ∃ s t, Singleton1 m x s ∧ Doubleton1 m x y t ∧ Doubleton1 m s t p

def Triple1 (m : Membership A) (x y z p : A) : Prop :=
  ∃ q, Pair1 m y z q ∧ Pair1 m x q p

def Graph2 (m : Membership A) (g x y : A) : Prop :=
  ∃ p, Pair1 m x y p ∧ m 2 p g

def Graph3 (m : Membership A) (g x y z : A) : Prop :=
  ∃ p, Triple1 m x y z p ∧ m 2 p g

/-- Exact graphs: no junk members, no outputs outside the indicated codomain. -/
def MapOn (m : Membership A) (g d c : A) : Prop :=
  (∀ p, m 2 p g → ∃ x y, Pair1 m x y p ∧ m 2 x d ∧ m 2 y c) ∧
  ∀ x, m 2 x d → ∃! y, m 2 y c ∧ Graph2 m g x y

structure CatFields (A : Type u) where
  objects : A
  arrows : A
  source : A
  target : A
  ident : A
  comp : A

def CatRecord (m : Membership A) (a : A) (d : CatFields A) : Prop :=
  ∃ p q r s,
    Pair1 m d.ident d.comp s ∧ Pair1 m d.target s r ∧
    Pair1 m d.source r q ∧ Pair1 m d.arrows q p ∧ Pair1 m d.objects p a

def Composable (m : Membership A) (d : CatFields A) (g f : A) : Prop :=
  m 2 g d.arrows ∧ m 2 f d.arrows ∧
    ∃ x, Graph2 m d.target f x ∧ Graph2 m d.source g x

def CatLaws (m : Membership A) (d : CatFields A) : Prop :=
  MapOn m d.source d.arrows d.objects ∧
  MapOn m d.target d.arrows d.objects ∧
  MapOn m d.ident d.objects d.arrows ∧
  (∀ p, m 2 p d.comp → ∃ g f h,
    Triple1 m g f h p ∧ Composable m d g f ∧ m 2 h d.arrows) ∧
  (∀ g f, Composable m d g f → ∃! h, m 2 h d.arrows ∧ Graph3 m d.comp g f h) ∧
  (∀ g f h x, Graph3 m d.comp g f h →
    (Graph2 m d.source h x ↔ Graph2 m d.source f x) ∧
    (Graph2 m d.target h x ↔ Graph2 m d.target g x)) ∧
  (∀ x i, Graph2 m d.ident x i →
    Graph2 m d.source i x ∧ Graph2 m d.target i x) ∧
  (∀ f x i, Graph2 m d.target f x → Graph2 m d.ident x i → Graph3 m d.comp i f f) ∧
  (∀ f x i, Graph2 m d.source f x → Graph2 m d.ident x i → Graph3 m d.comp f i f) ∧
  (∀ k g f u v w z,
    Graph3 m d.comp g f u → Graph3 m d.comp k g v →
    Graph3 m d.comp k u w → Graph3 m d.comp v f z → w = z)

def Category2 (m : Membership A) (a : A) : Prop :=
  ∃ d : CatFields A, CatRecord m a d ∧ CatLaws m d

structure FunFields (A : Type u) where
  dom : A
  cod : A
  objMap : A
  arrMap : A

def FunRecord (m : Membership A) (f : A) (d : FunFields A) : Prop :=
  ∃ p q, Pair1 m d.objMap d.arrMap q ∧ Pair1 m d.cod q p ∧ Pair1 m d.dom p f

def FunLaws (m : Membership A) (d : FunFields A) : Prop :=
  ∃ c e : CatFields A,
    CatRecord m d.dom c ∧ CatLaws m c ∧
    CatRecord m d.cod e ∧ CatLaws m e ∧
    MapOn m d.objMap c.objects e.objects ∧
    MapOn m d.arrMap c.arrows e.arrows ∧
    (∀ f f' x x', Graph2 m d.arrMap f f' → Graph2 m d.objMap x x' →
      Graph2 m c.source f x → Graph2 m e.source f' x') ∧
    (∀ f f' x x', Graph2 m d.arrMap f f' → Graph2 m d.objMap x x' →
      Graph2 m c.target f x → Graph2 m e.target f' x') ∧
    (∀ x x' i i', Graph2 m d.objMap x x' → Graph2 m c.ident x i →
      Graph2 m d.arrMap i i' → Graph2 m e.ident x' i') ∧
    (∀ g f h g' f' h', Graph3 m c.comp g f h →
      Graph2 m d.arrMap g g' → Graph2 m d.arrMap f f' →
      Graph2 m d.arrMap h h' → Graph3 m e.comp g' f' h')

def Functor2 (m : Membership A) (f : A) : Prop :=
  ∃ d : FunFields A, FunRecord m f d ∧ FunLaws m d

def PointwiseComposite (m : Membership A) (f g h : A) : Prop :=
  ∀ x z, Graph2 m h x z ↔ ∃ y, Graph2 m f x y ∧ Graph2 m g y z

def Comp2 (m : Membership A) (f g h : A) : Prop :=
  ∃ d e k : FunFields A,
    FunRecord m f d ∧ FunLaws m d ∧ FunRecord m g e ∧ FunLaws m e ∧
    FunRecord m h k ∧ FunLaws m k ∧ d.cod = e.dom ∧
    k.dom = d.dom ∧ k.cod = e.cod ∧
    PointwiseComposite m d.objMap e.objMap k.objMap ∧
    PointwiseComposite m d.arrMap e.arrMap k.arrMap

def ExactTable (m : Membership A) (Γ : A) : Prop :=
  ∀ z, m 2 z Γ ↔ ∃ f g h, Triple1 m f g h z ∧ Comp2 m f g h

def HasCompositionTable (m : Membership A) : Prop := ∃ Γ, ExactTable m Γ

/-! A separate reified two-sorted arithmetic language. Bound number and set
    names are overwritten independently. Comprehension has arbitrary
    number/set parameters; it does not assert arbitrary external subsets. -/
inductive ArithTerm where
  | var : Nat → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm

inductive ArithFormula where
  | eq : ArithTerm → ArithTerm → ArithFormula
  | mem : ArithTerm → Nat → ArithFormula
  | neg : ArithFormula → ArithFormula
  | conj : ArithFormula → ArithFormula → ArithFormula
  | allNum : Nat → ArithFormula → ArithFormula
  | allSet : Nat → ArithFormula → ArithFormula

structure ArithModel (N : Type u) (S : Type v) where
  zero : N
  succ : N → N
  add : N → N → N
  mul : N → N → N
  mem : N → S → Prop

variable {N : Type u} {S : Type v}

def ArithTerm.eval (M : ArithModel N S) (v : Nat → N) : ArithTerm → N
  | .var n => v n
  | .zero => M.zero
  | .succ t => M.succ (t.eval M v)
  | .add t s => M.add (t.eval M v) (s.eval M v)
  | .mul t s => M.mul (t.eval M v) (s.eval M v)

def ArithFormula.eval (M : ArithModel N S) (v : Nat → N) (w : Nat → S) :
    ArithFormula → Prop
  | .eq t s => t.eval M v = s.eval M v
  | .mem t i => M.mem (t.eval M v) (w i)
  | .neg p => ¬ p.eval M v w
  | .conj p q => p.eval M v w ∧ q.eval M v w
  | .allNum i p => ∀ n, p.eval M (put v i n) w
  | .allSet i p => ∀ s, p.eval M v (put w i s)

def ArithBase (M : ArithModel N S) : Prop :=
  (∀ n, M.succ n ≠ M.zero) ∧ Function.Injective M.succ ∧
  (∀ n, n = M.zero ∨ ∃ k, M.succ k = n) ∧
  (∀ n, M.add n M.zero = n) ∧
  (∀ n k, M.add n (M.succ k) = M.succ (M.add n k)) ∧
  (∀ n, M.mul n M.zero = M.zero) ∧
  (∀ n k, M.mul n (M.succ k) = M.add (M.mul n k) n)

def Z2Comp (M : ArithModel N S) : Prop :=
  ∀ (p : ArithFormula) (v : Nat → N) (w : Nat → S),
    ∃ s, ∀ n, M.mem n s ↔ p.eval M (put v 0 n) w

def Z2Ind (M : ArithModel N S) : Prop :=
  ∀ (p : ArithFormula) (v : Nat → N) (w : Nat → S),
    p.eval M (put v 0 M.zero) w →
    (∀ n, p.eval M (put v 0 n) w → p.eval M (put v 0 (M.succ n)) w) →
    ∀ n, p.eval M (put v 0 n) w

def Z2 (M : ArithModel N S) : Prop :=
  Nonempty S ∧ ArithBase M ∧
  (∀ s t, (∀ n, M.mem n s ↔ M.mem n t) → s = t) ∧
  Z2Comp M ∧ Z2Ind M

def NumSort (m : Membership A) (n : A) := {x : A // m 2 x n}
def SetSort (m : Membership A) (n : A) := {a : A // Sub m 2 a n}

/-- All arithmetic operations must be witnessed by second-level graphs;
    the set sort consists of ALL second-level subsets of the number code. -/
structure InternalArithmetic (m : Membership A) where
  numbers : A
  zero : NumSort m numbers
  succ : NumSort m numbers → NumSort m numbers
  add : NumSort m numbers → NumSort m numbers → NumSort m numbers
  mul : NumSort m numbers → NumSort m numbers → NumSort m numbers
  succCode : A
  addCode : A
  mulCode : A
  naturalLabels : ∀ x : NumSort m numbers, NatObj m x.val
  succExact : ∀ x y : A, Graph2 m succCode x y ↔
    ∃ a : NumSort m numbers, a.val = x ∧ (succ a).val = y
  addExact : ∀ x y z : A, Graph3 m addCode x y z ↔
    ∃ a b : NumSort m numbers, a.val = x ∧ b.val = y ∧ (add a b).val = z
  mulExact : ∀ x y z : A, Graph3 m mulCode x y z ↔
    ∃ a b : NumSort m numbers, a.val = x ∧ b.val = y ∧ (mul a b).val = z
  zeroFirst : Zero m zero.val
  succFirst : ∀ x, Succ m x.val (succ x).val
  succNoJunk : ∀ p, m 2 p succCode → ∃ x y, Pair1 m x y p
  addNoJunk : ∀ p, m 2 p addCode → ∃ x y z, Triple1 m x y z p
  mulNoJunk : ∀ p, m 2 p mulCode → ∃ x y z, Triple1 m x y z p

def InternalArithmetic.asModel {m : Membership A} (C : InternalArithmetic m) :
    ArithModel (NumSort m C.numbers) (SetSort m C.numbers) where
  zero := C.zero
  succ := C.succ
  add := C.add
  mul := C.mul
  mem n s := m 2 n.val s.val

def HasZ2 (m : Membership A) : Prop :=
  ∃ C : InternalArithmetic m, Z2 C.asModel

/-- Every finite list of elements has a first-membership representative. -/
def FirstFiniteSets (m : Membership A) : Prop :=
  ∀ l : List A, ∃ a, Rep m 1 a (fun x => x ∈ l)

def FirstPowersets (m : Membership A) : Prop :=
  ∀ a, ∃ p, Rep m 1 p (fun x => Sub m 1 x a)

/-! First-language graph arithmetic on the FULL NatObj domain. -/
def FirstGraph2 (m : Membership A) (g x y : A) : Prop :=
  ∃ p, Pair1 m x y p ∧ m 1 p g

def FirstBijection (m : Membership A) (g : A) (P Q : A → Prop) : Prop :=
  (∀ p, m 1 p g → ∃ x y, Pair1 m x y p ∧ P x ∧ Q y) ∧
  (∀ x, P x → ∃! y, Q y ∧ FirstGraph2 m g x y) ∧
  (∀ y, Q y → ∃! x, P x ∧ FirstGraph2 m g x y)

def FirstSum (m : Membership A) (a b c : A) : Prop :=
  ∃ z o g, Zero m z ∧ Succ m z o ∧ FirstBijection m g (fun x => m 1 x c)
    (fun t => (∃ x, m 1 x a ∧ Pair1 m z x t) ∨
              (∃ y, m 1 y b ∧ Pair1 m o y t))

def FirstProduct (m : Membership A) (a b c : A) : Prop :=
  ∃ g, FirstBijection m g (fun x => m 1 x c)
    (fun t => ∃ x y, m 1 x a ∧ m 1 y b ∧ Pair1 m x y t)

def FirstNumSort (m : Membership A) := {x : A // NatObj m x}

structure FirstArithmetic (m : Membership A) where
  zero : FirstNumSort m
  succ : FirstNumSort m → FirstNumSort m
  add : FirstNumSort m → FirstNumSort m → FirstNumSort m
  mul : FirstNumSort m → FirstNumSort m → FirstNumSort m
  zeroExact : Zero m zero.val
  succExact : ∀ a b, Succ m a.val b.val ↔ succ a = b
  addExact : ∀ a b c, FirstSum m a.val b.val c.val ↔ add a b = c
  mulExact : ∀ a b c, FirstProduct m a.val b.val c.val ↔ mul a b = c

/-- A dummy one-element set sort is used only to reuse the formula evaluator.
    Its membership is constantly false; number-language PA is not Z₂. -/
def FirstArithmetic.asModel {m : Membership A} (C : FirstArithmetic m) :
    ArithModel (FirstNumSort m) Unit where
  zero := C.zero
  succ := C.succ
  add := C.add
  mul := C.mul
  mem _ _ := False

def HasFirstPA (m : Membership A) : Prop :=
  ∃ C : FirstArithmetic m, ArithBase C.asModel ∧ Z2Ind C.asModel

/-- New semantic target, separate from MLEST.ModelExists. -/
def ExpandedTheory (m : Membership A) : Prop :=
  Theory m ∧ FirstFiniteSets m ∧ FirstPowersets m ∧
  FixedContainerComp m ∧ HasCompositionTable m ∧ HasFirstPA m ∧ HasZ2 m

def ExpandedModelExists : Prop :=
  ∃ (A : Type) (_ : Nonempty A) (m : Membership A), ExpandedTheory m

end MLEST.CompositionArithmetic
