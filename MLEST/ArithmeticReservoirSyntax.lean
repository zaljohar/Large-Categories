import MLEST.ArithmeticRelationalSyntax
import MLEST.GroundArithmeticSeeds

/-! First-order interpretation of relational arithmetic in the two-sorted
reservoir language. All lexical binders use fresh sum names, including the
binders used to decode graph tuples. No satisfaction predicate is added. -/
noncomputable section
namespace MLEST.Reference.ArithmeticReservoir
open FirstOrder FirstOrder.Language
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational

abbrev old {α : Type} : α → α ⊕ Unit := Sum.inl
abbrev fresh {α : Type} : α ⊕ Unit := Sum.inr ()
abbrev extend {α Y : Type} (w : α → Y) (y : Y) : α ⊕ Unit → Y := Sum.elim w (fun _ => y)

def allOne {α : Type} (p : L.Formula (α ⊕ Unit)) : L.Formula α := Formula.iAlls Unit p
def exOne {α : Type} (p : L.Formula (α ⊕ Unit)) : L.Formula α := Formula.iExs Unit p

@[simp] theorem allOne_realize {α Y : Type} [L.Structure Y] (p : L.Formula (α ⊕ Unit)) (w : α → Y) :
    (allOne p).Realize w ↔ ∀ y, p.Realize (extend w y) := by
  rw [allOne,Formula.realize_iAlls]
  constructor
  · intro h y; exact h (fun _ => y)
  · intro h v
    have he : v = fun _ => v () := by funext i; cases i; rfl
    rw [he]; exact h (v ())

@[simp] theorem exOne_realize {α Y : Type} [L.Structure Y] (p : L.Formula (α ⊕ Unit)) (w : α → Y) :
    (exOne p).Realize w ↔ ∃ y, p.Realize (extend w y) := by
  rw [exOne,Formula.realize_iExs]
  constructor
  · rintro ⟨v,h⟩
    have he : v = fun _ => v () := by funext i; cases i; rfl
    exact ⟨v (),he ▸ h⟩
  · rintro ⟨y,h⟩; exact ⟨fun _ => y,h⟩

-- Relation 3 distinguishes the label sort from the reservoir-code sort.
def labelQ {α : Type} (x : α) : L.Formula α := atomMem 3 x x
def numberQ {α : Type} (n x : α) : L.Formula α := labelQ x ⊓ atomMem 2 x n
def subsetQ {α : Type} (n s : α) : L.Formula α :=
  (labelQ s).not ⊓ allOne ((labelQ fresh ⊓ atomMem 2 fresh (old s)).imp (atomMem 2 fresh (old n)))

def singletonQ {α : Type} (x s : α) : L.Formula α :=
  allOne ((labelQ fresh).imp ((atomMem 1 fresh (old s)).iff (atomEq fresh (old x))))
def doubletonQ {α : Type} (x y s : α) : L.Formula α :=
  allOne ((labelQ fresh).imp ((atomMem 1 fresh (old s)).iff (atomEq fresh (old x) ⊔ atomEq fresh (old y))))
def pairQ {α : Type} (x y p : α) : L.Formula α :=
  exOne (labelQ fresh ⊓ (singletonQ (old x) fresh ⊓
    exOne (labelQ fresh ⊓ (doubletonQ (old (old x)) (old (old y)) fresh ⊓
      doubletonQ (old fresh) fresh (old (old p))))))
def tripleQ {α : Type} (x y z p : α) : L.Formula α :=
  exOne (labelQ fresh ⊓ (pairQ (old y) (old z) fresh ⊓ pairQ (old x) fresh (old p)))
def graph2Q {α : Type} (g x y : α) : L.Formula α :=
  exOne (labelQ fresh ⊓ (pairQ (old x) (old y) fresh ⊓ atomMem 2 fresh (old g)))
def graph3Q {α : Type} (g x y z : α) : L.Formula α :=
  exOne (labelQ fresh ⊓ (tripleQ (old x) (old y) (old z) fresh ⊓ atomMem 2 fresh (old g)))

-- c(0)=number domain, c(1)=zero, c(2..4)=operation graphs.
def compile (p : RelFormula) : (α : Type) → (Fin 5 → α) → (Nat → α) → (Nat → α) → L.Formula α :=
  match p with
  | .eq i j => fun _ _ n _ => atomEq (n i) (n j)
  | .zero i => fun _ c n _ => atomEq (c 1) (n i)
  | .succ i j => fun _ c n _ => graph2Q (c 2) (n i) (n j)
  | .add i j k => fun _ c n _ => graph3Q (c 3) (n i) (n j) (n k)
  | .mul i j k => fun _ c n _ => graph3Q (c 4) (n i) (n j) (n k)
  | .mem i j => fun _ _ n s => atomMem 2 (n i) (s j)
  | .neg q => fun α c n s => (compile q α c n s).not
  | .conj q r => fun α c n s => compile q α c n s ⊓ compile r α c n s
  | .allNum q => fun _ c n s => allOne ((numberQ (old (c 0)) fresh).imp
      (compile q _ (old ∘ c) (push fresh (old ∘ n)) (old ∘ s)))
  | .exNum q => fun _ c n s => exOne (numberQ (old (c 0)) fresh ⊓
      compile q _ (old ∘ c) (push fresh (old ∘ n)) (old ∘ s))
  | .allSet q => fun _ c n s => allOne ((subsetQ (old (c 0)) fresh).imp
      (compile q _ (old ∘ c) (old ∘ n) (push fresh (old ∘ s))))
  | .exSet q => fun _ c n s => exOne (subsetQ (old (c 0)) fresh ⊓
      compile q _ (old ∘ c) (old ∘ n) (push fresh (old ∘ s)))

/-- Interface for a definable arithmetic interpretation. The exact guards
are essential: no restriction to a selected subfamily of represented sets. -/
structure Reading {N S Y : Type} [L.Structure Y] (M : ArithModel N S) where
  num : N → Y
  sets : S → Y
  num_inj : Function.Injective num
  const : Fin 5 → Y
  zero : const 1 = num M.zero
  number : ∀ (α : Type) (w : α → Y) (c x : α), w c = const 0 →
    ((numberQ c x).Realize w ↔ ∃ a, num a = w x)
  subset : ∀ (α : Type) (w : α → Y) (c x : α), w c = const 0 →
    ((subsetQ c x).Realize w ↔ ∃ a, sets a = w x)
  succ : ∀ (α : Type) (w : α → Y) (c x y : α) (a b : N),
    w c = const 2 → w x = num a → w y = num b →
    ((graph2Q c x y).Realize w ↔ M.succ a = b)
  add : ∀ (α : Type) (w : α → Y) (c x y z : α) (a b d : N),
    w c = const 3 → w x = num a → w y = num b → w z = num d →
    ((graph3Q c x y z).Realize w ↔ M.add a b = d)
  mul : ∀ (α : Type) (w : α → Y) (c x y z : α) (a b d : N),
    w c = const 4 → w x = num a → w y = num b → w z = num d →
    ((graph3Q c x y z).Realize w ↔ M.mul a b = d)
  mem : ∀ a b, membershipOf Y 2 (num a) (sets b) ↔ M.mem a b

private theorem push_extend {α Y X : Type} (w : α → Y) (e : Nat → α) (f : X → Y)
    (v : Nat → X) (h : ∀ i, w (e i) = f (v i)) (a : X) :
    ∀ i, extend w (f a) (push fresh (old ∘ e) i) = f (push a v i) := by
  intro i; cases i with
  | zero => rfl
  | succ i => exact h i

set_option maxHeartbeats 1000000 in
theorem Reading.correct {N S Y : Type} [L.Structure Y] {M : ArithModel N S} (R : Reading (Y := Y) M)
    (p : RelFormula) (α : Type) (c : Fin 5 → α) (n s : Nat → α) (w : α → Y)
    (v : Nat → N) (u : Nat → S) (hc : ∀ i, w (c i) = R.const i)
    (hn : ∀ i, w (n i) = R.num (v i)) (hs : ∀ i, w (s i) = R.sets (u i)) :
    (compile p α c n s).Realize w ↔ p.eval M v u := by
  induction p generalizing α v u with
  | eq i j => simp only [compile,eq_realize,hn,RelFormula.eval]; exact ⟨fun h => R.num_inj h,congrArg R.num⟩
  | zero i => simp only [compile,eq_realize,hc,R.zero,hn,RelFormula.eval]; exact ⟨fun h => R.num_inj h,congrArg R.num⟩
  | succ i j => exact R.succ α w _ _ _ _ _ (hc 2) (hn i) (hn j)
  | add i j k => exact R.add α w _ _ _ _ _ _ _ (hc 3) (hn i) (hn j) (hn k)
  | mul i j k => exact R.mul α w _ _ _ _ _ _ _ (hc 4) (hn i) (hn j) (hn k)
  | mem i j => simpa only [compile,mem_realize,hn,hs,RelFormula.eval] using R.mem (v i) (u j)
  | neg q ih => exact not_congr (ih α c n s w v u hc hn hs)
  | conj q r ihq ihr =>
    simp only [compile, Formula.realize_inf, RelFormula.eval]
    exact and_congr (ihq α c n s w v u hc hn hs) (ihr α c n s w v u hc hn hs)
  | allNum q ih =>
    have number (y : Y) : (numberQ (old (c 0)) fresh).Realize (extend w y) ↔ ∃ a, R.num a = y :=
      R.number _ (extend w y) (old (c 0)) fresh (hc 0)
    simp only [compile,allOne_realize,Formula.realize_imp,RelFormula.eval]
    constructor
    · intro h a
      have h' := h (R.num a) ((number (R.num a)).mpr ⟨a,rfl⟩)
      exact (ih (α ⊕ Unit) (old ∘ c) (push fresh (old ∘ n)) (old ∘ s) (extend w (R.num a)) (push a v) u hc (push_extend w n R.num v hn a) hs).mp h'
    · intro h y hy
      obtain ⟨a,ha⟩ := (number y).mp hy
      subst y
      exact (ih (α ⊕ Unit) (old ∘ c) (push fresh (old ∘ n)) (old ∘ s) (extend w (R.num a)) (push a v) u hc (push_extend w n R.num v hn a) hs).mpr (h a)
  | exNum q ih =>
    have number (y : Y) : (numberQ (old (c 0)) fresh).Realize (extend w y) ↔ ∃ a, R.num a = y :=
      R.number _ (extend w y) (old (c 0)) fresh (hc 0)
    simp only [compile,exOne_realize,Formula.realize_inf,RelFormula.eval]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨a,ha⟩ := (number y).mp hy
      subst y
      exact ⟨a,(ih (α ⊕ Unit) (old ∘ c) (push fresh (old ∘ n)) (old ∘ s) (extend w (R.num a)) (push a v) u hc (push_extend w n R.num v hn a) hs).mp h⟩
    · rintro ⟨a,h⟩
      exact ⟨R.num a,(number (R.num a)).mpr ⟨a,rfl⟩,
        (ih (α ⊕ Unit) (old ∘ c) (push fresh (old ∘ n)) (old ∘ s) (extend w (R.num a)) (push a v) u hc (push_extend w n R.num v hn a) hs).mpr h⟩
  | allSet q ih =>
    have subset (y : Y) : (subsetQ (old (c 0)) fresh).Realize (extend w y) ↔ ∃ a, R.sets a = y :=
      R.subset _ (extend w y) (old (c 0)) fresh (hc 0)
    simp only [compile,allOne_realize,Formula.realize_imp,RelFormula.eval]
    constructor
    · intro h a
      have h' := h (R.sets a) ((subset (R.sets a)).mpr ⟨a,rfl⟩)
      exact (ih (α ⊕ Unit) (old ∘ c) (old ∘ n) (push fresh (old ∘ s)) (extend w (R.sets a)) v (push a u) hc hn (push_extend w s R.sets u hs a)).mp h'
    · intro h y hy
      obtain ⟨a,ha⟩ := (subset y).mp hy
      subst y
      exact (ih (α ⊕ Unit) (old ∘ c) (old ∘ n) (push fresh (old ∘ s)) (extend w (R.sets a)) v (push a u) hc hn (push_extend w s R.sets u hs a)).mpr (h a)
  | exSet q ih =>
    have subset (y : Y) : (subsetQ (old (c 0)) fresh).Realize (extend w y) ↔ ∃ a, R.sets a = y :=
      R.subset _ (extend w y) (old (c 0)) fresh (hc 0)
    simp only [compile,exOne_realize,Formula.realize_inf,RelFormula.eval]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨a,ha⟩ := (subset y).mp hy
      subst y
      exact ⟨a,(ih (α ⊕ Unit) (old ∘ c) (old ∘ n) (push fresh (old ∘ s)) (extend w (R.sets a)) v (push a u) hc hn (push_extend w s R.sets u hs a)).mp h⟩
    · rintro ⟨a,h⟩
      exact ⟨R.sets a,(subset (R.sets a)).mpr ⟨a,rfl⟩,
        (ih (α ⊕ Unit) (old ∘ c) (old ∘ n) (push fresh (old ∘ s)) (extend w (R.sets a)) v (push a u) hc hn (push_extend w s R.sets u hs a)).mpr h⟩

/-- One complete comprehension instance, including the existential set
witness. Free set parameters are shifted rather than captured. -/
def iffQ (p q : RelFormula) : RelFormula := .conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p)))
def compQ (p : ArithFormula) : RelFormula :=
  .exSet (.allNum (iffQ (.mem 0 0) (formulaQ (put (fun i => i+1) 0 0) (fun i => i+1) p)))

theorem compQ_correct {N S : Type} (M : ArithModel N S) (p : ArithFormula) (v : Nat → N) (w : Nat → S) :
    (compQ p).eval M v w ↔ ∃ s, ∀ n, M.mem n s ↔ p.eval M (put v 0 n) w := by
  classical
  simp only [compQ,RelFormula.eval,iffQ,push_zero]
  apply exists_congr; intro s
  apply forall_congr'; intro n
  have he := formulaQ_correct M p (put (fun i => i+1) 0 0) (fun i => i+1)
    (push n v) (put v 0 n) (push s w) w
    (by intro i; by_cases hi : i = 0 <;> simp [put,hi,push]) (fun _ => rfl)
  rw [he]
  tauto

/-- Transfer all instances together, using actual elementary truth, not
merely preservation of graph atoms. -/
theorem comprehension_of_elementary {N S N' S' Y Z : Type} [L.Structure Y] [L.Structure Z]
    {M : ArithModel N S} {M' : ArithModel N' S'} (R : Reading (Y := Y) M)
    (R' : Reading (Y := Z) M') (f : L.ElementaryEmbedding Y Z)
    (en : N → N') (es : S → S')
    (hc : ∀ i, f (R.const i) = R'.const i)
    (hn : ∀ n, f (R.num n) = R'.num (en n)) (hs : ∀ s, f (R.sets s) = R'.sets (es s))
    (H : Z2Comp M') : Z2Comp M := by
  intro p v w
  let α := Fin 5 ⊕ (Nat ⊕ Nat)
  let c : Fin 5 → α := Sum.inl
  let n : Nat → α := Sum.inr ∘ Sum.inl
  let s : Nat → α := Sum.inr ∘ Sum.inr
  let q : α → Y := Sum.elim R.const (Sum.elim (R.num ∘ v) (R.sets ∘ w))
  let φ := compile (compQ p) α c n s
  have h' : φ.Realize (f ∘ q) :=
    (R'.correct (compQ p) α c n s (f ∘ q) (en ∘ v) (es ∘ w)
      (fun i => hc i) (fun i => hn (v i)) (fun i => hs (w i))).mpr
      ((compQ_correct M' p (en ∘ v) (es ∘ w)).mpr (H p (en ∘ v) (es ∘ w)))
  have h := (f.map_formula φ q).mp h'
  exact (compQ_correct M p v w).mp ((R.correct (compQ p) α c n s q v w
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mp h)

end MLEST.Reference.ArithmeticReservoir
