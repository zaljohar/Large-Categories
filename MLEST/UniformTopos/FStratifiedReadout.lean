import MLEST.UniformTopos.FRankNames
import MLEST.UniformTopos.FConcreteRanks
import MLEST.UniformTopos.FRankGround
import MLEST.UniformTopos.FGlobalRank

/-! Compile the stratified language of an interpreted set theory to
bounded first-membership formulas in a system of shifted coordinates. -/
namespace MLEST.UniformTopos.FStratifiedReadout

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.UniformTopos.FRankNames

structure Signature (E : Type) where
  mem : E → E → Prop
  isSet : E → Prop
  pair : E → E → E

/-- The index is depth relative to a common upper type. A membership
argument has one greater depth than its container. -/
inductive STerm (depth : Nat → Nat) : Nat → Type
  | var (i : Nat) : STerm depth (depth i)
  | pair {k : Nat} : STerm depth k → STerm depth k → STerm depth k

inductive SFormula (depth : Nat → Nat) where
  | eq {k : Nat} : STerm depth k → STerm depth k → SFormula depth
  | mem {k : Nat} : STerm depth (k + 1) → STerm depth k → SFormula depth
  | isSet {k : Nat} : STerm depth k → SFormula depth
  | bot : SFormula depth
  | imp : SFormula depth → SFormula depth → SFormula depth
  | all : Nat → SFormula depth → SFormula depth

variable {A E : Type} {depth : Nat → Nat} {m : Membership A}

def STerm.eval (N : Signature E) (v : Nat → E) : {k : Nat} → STerm depth k → E
  | _, .var i => v i
  | _, .pair a b => N.pair (a.eval N v) (b.eval N v)

def SFormula.eval (N : Signature E) (v : Nat → E) : SFormula depth → Prop
  | .eq a b => a.eval N v = b.eval N v
  | .mem a b => N.mem (a.eval N v) (b.eval N v)
  | .isSet a => N.isSet (a.eval N v)
  | .bot => False
  | .imp p q => p.eval N v → q.eval N v
  | .all i p => ∀ x, p.eval N (put v i x)

variable {E' : Type}

def Signature.pullback (e : E' ≃ E) (S : Signature E) : Signature E' :=
  ⟨fun a b => S.mem (e a) (e b),fun a => S.isSet (e a),
    fun a b => e.symm (S.pair (e a) (e b))⟩

theorem STerm.eval_pullback (e : E' ≃ E) (S : Signature E) (v : Nat → E')
    {k : Nat} (t : STerm depth k) :
    e (t.eval (S.pullback e) v) = t.eval S (e ∘ v) := by
  induction t with
  | var => rfl
  | pair a b ia ib =>
    change e (e.symm (S.pair (e (a.eval (S.pullback e) v)) (e (b.eval (S.pullback e) v)))) = _
    rw [Equiv.apply_symm_apply,ia,ib]
    rfl

theorem SFormula.eval_pullback (e : E' ≃ E) (S : Signature E) (v : Nat → E')
    (p : SFormula depth) :
    p.eval (S.pullback e) v ↔ p.eval S (e ∘ v) := by
  induction p generalizing v with
  | eq a b =>
    change (a.eval (S.pullback e) v = b.eval (S.pullback e) v) ↔ _
    exact e.injective.eq_iff.symm.trans (by rw [a.eval_pullback,b.eval_pullback]; rfl)
  | mem a b =>
    change S.mem (e (a.eval (S.pullback e) v)) (e (b.eval (S.pullback e) v)) ↔ _
    rw [a.eval_pullback,b.eval_pullback]
    rfl
  | isSet a =>
    change S.isSet (e (a.eval (S.pullback e) v)) ↔ _
    rw [a.eval_pullback]
    rfl
  | bot => rfl
  | imp p q ip iq => exact imp_congr (ip v) (iq v)
  | all i p ih =>
    have upd (a : E') : e ∘ put v i a = put (e ∘ v) i (e a) := by
      funext j
      by_cases h : j = i <;> simp [put,h]
    constructor
    · intro H z
      obtain ⟨a,rfl⟩ := e.surjective z
      rw [← upd]
      exact (ih _).mp (H a)
    · intro H a
      exact (ih _).mpr (upd a ▸ H (e a))

theorem Signature.pullback_comprehension (e : E' ≃ E) (S : Signature E)
    (C : ∀ (p : SFormula depth) (v : Nat → E) i,
      ∃ s, S.isSet s ∧ ∀ x, S.mem x s ↔ p.eval S (put v i x))
    (p : SFormula depth) (v : Nat → E') (i : Nat) :
    ∃ s, (S.pullback e).isSet s ∧
      ∀ x, (S.pullback e).mem x s ↔ p.eval (S.pullback e) (put v i x) := by
  obtain ⟨s,hs,read⟩ := C p (e ∘ v) i
  refine ⟨e.symm s, by simpa [Signature.pullback] using hs, fun x => ?_⟩
  have upd : e ∘ put v i x = put (e ∘ v) i (e x) := by
    funext j
    by_cases h : j = i <;> simp [put,h]
  simp only [Signature.pullback,Equiv.apply_symm_apply]
  exact (read _).trans (upd ▸ (p.eval_pullback e S (put v i x)).symm)

/-- Each depth has its own represented carrier, sethood guard and pair
marker. Only membership relates consecutive depths. -/
structure Coordinates (m : Membership A) (N : Signature E) where
  carrier : Nat → A
  sethood : Nat → A
  marker : Nat → A
  point : Nat → E → A
  inj : ∀ k, Function.Injective (point k)
  carrier_read : ∀ k x, m 1 x (carrier k) ↔ ∃ y, point k y = x
  sethood_read : ∀ k a, m 1 (point k a) (sethood k) ↔ N.isSet a
  mem_read : ∀ k a b, N.mem a b ↔
    m 1 (point k b) (sethood k) ∧ m 1 (point (k + 1) a) (point k b)
  pair_read : ∀ k a b z, TaggedPair m (marker k) (point k a) (point k b) z ↔
    z = point k (N.pair a b)

/-- Source separation is required only inside a represented moved rank. -/
def SourceSeparation (m : Membership A) (carrier : Nat → A) : Prop :=
  ∀ k (p : Formula A) (v : Nat → A) i, p.belowLevel 2 →
    ∃ s, Rep m 1 s (fun x => m 1 x (carrier k) ∧ p.eval m (put v i x))

/-- An exact first subset of a moved rank gives a set at the original
interpreted grade. -/
def SubsetReadback {N : Signature E} (C : Coordinates m N) : Prop :=
  ∀ k s, Sub m 1 s (C.carrier k) → ∃ b, N.isSet b ∧
    ∀ x, N.mem x b ↔ m 1 (C.point k x) s

private def atom (a b : Nat) : Formula A := .mem 1 (.var a) (.var b)
private def eqVar (a b : Nat) : Formula A := .eq (.var a) (.var b)

private def singleCode (a s t : Nat) : Formula A :=
  .all t (.iff (atom t s) (eqVar t a))

private def doubleCode (a b s t : Nat) : Formula A :=
  .all t (.iff (atom t s) (.disj (eqVar t a) (eqVar t b)))

private theorem singleCode_correct (v : Nat → A) {a s t : Nat} (ha : a ≠ t)
    (hs : s ≠ t) : (singleCode (A := A) a s t).eval m v ↔ Singleton1 m (v a) (v s) := by
  simp [singleCode,atom,eqVar,Formula.eval,Term.eval,Singleton1,Rep,put,ha,hs]

private theorem doubleCode_correct (v : Nat → A) {a b s t : Nat} (ha : a ≠ t)
    (hb : b ≠ t) (hs : s ≠ t) :
    (doubleCode (A := A) a b s t).eval m v ↔ Doubleton1 m (v a) (v b) (v s) := by
  simp [doubleCode,atom,eqVar,Formula.eval,Term.eval,Doubleton1,Rep,put,ha,hb,hs]

private def pairCode (a b p t : Nat) : Formula A :=
  .ex t (.ex (t + 1) (.conj (singleCode a t (t + 2))
    (.conj (doubleCode a b (t + 1) (t + 2))
      (doubleCode t (t + 1) p (t + 2)))))

private theorem pairCode_correct (v : Nat → A) {a b p t : Nat} (ha : a < t)
    (hb : b < t) (hp : p < t) :
    (pairCode (A := A) a b p t).eval m v ↔ Pair1 m (v a) (v b) (v p) := by
  unfold pairCode
  simp only [Formula.eval]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  have ha₀ : a ≠ t := by omega
  have hb₀ : b ≠ t := by omega
  have hp₀ : p ≠ t := by omega
  have ha₁ : a ≠ t + 1 := by omega
  have hb₁ : b ≠ t + 1 := by omega
  have hp₁ : p ≠ t + 1 := by omega
  rw [singleCode_correct _ (by omega) (by omega),
    doubleCode_correct _ (by omega) (by omega) (by omega),
    doubleCode_correct _ (by omega) (by omega) (by omega)]
  simp [put,ha₀,hb₀,hp₀,ha₁,hb₁,hp₁]

private def tagCode (marker : A) (x y p t : Nat) : Formula A :=
  .ex t (.ex (t + 1) (.conj (.eq (.var (t + 1)) (.par marker))
    (.conj (pairCode x y t (t + 2)) (pairCode (t + 1) t p (t + 2)))))

private theorem tagCode_correct (v : Nat → A) (marker : A) {x y p t : Nat}
    (hx : x < t) (hy : y < t) (hp : p < t) :
    (tagCode marker x y p t).eval m v ↔ TaggedPair m marker (v x) (v y) (v p) := by
  unfold tagCode TaggedPair
  simp only [Formula.eval,Term.eval]
  apply exists_congr
  intro q
  have hx₀ : x ≠ t := by omega
  have hy₀ : y ≠ t := by omega
  have hp₀ : p ≠ t := by omega
  have hx₁ : x ≠ t + 1 := by omega
  have hy₁ : y ≠ t + 1 := by omega
  have hp₁ : p ≠ t + 1 := by omega
  simp [pairCode_correct _ (by omega : x < t + 2) (by omega : y < t + 2)
      (by omega : t < t + 2),
    pairCode_correct _ (by omega : t + 1 < t + 2) (by omega : t < t + 2)
      (by omega : p < t + 2),put,hx₀,hy₀,hp₀,hx₁,hy₁,hp₁]

namespace Coordinates

variable {N : Signature E} (C : Coordinates m N)

private def Good (v : Nat → E) (w : Nat → A) : Prop :=
  ∀ i, w (2 * i) = C.point (depth i) (v i)

private theorem good_scratch {v : Nat → E} {w : Nat → A}
    (G : C.Good (depth := depth) v w) {j : Nat} (ho : j % 2 = 1) (z : A) :
    C.Good (depth := depth) v (put w j z) := by
  intro i
  have ne : 2 * i ≠ j := by omega
  simpa [put,ne] using G i

private theorem good_var {v : Nat → E} {w : Nat → A}
    (G : C.Good (depth := depth) v w) (i : Nat) (x : E) :
    C.Good (depth := depth) (put v i x) (put w (2 * i) (C.point (depth i) x)) := by
  intro j
  by_cases e : j = i
  · subst j
    simp [put]
  · have ne : 2 * j ≠ 2 * i := by omega
    simpa [put,e,ne] using G j

/-- Scratch slots are odd. The two subterms reuse scratch space in
disjoint quantifier scopes. -/
def termCode : {k : Nat} → STerm depth k → Nat → Formula A
  | _, .var i, r => eqVar r (2 * i)
  | k, .pair a b, r => .ex (r + 2) (.ex (r + 4) (.conj
      ((termCode a (r + 2)).conj (termCode b (r + 4)))
      (tagCode (C.marker k) (r + 2) (r + 4) r (r + 6))))

private theorem codeTerm_correct {k : Nat} (t : STerm depth k) (r : Nat)
    (hor : r % 2 = 1) (v : Nat → E) (w : Nat → A) (G : C.Good (depth := depth) v w) :
    (C.termCode t r).eval m w ↔ w r = C.point k (t.eval N v) := by
  induction t generalizing r v w with
  | var i =>
    simpa [termCode,eqVar,Formula.eval,Term.eval,STerm.eval] using
      (by rw [G i] : (w r = w (2*i)) ↔ w r = C.point (depth i) (v i))
  | @pair k a b ia ib =>
    have hs (x y : A) := C.good_scratch
      (C.good_scratch G (by omega : (r + 2) % 2 = 1) x)
      (by omega : (r + 4) % 2 = 1) y
    simp only [termCode, Formula.eval, STerm.eval]
    constructor
    · rintro ⟨x,y,⟨hx,hy⟩,hp⟩
      have e₁ := (ia (r+2) (by omega) v _ (hs x y)).mp hx
      have e₂ := (ib (r+4) (by omega) v _ (hs x y)).mp hy
      have hp' := (tagCode_correct _ _ (by omega : r+2 < r+6)
        (by omega : r+4 < r+6) (by omega : r < r+6)).mp hp
      simp [put] at e₁ e₂ hp'
      rw [e₁,e₂] at hp'
      exact (C.pair_read k _ _ _).mp hp'
    · intro H
      let x := C.point k (a.eval N v)
      let y := C.point k (b.eval N v)
      have h₁ : r + 2 ≠ r + 4 := by omega
      have h₂ : r ≠ r + 2 := by omega
      have h₃ : r ≠ r + 4 := by omega
      refine ⟨x,y,⟨(ia (r+2) (by omega) v _ (hs x y)).mpr ?_,
        (ib (r+4) (by omega) v _ (hs x y)).mpr ?_⟩,?_⟩
      · simp [put,x]
      · simp [put,y]
      · apply (tagCode_correct _ _ (by omega : r+2 < r+6)
          (by omega : r+4 < r+6) (by omega : r < r+6)).mpr
        simpa [put,h₁,h₂,h₃,x,y] using (C.pair_read k _ _ _).mpr H

private theorem termCode_low {k : Nat} (t : STerm depth k) (r : Nat) :
    (C.termCode t r).belowLevel 2 := by
  induction t generalizing r with
  | var => trivial
  | pair a b ia ib =>
    simp [termCode, Formula.belowLevel, ia, ib, tagCode, pairCode, singleCode, doubleCode, atom, eqVar]

private def binaryCode {k l : Nat} (a : STerm depth k) (b : STerm depth l) (p : Formula A) :
    Formula A :=
  .ex 1 (.ex 3 (.conj ((C.termCode a 1).conj (C.termCode b 3)) p))

private theorem binaryCode_correct {k l : Nat} (a : STerm depth k) (b : STerm depth l)
    (p : Formula A) (v : Nat → E) (w : Nat → A) (G : C.Good (depth := depth) v w)
    (Q : A → A → Prop) (read : ∀ x y, p.eval m (put (put w 1 x) 3 y) ↔ Q x y) :
    (C.binaryCode a b p).eval m w ↔ Q (C.point k (a.eval N v)) (C.point l (b.eval N v)) := by
  have good (x y : A) := C.good_scratch (C.good_scratch G (by decide : 1 % 2 = 1) x)
    (by decide : 3 % 2 = 1) y
  simp only [binaryCode, Formula.eval]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,h⟩
    have ex := (C.codeTerm_correct a 1 (by decide) v _ (good x y)).mp hx
    have ey := (C.codeTerm_correct b 3 (by decide) v _ (good x y)).mp hy
    simp [put] at ex ey
    exact ex ▸ ey ▸ (read x y).mp h
  · intro h
    let x := C.point k (a.eval N v)
    let y := C.point l (b.eval N v)
    exact ⟨x,y,⟨(C.codeTerm_correct a 1 (by decide) v _ (good x y)).mpr (by simp [put,x]),
      (C.codeTerm_correct b 3 (by decide) v _ (good x y)).mpr (by simp [put,y])⟩,
      (read x y).mpr h⟩

/-- All primitive pair terms are expanded as exact first-pair graphs.
Set guards and quantifier bounds are constants at the appropriate depth. -/
def formulaCode : SFormula depth → Formula A
  | .eq a b => C.binaryCode a b (eqVar 1 3)
  | @SFormula.mem _ k a b =>
    C.binaryCode a b (.conj (.mem 1 (.var 3) (.par (C.sethood k))) (atom 1 3))
  | @SFormula.isSet _ k a =>
    .ex 1 (.conj (C.termCode a 1) (.mem 1 (.var 1) (.par (C.sethood k))))
  | .bot => .neg (eqVar 0 0)
  | .imp p q => .impl (formulaCode p) (formulaCode q)
  | .all i p => .all (2 * i)
      (.impl (.mem 1 (.var (2 * i)) (.par (C.carrier (depth i)))) (formulaCode p))

theorem formulaCode_low (p : SFormula depth) : (C.formulaCode p).belowLevel 2 := by
  induction p <;>
    simp_all [formulaCode,binaryCode,atom,eqVar,Formula.belowLevel,termCode_low]

theorem formulaCode_eval (p : SFormula depth) (v : Nat → E) (w : Nat → A)
    (G : C.Good (depth := depth) v w) : (C.formulaCode p).eval m w ↔ p.eval N v := by
  induction p generalizing v w with
  | @eq k a b =>
    exact (C.binaryCode_correct a b _ v w G Eq (fun x y => by
      simp [eqVar,Formula.eval,Term.eval,put])).trans (C.inj k).eq_iff
  | @mem k a b =>
    exact (C.binaryCode_correct a b _ v w G (fun x y => m 1 y (C.sethood k) ∧ m 1 x y)
      (fun x y => by simp [atom,Formula.eval,Term.eval,put])).trans (C.mem_read k _ _).symm
  | @isSet k a =>
    simp only [formulaCode,Formula.eval,Term.eval,SFormula.eval]
    constructor
    · rintro ⟨z,hz,h⟩
      have eq := (C.codeTerm_correct a 1 (by decide) v _ (C.good_scratch G (by decide) z)).mp hz
      simp [put] at eq h
      exact (C.sethood_read k _).mp (eq ▸ h)
    · intro h
      let z := C.point k (a.eval N v)
      exact ⟨z,(C.codeTerm_correct a 1 (by decide) v _ (C.good_scratch G (by decide) z)).mpr
        (by simp [put,z]),by simpa [put] using (C.sethood_read k _).mpr h⟩
  | bot => simp [formulaCode,eqVar,Formula.eval,Term.eval,SFormula.eval]
  | imp p q ip iq =>
    exact imp_congr (ip v w G) (iq v w G)
  | all i p ih =>
    simp only [formulaCode,Formula.eval,Term.eval,SFormula.eval]
    constructor
    · intro H x
      apply (ih _ _ (C.good_var G i x)).mp
      apply H
      simpa [put] using (C.carrier_read (depth i) (C.point (depth i) x)).mpr ⟨x,rfl⟩
    · intro H z hz
      have hz' : m 1 z (C.carrier (depth i)) := by simpa [put] using hz
      obtain ⟨x,rfl⟩ := (C.carrier_read (depth i) z).mp hz'
      exact (ih _ _ (C.good_var G i x)).mpr (H x)

/-- Bounded separation and exact readback prove all comprehension
instances in the typed language, including terms with nested pairs. -/
theorem stratified_comprehension (separate : SourceSeparation m C.carrier)
    (readback : SubsetReadback C) (p : SFormula depth) (v : Nat → E) (i : Nat) :
    ∃ s, N.isSet s ∧ ∀ x, N.mem x s ↔ p.eval N (put v i x) := by
  let w : Nat → A := fun j => C.point (depth (j / 2)) (v (j / 2))
  have G : C.Good (depth := depth) v w := by
    intro j
    simp [w]
  obtain ⟨b,B⟩ := separate (depth i) (C.formulaCode p) w (2*i) (C.formulaCode_low p)
  obtain ⟨s,hs,S⟩ := readback (depth i) b (fun z hz => ((B z).mp hz).1)
  refine ⟨s,hs,fun x => (S x).trans ((B _).trans ?_)⟩
  exact (and_iff_right ((C.carrier_read _ _).mpr ⟨x,rfl⟩)).trans
    (C.formulaCode_eval p _ _ (C.good_var G i x))

end Coordinates

/-- The actual ambient automorphism acts on the first relation. -/
def PreservesFirst (m : Membership A) (shift : A ≃ A) : Prop :=
  ∀ x a, m 1 x a ↔ m 1 (shift x) (shift a)

def moves (shift : A ≃ A) : Nat → A ≃ A
  | 0 => Equiv.refl A
  | n + 1 => (moves shift n).trans shift

theorem moves_right (shift : A ≃ A) (k : Nat) (a : A) :
    moves shift (k + 1) a = moves shift k (shift a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg shift ih

theorem moves_first {shift : A ≃ A} (P : PreservesFirst m shift) (k : Nat) :
    PreservesFirst m (moves shift k) := by
  intro x y
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (P _ _)

private theorem rep_moves {shift : A ≃ A} (P : PreservesFirst m shift)
    {x : A} {p q : A → Prop} (read : ∀ a, p a ↔ q (shift a)) :
    Rep m 1 x p ↔ Rep m 1 (shift x) q := by
  constructor
  · intro h a
    obtain ⟨a,rfl⟩ := shift.surjective a
    exact ((P _ _).symm.trans (h _)).trans (read _)
  · intro h a
    exact (P _ _).trans ((h _).trans (read _).symm)

theorem pair_moves {shift : A ≃ A} (P : PreservesFirst m shift) {a b p : A} :
    Pair1 m a b p ↔ Pair1 m (shift a) (shift b) (shift p) := by
  have s (x u : A) : Singleton1 m x u ↔ Singleton1 m (shift x) (shift u) :=
    rep_moves P (fun _ => shift.injective.eq_iff.symm)
  have d (x y u : A) : Doubleton1 m x y u ↔ Doubleton1 m (shift x) (shift y) (shift u) :=
    rep_moves P (fun _ => or_congr shift.injective.eq_iff.symm shift.injective.eq_iff.symm)
  constructor
  · rintro ⟨x,y,X,Y,Q⟩
    exact ⟨shift x,shift y,(s _ _).mp X,(d _ _ _).mp Y,(d _ _ _).mp Q⟩
  · rintro ⟨x,y,X,Y,Q⟩
    obtain ⟨x,rfl⟩ := shift.surjective x
    obtain ⟨y,rfl⟩ := shift.surjective y
    exact ⟨x,y,(s _ _).mpr X,(d _ _ _).mpr Y,(d _ _ _).mpr Q⟩

theorem taggedPair_moves {shift : A ≃ A} (P : PreservesFirst m shift) {tag a b p : A} :
    TaggedPair m tag a b p ↔ TaggedPair m (shift tag) (shift a) (shift b) (shift p) := by
  constructor
  · rintro ⟨z,hz,hp⟩
    exact ⟨shift z,(pair_moves P).mp hz,(pair_moves P).mp hp⟩
  · rintro ⟨z,hz,hp⟩
    obtain ⟨z,rfl⟩ := shift.surjective z
    exact ⟨z,(pair_moves P).mpr hz,(pair_moves P).mpr hp⟩

section Window

variable (m) (shift : A ≃ A) (upper guard marker : A)
variable (finite : FirstFiniteSets m) (closed : PairClosed m (fun x => m 1 x upper))
variable (markerIn : m 1 marker upper)

private noncomputable def rankPair (a b : {x // m 1 x upper}) : {x // m 1 x upper} :=
  ⟨Classical.choose (tagged_pair_exists finite marker a.val b.val),
    tagged_pair_in_rank closed markerIn a.property b.property
      (Classical.choose_spec (tagged_pair_exists finite marker a.val b.val))⟩

private theorem rankPair_spec {a b : {x // m 1 x upper}} :
    TaggedPair m marker a.val b.val (rankPair m upper marker finite closed markerIn a b).val :=
  Classical.choose_spec (tagged_pair_exists finite marker a.val b.val)

theorem taggedPair_ext (ext : Ext m 1) {mark x y z t : A}
    (Z : TaggedPair m mark x y z) (T : TaggedPair m mark x y t) : z = t := by
  obtain ⟨q,hz,hz'⟩ := Z
  obtain ⟨p,ht,ht'⟩ := T
  have eq := pair_code_unique ext hz ht
  subst p
  exact pair_code_unique ext hz' ht'

/-- The interpreted carrier and guards in global first coordinates.
Membership shifts the element down by one coordinate step. -/
noncomputable def rankSignature : Signature {x // m 1 x upper} where
  mem a b := m 1 b.val guard ∧ m 1 (shift a.val) b.val
  isSet a := m 1 a.val guard
  pair := rankPair m upper marker finite closed markerIn

private theorem read_carrier (P : PreservesFirst m shift) (k : Nat) (x : A) :
    m 1 x (moves shift k upper) ↔
      ∃ y : {x // m 1 x upper}, moves shift k y.val = x := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := (moves shift k).surjective x
    exact ⟨⟨y,(moves_first P k _ _).mpr h⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact (moves_first P k _ _).mp y.property

/-- The moved atoms and guards used by the translation come entirely
from an automorphism of the first relation and the tagged pair. -/
noncomputable def rankCoordinates (P : PreservesFirst m shift) (ext : Ext m 1) :
    Coordinates m (rankSignature m shift upper guard marker finite closed markerIn) where
  carrier k := moves shift k upper
  sethood k := moves shift k guard
  marker k := moves shift k marker
  point k a := moves shift k a.val
  inj k := fun _ _ h => Subtype.ext ((moves shift k).injective h)
  carrier_read := read_carrier m shift upper P
  sethood_read k a := (moves_first P k _ _).symm
  mem_read k a b := (and_congr (moves_first P k _ _) (moves_first P k _ _)).trans
    (by rw [moves_right])
  pair_read k a b z := by
    obtain ⟨z,rfl⟩ := (moves shift k).surjective z
    rw [(taggedPair_moves (moves_first P k)).symm, (moves shift k).injective.eq_iff]
    have H := rankPair_spec m upper marker finite closed markerIn (a := a) (b := b)
    exact ⟨fun hz => taggedPair_ext m ext hz H,fun h => h.symm ▸ H⟩

/-- A source subset is returned as a genuine interpreted set when the
guard is the first power of the shifted bound and lies inside the
original interpreted carrier. -/
theorem rank_readback (P : PreservesFirst m shift) (ext : Ext m 1)
    (power : Rep m 1 guard (fun a => Sub m 1 a (shift upper)))
    (inside : Sub m 1 guard upper) :
    SubsetReadback (rankCoordinates m shift upper guard marker finite closed markerIn P ext) := by
  intro k s sub
  obtain ⟨b,rfl⟩ := (moves shift k).surjective s
  have bSub : Sub m 1 b upper := fun x hx =>
    (moves_first P k _ _).mpr (sub _ ((moves_first P k _ _).mp hx))
  have hguard : m 1 (shift b) guard :=
    (power _).mpr (fun z hz => by
      obtain ⟨x,rfl⟩ := shift.surjective z
      exact (P _ _).mp (bSub _ ((P _ _).mpr hz)))
  refine ⟨⟨shift b,inside _ hguard⟩,hguard,fun x => ?_⟩
  change (m 1 (shift b) guard ∧ m 1 (shift x.val) (shift b)) ↔
    m 1 (moves shift k x.val) (moves shift k b)
  exact (and_iff_right hguard).trans ((P _ _).symm.trans (moves_first P k _ _))

/-- Every typed comprehension instance in a rank interpretation with
a moving first-membership automorphism and bounded first separation. -/
theorem rank_stratified_comprehension (P : PreservesFirst m shift) (ext : Ext m 1)
    (power : Rep m 1 guard (fun a => Sub m 1 a (shift upper)))
    (inside : Sub m 1 guard upper)
    (separate : SourceSeparation m (fun k => moves shift k upper))
    (p : SFormula depth) (v : Nat → {x // m 1 x upper}) (i : Nat) :
    let N := rankSignature m shift upper guard marker finite closed markerIn
    ∃ s, N.isSet s ∧ ∀ x, N.mem x s ↔ p.eval N (put v i x) :=
  (rankCoordinates m shift upper guard marker finite closed markerIn P ext).stratified_comprehension
    separate (rank_readback m shift upper guard marker finite closed markerIn P ext power inside)
    p v i

end Window

namespace LabelReadout

open MLEST.Reference

/-- The label sort excludes the index, reservoir and auxiliary tuple
nodes. The first relation is extensional only on labels. -/
abbrev Label (r : Membership A) := {a : A // r 2 a a}

def first (r : Membership A) : Membership (Label r) :=
  fun n x y => n = 1 ∧ r 7 x.val y.val

private def freezeTerm (active : List Nat) (v : Nat → E) : Term E → Term E
  | .var j => if j ∈ active then .var j else .par (v j)
  | .par a => .par a

private def freeze (active : List Nat) (v : Nat → E) : Formula E → Formula E
  | .eq a b => .eq (freezeTerm active v a) (freezeTerm active v b)
  | .mem n a b => .mem n (freezeTerm active v a) (freezeTerm active v b)
  | .neg p => .neg (freeze active v p)
  | .conj p q => .conj (freeze active v p) (freeze active v q)
  | .disj p q => .disj (freeze active v p) (freeze active v q)
  | .impl p q => .impl (freeze active v p) (freeze active v q)
  | .iff p q => .iff (freeze active v p) (freeze active v q)
  | .all i p => .all i (freeze (i :: active) v p)
  | .ex i p => .ex i (freeze (i :: active) v p)

private theorem freeze_low (active : List Nat) (v : Nat → E) (p : Formula E) :
    (freeze active v p).belowLevel 2 ↔ p.belowLevel 2 := by
  induction p generalizing active <;> simp_all [freeze,Formula.belowLevel]

private theorem freeze_eval (r : Membership E) (p : Formula E) (v : Nat → E)
    (active : List Nat) (w u : Nat → E) (matchVal : ∀ j, u j = if j ∈ active then w j else v j) :
    (freeze active v p).eval r w ↔ p.eval r u := by
  have term (active' : List Nat) (w' u' : Nat → E)
      (rel : ∀ j, u' j = if j ∈ active' then w' j else v j) (t : Term E) :
      (freezeTerm active' v t).eval w' = t.eval u' := by
    cases t with
    | var i =>
      by_cases hi : i ∈ active' <;> simp [freezeTerm,Term.eval,hi,rel]
    | par a => rfl
  have step (active' : List Nat) (w' u' : Nat → E)
      (rel : ∀ j, u' j = if j ∈ active' then w' j else v j)
      (i : Nat) (a : E) (j : Nat) :
      put u' i a j = if j ∈ i :: active' then put w' i a j else v j := by
    by_cases e : j = i
    · subst j
      simp [put]
    · simp [put,e,rel]
  induction p generalizing active w u with
  | eq a b => simp [freeze,Formula.eval,term active w u matchVal]
  | mem n a b => simp [freeze,Formula.eval,term active w u matchVal]
  | neg p ih => exact not_congr (ih _ _ _ matchVal)
  | conj p q ip iq => exact and_congr (ip _ _ _ matchVal) (iq _ _ _ matchVal)
  | disj p q ip iq => exact or_congr (ip _ _ _ matchVal) (iq _ _ _ matchVal)
  | impl p q ip iq => exact imp_congr (ip _ _ _ matchVal) (iq _ _ _ matchVal)
  | iff p q ip iq => exact iff_congr (ip _ _ _ matchVal) (iq _ _ _ matchVal)
  | all i p ih =>
    exact forall_congr' (fun a => ih _ _ _ (step _ _ _ matchVal i a))
  | ex i p ih =>
    exact exists_congr (fun a => ih _ _ _ (step _ _ _ matchVal i a))

private theorem freeze_sat (r : Membership E) (p : Formula E) (v : Nat → E) (i : Nat) (x : E) :
    (freeze [i] v p).sat r x ↔ p.eval r (put v i x) :=
  freeze_eval r p v [i] _ _ (fun j => by simp [put])

private def onlyLabel {P : Type} (i : Nat) : Formula P :=
  .mem 2 (.var i) (.var i)

/-- Relativize an arbitrary finite first-language formula to the label
sort of the full auxiliary language. -/
private def labelCode {P : Type} : Formula P → Formula (Option P)
  | .eq a b => .eq (mapTerm some a) (mapTerm some b)
  | .mem _ a b => .mem 7 (mapTerm some a) (mapTerm some b)
  | .neg p => .neg (labelCode p)
  | .conj p q => .conj (labelCode p) (labelCode q)
  | .disj p q => .disj (labelCode p) (labelCode q)
  | .impl p q => .impl (labelCode p) (labelCode q)
  | .iff p q => .iff (labelCode p) (labelCode q)
  | .all i p => .all i (.impl (onlyLabel i) (labelCode p))
  | .ex i p => .ex i (.conj (onlyLabel i) (labelCode p))

private theorem labelCode_low {P : Type} (p : Formula P) : (labelCode p).belowLevel 15 := by
  induction p <;> simp_all [labelCode,onlyLabel,Formula.belowLevel]

private theorem labelCode_eval {P : Type} (r : Membership A) (p : Formula P)
    (hp : p.belowLevel 2) (t : P → Label r) (ρ : Option P → A)
    (ht : ∀ a, ρ (some a) = (t a).val) (v : Nat → Label r) (w : Nat → A)
    (hw : ∀ j, w j = (v j).val) :
    (mapFormula ρ (labelCode p)).eval r w ↔ (mapFormula t p).eval (first r) v := by
  have term (v' : Nat → Label r) (w' : Nat → A)
      (rel : ∀ j, w' j = (v' j).val) (u : Term P) :
      (mapTerm ρ (mapTerm some u)).eval w' = ((mapTerm t u).eval v').val := by
    cases u with
    | var i => exact rel i
    | par a => exact ht a
  have update (v' : Nat → Label r) (w' : Nat → A) (rel : ∀ j, w' j = (v' j).val)
      (i : Nat) (a : Label r) (j : Nat) :
      put w' i a.val j = (put v' i a j).val := by
    by_cases e : j = i <;> simp [put,e,rel]
  induction p generalizing v w with
  | eq a b =>
    simp only [labelCode,mapFormula,Formula.eval,term v w hw,Subtype.coe_inj]
  | mem k a b =>
    have hk : k = 1 := by simp [Formula.belowLevel] at hp; omega
    subst k
    simp [labelCode,mapFormula,Formula.eval,term v w hw,first]
  | neg p ih => exact not_congr (ih hp _ _ hw)
  | conj p q ip iq => exact and_congr (ip hp.1 _ _ hw) (iq hp.2 _ _ hw)
  | disj p q ip iq => exact or_congr (ip hp.1 _ _ hw) (iq hp.2 _ _ hw)
  | impl p q ip iq => exact imp_congr (ip hp.1 _ _ hw) (iq hp.2 _ _ hw)
  | iff p q ip iq => exact iff_congr (ip hp.1 _ _ hw) (iq hp.2 _ _ hw)
  | all i p ih =>
    have guard (a : A) : (mapFormula ρ (onlyLabel i)).eval r (put w i a) ↔ r 2 a a := by
      simp [onlyLabel,mapFormula,mapTerm,Formula.eval,Term.eval,put]
    simp only [labelCode,mapFormula,Formula.eval,guard]
    constructor
    · intro H a
      exact (ih hp _ _ (update _ _ hw i a)).mp (H a.val a.property)
    · intro H a ha
      exact (ih hp _ _ (update _ _ hw i ⟨a,ha⟩)).mpr (H ⟨a,ha⟩)
  | ex i p ih =>
    have guard (a : A) : (mapFormula ρ (onlyLabel i)).eval r (put w i a) ↔ r 2 a a := by
      simp [onlyLabel,mapFormula,mapTerm,Formula.eval,Term.eval,put]
    simp only [labelCode,mapFormula,Formula.eval,guard]
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨⟨a,ha⟩,(ih hp _ _ (update _ _ hw i ⟨a,ha⟩)).mp h⟩
    · rintro ⟨a,h⟩
      exact ⟨a.val,a.property,(ih hp _ _ (update _ _ hw i a)).mpr h⟩

/-- The arbitrary formula has ordinary finite syntax. The rank test is
on the moving guard, and the separator is a first label. -/
private def separationLaw {P : Type} (p : Formula P) : Formula (Option P) :=
  .impl (.mem 14 (.var 2) (.par none))
    (.ex 1 (.conj (onlyLabel 1)
      (.all 0 (.iff (.mem 7 (.var 0) (.var 1))
        (.conj (.mem 7 (.var 0) (.par none)) (NativeInduction.unaryAt (labelCode p) 0))))))

private theorem separationLaw_low {P : Type} (p : Formula P) :
    (separationLaw p).belowLevel 15 := by
  simp [separationLaw,onlyLabel,Formula.belowLevel,NativeInduction.unaryAt,NativeInduction.rename_low,labelCode_low]

/-- The pure ground ranks support arbitrary subset representation. This
condition is used to prove a first-order schema, whose instances transfer
individually. -/
def GroundSeparation (r : Membership A) : Prop :=
  ∀ i u, r 14 i u → ∀ P : A → Prop,
    ∃ b, r 2 b b ∧ Rep r 7 b (fun x => r 7 x u ∧ P x)

private theorem separationLaw_eval {P : Type} (p : Formula P)
    (ρ : Option P → A) (v : Nat → A) :
    (mapFormula ρ (separationLaw p)).eval m v ↔
      (m 14 (v 2) (ρ none) → ∃ b, m 2 b b ∧ Rep m 7 b
        (fun x => m 7 x (ρ none) ∧ (mapFormula ρ (labelCode p)).sat m x)) := by
  simp [separationLaw,onlyLabel,mapFormula,mapTerm,Formula.eval,Term.eval,put,
    NativeInduction.unaryAt_correct,Rep]

private theorem separationLaw_ground {P : Type} (ground : GroundSeparation m) (p : Formula P) :
    SchemaValid m (separationLaw p) := by
  intro ρ v
  apply (separationLaw_eval p ρ v).mpr
  intro mark
  exact ground _ _ mark _

open MLEST.HUInfinity.ER

/-- The compiler plus the tagged pure-ground separation schema gives
bounded first separation on each marked rank in the shifted diagram. -/
theorem diagram_first_separation [Nonempty A] {names : Nat → A}
    (D : CountableDiagram m names) (ground : GroundSeparation m)
    {u : Label D.r} {index : D.B} (marked : D.r 14 index u.val)
    (p : Formula (Label D.r)) (v : Nat → Label D.r) (i : Nat) (hp : p.belowLevel 2) :
    ∃ b, Rep (first D.r) 1 b
      (fun x => first D.r 1 x u ∧ p.eval (first D.r) (put v i x)) := by
  let : Countable D.B := D.countable
  let : Countable (Label D.r) := inferInstance
  let P := freeze [i] v p
  let ρ : Option (Label D.r) → D.B := fun a => a.elim u.val Subtype.val
  have room := (D.transfer_schema (separationLaw P) 15 (separationLaw_low P)).mp
    (separationLaw_ground ground P)
  obtain ⟨b,hb,B⟩ := (separationLaw_eval P ρ (fun _ => index)).mp (room ρ (fun _ => index)) marked
  refine ⟨⟨b,hb⟩,fun x => ?_⟩
  have read := labelCode_eval D.r P ((freeze_low _ _ _).mpr hp) id ρ (fun _ => rfl)
    (fun _ => x) (fun _ => x.val) (fun _ => rfl)
  simp only [map_id] at read
  simpa only [first,true_and,ρ,Option.elim] using (B x.val).trans
    (and_congr_right (fun _ => read.trans (freeze_sat _ _ _ _ _)))

open MLEST.HUInfinity

/-- An exact subset representative on the first source rank yields an
exact global label witness in the auxiliary ground. -/
theorem ground_marked_first_separation [Nonempty A] {I : Type} [LinearOrder I]
    {κ δ : Cardinal} (G : LargeArrayData I m κ δ) (rank power : I → A)
    (separate : ∀ i (Q : A → Prop), ∃ b, Rep m 1 b (fun z => m 1 z (rank i) ∧ Q z)) :
    GroundSeparation (G.withRankMarks rank power) := by
  rintro _ _ ⟨i,rfl,rfl⟩ P
  obtain ⟨b,B⟩ := separate i (P ∘ G.labelNode)
  refine ⟨G.labelNode b, ?_, fun x => ?_⟩
  · simp [LargeArrayData.withRankMarks,LargeArrayData.auxiliaryMembership,LargeArrayData.labelNode]
  · cases x with
    | inr l => simp [LargeArrayData.withRankMarks,LargeArrayData.auxiliaryMembership,
        LargeArrayData.labelNode]
    | inl a =>
      cases a with
      | index j => simp [LargeArrayData.withRankMarks,LargeArrayData.auxiliaryMembership,
          LargeArrayData.labelNode]
      | code s => simp [LargeArrayData.withRankMarks,LargeArrayData.auxiliaryMembership,
          LargeArrayData.labelNode]
      | label z => exact B z

open Cardinal Ordinal LargeSeed

/-- The marked ranks used by the protected large model discharge the
ground separation premise without an added model axiom. -/
theorem concrete_ground_first_separation {I : Type} [LinearOrder I]
    [IsWellOrder I (LT.lt : I → I → Prop)] {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ)
    (hi : #I ≤ δ)
    [Nonempty (Carrier (height ((2 : Cardinal) ^ rankProtection δ)))]
    (G : LargeArrayData I (membership (height ((2 : Cardinal) ^ rankProtection δ)))
      ((2 : Cardinal) ^ rankProtection δ) δ) :
    GroundSeparation (G.withRankMarks (movingRankLabel hδ hi) (movingPowerLabel hδ hi)) := by
  apply ground_marked_first_separation
  intro i Q
  exact pureLabel_separate (movingGround_infinite hδ) (ZFSet.vonNeumann (movingHeight δ i))
    (by simpa [height] using (movingHeight_below hδ hi i).trans (movingHeight_seed_below_ground δ)) Q


private theorem label_pair_global (r : Membership A) (H : GlobalRankFacts r)
    {x y p : Label r} (hp : Pair1 (first r) x y p) :
    Pair1 (fun _ => r 7) x.val y.val p.val := by
  obtain ⟨s,t,S,T,P⟩ := hp
  have rows {a b c : Label r} (row : Doubleton1 (first r) a b c) :
      Doubleton1 (fun _ => r 7) a.val b.val c.val := by
    intro u
    constructor
    · intro h
      rcases (row ⟨u,(H.memberLabels _ _ h).1⟩).mp ⟨rfl,h⟩ with e | e
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr (congrArg Subtype.val e)
    · rintro (rfl | rfl)
      · exact ((row a).mpr (Or.inl rfl)).2
      · exact ((row b).mpr (Or.inr rfl)).2
  refine ⟨s.val,t.val,?_,rows T,rows P⟩
  intro u
  constructor
  · intro h
    exact congrArg Subtype.val ((S ⟨u,(H.memberLabels _ _ h).1⟩).mp ⟨rfl,h⟩)
  · rintro rfl
    exact ((S x).mpr rfl).2

section Diagram

variable [Nonempty A] {names : Nat → A}

def labelShift (D : CountableDiagram m names) : Label D.r ≃ Label D.r where
  toFun x := ⟨D.j x.val,(D.preserves 2 _ _ (by decide)).mp x.property⟩
  invFun x := ⟨D.j.symm x.val,(D.preserves 2 _ _ (by decide)).mpr (by simpa using x.property)⟩
  left_inv x := Subtype.ext (D.j.symm_apply_apply x.val)
  right_inv x := Subtype.ext (D.j.apply_symm_apply x.val)

omit [Nonempty A] in
theorem labelShift_first (D : CountableDiagram m names) :
    PreservesFirst (first D.r) (labelShift D) :=
  fun _ _ => and_congr_right (fun _ => D.preserves 7 _ _ (by decide))

omit [Nonempty A] in
theorem diagram_moved_mark (D : CountableDiagram m names) {u : Label D.r} {index : D.B}
    (mark : D.r 14 index u.val) (k : Nat) :
    ∃ g, D.r 14 g (moves (labelShift D) k u).val := by
  induction k with
  | zero => exact ⟨index,mark⟩
  | succ k ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨D.j g,(D.preserves 14 _ _ (by decide)).mp hg⟩

/-- Shifted separation on every coordinate of a marked interpretation
follows from a single moving rank marker and the pure ground. -/
theorem diagram_source_separation (D : CountableDiagram m names)
    (ground : GroundSeparation m) {u : Label D.r} {index : D.B}
    (mark : D.r 14 index u.val) :
    SourceSeparation (first D.r) (fun k => moves (labelShift D) k u) := by
  intro k p v i hp
  obtain ⟨g,hg⟩ := diagram_moved_mark D mark k
  exact diagram_first_separation D ground hg p v i hp

open MLEST.UniformTopos.FWindow

/-- The global first-coordinate interpretation of the same even-stage
window recovers its membership without changing the underlying labels. -/
theorem window_label_membership (D : CountableDiagram m names)
    (L : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (a b : D.evenStages.eraseMarks.Upper) :
    W.InterpretedMem a b ↔ D.r 7 b.val W.lowerPower.val ∧
      D.r 7 (D.evenStages.j a.val) b.val := by
  constructor
  · rintro ⟨hb,hmem⟩
    obtain ⟨q,rfl,hq⟩ := (W.stablePower b).mp hb
    exact ⟨hq.2,((RankWindow.reserved_mem2 (F := D.evenStages.eraseMarks.frame L) a q).mp hmem).2⟩
  · rintro ⟨hb,hmem⟩
    have hs : W.IsSet b := ⟨rfl,hb⟩
    obtain ⟨q,rfl,_⟩ := (W.stablePower b).mp hs
    exact ⟨hs,(RankWindow.reserved_mem2 (F := D.evenStages.eraseMarks.frame L) a q).mpr ⟨rfl,hmem⟩⟩

/-- A typed stratified comprehension scheme with the exact
interpreted membership and sethood of the existing window. -/
def HasStratifiedWindow (D : CountableDiagram m names) (L : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.evenStages.eraseMarks.frame L)) : Prop :=
  ∃ (N : Signature {x : D.evenStages.eraseMarks.Upper // W.Carrier x}),
    (∀ a b, N.mem a b ↔ W.InterpretedMem a.val b.val) ∧
    (∀ a, N.isSet a ↔ W.IsSet a.val) ∧
    (∀ a b, TaggedPair (fun _ => D.r 7) (D.evenStages.j W.upper.val)
      a.val.val b.val.val (N.pair a b).val.val) ∧
    ∀ (depth : Nat → Nat) (p : SFormula depth)
      (v : Nat → {x : D.evenStages.eraseMarks.Upper // W.Carrier x}) i,
      ∃ s, N.isSet s ∧ ∀ x, N.mem x s ↔ p.eval N (put v i x)

/-- The concrete stage-zero window has a global labelled realization.
Its guarded membership agrees with the grade-two membership readout.
Comprehension uses genuine first label separation in that diagram. -/
theorem window_stratified_comprehension (D : CountableDiagram m names)
    (L : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (global : GlobalRankFacts D.r) (ground : GroundSeparation m)
    (uMark : D.r 14 (D.c 0) W.upper.val)
    (pMark : D.r 15 (D.c (-2)) W.lowerPower.val)
    (ext : Ext (first D.r) 1) (finite : FirstFiniteSets (first D.r))
    (closed : PairClosed (first D.r) (fun x => D.r 7 x.val W.upper.val))
    (markerIn : D.r 7 (D.evenStages.j W.upper.val) W.upper.val) :
    HasStratifiedWindow D L W := by
  let D₂ := D.evenStages
  let u : Label D.r := ⟨W.upper.val,global.stageLabel _ _ W.upper.property⟩
  let g : Label D.r := ⟨W.lowerPower.val,global.stageLabel _ _ W.lowerPower.property⟩
  let j := labelShift D₂
  let marker := j u
  have moved : D.r 14 (D.c (-2)) marker.val := by
    have h := (D₂.preserves 14 _ _ (by decide)).mp uMark
    change D₂.r 14 (D₂.j (D₂.c 0)) (D₂.j W.upper.val) at h
    rw [D₂.shift 0] at h
    exact h
  have power : Rep (first D.r) 1 g (fun a => Sub (first D.r) 1 a (j u)) := by
    intro a
    simp only [first,Sub,true_and]
    refine (global.exactPower _ _ _ _ moved pMark a.property).trans ?_
    exact ⟨fun H x hx => H x.val hx,fun H x hx => H ⟨x,(global.memberLabels _ _ hx).1⟩ hx⟩
  have inside : Sub (first D.r) 1 g u := by
    intro x hx
    obtain ⟨a,ea⟩ := (D.windowSetsGlobalEquiv L W global pMark).surjective ⟨x.val,hx.2⟩
    have he := congrArg Subtype.val ea
    exact ⟨rfl,he ▸ (W.powerInside a.val a.property).2⟩
  let e₀ : {x : Label D.r // first D.r 1 x u} ≃ {x : Label D.r // D.r 7 x.val W.upper.val} :=
    ⟨fun x => ⟨x.val,x.property.2⟩,fun x => ⟨x.val,rfl,x.property⟩,
      fun x => Subtype.ext rfl,fun x => Subtype.ext rfl⟩
  let E := e₀.trans ((D.globalRankLabelEquiv global W.upper.val).trans
    (D.windowCarrierGlobalEquiv L W global uMark).symm)
  have pairClosed : PairClosed (first D.r) (fun x => first D.r 1 x u) :=
    fun x y p hx hy pair => ⟨rfl,closed x y p hx.2 hy.2 pair⟩
  let S := rankSignature (first D.r) j u g marker finite pairClosed ⟨rfl,markerIn⟩
  let N := S.pullback E.symm
  refine ⟨N,?_,?_,?_,?_⟩
  · intro a b
    simp only [N,Signature.pullback,S,rankSignature,first,true_and]
    change (D.r 7 b.val.val W.lowerPower.val ∧ D.r 7 (D.evenStages.j a.val.val) b.val.val) ↔ _
    exact (window_label_membership D L W a.val b.val).symm
  · intro a
    simp only [N,Signature.pullback,S,rankSignature,first,true_and]
    change D.r 7 a.val.val W.lowerPower.val ↔ W.IsSet a.val
    exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  · intro a b
    obtain ⟨q,hq,hp⟩ := rankPair_spec (first D.r) u marker finite pairClosed ⟨rfl,markerIn⟩
      (a := E.symm a) (b := E.symm b)
    refine ⟨q.val,label_pair_global _ global hq,?_⟩
    exact label_pair_global _ global hp
  · intro depth p v i
    apply Signature.pullback_comprehension E.symm S
    intro f vals n
    exact rank_stratified_comprehension _ _ _ _ _ finite pairClosed ⟨rfl,markerIn⟩
      (labelShift_first D₂) ext power inside
      (diagram_source_separation D₂ ground uMark) f vals n


end Diagram

/-- Pair closure of a marked rank is a finite auxiliary law using
only first membership of labels. -/
def GroundPairClosure (r : Membership A) : Prop :=
  ∀ i u x y p, r 14 i u → r 7 x u → r 7 y u →
    Pair1 (fun _ => r 7) x y p → r 7 p u

private def forceSeven {P : Type} : Formula P → Formula P
  | .eq a b => .eq a b
  | .mem _ a b => .mem 7 a b
  | .neg p => .neg (forceSeven p)
  | .conj p q => .conj (forceSeven p) (forceSeven q)
  | .disj p q => .disj (forceSeven p) (forceSeven q)
  | .impl p q => .impl (forceSeven p) (forceSeven q)
  | .iff p q => .iff (forceSeven p) (forceSeven q)
  | .all i p => .all i (forceSeven p)
  | .ex i p => .ex i (forceSeven p)

private theorem forceSeven_low {P : Type} (p : Formula P) : (forceSeven p).belowLevel 15 := by
  induction p <;> simp_all [forceSeven,Formula.belowLevel]

private theorem forceSeven_map {P Q : Type} (f : P → Q) (p : Formula P) :
    mapFormula f (forceSeven p) = forceSeven (mapFormula f p) := by
  induction p <;> simp_all [forceSeven,mapFormula]

private theorem forceSeven_eval (r : Membership A) (p : Formula A) (v : Nat → A) :
    (forceSeven p).eval r v ↔ p.eval (fun _ => r 7) v := by
  induction p generalizing v <;> simp_all [forceSeven,Formula.eval]

private theorem pairCode_map {P Q : Type} (f : P → Q) (a b p t : Nat) :
    mapFormula f (pairCode a b p t) = pairCode a b p t := rfl

private def pairClosureLaw : Formula Empty :=
  .impl (.mem 14 (.var 0) (.var 1)) (.impl (.mem 7 (.var 2) (.var 1))
    (.impl (.mem 7 (.var 3) (.var 1)) (.impl (forceSeven (pairCode 2 3 4 5))
      (.mem 7 (.var 4) (.var 1)))))

private theorem pairClosureLaw_low : pairClosureLaw.belowLevel 15 := by
  simp [pairClosureLaw,forceSeven_low,Formula.belowLevel]

private theorem pairClosureLaw_correct (r : Membership A) :
    OpenValid r pairClosureLaw ↔ GroundPairClosure r := by
  have read (v : Nat → A) : (mapFormula (Empty.elim : Empty → A) pairClosureLaw).eval r v ↔
      (r 14 (v 0) (v 1) → r 7 (v 2) (v 1) → r 7 (v 3) (v 1) →
        Pair1 (fun _ => r 7) (v 2) (v 3) (v 4) → r 7 (v 4) (v 1)) := by
    simp only [pairClosureLaw,mapFormula,mapTerm,Formula.eval,Term.eval,forceSeven_map,pairCode_map,
      forceSeven_eval,pairCode_correct _ (by decide : 2 < 5) (by decide : 3 < 5) (by decide : 4 < 5)]
  constructor
  · intro H i u x y p hi hx hy hq
    let v (n : Nat) : A := ![i,u,x,y,p] ⟨n % 5,Nat.mod_lt n (by decide)⟩
    exact (read v).mp (H v) hi hx hy hq
  · exact fun H v => (read v).mpr (H _ _ _ _ _)

/-- Recover pair closure on the entire label rank, including pairs
whose labels were initially presented outside the stage subtype. -/
theorem diagram_pair_closed [Nonempty A] {names : Nat → A} (D : CountableDiagram m names)
    (H : GlobalRankFacts D.r) (ground : GroundPairClosure m) {u index : D.B}
    (marked : D.r 14 index u) :
    PairClosed (first D.r) (fun x => D.r 7 x.val u) := by
  let : Nonempty D.B := D.inhabited
  have law := (pairClosureLaw_correct D.r).mp
    ((D.transfer_open pairClosureLaw 15 pairClosureLaw_low).mp ((pairClosureLaw_correct m).mpr ground))
  intro x y p hx hy pair
  exact law _ _ _ _ _ marked hx hy (label_pair_global D.r H pair)

open MLEST.HUInfinity

private theorem ground_member_labels [Nonempty A] {I : Type} [LinearOrder I] {κ δ : Cardinal}
    (G : LargeArrayData I m κ δ) {x y : G.Node} (h : G.auxiliaryMembership 7 x y) :
    ∃ a b, x = G.labelNode a ∧ y = G.labelNode b ∧ m 1 a b := by
  rcases x with (left | _)
  · rcases y with (right | _)
    · cases left <;> cases right
      all_goals first | exact False.elim h | exact ⟨_,_,rfl,rfl,h⟩
    · cases left <;> exact False.elim h
  · rcases y with (right | _)
    · cases right <;> simp [LargeArrayData.auxiliaryMembership] at h
    · exact False.elim h

theorem ground_pair_closed [Nonempty A] {I : Type} [LinearOrder I] {κ δ : Cardinal}
    (G : LargeArrayData I m κ δ) (rank power : I → A)
    (closed : ∀ i, PairClosed m (fun x => m 1 x (rank i))) :
    GroundPairClosure (G.withRankMarks rank power) := by
  rintro _ _ x y p ⟨i,rfl,rfl⟩ hx hy pair
  obtain ⟨a,_,rfl,ea,ma⟩ := ground_member_labels G hx
  obtain ⟨b,_,rfl,eb,mb⟩ := ground_member_labels G hy
  obtain ⟨s,t,S,T,P⟩ := pair
  obtain ⟨_,c,_,rfl,_⟩ := ground_member_labels G ((S (G.labelNode a)).mpr rfl)
  obtain ⟨_,d,_,rfl,_⟩ := ground_member_labels G ((T (G.labelNode a)).mpr (Or.inl rfl))
  obtain ⟨_,q,_,rfl,_⟩ := ground_member_labels G ((P (G.labelNode c)).mpr (Or.inl rfl))
  have eq {x y : A} (h : G.labelNode x = G.labelNode y) : x = y :=
    LargeArrayData.Atom.label.inj (Sum.inl.inj h)
  have pair' : Pair1 m a b q := by
    refine ⟨c,d,fun z => ?_,fun z => ?_,fun z => ?_⟩
    · exact (S (G.labelNode z)).trans ⟨eq,congrArg G.labelNode⟩
    · exact (T (G.labelNode z)).trans
        (or_congr ⟨eq,congrArg G.labelNode⟩ ⟨eq,congrArg G.labelNode⟩)
    · exact (P (G.labelNode z)).trans
        (or_congr ⟨eq,congrArg G.labelNode⟩ ⟨eq,congrArg G.labelNode⟩)
  exact closed i a b q ((eq ea).symm ▸ ma) ((eq eb).symm ▸ mb) pair'

open Cardinal LargeSeed

/-- The same concrete pure ranks used for protection and separation
are closed under the exact first pair codes. -/
theorem concrete_ground_pair_closed {I : Type} [LinearOrder I]
    [IsWellOrder I (LT.lt : I → I → Prop)] {δ : Cardinal.{0}} (hδ : aleph0 ≤ δ)
    (hi : #I ≤ δ)
    [Nonempty (Carrier (height ((2 : Cardinal) ^ rankProtection δ)))]
    (G : LargeArrayData I (membership (height ((2 : Cardinal) ^ rankProtection δ)))
      ((2 : Cardinal) ^ rankProtection δ) δ) :
    GroundPairClosure (G.withRankMarks (movingRankLabel hδ hi) (movingPowerLabel hδ hi)) :=
  ground_pair_closed G _ _ (movingRankLabel_pair_closed hδ hi)


open MLEST.UniformTopos.FWindow

/-- All inputs beyond the concrete window and its rank markers are
ground facts. No comprehension premise on the extracted model remains. -/
theorem window_stratified_comprehension_from_ground [Nonempty A] {names : Nat → A}
    (D : CountableDiagram m names) (L : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (globalLaw : AuxValid m globalRankLaw) (chainLaw : AuxValid m rankChainLaw)
    (separate : GroundSeparation m) (closed : GroundPairClosure m) (algebra : GroundLabelAlgebra m)
    (uMark : D.r 14 (D.c 0) W.upper.val)
    (pMark : D.r 15 (D.c (-2)) W.lowerPower.val) : HasStratifiedWindow D L W := by
  let : Nonempty D.B := D.inhabited
  let global := D.globalRankFacts globalLaw
  have chain := (rankChainLaw_correct D.r).mp ((D.transfer _ _ rankChainLaw_low).mp chainLaw)
  have cMark : D.r 14 (D.c (-2)) (D.evenStages.j W.upper.val) := by
    have h := (D.evenStages.preserves 14 (D.evenStages.c 0) W.upper.val (by decide)).mp uMark
    rw [D.evenStages.shift 0] at h
    exact h
  exact window_stratified_comprehension D L W global separate uMark pMark
    (D.globalLabel_ext global algebra) (D.globalLabel_firstFinite algebra)
    (diagram_pair_closed D global closed uMark)
    (chain _ _ _ _ (D.ordered (-2) 0 (by decide)) cMark uMark)

end LabelReadout



open MLEST.UniformTopos.FWindow

/-- The interpreted signature and scheme, expressed solely in the
original carrier and its actual first pair codes. -/
def HasStratifiedRank {F : ShiftFrame A E} (W : RankWindow F) (marker : A) : Prop :=
  ∃ N : Signature {x : A // W.Carrier x},
    (∀ a b, N.mem a b ↔ W.InterpretedMem a.val b.val) ∧
    (∀ a, N.isSet a ↔ W.IsSet a.val) ∧
    (∀ a b, TaggedPair F.membership marker a.val b.val (N.pair a b).val) ∧
    ∀ (depth : Nat → Nat) (p : SFormula depth) (v : Nat → {x : A // W.Carrier x}) i,
      ∃ s, N.isSet s ∧ ∀ x, N.mem x s ↔ p.eval N (put v i x)

namespace LabelReadout

open MLEST.Reference
open MLEST.HUInfinity MLEST.HUInfinity.ER
open MLEST.UniformTopos.FWindow

def GroundRankTransitive (r : Membership A) : Prop :=
  ∀ i u x y, r 14 i u → r 7 x y → r 7 y u → r 7 x u

private def transitiveLaw : Formula Empty :=
  .impl (.mem 14 (.var 0) (.var 1))
    (.impl (.mem 7 (.var 2) (.var 3))
      (.impl (.mem 7 (.var 3) (.var 1)) (.mem 7 (.var 2) (.var 1))))

private theorem transitiveLaw_low : transitiveLaw.belowLevel 15 := by
  simp [transitiveLaw,Formula.belowLevel]

private theorem transitiveLaw_correct (r : Membership A) :
    OpenValid r transitiveLaw ↔ GroundRankTransitive r := by
  have read (v : Nat → A) : (mapFormula (Empty.elim : Empty → A) transitiveLaw).eval r v ↔
      (r 14 (v 0) (v 1) → r 7 (v 2) (v 3) → r 7 (v 3) (v 1) → r 7 (v 2) (v 1)) := Iff.rfl
  constructor
  · intro H i u x y hi hx hy
    let v (n : Nat) : A := ![i,u,x,y] ⟨n % 4,Nat.mod_lt n (by decide)⟩
    exact (read v).mp (H v) hi hx hy
  · exact fun H v => (read v).mpr (H _ _ _ _)

theorem ground_marked_transitive [Nonempty A] {I : Type} [LinearOrder I] {κ δ : Cardinal}
    (G : LargeArrayData I m κ δ) (rank power : I → A) (ht : ∀ i, Trans m (rank i)) :
    GroundRankTransitive (G.withRankMarks rank power) := by
  rintro _ _ x y ⟨i,rfl,rfl⟩ hx hy
  obtain ⟨a,b,rfl,eb,hab⟩ := ground_member_labels G hx
  obtain ⟨b',_,rfl,ec,hbc⟩ := ground_member_labels G hy
  have eq₁ : b' = b := LargeArrayData.Atom.label.inj (Sum.inl.inj eb)
  have eq₂ := LargeArrayData.Atom.label.inj (Sum.inl.inj ec)
  exact ht i a b (eq₁ ▸ hab) (eq₁ ▸ eq₂.symm ▸ hbc)

private theorem global_stage_pair [Nonempty A] {names : Nat → A}
    (D : CountableDiagram m names) (L : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (global : GlobalRankFacts D.r)
    (uMark : D.r 14 (D.c 0) W.upper.val)
    (trans : ∀ x y, D.r 7 x y → D.r 7 y W.upper.val → D.r 7 x W.upper.val)
    {a b p : D.evenStages.eraseMarks.Upper} (hp : W.Carrier p)
    (pair : Pair1 (fun _ => D.r 7) a.val b.val p.val) :
    Pair1 (D.evenStages.eraseMarks.frame L).membership a b p := by
  obtain ⟨s,t,S,T,P⟩ := pair
  let s' : D.evenStages.eraseMarks.Upper :=
    ⟨s,global.rankStable _ _ _ uMark (trans _ _ ((P s).mpr (Or.inl rfl)) hp.2)⟩
  let t' : D.evenStages.eraseMarks.Upper :=
    ⟨t,global.rankStable _ _ _ uMark (trans _ _ ((P t).mpr (Or.inr rfl)) hp.2)⟩
  let F := D.evenStages.eraseMarks.frame L
  have read (x y : D.evenStages.eraseMarks.Upper) : F.membership 1 x y ↔ D.r 7 x.val y.val :=
    (F.mem1 _ _).trans (and_iff_right rfl)
  refine ⟨s',t',fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact (read x s').trans ((S x.val).trans Subtype.coe_inj)
  · exact (read x t').trans ((T x.val).trans (or_congr Subtype.coe_inj Subtype.coe_inj))
  · exact (read x p).trans ((P x.val).trans (or_congr
      (show x.val = s'.val ↔ x = s' from Subtype.coe_inj)
      (show x.val = t'.val ↔ x = t' from Subtype.coe_inj)))

/-- The two exact pair graphs restrict together because all their
intermediate labels lie in the transitive protected upper rank. -/
theorem global_stage_taggedPair [Nonempty A] {names : Nat → A}
    (D : CountableDiagram m names) (L : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (global : GlobalRankFacts D.r)
    (uMark : D.r 14 (D.c 0) W.upper.val)
    (trans : ∀ x y, D.r 7 x y → D.r 7 y W.upper.val → D.r 7 x W.upper.val)
    {marker a b p : D.evenStages.eraseMarks.Upper} (hp : W.Carrier p)
    (pair : TaggedPair (fun _ => D.r 7) marker.val a.val b.val p.val) :
    TaggedPair (D.evenStages.eraseMarks.frame L).membership marker a b p := by
  obtain ⟨q,Q,P⟩ := pair
  have hq : D.r 7 q W.upper.val := by
    obtain ⟨_,t,_,T,S⟩ := P
    exact trans _ _ ((T q).mpr (Or.inr rfl)) (trans _ _ ((S t).mpr (Or.inr rfl)) hp.2)
  let q' : D.evenStages.eraseMarks.Upper := ⟨q,global.rankStable _ _ _ uMark hq⟩
  exact ⟨q',global_stage_pair D L W global uMark trans (⟨rfl,hq⟩ : W.Carrier q') Q,
    global_stage_pair D L W global uMark trans hp P⟩

/-- The extracted model satisfies the complete typed comprehension
scheme for the same carrier, sethood and exact stage pair marker. -/
theorem window_stratified_rank_from_ground [Nonempty A] {names : Nat → A}
    (D : CountableDiagram m names) (L : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (globalLaw : AuxValid m globalRankLaw) (chainLaw : AuxValid m rankChainLaw)
    (separate : GroundSeparation m) (closed : GroundPairClosure m) (algebra : GroundLabelAlgebra m)
    (groundTrans : GroundRankTransitive m)
    (uMark : D.r 14 (D.c 0) W.upper.val)
    (pMark : D.r 15 (D.c (-2)) W.lowerPower.val) :
    let F := D.evenStages.eraseMarks.frame L
    HasStratifiedRank W (F.inc (F.j W.upper)) := by
  let : Nonempty D.B := D.inhabited
  have trans := (transitiveLaw_correct D.r).mp
    ((D.transfer_open _ _ transitiveLaw_low).mp ((transitiveLaw_correct m).mpr groundTrans))
  obtain ⟨N,mem,set,pair,comp⟩ :=
    window_stratified_comprehension_from_ground D L W globalLaw chainLaw separate closed algebra uMark pMark
  exact ⟨N,mem,set,fun a b => global_stage_taggedPair D L W (D.globalRankFacts globalLaw)
    uMark (fun x y => trans _ _ x y uMark) (N.pair a b).property (pair a b),comp⟩

end LabelReadout

end MLEST.UniformTopos.FStratifiedReadout

#print axioms MLEST.UniformTopos.FStratifiedReadout.Coordinates.formulaCode_eval
#print axioms MLEST.UniformTopos.FStratifiedReadout.Coordinates.stratified_comprehension
#print axioms MLEST.UniformTopos.FStratifiedReadout.rank_stratified_comprehension
#print axioms MLEST.UniformTopos.FStratifiedReadout.LabelReadout.diagram_first_separation
#print axioms MLEST.UniformTopos.FStratifiedReadout.LabelReadout.concrete_ground_first_separation
#print axioms MLEST.UniformTopos.FStratifiedReadout.LabelReadout.window_stratified_comprehension
#print axioms MLEST.UniformTopos.FStratifiedReadout.LabelReadout.diagram_pair_closed
#print axioms MLEST.UniformTopos.FStratifiedReadout.LabelReadout.concrete_ground_pair_closed
#print axioms MLEST.UniformTopos.FStratifiedReadout.LabelReadout.window_stratified_comprehension_from_ground
#print axioms MLEST.UniformTopos.FStratifiedReadout.LabelReadout.window_stratified_rank_from_ground
