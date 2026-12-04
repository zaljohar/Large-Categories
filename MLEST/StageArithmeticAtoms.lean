import MLEST.NamedArithmeticSeedData
import MLEST.ArithmeticClosedSchemas

/-! Stage-local atomic arithmetic queries. Slots 0..4 are local scratch
variables, never arithmetic variables. The only parameters are the six
synchronously named stage/seed objects. -/
noncomputable section
namespace MLEST.Reference.StageArithmetic
open MLEST.CompositionArithmetic

abbrev P := Fin 6
abbrev T := MLEST.Term P
abbrev Q := MLEST.Formula P

abbrev stage : T := .par 0
abbrev numCode : T := .par 1
abbrev zeroCode : T := .par 2
abbrev succCode : T := .par 3
abbrev addCode : T := .par 4
abbrev mulCode : T := .par 5

def labelGuard (x : T) : Q := .mem 5 stage x
def numberGuard (x : T) : Q := .conj (labelGuard x) (.mem 8 x numCode)
def codeGuard (x : T) : Q := .mem 6 stage x
def setGuard (x : T) : Q := .conj (codeGuard x)
  (.all 4 (.impl (labelGuard (.var 4)) (.impl (.mem 8 (.var 4) x) (.mem 8 (.var 4) numCode))))

def allLabel (i : Nat) (p : Q) : Q := .all i (.impl (labelGuard (.var i)) p)
def exLabel (i : Nat) (p : Q) : Q := .ex i (.conj (labelGuard (.var i)) p)

def singletonQ (x s : T) : Q :=
  allLabel 4 (.iff (.mem 7 (.var 4) s) (.eq (.var 4) x))
def doubletonQ (x y s : T) : Q :=
  allLabel 4 (.iff (.mem 7 (.var 4) s) (.disj (.eq (.var 4) x) (.eq (.var 4) y)))
def pairQ (x y p : T) : Q :=
  exLabel 2 (exLabel 3 (.conj (singletonQ x (.var 2))
    (.conj (doubletonQ x y (.var 3)) (doubletonQ (.var 2) (.var 3) p))))
def tripleQ (x y z p : T) : Q :=
  exLabel 1 (.conj (pairQ y z (.var 1)) (pairQ x (.var 1) p))
def graph2Q (g x y : T) : Q := exLabel 0 (.conj (pairQ x y (.var 0)) (.mem 8 (.var 0) g))
def graph3Q (g x y z : T) : Q := exLabel 0 (.conj (tripleQ x y z (.var 0)) (.mem 8 (.var 0) g))

-- An input term may refer to a parameter or to a variable above the
-- indicated scratch range. These bounds make capture avoidance explicit.
def Safe (slots : List Nat) : T → Prop
  | .par _ => True
  | .var n => n ∉ slots

abbrev value {Y : Type} (ρ : P → Y) (w : Nat → Y) (t : T) := (mapTerm ρ t).eval w
abbrev truth {Y : Type} (m : Membership Y) (ρ : P → Y) (w : Nat → Y) (p : Q) :=
  (mapFormula ρ p).eval m w

theorem safe_mono {a b : List Nat} {t : T} (h : Safe b t) (hab : a ⊆ b) : Safe a t := by
  cases t with
  | par p => trivial
  | var i => exact fun hi => h (hab hi)

theorem value_put {Y : Type} (ρ : P → Y) (w : Nat → Y) (t : T) (i : Nat) (a : Y)
    (h : Safe [i] t) : value ρ (put w i a) t = value ρ w t := by
  cases t with
  | par p => rfl
  | var j =>
    have hj : j ≠ i := by simpa [Safe] using h
    simp [value,mapTerm,MLEST.Term.eval,put,hj]

/-- The first-membership label domain of a single stage. Reservoir code
membership is a separate relation, not first membership. -/
structure Labels {X Y : Type} (m₁ : Membership X) (m : Membership Y) (ρ : P → Y) where
  label : X → Y
  injective : Function.Injective label
  guard : ∀ y, m 5 (ρ 0) y ↔ ∃ x, label x = y
  first : ∀ a b, m 7 (label a) (label b) ↔ m₁ 1 a b

namespace Labels
variable {X Y : Type} {m₁ : Membership X} {m : Membership Y} {ρ : P → Y}
variable (L : Labels m₁ m ρ)

theorem allLabel_correct (w : Nat → Y) (i : Nat) (q : Q) :
    truth m ρ w (allLabel i q) ↔ ∀ x, truth m ρ (put w i (L.label x)) q := by
  change (∀ y, m 5 (ρ 0) (put w i y i) → truth m ρ (put w i y) q) ↔ _
  simp only [put,ite_true]
  constructor
  · intro h x; exact h _ ((L.guard _).mpr ⟨x,rfl⟩)
  · intro h y hy; obtain ⟨x,rfl⟩ := (L.guard y).mp hy; exact h x

theorem exLabel_correct (w : Nat → Y) (i : Nat) (q : Q) :
    truth m ρ w (exLabel i q) ↔ ∃ x, truth m ρ (put w i (L.label x)) q := by
  change (∃ y, m 5 (ρ 0) (put w i y i) ∧ truth m ρ (put w i y) q) ↔ _
  simp only [put,ite_true]
  constructor
  · rintro ⟨y,hy,h⟩; obtain ⟨x,rfl⟩ := (L.guard y).mp hy; exact ⟨x,h⟩
  · rintro ⟨x,h⟩; exact ⟨_,(L.guard _).mpr ⟨x,rfl⟩,h⟩

theorem singleton_correct (w : Nat → Y) (x s : T) (a b : X)
    (hx : Safe [4] x) (hs : Safe [4] s) (ha : value ρ w x = L.label a)
    (hb : value ρ w s = L.label b) :
    truth m ρ w (singletonQ x s) ↔ Singleton1 m₁ a b := by
  rw [singletonQ,L.allLabel_correct]
  change (∀ u : X, (m 7 (put w 4 (L.label u) 4) (value ρ (put w 4 (L.label u)) s) ↔
    put w 4 (L.label u) 4 = value ρ (put w 4 (L.label u)) x)) ↔ _
  simp only [value_put ρ w x 4 _ hx,value_put ρ w s 4 _ hs,ha,hb,put,ite_true,L.first]
  exact forall_congr' (fun u => iff_congr Iff.rfl ⟨fun h => L.injective h, congrArg L.label⟩)

theorem doubleton_correct (w : Nat → Y) (x y s : T) (a b c : X)
    (hx : Safe [4] x) (hy : Safe [4] y) (hs : Safe [4] s)
    (ha : value ρ w x = L.label a) (hb : value ρ w y = L.label b)
    (hc : value ρ w s = L.label c) :
    truth m ρ w (doubletonQ x y s) ↔ Doubleton1 m₁ a b c := by
  rw [doubletonQ,L.allLabel_correct]
  change (∀ u : X, (m 7 (put w 4 (L.label u) 4) (value ρ (put w 4 (L.label u)) s) ↔
    put w 4 (L.label u) 4 = value ρ (put w 4 (L.label u)) x ∨
    put w 4 (L.label u) 4 = value ρ (put w 4 (L.label u)) y)) ↔ _
  simp only [value_put ρ w x 4 _ hx,value_put ρ w y 4 _ hy,value_put ρ w s 4 _ hs,
    ha,hb,hc,put,ite_true,L.first]
  exact forall_congr' (fun u => iff_congr Iff.rfl (or_congr ⟨fun h => L.injective h, congrArg L.label⟩ ⟨fun h => L.injective h, congrArg L.label⟩))

/-- The two intermediate codes are quantified over this stage, and the
membership tests in the defining singletons/doubletons use this same stage. -/
theorem pair_correct (w : Nat → Y) (x y p : T) (a b c : X)
    (hx : Safe [2,3,4] x) (hy : Safe [2,3,4] y) (hp : Safe [2,3,4] p)
    (ha : value ρ w x = L.label a) (hb : value ρ w y = L.label b)
    (hc : value ρ w p = L.label c) : truth m ρ w (pairQ x y p) ↔ Pair1 m₁ a b c := by
  rw [pairQ,L.exLabel_correct,Pair1]
  apply exists_congr; intro s
  rw [L.exLabel_correct]
  apply exists_congr; intro t
  let v := put (put w 2 (L.label s)) 3 (L.label t)
  have keep (q : T) (h : Safe [2,3,4] q) : value ρ v q = value ρ w q := by
    dsimp only [v]
    rw [value_put ρ _ q 3 _ (safe_mono h (by intro i hi; simp at hi ⊢ <;> tauto)),
      value_put ρ _ q 2 _ (safe_mono h (by intro i hi; simp at hi ⊢ <;> tauto))]
  have vs : value ρ v (.var 2) = L.label s := rfl
  have vt : value ρ v (.var 3) = L.label t := rfl
  change (truth m ρ v (singletonQ x (.var 2)) ∧
    truth m ρ v (doubletonQ x y (.var 3)) ∧
    truth m ρ v (doubletonQ (.var 2) (.var 3) p)) ↔ _
  exact and_congr
    (L.singleton_correct v x (.var 2) a s (safe_mono hx (by intro i hi; simp at hi ⊢ <;> tauto)) (by simp [Safe])
      ((keep x hx).trans ha) vs)
    (and_congr (L.doubleton_correct v x y (.var 3) a b t
      (safe_mono hx (by intro i hi; simp at hi ⊢ <;> tauto)) (safe_mono hy (by intro i hi; simp at hi ⊢ <;> tauto)) (by simp [Safe])
      ((keep x hx).trans ha) ((keep y hy).trans hb) vt)
      (L.doubleton_correct v (.var 2) (.var 3) p s t c
        (by simp [Safe]) (by simp [Safe]) (safe_mono hp (by intro i hi; simp at hi ⊢ <;> tauto)) vs vt ((keep p hp).trans hc)))

theorem triple_correct (w : Nat → Y) (x y z p : T) (a b c d : X)
    (hx : Safe [1,2,3,4] x) (hy : Safe [1,2,3,4] y) (hz : Safe [1,2,3,4] z)
    (hp : Safe [1,2,3,4] p) (ha : value ρ w x = L.label a)
    (hb : value ρ w y = L.label b) (hc : value ρ w z = L.label c)
    (hd : value ρ w p = L.label d) : truth m ρ w (tripleQ x y z p) ↔ Triple1 m₁ a b c d := by
  rw [tripleQ,L.exLabel_correct,Triple1]
  apply exists_congr; intro q
  let v := put w 1 (L.label q)
  have keep (t : T) (h : Safe [1,2,3,4] t) : value ρ v t = value ρ w t :=
    value_put ρ w t 1 _ (safe_mono h (by intro i hi; simp at hi ⊢ <;> tauto))
  have vq : value ρ v (.var 1) = L.label q := rfl
  change (truth m ρ v (pairQ y z (.var 1)) ∧ truth m ρ v (pairQ x (.var 1) p)) ↔ _
  exact and_congr
    (L.pair_correct v y z (.var 1) b c q (safe_mono hy (by intro i hi; simp at hi ⊢ <;> tauto))
      (safe_mono hz (by intro i hi; simp at hi ⊢ <;> tauto)) (by simp [Safe]) ((keep y hy).trans hb) ((keep z hz).trans hc) vq)
    (L.pair_correct v x (.var 1) p a q d (safe_mono hx (by intro i hi; simp at hi ⊢ <;> tauto)) (by simp [Safe])
      (safe_mono hp (by intro i hi; simp at hi ⊢ <;> tauto)) ((keep x hx).trans ha) vq ((keep p hp).trans hd))

theorem graph2_correct (w : Nat → Y) (g x y : T) (a b : X) (s : Set X)
    (hg : Safe [0] g) (hx : Safe [0,1,2,3,4] x) (hy : Safe [0,1,2,3,4] y)
    (ha : value ρ w x = L.label a) (hb : value ρ w y = L.label b)
    (ht : ∀ u, m 8 (L.label u) (value ρ w g) ↔ u ∈ s) :
    truth m ρ w (graph2Q g x y) ↔ ∃ p, Pair1 m₁ a b p ∧ p ∈ s := by
  rw [graph2Q,L.exLabel_correct]
  apply exists_congr; intro p
  let v := put w 0 (L.label p)
  change (truth m ρ v (pairQ x y (.var 0)) ∧ m 8 (L.label p) (value ρ v g)) ↔ _
  exact and_congr (L.pair_correct v x y (.var 0) a b p (safe_mono hx (by intro i hi; simp at hi ⊢ <;> tauto))
    (safe_mono hy (by intro i hi; simp at hi ⊢ <;> tauto)) (by simp [Safe])
    ((value_put ρ w x 0 _ (safe_mono hx (by intro i hi; simp at hi ⊢ <;> tauto))).trans ha)
    ((value_put ρ w y 0 _ (safe_mono hy (by intro i hi; simp at hi ⊢ <;> tauto))).trans hb) rfl)
    (by dsimp only [v]; rw [value_put ρ w g 0 _ hg]; exact ht p)

theorem graph3_correct (w : Nat → Y) (g x y z : T) (a b c : X) (s : Set X)
    (hg : Safe [0] g) (hx : Safe [0,1,2,3,4] x) (hy : Safe [0,1,2,3,4] y)
    (hz : Safe [0,1,2,3,4] z) (ha : value ρ w x = L.label a)
    (hb : value ρ w y = L.label b) (hc : value ρ w z = L.label c)
    (ht : ∀ u, m 8 (L.label u) (value ρ w g) ↔ u ∈ s) :
    truth m ρ w (graph3Q g x y z) ↔ ∃ p, Triple1 m₁ a b c p ∧ p ∈ s := by
  rw [graph3Q,L.exLabel_correct]
  apply exists_congr; intro p
  let v := put w 0 (L.label p)
  change (truth m ρ v (tripleQ x y z (.var 0)) ∧ m 8 (L.label p) (value ρ v g)) ↔ _
  exact and_congr (L.triple_correct v x y z (.var 0) a b c p (safe_mono hx (by intro i hi; simp at hi ⊢ <;> tauto))
    (safe_mono hy (by intro i hi; simp at hi ⊢ <;> tauto)) (safe_mono hz (by intro i hi; simp at hi ⊢ <;> tauto)) (by simp [Safe])
    ((value_put ρ w x 0 _ (safe_mono hx (by intro i hi; simp at hi ⊢ <;> tauto))).trans ha)
    ((value_put ρ w y 0 _ (safe_mono hy (by intro i hi; simp at hi ⊢ <;> tauto))).trans hb)
    ((value_put ρ w z 0 _ (safe_mono hz (by intro i hi; simp at hi ⊢ <;> tauto))).trans hc) rfl)
    (by dsimp only [v]; rw [value_put ρ w g 0 _ hg]; exact ht p)

/-- A set-quantifier guard asks for an actual reservoir code, whose
extension on the stage is a subset of the named number domain. -/
theorem setGuard_correct (w : Nat → Y) (s : T) (hs : Safe [4] s) :
    truth m ρ w (setGuard s) ↔ m 6 (ρ 0) (value ρ w s) ∧
      ∀ x : X, m 8 (L.label x) (value ρ w s) → m 8 (L.label x) (ρ 1) := by
  change (m 6 (ρ 0) (value ρ w s) ∧ truth m ρ w
    (allLabel 4 (.impl (.mem 8 (.var 4) s) (.mem 8 (.var 4) numCode)))) ↔ _
  rw [L.allLabel_correct]
  apply and_congr Iff.rfl
  apply forall_congr'; intro x
  change (m 8 (L.label x) (value ρ (put w 4 (L.label x)) s) → m 8 (L.label x) (ρ 1)) ↔ _
  rw [value_put ρ w s 4 _ hs]


end Labels
end MLEST.Reference.StageArithmetic
