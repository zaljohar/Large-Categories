import MLEST.FirstPASeedArrays
import MLEST.ArithmeticGraphExtractionCore

/-! Native reification for the final consistency argument. The same compiler
is used for full first-natural PA and for the designated second-order domain.
No new arithmetic structure or elementary-transfer assumption is introduced. -/
noncomputable section
namespace MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational
open MLEST.CompositionArithmetic.InternalCat

variable {P A : Type}
abbrev F (P : Type) := MLEST.Formula P
abbrev T (P : Type) := MLEST.Term P
abbrev val (t : P → A) (w : Nat → A) (a : T P) := (mapTerm t a).eval w
abbrev sat (m : Membership A) (t : P → A) (w : Nat → A) (p : F P) := (mapFormula t p).eval m w

-- Template substitution: outer variables occupy slots below d, while the
-- lexical binders of the inserted template occupy d+i. Parameters are unchanged.
def plugTerm (e : Nat → T P) : T P → T P
  | .var i => e i
  | .par p => .par p

def plug (d : Nat) (e : Nat → T P) : F P → F P
  | .eq a b => .eq (plugTerm e a) (plugTerm e b)
  | .mem k a b => .mem k (plugTerm e a) (plugTerm e b)
  | .neg p => .neg (plug d e p)
  | .conj p q => .conj (plug d e p) (plug d e q)
  | .disj p q => .disj (plug d e p) (plug d e q)
  | .impl p q => .impl (plug d e p) (plug d e q)
  | .iff p q => .iff (plug d e p) (plug d e q)
  | .all i p => .all (d+i) (plug d (put e i (.var (d+i))) p)
  | .ex i p => .ex (d+i) (plug d (put e i (.var (d+i))) p)

def Bounded (d : Nat) : T P → Prop
  | .par _ => True
  | .var i => i < d

def Good (d : Nat) (e : Nat → T P) : Prop :=
  ∀ i, Bounded d (e i) ∨ e i = .var (d+i)

theorem good_put {d : Nat} {e : Nat → T P} (h : Good d e) (i : Nat) :
    Good d (put e i (.var (d+i))) := by
  intro j
  by_cases hj : j=i
  · subst j; simp [put]
  · simpa [put,hj] using h j

theorem val_bound_keep (t : P → A) (w : Nat → A) (a : T P) {d k : Nat}
    (ha : Bounded d a) (hk : d ≤ k) (x : A) : val t (put w k x) a = val t w a := by
  cases a with
  | par p => rfl
  | var i =>
    have hi : i ≠ k := by change i < d at ha; omega
    simp [val,mapTerm,MLEST.Term.eval,put,hi]

theorem plugVal_put (t : P → A) (w : Nat → A) (d : Nat) (e : Nat → T P)
    (h : Good d e) (i : Nat) (x : A) :
    (fun j => val t (put w (d+i) x) (put e i (.var (d+i)) j)) =
      put (fun j => val t w (e j)) i x := by
  funext j
  by_cases hj : j=i
  · subst j; simp [val,put,mapTerm,MLEST.Term.eval]
  · simp only [put,if_neg hj]
    rcases h j with hb | he
    · exact val_bound_keep t w _ hb (by omega) x
    · have hn : d+j ≠ d+i := by omega
      simp [val,he,mapTerm,MLEST.Term.eval,put,hn,hj]

theorem plug_low (d : Nat) (e : Nat → T P) (p : F P) (n : Nat) :
    (plug d e p).belowLevel n ↔ p.belowLevel n := by
  induction p generalizing e <;> simp [plug,MLEST.Formula.belowLevel, *]

theorem plug_correct (m : Membership A) (t : P → A) (w : Nat → A)
    (d : Nat) (e : Nat → T P) (h : Good d e) (p : F P) :
    sat m t w (plug d e p) ↔ sat m t (fun i => val t w (e i)) p := by
  induction p generalizing e w with
  | eq a b =>
    have ht (a : T P) : val t w (plugTerm e a) = val t (fun i => val t w (e i)) a := by cases a <;> rfl
    simp only [sat,plug,mapFormula,MLEST.Formula.eval,ht]
  | mem k a b =>
    have ht (a : T P) : val t w (plugTerm e a) = val t (fun i => val t w (e i)) a := by cases a <;> rfl
    simp only [sat,plug,mapFormula,MLEST.Formula.eval,ht]
  | neg p ih => exact not_congr (ih w e h)
  | conj p q ihp ihq => exact and_congr (ihp w e h) (ihq w e h)
  | disj p q ihp ihq => exact or_congr (ihp w e h) (ihq w e h)
  | impl p q ihp ihq => exact imp_congr (ihp w e h) (ihq w e h)
  | iff p q ihp ihq => exact iff_congr (ihp w e h) (ihq w e h)
  | all i p ih =>
    change (∀ x, sat m t (put w (d+i) x) (plug d (put e i (.var (d+i))) p)) ↔ _
    apply forall_congr'; intro x
    rw [ih _ _ (good_put h i),plugVal_put t w d e h i x]
  | ex i p ih =>
    change (∃ x, sat m t (put w (d+i) x) (plug d (put e i (.var (d+i))) p)) ↔ _
    apply exists_congr; intro x
    rw [ih _ _ (good_put h i),plugVal_put t w d e h i x]

-- The templates only use the displayed argument slots 0,1,2.
def args (a b c : T P) : Nat → T P := fun i => if i=0 then a else if i=1 then b else c

def atom (p : F P) (d : Nat) (a b c : T P) := plug d (args a b c) p

theorem atom_correct (m : Membership A) (t : P → A) (w : Nat → A) (p : F P)
    (d : Nat) (a b c : T P) (ha : Bounded d a) (hb : Bounded d b) (hc : Bounded d c) :
    sat m t w (atom p d a b c) ↔
      sat m t (fun i => if i=0 then val t w a else if i=1 then val t w b else val t w c) p := by
  have hg : Good d (args a b c) := by
    intro i; left
    by_cases hi : i=0
    · simpa [args,hi] using ha
    · by_cases hj : i=1
      · simpa [args,hi,hj] using hb
      · simpa [args,hi,hj] using hc
  rw [atom,plug_correct m t w d _ hg]
  have he : (fun i => val t w (args a b c i)) =
      fun i => if i=0 then val t w a else if i=1 then val t w b else val t w c := by
    funext i
    by_cases hi : i=0 <;> by_cases hj : i=1 <;> simp [args,hi,hj]
  rw [he]

structure Signature (P : Type) where
  num : F P
  sets : F P
  zero : F P
  succ : F P
  add : F P
  mul : F P
  mem : F P

def Signature.low (s : Signature P) (n : Nat) : Prop :=
  s.num.belowLevel n ∧ s.sets.belowLevel n ∧ s.zero.belowLevel n ∧
    s.succ.belowLevel n ∧ s.add.belowLevel n ∧ s.mul.belowLevel n ∧ s.mem.belowLevel n

def guard (q : F P) (d : Nat) (x : T P) := atom q d x x x

def compile (s : Signature P) : RelFormula → Nat → (Nat → T P) → (Nat → T P) → F P
  | .eq i j, _, n, _ => .eq (n i) (n j)
  | .zero i, d, n, _ => guard s.zero d (n i)
  | .succ i j, d, n, _ => atom s.succ d (n i) (n j) (n j)
  | .add i j k, d, n, _ => atom s.add d (n i) (n j) (n k)
  | .mul i j k, d, n, _ => atom s.mul d (n i) (n j) (n k)
  | .mem i j, d, n, u => atom s.mem d (n i) (u j) (u j)
  | .neg p, d, n, u => .neg (compile s p d n u)
  | .conj p q, d, n, u => .conj (compile s p d n u) (compile s q d n u)
  | .allNum p, d, n, u => .all d (.impl (guard s.num (d+1) (.var d))
      (compile s p (d+1) (push (.var d) n) u))
  | .exNum p, d, n, u => .ex d (.conj (guard s.num (d+1) (.var d))
      (compile s p (d+1) (push (.var d) n) u))
  | .allSet p, d, n, u => .all d (.impl (guard s.sets (d+1) (.var d))
      (compile s p (d+1) n (push (.var d) u)))
  | .exSet p, d, n, u => .ex d (.conj (guard s.sets (d+1) (.var d))
      (compile s p (d+1) n (push (.var d) u)))

theorem compile_low (s : Signature P) {k : Nat} (h : s.low k) (p : RelFormula)
    (d : Nat) (n u : Nat → T P) : (compile s p d n u).belowLevel k := by
  rcases h with ⟨hN,hS,hZ,hSu,hA,hM,hMem⟩
  induction p generalizing d n u <;> simp [compile,guard,atom,plug_low,MLEST.Formula.belowLevel, *]

def tripleVal (a b c : A) : Nat → A := fun i => if i=0 then a else if i=1 then b else c

-- An exact reading requires the two guards to exhaust the interpreted sorts.
structure Reading {N S : Type} (m : Membership A) (t : P → A) (s : Signature P)
    (M : ArithModel N S) where
  num : N → A
  sets : S → A
  num_inj : Function.Injective num
  number : ∀ x, sat m t (fun _ => x) s.num ↔ ∃ a, num a = x
  subset : ∀ x, sat m t (fun _ => x) s.sets ↔ ∃ a, sets a = x
  zero : ∀ a, sat m t (fun _ => num a) s.zero ↔ M.zero = a
  succ : ∀ a b, sat m t (tripleVal (num a) (num b) (num b)) s.succ ↔ M.succ a = b
  add : ∀ a b c, sat m t (tripleVal (num a) (num b) (num c)) s.add ↔ M.add a b = c
  mul : ∀ a b c, sat m t (tripleVal (num a) (num b) (num c)) s.mul ↔ M.mul a b = c
  mem : ∀ a b, sat m t (tripleVal (num a) (sets b) (sets b)) s.mem ↔ M.mem a b

private theorem bound_raise {d : Nat} {a : T P} (h : Bounded d a) : Bounded (d+1) a := by
  cases a with
  | par _ => trivial
  | var i => change i < d at h; change i < d+1; omega
private theorem push_bound {d : Nat} {e : Nat → T P} (h : ∀ i, Bounded d (e i)) :
    ∀ i, Bounded (d+1) (push (.var d) e i) := by
  intro i; cases i with
  | zero => change d < d+1; omega
  | succ i => exact bound_raise (h i)
private theorem keep_push (t : P → A) (w : Nat → A) (d : Nat) (e : Nat → T P)
    (h : ∀ i, Bounded d (e i)) (x : A) (i : Nat) :
    val t (put w d x) (push (.var d) e i) = push x (fun j => val t w (e j)) i := by
  cases i with
  | zero => simp [val,push,put,mapTerm,MLEST.Term.eval]
  | succ i => exact val_bound_keep t w _ (h i) le_rfl x

namespace Reading
variable {N S : Type} {m : Membership A} {t : P → A} {s : Signature P} {M : ArithModel N S}
variable (R : Reading m t s M)
private theorem constantVal (a : A) : tripleVal a a a = fun _ => a := by
  funext i; simp [tripleVal]

theorem correct (p : RelFormula) (d : Nat) (n u : Nat → T P) (w : Nat → A)
    (v : Nat → N) (z : Nat → S) (hn : ∀ i, Bounded d (n i)) (hu : ∀ i, Bounded d (u i))
    (hv : ∀ i, val t w (n i) = R.num (v i)) (hz : ∀ i, val t w (u i) = R.sets (z i)) :
    sat m t w (compile s p d n u) ↔ p.eval M v z := by
  induction p generalizing d n u w v z with
  | eq i j =>
    change val t w (n i) = val t w (n j) ↔ v i = v j
    rw [hv,hv]; exact ⟨fun h => R.num_inj h,congrArg R.num⟩
  | zero i =>
    rw [compile,guard,atom_correct _ _ _ _ _ _ _ _ (hn i) (hn i) (hn i),hv]
    change sat m t (tripleVal _ _ _) s.zero ↔ _
    rw [constantVal]; exact R.zero _
  | succ i j =>
    rw [compile,atom_correct _ _ _ _ _ _ _ _ (hn i) (hn j) (hn j),hv,hv]
    exact R.succ _ _
  | add i j k =>
    rw [compile,atom_correct _ _ _ _ _ _ _ _ (hn i) (hn j) (hn k),hv,hv,hv]
    exact R.add _ _ _
  | mul i j k =>
    rw [compile,atom_correct _ _ _ _ _ _ _ _ (hn i) (hn j) (hn k),hv,hv,hv]
    exact R.mul _ _ _
  | mem i j =>
    rw [compile,atom_correct _ _ _ _ _ _ _ _ (hn i) (hu j) (hu j),hv,hz]
    exact R.mem _ _
  | neg p ih => exact not_congr (ih d n u w v z hn hu hv hz)
  | conj p q ihp ihq => exact and_congr (ihp d n u w v z hn hu hv hz) (ihq d n u w v z hn hu hv hz)
  | allNum p ih =>
    change (∀ x, sat m t (put w d x) (guard s.num (d+1) (.var d)) →
      sat m t (put w d x) (compile s p (d+1) (push (.var d) n) u)) ↔ ∀ a, p.eval M (push a v) z
    have hg (x : A) : sat m t (put w d x) (guard s.num (d+1) (.var d)) ↔ ∃ a, R.num a=x := by
      rw [guard,atom_correct _ _ _ _ _ _ _ _ (by change d<d+1;omega) (by change d<d+1;omega) (by change d<d+1;omega)]
      simpa [val,mapTerm,MLEST.Term.eval,put,tripleVal] using R.number x
    have hb (a : N) := ih (d+1) _ _ (put w d (R.num a)) (push a v) z (push_bound hn)
      (fun i => bound_raise (hu i))
      (fun i => by rw [keep_push t w d n hn]; cases i <;> simp [push,hv])
      (fun i => (val_bound_keep t w _ (hu i) le_rfl _).trans (hz i))
    constructor
    · intro H a; exact (hb a).mp (H _ ((hg _).mpr ⟨a,rfl⟩))
    · intro H x hx; obtain ⟨a,rfl⟩ := (hg x).mp hx; exact (hb a).mpr (H a)
  | exNum p ih =>
    change (∃ x, sat m t (put w d x) (guard s.num (d+1) (.var d)) ∧
      sat m t (put w d x) (compile s p (d+1) (push (.var d) n) u)) ↔ ∃ a, p.eval M (push a v) z
    have hg (x : A) : sat m t (put w d x) (guard s.num (d+1) (.var d)) ↔ ∃ a, R.num a=x := by
      rw [guard,atom_correct _ _ _ _ _ _ _ _ (by change d<d+1;omega) (by change d<d+1;omega) (by change d<d+1;omega)]
      simpa [val,mapTerm,MLEST.Term.eval,put,tripleVal] using R.number x
    have hb (a : N) := ih (d+1) _ _ (put w d (R.num a)) (push a v) z (push_bound hn)
      (fun i => bound_raise (hu i))
      (fun i => by rw [keep_push t w d n hn]; cases i <;> simp [push,hv])
      (fun i => (val_bound_keep t w _ (hu i) le_rfl _).trans (hz i))
    constructor
    · rintro ⟨x,hx,h⟩; obtain ⟨a,rfl⟩ := (hg x).mp hx; exact ⟨a,(hb a).mp h⟩
    · rintro ⟨a,h⟩; exact ⟨_,(hg _).mpr ⟨a,rfl⟩,(hb a).mpr h⟩
  | allSet p ih =>
    change (∀ x, sat m t (put w d x) (guard s.sets (d+1) (.var d)) →
      sat m t (put w d x) (compile s p (d+1) n (push (.var d) u))) ↔ ∀ a, p.eval M v (push a z)
    have hg (x : A) : sat m t (put w d x) (guard s.sets (d+1) (.var d)) ↔ ∃ a, R.sets a=x := by
      rw [guard,atom_correct _ _ _ _ _ _ _ _ (by change d<d+1;omega) (by change d<d+1;omega) (by change d<d+1;omega)]
      simpa [val,mapTerm,MLEST.Term.eval,put,tripleVal] using R.subset x
    have hb (a : S) := ih (d+1) _ _ (put w d (R.sets a)) v (push a z)
      (fun i => bound_raise (hn i)) (push_bound hu)
      (fun i => (val_bound_keep t w _ (hn i) le_rfl _).trans (hv i))
      (fun i => by rw [keep_push t w d u hu]; cases i <;> simp [push,hz])
    constructor
    · intro H a; exact (hb a).mp (H _ ((hg _).mpr ⟨a,rfl⟩))
    · intro H x hx; obtain ⟨a,rfl⟩ := (hg x).mp hx; exact (hb a).mpr (H a)
  | exSet p ih =>
    change (∃ x, sat m t (put w d x) (guard s.sets (d+1) (.var d)) ∧
      sat m t (put w d x) (compile s p (d+1) n (push (.var d) u))) ↔ ∃ a, p.eval M v (push a z)
    have hg (x : A) : sat m t (put w d x) (guard s.sets (d+1) (.var d)) ↔ ∃ a, R.sets a=x := by
      rw [guard,atom_correct _ _ _ _ _ _ _ _ (by change d<d+1;omega) (by change d<d+1;omega) (by change d<d+1;omega)]
      simpa [val,mapTerm,MLEST.Term.eval,put,tripleVal] using R.subset x
    have hb (a : S) := ih (d+1) _ _ (put w d (R.sets a)) v (push a z)
      (fun i => bound_raise (hn i)) (push_bound hu)
      (fun i => (val_bound_keep t w _ (hn i) le_rfl _).trans (hv i))
      (fun i => by rw [keep_push t w d u hu]; cases i <;> simp [push,hz])
    constructor
    · rintro ⟨x,hx,h⟩; obtain ⟨a,rfl⟩ := (hg x).mp hx; exact ⟨a,(hb a).mp h⟩
    · rintro ⟨a,h⟩; exact ⟨_,(hg _).mpr ⟨a,rfl⟩,(hb a).mpr h⟩
end Reading

-- Initial dummy values are quantified and guarded; the relational closure
-- is independent of them. This keeps all parameters common across schemas.
def sentence (s : Signature P) (p : RelFormula) : F P :=
  .all 0 (.all 1 (.impl (.conj (guard s.num 2 (.var 0)) (guard s.sets 2 (.var 1)))
    (compile s (closeRel p) 2 (fun _ => .var 0) (fun _ => .var 1))))

theorem sentence_low (s : Signature P) {k : Nat} (h : s.low k) (p : RelFormula) :
    (sentence s p).belowLevel k := by
  simp [sentence,guard,atom,plug_low,MLEST.Formula.belowLevel,h.1,h.2.1,compile_low s h]

theorem Reading.sentence_correct {N S : Type} {m : Membership A} {t : P → A}
    {s : Signature P} {M : ArithModel N S} (R : Reading m t s M) (top : S)
    (p : RelFormula) (w : Nat → A) : sat m t w (sentence s p) ↔ ∀ v u, p.eval M v u := by
  change (∀ x y, sat m t (put (put w 0 x) 1 y) (guard s.num 2 (.var 0)) ∧
    sat m t (put (put w 0 x) 1 y) (guard s.sets 2 (.var 1)) → _) ↔ _
  have hn (x y : A) : sat m t (put (put w 0 x) 1 y) (guard s.num 2 (.var 0)) ↔ ∃ a, R.num a=x := by
    rw [guard,atom_correct m t _ s.num 2 (.var 0) (.var 0) (.var 0) (by simp [Bounded]) (by simp [Bounded]) (by simp [Bounded])]
    simpa [val,mapTerm,MLEST.Term.eval,put] using R.number x
  have hs (x y : A) : sat m t (put (put w 0 x) 1 y) (guard s.sets 2 (.var 1)) ↔ ∃ a, R.sets a=y := by
    rw [guard,atom_correct m t _ s.sets 2 (.var 1) (.var 1) (.var 1) (by simp [Bounded]) (by simp [Bounded]) (by simp [Bounded])]
    simpa [val,mapTerm,MLEST.Term.eval,put] using R.subset y
  have hb (a : N) (b : S) := (R.correct (closeRel p) 2 (fun _ => .var 0) (fun _ => .var 1)
    (put (put w 0 (R.num a)) 1 (R.sets b)) (fun _ => a) (fun _ => b)
    (fun _ => by simp [Bounded]) (fun _ => by simp [Bounded]) (fun _ => by simp [val,mapTerm,MLEST.Term.eval,put])
    (fun _ => by simp [val,mapTerm,MLEST.Term.eval,put])).trans (closeRel_correct M p _ _)
  constructor
  · intro h; exact (hb M.zero top).mp (h _ _ ⟨(hn _ _).mpr ⟨_,rfl⟩,(hs _ _).mpr ⟨_,rfl⟩⟩)
  · intro h x y hy
    obtain ⟨a,rfl⟩ := (hn x y).mp hy.1
    obtain ⟨b,rfl⟩ := (hs _ y).mp hy.2
    exact (hb a b).mpr h

end MLEST.Reference.FinalArithmetic

namespace MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational
open MLEST.CompositionArithmetic.InternalCat
variable {A : Type}

-- PA: the set sort is the unique first empty object (the dummy Unit sort
-- of FirstArithmetic). Thus even formulas with vacuous set quantification
-- have exactly the specified interpretation.
def firstSig : Signature Empty :=
  ⟨NativeInduction.natQ 0,NativeInduction.zeroQ 0,NativeInduction.zeroQ 0,
    NativeInduction.succQ 0 1,FirstArithmeticSyntax.sumQ,FirstArithmeticSyntax.productQ,
    .neg (.eq (.var 0) (.var 0))⟩

theorem firstSig_low : firstSig.low 2 := by
  refine ⟨?_,?_,?_,?_,FirstArithmeticSyntax.sumQ_low,FirstArithmeticSyntax.productQ_low,by trivial⟩ <;>
    simp [sat,firstSig,NativeInduction.natQ,NativeInduction.ordQ,NativeInduction.transQ,
      NativeInduction.subQ,NativeInduction.zeroQ,NativeInduction.succQ,NativeInduction.memQ,
      NativeInduction.eqQ,MLEST.Formula.belowLevel]

private theorem firstNat_correct (m : Membership A) (v : Nat → A) :
    sat m Empty.elim v firstSig.num ↔ NatObj m (v 0) := by
  simp [sat,firstSig,NativeInduction.natQ,NativeInduction.ordQ,NativeInduction.transQ,
    NativeInduction.subQ,NativeInduction.zeroQ,NativeInduction.succQ,NativeInduction.memQ,
    NativeInduction.eqQ,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,
    NatObj,Ord,Trans,Sub,Zero,Succ]
private theorem firstZero_correct (m : Membership A) (v : Nat → A) :
    sat m Empty.elim v firstSig.zero ↔ Zero m (v 0) := by
  simp [sat,firstSig,NativeInduction.zeroQ,NativeInduction.memQ,mapFormula,mapTerm,
    MLEST.Formula.eval,MLEST.Term.eval,put,Zero]
private theorem firstSucc_correct (m : Membership A) (v : Nat → A) :
    sat m Empty.elim v firstSig.succ ↔ Succ m (v 0) (v 1) := by
  simp [sat,firstSig,NativeInduction.succQ,NativeInduction.memQ,NativeInduction.eqQ,
    mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Succ]

-- Totality and uniqueness are first-order even before the operation
-- functions have been constructed.
def FirstOps (m : Membership A) : Prop :=
  (∃! z : FirstNumSort m, Zero m z.val) ∧
  (∀ x : FirstNumSort m, ∃! y : FirstNumSort m, Succ m x.val y.val) ∧
  (∀ x y : FirstNumSort m, ∃! z : FirstNumSort m, FirstSum m x.val y.val z.val) ∧
  (∀ x y : FirstNumSort m, ∃! z : FirstNumSort m, FirstProduct m x.val y.val z.val)

private def nQ (i : Nat) : F Empty := guard firstSig.num 5 (.var i)
private def zQ (i : Nat) : F Empty := guard firstSig.zero 5 (.var i)
private def sQ (i j : Nat) : F Empty := atom firstSig.succ 5 (.var i) (.var j) (.var j)
private def bQ (q : F Empty) (i j k : Nat) : F Empty := atom q 5 (.var i) (.var j) (.var k)
private def eqQ (i j : Nat) : F Empty := .eq (.var i) (.var j)
private def allN (i : Nat) (p : F Empty) := MLEST.Formula.all i (.impl (nQ i) p)
private def exN (i : Nat) (p : F Empty) := MLEST.Formula.ex i (.conj (nQ i) p)
private def binaryTotal (q : F Empty) : F Empty :=
  allN 0 (allN 1 (exN 2 (.conj (bQ q 0 1 2) (allN 3 (.impl (bQ q 0 1 3) (eqQ 3 2))))))
def firstOpsLaw : F Empty :=
  .conj (exN 0 (.conj (zQ 0) (allN 1 (.impl (zQ 1) (eqQ 1 0)))))
    (.conj (allN 0 (exN 1 (.conj (sQ 0 1) (allN 2 (.impl (sQ 0 2) (eqQ 2 1))))))
      (.conj (binaryTotal firstSig.add) (binaryTotal firstSig.mul)))

theorem firstOpsLaw_low : firstOpsLaw.belowLevel 2 := by
  simp [firstOpsLaw,binaryTotal,allN,exN,nQ,zQ,sQ,bQ,eqQ,guard,atom,plug_low,
    MLEST.Formula.belowLevel,firstSig_low.1,firstSig_low.2.2.1,firstSig_low.2.2.2.1,
    firstSig_low.2.2.2.2.1,firstSig_low.2.2.2.2.2.1]

private theorem nQ_correct (m : Membership A) (v : Nat → A) (i : Nat) (hi : i<5) :
    sat m Empty.elim v (nQ i) ↔ NatObj m (v i) := by
  rw [nQ,guard,atom_correct m Empty.elim v firstSig.num 5 (.var i) (.var i) (.var i) hi hi hi]
  exact firstNat_correct _ _
private theorem zQ_correct (m : Membership A) (v : Nat → A) (i : Nat) (hi : i<5) :
    sat m Empty.elim v (zQ i) ↔ Zero m (v i) := by
  rw [zQ,guard,atom_correct m Empty.elim v firstSig.zero 5 (.var i) (.var i) (.var i) hi hi hi]
  exact firstZero_correct _ _
private theorem sQ_correct (m : Membership A) (v : Nat → A) (i j : Nat) (hi : i<5) (hj : j<5) :
    sat m Empty.elim v (sQ i j) ↔ Succ m (v i) (v j) := by
  rw [sQ,atom_correct m Empty.elim v firstSig.succ 5 (.var i) (.var j) (.var j) hi hj hj]
  exact firstSucc_correct _ _
private theorem addQ_correct (m : Membership A) (v : Nat → A) (i j k : Nat)
    (hi : i<5) (hj : j<5) (hk : k<5) :
    sat m Empty.elim v (bQ firstSig.add i j k) ↔ FirstSum m (v i) (v j) (v k) := by
  rw [bQ,atom_correct m Empty.elim v firstSig.add 5 (.var i) (.var j) (.var k) hi hj hk]
  exact FirstArithmeticSyntax.sumQ_correct _ _ _
private theorem mulQ_correct (m : Membership A) (v : Nat → A) (i j k : Nat)
    (hi : i<5) (hj : j<5) (hk : k<5) :
    sat m Empty.elim v (bQ firstSig.mul i j k) ↔ FirstProduct m (v i) (v j) (v k) := by
  rw [bQ,atom_correct m Empty.elim v firstSig.mul 5 (.var i) (.var j) (.var k) hi hj hk]
  exact FirstArithmeticSyntax.productQ_correct _ _ _

-- Keep the reified atom lemmas opaque while simplifying concrete binders.
private theorem evalAnd (m : Membership A) (v : Nat → A) (p q : F Empty) :
    sat m Empty.elim v (.conj p q) ↔ sat m Empty.elim v p ∧ sat m Empty.elim v q := Iff.rfl
private theorem evalImpl (m : Membership A) (v : Nat → A) (p q : F Empty) :
    sat m Empty.elim v (.impl p q) ↔ (sat m Empty.elim v p → sat m Empty.elim v q) := Iff.rfl
private theorem evalAll (m : Membership A) (v : Nat → A) (i : Nat) (p : F Empty) :
    sat m Empty.elim v (.all i p) ↔ ∀ x, sat m Empty.elim (put v i x) p := Iff.rfl
private theorem evalEx (m : Membership A) (v : Nat → A) (i : Nat) (p : F Empty) :
    sat m Empty.elim v (.ex i p) ↔ ∃ x, sat m Empty.elim (put v i x) p := Iff.rfl
private theorem evalEq (m : Membership A) (v : Nat → A) (i j : Nat) :
    sat m Empty.elim v (eqQ i j) ↔ v i=v j := Iff.rfl

set_option maxHeartbeats 4000000 in
theorem firstOpsLaw_correct (m : Membership A) (v : Nat → A) :
    sat m Empty.elim v firstOpsLaw ↔ FirstOps m := by
  simp [firstOpsLaw,binaryTotal,allN,exN,evalAnd,evalImpl,evalAll,evalEx,evalEq,
    nQ_correct,zQ_correct,sQ_correct,addQ_correct,mulQ_correct,put,FirstOps,ExistsUnique,
    FirstNumSort,Subtype.forall,Subtype.exists,Subtype.ext_iff, exists_prop, and_imp, and_assoc, and_comm, and_left_comm]

private theorem firstOps_of_record {m : Membership A} (e : Ext m 1) (C : FirstArithmetic m) : FirstOps m := by
  refine ⟨⟨C.zero,C.zeroExact,?_⟩,?_,?_,?_⟩
  · intro z hz; apply Subtype.ext; apply e; intro x
    exact ⟨fun h => False.elim (hz x h),fun h => False.elim (C.zeroExact x h)⟩
  · intro x; exact ⟨C.succ x,(C.succExact x _).mpr rfl,fun y h => ((C.succExact x y).mp h).symm⟩
  · intro x y; exact ⟨C.add x y,(C.addExact x y _).mpr rfl,fun z h => ((C.addExact x y z).mp h).symm⟩
  · intro x y; exact ⟨C.mul x y,(C.mulExact x y _).mpr rfl,fun z h => ((C.mulExact x y z).mp h).symm⟩

def firstRecord {m : Membership A} (H : FirstOps m) : FirstArithmetic m where
  zero := Classical.choose H.1
  succ x := Classical.choose (H.2.1 x)
  add x y := Classical.choose (H.2.2.1 x y)
  mul x y := Classical.choose (H.2.2.2 x y)
  zeroExact := (Classical.choose_spec H.1).1
  succExact x y := ⟨fun h => ((Classical.choose_spec (H.2.1 x)).2 y h).symm,
    fun h => h ▸ (Classical.choose_spec (H.2.1 x)).1⟩
  addExact x y z := ⟨fun h => ((Classical.choose_spec (H.2.2.1 x y)).2 z h).symm,
    fun h => h ▸ (Classical.choose_spec (H.2.2.1 x y)).1⟩
  mulExact x y z := ⟨fun h => ((Classical.choose_spec (H.2.2.2 x y)).2 z h).symm,
    fun h => h ▸ (Classical.choose_spec (H.2.2.2 x y)).1⟩

def firstReading {m : Membership A} (ext : Ext m 1) (C : FirstArithmetic m) :
    Reading m Empty.elim firstSig C.asModel where
  num := Subtype.val
  sets := fun _ => C.zero.val
  num_inj := Subtype.val_injective
  number x := (firstNat_correct _ _).trans ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩
  subset x := (firstZero_correct _ _).trans (by
    constructor
    · intro h; refine ⟨(),?_⟩; apply ext; intro y
      exact ⟨fun hy => False.elim (C.zeroExact y hy),fun hy => False.elim (h y hy)⟩
    · rintro ⟨a,rfl⟩; exact C.zeroExact)
  zero a := (firstZero_correct _ _).trans (by
    constructor
    · intro h; apply Subtype.ext; apply ext; intro y
      exact ⟨fun hy => False.elim (C.zeroExact y hy),fun hy => False.elim (h y hy)⟩
    · rintro rfl; exact C.zeroExact)
  succ a b := (firstSucc_correct _ _).trans (C.succExact a b)
  add a b c := (FirstArithmeticSyntax.sumQ_correct _ _ _).trans (C.addExact a b c)
  mul a b c := (FirstArithmeticSyntax.productQ_correct _ _ _).trans (C.mulExact a b c)
  mem a b := by simp [sat,firstSig,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,FirstArithmetic.asModel]

-- The PA scheme is an actual set of first-language sentences.
def paLaws : Set (F Empty) :=
  {p | p=firstOpsLaw ∨ p=sentence firstSig StageArithmetic.baseQ ∨
    ∃ q : ArithFormula, p=sentence firstSig (indQ q)}

theorem paLaws_low {p : F Empty} (h : p ∈ paLaws) : p.belowLevel 2 := by
  rcases h with rfl|rfl|⟨q,rfl⟩
  · exact firstOpsLaw_low
  · exact sentence_low firstSig firstSig_low _
  · exact sentence_low firstSig firstSig_low _

theorem paLaws_valid {m : Membership A} (e : Ext m 1) (h : HasFirstPA m) :
    NamedValid m Empty.elim paLaws := by
  obtain ⟨C,hb,hi⟩ := h
  let R := firstReading e C
  intro p hp x
  rcases hp with rfl|rfl|⟨q,rfl⟩
  · exact (firstOpsLaw_correct _ _).mpr (firstOps_of_record e C)
  · exact (R.sentence_correct () _ _).mpr (fun v u => (StageArithmetic.baseQ_correct _ v u).mpr hb)
  · exact (R.sentence_correct () _ _).mpr (fun v u => (indQ_correct _ q v u).mpr (hi q v u))

theorem pa_of_laws {m : Membership A} [Nonempty A] (e : Ext m 1)
    (h : NamedValid m Empty.elim paLaws) : HasFirstPA m := by
  let x : A := Classical.choice inferInstance
  have H := (firstOpsLaw_correct m (fun _ => x)).mp (h firstOpsLaw (Or.inl rfl) x)
  let C := firstRecord H
  let R := firstReading e C
  refine ⟨C,?_,?_⟩
  · have hb := (R.sentence_correct () _ _).mp
      (h (sentence firstSig StageArithmetic.baseQ) (Or.inr (Or.inl rfl)) x)
    exact (StageArithmetic.baseQ_correct _ _ _).mp (hb (fun _ => C.zero) (fun _ => ()))
  · intro q v u
    have hi := (R.sentence_correct () _ _).mp
      (h (sentence firstSig (indQ q)) (Or.inr (Or.inr ⟨q,rfl⟩)) x)
    exact (indQ_correct _ q v u).mp (hi v u)

-- Each ground-stage copy preserves the entire first-language PA theory.
theorem ground_pa_valid (G : GroundArrayData) (h : HasFirstPA G.seed.m) :
    ∀ k, NamedValid (groundStage G.seed k).m Empty.elim paLaws := by
  intro k; induction k with
  | zero => exact paLaws_valid G.seed.ext1 h
  | succ k ih =>
    have H := (groundStep G.seed k).copy.namedValid (Empty.elim : Empty → (groundStage G.seed k).A)
      (fun p hp => paLaws_low hp) ih
    have he : (groundStep G.seed k).copy.f ∘ Empty.elim = (Empty.elim : Empty → (groundStage G.seed (k+1)).A) := by
      funext x; exact x.elim
    rwa [he] at H

-- Transfer a closed first-language law from every ground stage to the
-- extracted shifted stage, by the existing stage-local compiler.
theorem stage_pa_valid {G : GroundArrayData} (D : CountableStageDiagram G)
    (h : HasFirstPA G.seed.m) (i : Int) : NamedValid (D.first i) Empty.elim paLaws := by
  intro p hp x
  let q := StageQuery.allAt false p
  have hq : q.belowLevel 104 := by simp [q,StageQuery.allAt,MLEST.Formula.belowLevel,StageQuery.atStage_low]
  have hg : SchemaValid G.auxiliaryMembership
      (.impl (.mem 1 (StageQuery.stageParam false) (StageQuery.stageParam false)) q) := by
    intro ρ w
    change G.auxiliaryMembership 1 (ρ (.inl false)) (ρ (.inl false)) → _
    intro hs
    obtain ⟨k,hk⟩ := G.index_view hs
    change ∀ y, G.auxiliaryMembership 5 (ρ (.inl false)) y → _
    intro y hy
    rw [hk] at hy
    obtain ⟨a,rfl⟩ := G.atNode_view hy
    exact (StageQuery.atStage_correct false p (paLaws_low hp) _ _ (G.atNode k)
      (G.atNode_injective k) Empty.elim ρ (fun p => p.elim)
      (fun y => by rw [hk]; exact G.atNode_guard k y) (G.atNode_mem k)
      (put w 0 (G.atNode k a)) a (by simp [put])).mpr (ground_pa_valid G h k p hp a)
  have hlow : (.impl (.mem 1 (StageQuery.stageParam false) (StageQuery.stageParam false)) q : F (Bool ⊕ Empty)).belowLevel 104 := by
    exact ⟨by simp [MLEST.Formula.belowLevel],hq⟩
  let ρ : Bool ⊕ Empty → D.B := fun _ => D.c i
  let w : Nat → D.B := fun _ => D.c i
  have ht := (D.transfer_schema _ 104 hlow).mp hg ρ w
  change D.m 1 (D.c i) (D.c i) → _ at ht
  have hv := ht (D.sort i)
  change ∀ y, D.m 5 (D.c i) y → _ at hv
  exact (StageQuery.atStage_correct false p (paLaws_low hp) (D.first i) D.m Subtype.val
    Subtype.val_injective Empty.elim ρ (fun p => p.elim)
    (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩)
    (fun _ _ => by simp [CountableStageDiagram.first])
    (put w 0 x.val) x (by simp [put])).mp (hv x.val x.property)

-- Equality of the first relations suffices: all PA laws are first-language.
theorem frame_pa_valid {G : GroundArrayData} (D : CountableStageDiagram G)
    (h : HasFirstPA G.seed.m) : NamedValid D.frame.membership Empty.elim paLaws := by
  intro p hp x
  have hm : ∀ k, 1 ≤ k → k < 2 → ∀ a b,
      D.frame.membership k a b ↔ D.first 0 k a b := by
    intro k hk hk' a b
    have he : k=1 := by omega
    subst k
    exact D.frame.mem1 a b
  exact (MLEST.Formula.eval_congr hm (mapFormula Empty.elim p) (fun _ => x)
    ((map_below _ _ _).mpr (paLaws_low hp))).mpr (stage_pa_valid D h 0 p hp x)

end MLEST.Reference.FinalArithmetic
