import MLEST.Feferman.FixedLanguage
import MLEST.MRPPT.Presheaves

/-! The categorical arguments use only this reduct of the strengthened
model. In particular a membership reindexing need not preserve adjacent
uniformity, UV, UP or UC. They are not postulated for a reindexing. -/
namespace MLEST.Feferman.Operational
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
open MLEST.Feferman
variable {A : Type} {m : Membership A}

structure GraphCore (m : Membership A) : Prop where
  ext1 : Ext m 1
  ext : ∀ n, 2 ≤ n → Ext m n
  comp : ∀ n, 2 ≤ n → CompAt m n

structure GraphModel (m : Membership A) : Prop where
  core : GraphCore m
  finite : FirstFiniteSets m
  fcc : FCC m
  rc : RC m

theorem of_unlimited (U : UnlimitedTheory m) : GraphModel m :=
  ⟨⟨U.1.1.ext1,fun n hn => (U.1.1.levels n hn).ext,fun n hn => (U.1.1.levels n hn).comp⟩,
    U.1.2.1,U.2.1,U.2.2⟩

theorem graph_comprehend (T : GraphCore m) {k : Nat} (hk : 2 ≤ k) {P : A → Prop}
    (h : DefAt m k P) : ∃ a, Rep m k a P := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨a,ha⟩ := T.comp k hk p hp
  exact ⟨a,fun x => (ha x).trans (he x)⟩

theorem graph_raise_exists (T : GraphCore m) {i j : Nat} (hi : 1 ≤ i) (hij : i < j) (a : A) :
    ∃! b, Rep m j b (fun x => m i x a) := by
  have hj : 2 ≤ j := by omega
  obtain ⟨b,hb⟩ := T.comp j hj (.mem i (.var 0) (.par a)) ⟨hi,hij⟩
  have H : Rep m j b (fun x => m i x a) := hb
  exact ⟨b,H,fun c hc => T.ext j hj c b (fun x => (hc x).trans (H x).symm)⟩

def gradeIndex (d i : Nat) : Nat := if i ≤ 1 then i else i+d

def gradeView (m : Membership A) (d : Nat) : Membership A := fun i => m (gradeIndex d i)

def reindexFormula (d : Nat) : Formula A → Formula A
  | .eq a b => .eq a b
  | .mem i a b => .mem (gradeIndex d i) a b
  | .neg p => .neg (reindexFormula d p)
  | .conj p q => .conj (reindexFormula d p) (reindexFormula d q)
  | .disj p q => .disj (reindexFormula d p) (reindexFormula d q)
  | .impl p q => .impl (reindexFormula d p) (reindexFormula d q)
  | .iff p q => .iff (reindexFormula d p) (reindexFormula d q)
  | .all i p => .all i (reindexFormula d p)
  | .ex i p => .ex i (reindexFormula d p)

theorem reindex_eval (d : Nat) (p : Formula A) (e : Nat → A) :
    (reindexFormula d p).eval m e = p.eval (gradeView m d) e := by
  induction p generalizing e with
  | eq a b => rfl
  | mem i a b => rfl
  | neg p ih => simp only [reindexFormula,Formula.eval,ih]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    simp only [reindexFormula,Formula.eval,ihp,ihq]
  | all i p ih | ex i p ih => simp only [reindexFormula,Formula.eval,ih]

theorem gradeIndex_pos (d : Nat) {i : Nat} (h : 1 ≤ i) : 1 ≤ gradeIndex d i := by
  unfold gradeIndex; split <;> omega

theorem gradeIndex_lt (d : Nat) {i n : Nat} (hn : 2 ≤ n) (h : i < n) :
    gradeIndex d i < gradeIndex d n := by
  simp only [gradeIndex,if_neg (show ¬ n ≤ 1 by omega)]
  split <;> omega

theorem reindex_below (d : Nat) {n : Nat} (hn : 2 ≤ n) (p : Formula A)
    (hp : p.belowLevel n) : (reindexFormula d p).belowLevel (gradeIndex d n) := by
  induction p with
  | eq a b => trivial
  | mem i a b => exact ⟨gradeIndex_pos d hp.1,gradeIndex_lt d hn hp.2⟩
  | neg p ih | all _ p ih | ex _ p ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq => exact ⟨ihp hp.1,ihq hp.2⟩

theorem reindex_fixed (d : Nat) {n : Nat} (hn : 2 ≤ n) (p : Formula A)
    (hp : FixedAt n p) : FixedAt (gradeIndex d n) (reindexFormula d p) := by
  induction p with
  | eq a b => trivial
  | mem i a b =>
    refine ⟨gradeIndex_pos d hp.1,?_⟩
    rcases hp.2 with h | ⟨h,hb⟩
    · exact Or.inl (gradeIndex_lt d hn h)
    · subst i; exact Or.inr ⟨rfl,hb⟩
  | neg p ih | all _ p ih | ex _ p ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq => exact ⟨ihp hp.1,ihq hp.2⟩

theorem gradeIndex_ge (d : Nat) {n : Nat} (hn : 2 ≤ n) : 2 ≤ gradeIndex d n := by
  simp only [gradeIndex,if_neg (show ¬ n ≤ 1 by omega)]; omega

-- All terms below are on the same carrier. The only change is the
-- interpretation of the membership relation symbols.
theorem grade_view_model (U : GraphModel m) (d : Nat) : GraphModel (gradeView m d) := by
  refine ⟨⟨U.core.ext1,?_,?_⟩,U.finite,?_,?_⟩
  · intro n hn; exact U.core.ext (gradeIndex d n) (gradeIndex_ge d hn)
  · intro n hn p hp
    obtain ⟨a,ha⟩ := U.core.comp (gradeIndex d n) (gradeIndex_ge d hn)
      (reindexFormula d p) (reindex_below d hn p hp)
    refine ⟨a,fun x => ?_⟩
    simpa only [Rep,Formula.sat,reindex_eval,gradeView] using ha x
  · intro n hn p hp
    obtain ⟨a,ha⟩ := U.fcc (gradeIndex d n) (gradeIndex_ge d hn)
      (reindexFormula d p) (reindex_fixed d hn p hp)
    refine ⟨a,fun x => ?_⟩
    simpa only [Rep,Formula.sat,reindex_eval,gradeView] using ha x
  · intro n hn
    exact U.rc (gradeIndex d n) (gradeIndex_ge d hn)

end MLEST.Feferman.Operational
