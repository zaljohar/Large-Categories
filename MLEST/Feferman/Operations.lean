import MLEST.Feferman.FixedLanguage

/-! Exact operations on the original carrier. The family of factors below
is a fixed flat incidence relation, not an arbitrary external function. -/
namespace MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}

theorem fixed_product {r : Nat} (hr : 2 ≤ r) (H : FixedCompAt m r) (a b : A) :
    ∃ c, Rep m r c (fun z => ∃ x y, Pair1 m x y z ∧ m r x a ∧ m r y b) := by
  apply fixed_comprehend H
  fo_fixed

theorem raised_union (T : Theory m) {r : Nat} (hr : 2 ≤ r) (a : A) :
    ∃ c, Rep m (r+1) c (fun x => ∃ b, m r b a ∧ m r x b) := by
  apply comprehend T (by omega)
  fo_def

theorem raised_powerset (T : Theory m) {r : Nat} (hr : 2 ≤ r) (a : A) :
    ∃ c, Rep m (r+1) c (fun b => Sub m r b a) := by
  apply comprehend T (by omega)
  fo_def

def ClassAt (m : Membership A) (r : Nat) (D R x c : A) : Prop :=
  Rep m r c (fun y => m r y D ∧ Bin m r R x y)

theorem class_exists {r : Nat} (hr : 2 ≤ r) (H : FixedCompAt m r) (D R x : A) :
    ∃ c, ClassAt m r D R x c := by
  unfold ClassAt
  apply fixed_comprehend H
  fo_fixed

theorem class_unique (T : Theory m) {r : Nat} (hr : 2 ≤ r) {D R x c d : A}
    (hc : ClassAt m r D R x c) (hd : ClassAt m r D R x d) : c=d :=
  (T.levels r hr).ext c d (fun y => (hc y).trans (hd y).symm)

theorem quotient_codes (T : Theory m) {r : Nat} (hr : 2 ≤ r) (D R : A) :
    ∃ Q, Rep m (r+1) Q (fun c => ∃ x, m r x D ∧ ClassAt m r D R x c) := by
  apply comprehend T (by omega)
  fo_def

theorem quotient_projection (T : Theory m) {r : Nat} (hr : 2 ≤ r) (D R : A) :
    ∃ q, ExactBin m (r+1) q (fun x c => m r x D ∧ ClassAt m r D R x c) := by
  apply comprehend T (by omega)
  fo_def

theorem quotient_total (T : Theory m) {r : Nat} (hr : 2 ≤ r) (H : FixedCompAt m r)
    (D R : A) : ∀ x, m r x D → ∃! c, ClassAt m r D R x c := by
  intro x _
  obtain ⟨c,hc⟩ := class_exists hr H D R x
  exact ⟨c,hc,fun d hd => class_unique T hr hd hc⟩

-- The kernel equivalence, with the equivalence laws restricted to D.
theorem quotient_kernel {r : Nat} {D R x y c d : A}
    (hx : m r x D) (hy : m r y D)
    (refl : ∀ a, m r a D → Bin m r R a a)
    (symm : ∀ a b, Bin m r R a b → Bin m r R b a)
    (trans : ∀ a b c, Bin m r R a b → Bin m r R b c → Bin m r R a c)
    (T : Theory m) (hr : 2 ≤ r)
    (hc : ClassAt m r D R x c) (hd : ClassAt m r D R y d) :
    c=d ↔ Bin m r R x y := by
  constructor
  · intro h
    subst d
    exact ((hc y).mp ((hd y).mpr ⟨hy,refl y hy⟩)).2
  · intro h
    apply (T.levels r hr).ext c d
    intro z
    rw [hc z,hd z]
    exact and_congr Iff.rfl ⟨trans y x z (symm x y h),trans x y z h⟩

/-- T is a flat relation of allowed (index,value) pairs. -/
def SectionAt (m : Membership A) (r : Nat) (I T g : A) : Prop :=
  (∀ p, m r p g → ∃ i y, Pair1 m i y p ∧ m r i I ∧ Bin m r T i y) ∧
  ∀ i, m r i I → ∃! y, Bin m r g i y

theorem indexed_product (T : Theory m) {r : Nat} (hr : 2 ≤ r) (I R : A) :
    ∃ P, Rep m (r+1) P (SectionAt m r I R) := by
  apply comprehend T (by omega)
  fo_def

theorem indexed_eval (T : Theory m) {r : Nat} (hr : 2 ≤ r) (P : A) :
    ∃ e, ExactTer m (r+2) e (fun g i y => m (r+1) g P ∧ Bin m r g i y) := by
  apply comprehend T (by omega)
  fo_def

-- H contains (parameter, pair(index,value)) labels. This is uniform input data.
def SliceAt (m : Membership A) (r : Nat) (H x g : A) : Prop :=
  Rep m r g (fun z => Bin m r H x z)

theorem slice_exists {r : Nat} (hr : 2 ≤ r) (S : FixedCompAt m r) (H x : A) :
    ∃ g, SliceAt m r H x g := by
  unfold SliceAt
  apply fixed_comprehend S
  fo_fixed

theorem product_mediator (T : Theory m) {r : Nat} (hr : 2 ≤ r) (S : FixedCompAt m r)
    (I R X H : A)
    (good : ∀ x g, m r x X → SliceAt m r H x g → SectionAt m r I R g) :
    ∃ q, ExactBin m (r+1) q (fun x g => m r x X ∧ SliceAt m r H x g) ∧
      ∀ x, m r x X → ∃! g, (m r x X ∧ SliceAt m r H x g) ∧ SectionAt m r I R g := by
  have hq : ∃ q, ExactBin m (r+1) q (fun x g => m r x X ∧ SliceAt m r H x g) := by
    apply comprehend T (by omega)
    fo_def
  obtain ⟨q,hq⟩ := hq
  refine ⟨q,hq,?_⟩
  intro x hx
  obtain ⟨g,hg⟩ := slice_exists hr S H x
  refine ⟨g,⟨⟨hx,hg⟩,good x g hx hg⟩,?_⟩
  intro t ht
  exact (T.levels r hr).ext t g (fun z => (ht.1.2 z).trans (hg z).symm)

/-- A precise diagonal impossibility, stated only at one fixed grade. -/
theorem no_same_grade_classifier {r : Nat} (hr : 2 ≤ r) (S : FixedCompAt m r)
    (P E : A)
    (all : ∀ d : A, ∃ p, m r p P ∧ ∀ x, m r x d ↔ Bin m r E p x) : False := by
  have h : ∃ d, Rep m r d (fun x => m r x P ∧ ¬ Bin m r E x x) := by
    apply fixed_comprehend S
    fo_fixed
  obtain ⟨d,hd⟩ := h
  obtain ⟨p,hp,he⟩ := all d
  have bad : Bin m r E p p ↔ ¬ Bin m r E p p :=
    ⟨fun h => ((hd p).mp ((he p).mpr h)).2,
     fun h => (he p).mp ((hd p).mpr ⟨hp,h⟩)⟩
  exact (fun h => h (bad.mpr h)) (fun h => (bad.mp h) h)

end MLEST.Feferman
