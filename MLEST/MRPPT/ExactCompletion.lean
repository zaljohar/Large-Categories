import MLEST.MRPPT.FiniteCoproducts
import MLEST.MRPPT.RegularEpimorphisms
import MLEST.MRPPT.Subobjects

/-! Exactness and extensivity, beyond the checked checkpoint. All inverses
are finite graph readouts; no choice of a family of labels is assumed. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {S : Frame A}

def ReverseN (t : NRel A) : NRel A := fun c y x => t c x y

theorem reverseN_rep (T : Theory m) (finite : FirstFiniteSets m)
    {t : NRel A} (ht : FinNRep m t) : FinNRep m (ReverseN t) := by
  obtain ⟨k, hk, ht⟩ := ht
  obtain ⟨p, rfl⟩ := nread finite ht
  have h : DefAt m (k+1) (fun z => ∃ c x y, Triple1 m c x y z ∧ ReverseN (Ter m k p) c x y) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

def inverseBijective {X Y : Presheaf S} (t : PHom X Y)
    (hi : PointwiseInjective t.val) (hs : PointwiseSurjective Y.data t.val) : PHom Y X :=
  ⟨ReverseN t.val, by
    constructor
    · intro c y x h
      exact ⟨(t.property.1.typed c x y h).2, (t.property.1.typed c x y h).1⟩
    · intro c y hy
      obtain ⟨x, hx⟩ := hs c y hy
      exact ⟨x, hx, fun x' hx' => hi c x' x y hx' hx⟩
    · intro c d u y y' x x' hu hy ht hx
      exact t.property.1.natural c d u x x' y y' hu hx ht hy,
    reverseN_rep S.theory S.finite t.property.2⟩

theorem inverseBijective_left {X Y : Presheaf S} (t : PHom X Y)
    (hi : PointwiseInjective t.val) (hs : PointwiseSurjective Y.data t.val) :
    CompN t.val (inverseBijective t hi hs).val = IdN X.data := by
  funext c x x'
  apply propext
  constructor
  · rintro ⟨y, h, h'⟩
    exact ⟨(t.property.1.typed c x y h).1, hi c x' x y h' h⟩
  · rintro ⟨hx, he⟩
    subst x'
    obtain ⟨y, hy, _⟩ := t.property.1.total c x hx
    exact ⟨y, hy, hy⟩

theorem inverseBijective_right {X Y : Presheaf S} (t : PHom X Y)
    (hi : PointwiseInjective t.val) (hs : PointwiseSurjective Y.data t.val) :
    CompN (inverseBijective t hi hs).val t.val = IdN Y.data := by
  funext c y y'
  apply propext
  constructor
  · rintro ⟨x, h, h'⟩
    exact ⟨(t.property.1.typed c x y h).2, nat_unique t.property.1 h' h⟩
  · rintro ⟨hy, he⟩
    subst y'
    obtain ⟨x, hx⟩ := hs c y hy
    exact ⟨x, hx, hx⟩

theorem sum_injections_mono {a b : A} (hab : a ≠ b) (X Y : Presheaf S) :
    LeftCancellable (sumInl S hab X Y) ∧ LeftCancellable (sumInr S hab X Y) := by
  constructor <;> apply (mono_iff_pointwise _).mpr
  · intro c x x' p h h'
    exact (pair_coordinates h.1 h'.1).2
  · intro c y y' p h h'
    exact (pair_coordinates h.1 h'.1).2

-- The two pullbacks of the coproduct injections over an arbitrary map.
def sumPullLeft {a b : A} (hab : a ≠ b) {X Y Z : Presheaf S}
    (f : PHom Z (sumPresheaf S hab X Y)) : Presheaf S :=
  pullbackPresheaf S f (sumInl S hab X Y)

def sumPullRight {a b : A} (hab : a ≠ b) {X Y Z : Presheaf S}
    (f : PHom Z (sumPresheaf S hab X Y)) : Presheaf S :=
  pullbackPresheaf S f (sumInr S hab X Y)

def sumPullComparison {a b : A} (hab : a ≠ b) {X Y Z : Presheaf S}
    (f : PHom Z (sumPresheaf S hab X Y)) :
    PHom (sumPresheaf S hab (sumPullLeft hab f) (sumPullRight hab f)) Z :=
  ⟨SumMap S.mem a b (pullbackFst S f (sumInl S hab X Y)).val
      (pullbackFst S f (sumInr S hab X Y)).val,
    sum_map_law hab (pullbackFst S f (sumInl S hab X Y)).property.1
      (pullbackFst S f (sumInr S hab X Y)).property.1,
    sum_map_rep S.theory S.finite a b (pullbackFst S f (sumInl S hab X Y)).property.2
      (pullbackFst S f (sumInr S hab X Y)).property.2⟩

-- A fiber element of a pullback over a mono is determined by its first coordinate.
theorem pullback_fst_injective_of_injective {X Y B : Presheaf S}
    (f : PHom X B) (g : PHom Y B) (hi : PointwiseInjective g.val) :
    PointwiseInjective (pullbackFst S f g).val := by
  intro c p p' x h h'
  obtain ⟨r, ⟨hp, er⟩, y, hxy, _, _⟩ := h
  obtain ⟨r', ⟨hp', er'⟩, y', hxy', _, _⟩ := h'
  subst r
  subst r'
  obtain ⟨z, hf, hg⟩ := (pullback_fiber S f g hxy).mp hp
  obtain ⟨z', hf', hg'⟩ := (pullback_fiber S f g hxy').mp hp'
  have ez := nat_unique f.property.1 hf' hf
  subst z'
  have ey := hi c y' y z hg' hg
  subst y'
  exact pair_code_unique S.theory.ext1 hxy hxy'

theorem sum_pull_comparison_bijective {a b : A} (hab : a ≠ b) {X Y Z : Presheaf S}
    (f : PHom Z (sumPresheaf S hab X Y)) :
    PointwiseInjective (sumPullComparison hab f).val ∧
      PointwiseSurjective Z.data (sumPullComparison hab f).val := by
  have hL := pullback_fst_injective_of_injective f (sumInl S hab X Y)
    ((mono_iff_pointwise _).mp (sum_injections_mono hab X Y).1)
  have hR := pullback_fst_injective_of_injective f (sumInr S hab X Y)
    ((mono_iff_pointwise _).mp (sum_injections_mono hab X Y).2)
  constructor
  · rintro c p p' z (⟨x, hx, hf⟩ | ⟨y, hy, hf⟩) (⟨x', hx', hf'⟩ | ⟨y', hy', hf'⟩)
    · have he := hL c x x' z hf hf'
      subst x'
      exact pair_code_unique S.theory.ext1 hx hx'
    · obtain ⟨x₀, s, hs, ht, _⟩ := pullback_coordinates hf
      obtain ⟨y₀, t, hs', ht', _⟩ := pullback_coordinates hf'
      have he := nat_unique f.property.1 hs' hs
      subst t
      exact (coproduct_disjoint S hab X Y ht ht').elim
    · obtain ⟨y₀, s, hs, ht, _⟩ := pullback_coordinates hf
      obtain ⟨x₀, t, hs', ht', _⟩ := pullback_coordinates hf'
      have he := nat_unique f.property.1 hs' hs
      subst t
      exact (coproduct_disjoint S hab X Y ht' ht).elim
    · have he := hR c y y' z hf hf'
      subst y'
      exact pair_code_unique S.theory.ext1 hy hy'
  · intro c z hz
    obtain ⟨s, hs, _⟩ := f.property.1.total c z hz
    rcases (f.property.1.typed c z s hs).2 with ⟨x, htag, hx⟩ | ⟨y, htag, hy⟩
    · obtain ⟨p, hp⟩ := exists_pair S.finite z x
      have hpf : (sumPullLeft hab f).data.fib c p :=
        (pullback_fiber S f (sumInl S hab X Y) hp).mpr ⟨s, hs, htag, hx⟩
      obtain ⟨q, hq⟩ := exists_pair S.finite a p
      exact ⟨q, Or.inl ⟨p, hq, pullback_fst_at hp hpf⟩⟩
    · obtain ⟨p, hp⟩ := exists_pair S.finite z y
      have hpf : (sumPullRight hab f).data.fib c p :=
        (pullback_fiber S f (sumInr S hab X Y) hp).mpr ⟨s, hs, htag, hy⟩
      obtain ⟨q, hq⟩ := exists_pair S.finite b p
      exact ⟨q, Or.inr ⟨p, hq, pullback_fst_at hp hpf⟩⟩

/-- Pulling a binary coproduct back along any map gives the same coproduct,
via the canonical comparison, not just an arbitrary external bijection. -/
theorem coproduct_stable {a b : A} (hab : a ≠ b) {X Y Z : Presheaf S}
    (f : PHom Z (sumPresheaf S hab X Y)) :
    ∃ i : PHom Z (sumPresheaf S hab (sumPullLeft hab f) (sumPullRight hab f)),
      CompN (sumPullComparison hab f).val i.val = IdN (sumPresheaf S hab (sumPullLeft hab f) (sumPullRight hab f)).data ∧
      CompN i.val (sumPullComparison hab f).val = IdN Z.data := by
  obtain ⟨hi, hs⟩ := sum_pull_comparison_bijective hab f
  exact ⟨inverseBijective (sumPullComparison hab f) hi hs,
    inverseBijective_left _ hi hs, inverseBijective_right _ hi hs⟩

/-- Pullback of distinct injections has empty fibers. -/
theorem coproduct_pullback_empty {a b : A} (hab : a ≠ b) (X Y : Presheaf S) :
    (pullbackPresheaf S (sumInl S hab X Y) (sumInr S hab X Y)).data = ZeroP := by
  let P := pullbackPresheaf S (sumInl S hab X Y) (sumInr S hab X Y)
  have hf : ∀ c p, ¬ P.data.fib c p := by
    intro c p h
    obtain ⟨x,y,hp,_,_⟩ := h.1
    obtain ⟨s,hx,hy⟩ := (pullback_fiber S (sumInl S hab X Y) (sumInr S hab X Y) hp).mp h
    exact coproduct_disjoint S hab X Y hx hy
  have hfa : P.data.fib = (ZeroP (A := A)).fib := by
    funext c p
    exact propext ⟨fun h => hf c p h, False.elim⟩
  have ha : P.data.act = (ZeroP (A := A)).act := by
    funext u x y
    apply propext
    constructor
    · intro h
      obtain ⟨c,d,_,hx,_⟩ := P.laws.typedAct u x y h
      exact hf d x hx
    · exact False.elim
  change P.data = ZeroP
  exact congrArg₂ PData.mk hfa ha

/-- The effective quotient of any finitely represented equivalence relation. -/
theorem effective_quotient (S : Frame A) (F : Presheaf S) (R : NRel A)
    (HR : EquivLaw S.mem S.site F.data R) (hR : FinNRep S.mem R) :
    ∃ (Q : Presheaf S) (q : PHom F Q), PointwiseSurjective Q.data q.val ∧
      (∀ c x y, R c x y ↔ ∃ s, q.val c x s ∧ q.val c y s) ∧
      ∀ (G : Presheaf S) (h : PHom F G), ConstantOn R h.val →
        ∃! t : PHom Q G, CompN q.val t.val = h.val := by
  obtain ⟨i,hi,hF⟩ := F.finiteRep
  obtain ⟨j,hj,hR⟩ := hR
  let k := max i j
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hf' : PRep S.mem k F.data := p_raise S.theory hi (Nat.le_max_left i j) hF
  have hr' : NRep S.mem k R := n_raise S.theory hj (Nat.le_max_right i j) hR
  have hp := quot_rep (C := S.site) S.theory S.finite hk hf' hr'
  let Q : Presheaf S := ⟨QuotP S.mem S.site F.data R k,
    quot_law S.theory S.finite S.laws F.laws HR hk hr', ⟨_, by omega, hp.1⟩⟩
  let q : PHom F Q := ⟨QuotN S.mem F.data R k,
    quot_map_law S.theory S.finite S.laws F.laws HR hk hr', ⟨_, by omega, hp.2⟩⟩
  refine ⟨Q,q,fun _ _ h => quot_surjective h,quot_kernel S.theory S.finite HR hk hr',?_⟩
  intro G h hc
  have hrep : FinNRep S.mem (QuotFactor S.mem F.data R h.val k) := by
    obtain ⟨l,hl,hh⟩ := h.property.2
    exact factor_rep S.theory S.finite hk hl hf' hr' hh
  let t : PHom Q G := ⟨QuotFactor S.mem F.data R h.val k,
    factor_law S.laws F.laws HR h.property.1 hc k,hrep⟩
  exact ⟨t,factor_equation S.theory S.finite HR h.property.1 hc hk hr',
    fun s hs => Subtype.ext (factor_unique S.theory hk s.property.1 hs)⟩

end MLEST.MRPPT
