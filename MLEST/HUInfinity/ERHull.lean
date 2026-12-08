import MLEST.HUInfinity.ERFilter
import Mathlib.ModelTheory.ElementarySubstructures

/-! Erdős–Rado finite-support ultrapower of the repository's auxiliary relational
language. Adapted from the existing checked finite-support construction. The restriction to finite-support representatives is essential:
translation need not preserve the ultrafilter on arbitrary predicates.
Tarski–Vaught proves this restriction elementary, using pointwise witness
selection as a function of a FINITE tuple of parameter values. -/
noncomputable section
namespace MLEST.HUInfinity.ER
open FirstOrder FirstOrder.Language Filter
open MLEST.Reference (L)
open scoped Filter

variable {I A : Type}

def Supports (s : Finset Int) (f : Assign I → A) : Prop :=
  ∀ v w, (∀ i ∈ s, v i = w i) → f v = f w

def FiniteSupport (f : Assign I → A) : Prop := ∃ s, Supports s f

theorem constant_support (a : A) : FiniteSupport (fun _ : Assign I => a) :=
  ⟨∅,fun _ _ _ => rfl⟩

theorem coordinate_support (q : I → A) (i : Int) : FiniteSupport (fun v => q (v i)) :=
  ⟨{i},fun v w h => congrArg q (h i (by simp))⟩

theorem support_move {s : Finset Int} {f : Assign I → A} (h : Supports s f) (k : Int) :
    Supports (s.map (moveEmb k)) (f ∘ move k) := by
  intro v w hv
  apply h
  intro i hi
  exact hv (i+k) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)

theorem finiteSupport_move {f : Assign I → A} (h : FiniteSupport f) (k : Int) :
    FiniteSupport (f ∘ move k) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨_,support_move hs k⟩

/-- Every operation on a finite tuple of finitely supported functions has
finite support. No definability assumption on the operation is required. -/
theorem finite_tuple_support {B : Type} {n : Nat} (f : Fin n → Assign I → A)
    (hf : ∀ i, FiniteSupport (f i)) (g : (Fin n → A) → B) :
    FiniteSupport (fun v => g (fun i => f i v)) := by
  classical
  choose s hs using hf
  refine ⟨Finset.univ.biUnion s,fun v w hw => congrArg g ?_⟩
  funext i
  exact hs i v w (fun j hj => hw j (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩))

theorem tuple_depends {n : Nat} (f : Fin n → Assign I → A)
    (hf : ∀ i, FiniteSupport (f i)) (P : (Fin n → A) → Prop) :
    ∃ s, Depends s (fun v => P (fun i => f i v)) := by
  obtain ⟨s,hs⟩ := finite_tuple_support f hf P
  exact ⟨s,fun v w h => Iff.of_eq (hs v w h)⟩

/-- Select the filter already constructed from the finite partition relation.
This typeclass is local data, not an additional set-theoretic axiom. -/
class ChosenPattern (I : Type) [LinearOrder I] where
  data : PatternFilter I

variable [LinearOrder I] [ChosenPattern I]

noncomputable abbrev chosenUF : Ultrafilter (Assign I) := (ChosenPattern.data (I := I)).uf

abbrev FullPower (A : Type) := (↑(chosenUF (I := I)) : Filter (Assign I)).Product (fun _ => A)

def castFun (f : Assign I → A) : FullPower (I := I) A :=
  @Quotient.mk' _ (Filter.productSetoid (↑(chosenUF (I := I)) : Filter (Assign I)) (fun _ => A)) f

theorem castFun_eq (f g : Assign I → A) :
    castFun f = castFun g ↔ ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)), f v = g v := by
  exact Quotient.eq

/-- Equality of finite-support representatives is translation invariant. -/
theorem cast_move_eq {f g : Assign I → A} (hf : FiniteSupport f) (hg : FiniteSupport g) (k : Int) :
    castFun f = castFun g ↔ castFun (f ∘ move k) = castFun (g ∘ move k) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  have hd : Depends (s ∪ t) (fun v => f v = g v) := by
    intro v w h
    change f v = g v ↔ f w = g w
    rw [hs v w (fun i hi => h i (Finset.mem_union_left _ hi)),
        ht v w (fun i hi => h i (Finset.mem_union_right _ hi))]
  rw [castFun_eq,castFun_eq]
  exact eventually_move (ChosenPattern.data (I := I)) hd k

def hasSupport (x : FullPower (I := I) A) : Prop := ∃ f : Assign I → A, FiniteSupport f ∧ castFun f = x

/-- The auxiliary language L is relation-only, so any subset is closed
under the (nonexistent) function symbols. -/
def supportSub (A : Type) [L.Structure A] : L.Substructure (FullPower (I := I) A) where
  carrier := {x | hasSupport x}
  fun_mem := by intro n f; exact f.elim

variable [L.Structure A] [Nonempty A]

/-- The bounded-formula version of Los with the last coordinate separated.
This is the only special-case interface needed by Tarski–Vaught. -/
theorem los_snoc {n : Nat} (p : L.BoundedFormula Empty (n+1))
    (f : Fin n → Assign I → A) (g : Assign I → A) :
    p.Realize default (Fin.snoc (fun i => castFun (f i)) (castFun g)) ↔
      ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)), p.Realize default (Fin.snoc (fun i => f i v) (g v)) := by
  let h : Fin (n+1) → Assign I → A := Fin.snoc f g
  have he : (fun i => castFun (h i)) = Fin.snoc (fun i => castFun (f i)) (castFun g) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h]
  have hv (v : Assign I) : (fun i => h i v) = Fin.snoc (fun i => f i v) (g v) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h]
  have hh := Ultraproduct.boundedFormula_realize_cast (u := chosenUF (I := I)) p
    (Empty.elim : Empty → Assign I → A) h
  have h₁ : (fun i : Empty => castFun (Empty.elim i : Assign I → A)) = default := by
    funext i; exact i.elim
  have h₂ (v : Assign I) : (fun i : Empty => (Empty.elim i : Assign I → A) v) = default := by
    funext i; exact i.elim
  rw [← he]
  change p.Realize (fun i : Empty => castFun (Empty.elim i : Assign I → A))
      (fun i => castFun (h i)) ↔
    ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)), p.Realize (fun i : Empty =>
      (Empty.elim i : Assign I → A) v) (fun i => h i v) at hh
  simpa only [hv, h₁, h₂] using hh

/-- Tarski–Vaught witnesses may be selected as functions of the finite
parameter tuple, hence have finite support. This proves actual
first-order elementarity rather than asserting it as a field. -/
theorem support_tarski_vaught (n : Nat) (p : L.BoundedFormula Empty (n+1))
    (x : Fin n → ↥(supportSub (I := I) A)) (a : FullPower (I := I) A)
    (ha : p.Realize default (Fin.snoc (Subtype.val ∘ x) a)) :
    ∃ b : ↥(supportSub (I := I) A), p.Realize default (Fin.snoc (Subtype.val ∘ x) b.val) := by
  classical
  have hx (i : Fin n) : ∃ f : Assign I → A, FiniteSupport f ∧ castFun f = (x i).val := (x i).property
  choose f hf hfx using hx
  let t : Assign I → A := Quotient.out a
  have ht : castFun t = a := Quotient.out_eq a
  have he : (fun i => castFun (f i)) = Subtype.val ∘ x := funext hfx
  have hlarge : ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)),
      p.Realize default (Fin.snoc (fun i => f i v) (t v)) := by
    apply (los_snoc p f t).mp
    rw [he,ht]
    exact ha
  let pick (w : Fin n → A) : A :=
    if h : ∃ b : A, p.Realize default (Fin.snoc w b) then Classical.choose h
    else Classical.choice inferInstance
  let g : Assign I → A := fun v => pick (fun i => f i v)
  have hg : FiniteSupport g := finite_tuple_support f hf pick
  have hgood : ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)), p.Realize default (Fin.snoc (fun i => f i v) (g v)) := by
    apply hlarge.mono
    intro v hv
    have hex : ∃ b : A, p.Realize default (Fin.snoc (fun i => f i v) b) := ⟨t v,hv⟩
    simpa only [g,pick,dif_pos hex] using Classical.choose_spec hex
  refine ⟨⟨castFun g,⟨g,hg,rfl⟩⟩,?_⟩
  have hh := (los_snoc p f g).mpr hgood
  rw [he] at hh
  exact hh

noncomputable def supportHull (A : Type) [L.Structure A] [Nonempty A] :
    L.ElementarySubstructure (FullPower (I := I) A) :=
  (supportSub (I := I) A).toElementarySubstructure support_tarski_vaught

abbrev Hull (A : Type) [L.Structure A] [Nonempty A] := ↥(supportHull (I := I) A)

def hullCast (f : Assign I → A) (hf : FiniteSupport f) : Hull (I := I) A :=
  ⟨castFun f,⟨f,hf,rfl⟩⟩

theorem hullCast_eq (f g : Assign I → A) (hf : FiniteSupport f) (hg : FiniteSupport g) :
    hullCast f hf = hullCast g hg ↔ castFun f = castFun g := by
  exact ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

theorem hull_cover (a : Hull (I := I) A) : ∃ f : Assign I → A, ∃ hf : FiniteSupport f, hullCast f hf = a := by
  obtain ⟨f,hf,he⟩ := a.property
  exact ⟨f,hf,Subtype.ext he⟩

noncomputable def chooseRep (a : Hull (I := I) A) : Assign I → A := Classical.choose (hull_cover a)
theorem chooseRep_support (a : Hull (I := I) A) : FiniteSupport (chooseRep a) :=
  Classical.choose (Classical.choose_spec (hull_cover a))
theorem chooseRep_eq (a : Hull (I := I) A) : hullCast (chooseRep a) (chooseRep_support a) = a :=
  Classical.choose_spec (Classical.choose_spec (hull_cover a))

noncomputable def translate (k : Int) (a : Hull (I := I) A) : Hull (I := I) A :=
  hullCast (chooseRep a ∘ move k) (finiteSupport_move (chooseRep_support a) k)

theorem translate_cast (k : Int) (f : Assign I → A) (hf : FiniteSupport f) :
    translate k (hullCast f hf) = hullCast (f ∘ move k) (finiteSupport_move hf k) := by
  apply (hullCast_eq _ _ _ _).mpr
  apply (cast_move_eq (chooseRep_support (hullCast f hf)) hf k).mp
  exact congrArg Subtype.val (chooseRep_eq (hullCast f hf))

theorem translate_zero (a : Hull (I := I) A) : translate 0 a = a := by
  obtain ⟨f,hf,rfl⟩ := hull_cover a
  rw [translate_cast]
  apply (hullCast_eq _ _ _ _).mpr
  congr 1
  funext v
  have he : move 0 v = v := by funext i; simp [move]
  simp [Function.comp_def,he]

theorem translate_add (k l : Int) (a : Hull (I := I) A) : translate l (translate k a) = translate (k+l) a := by
  obtain ⟨f,hf,rfl⟩ := hull_cover a
  rw [translate_cast,translate_cast,translate_cast]
  apply (hullCast_eq _ _ _ _).mpr
  congr 1
  funext v
  change f (move k (move l v)) = f (move (k+l) v)
  congr 1
  funext i
  simp only [move,add_assoc]

noncomputable def shiftEquiv (k : Int) : Hull (I := I) A ≃ Hull (I := I) A where
  toFun := translate k
  invFun := translate (-k)
  left_inv := by intro a; rw [translate_add,add_neg_cancel,translate_zero]
  right_inv := by intro a; rw [translate_add,neg_add_cancel,translate_zero]

/-- Los on finite parameter tuples in the elementary finite-support hull. -/
theorem hull_los {n : Nat} (p : L.Formula (Fin n)) (f : Fin n → Assign I → A)
    (hf : ∀ i, FiniteSupport (f i)) :
    p.Realize (fun i => hullCast (f i) (hf i)) ↔
      ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)), p.Realize (fun i => f i v) := by
  have he := (supportHull (I := I) A).subtype.map_formula p (fun i => hullCast (f i) (hf i))
  exact he.symm.trans (Ultraproduct.realize_formula_cast (u := chosenUF (I := I)) p f)

/-- The same shift preserves ALL first-order finite-arity formulas. This
is stronger than atomic preservation and supplies the auxiliary elementary
automorphism without a separate Skolem hull construction. -/
theorem translate_formula {n : Nat} (p : L.Formula (Fin n)) (a : Fin n → Hull (I := I) A) (k : Int) :
    p.Realize a ↔ p.Realize (translate k ∘ a) := by
  let f : Fin n → Assign I → A := fun i => chooseRep (a i)
  have hf (i : Fin n) : FiniteSupport (f i) := chooseRep_support (a i)
  have he : (fun i => hullCast (f i) (hf i)) = a := funext (fun i => chooseRep_eq (a i))
  have ht : (fun i => hullCast (f i ∘ move k) (finiteSupport_move (hf i) k)) = translate k ∘ a := by
    funext i
    change _ = translate k (a i)
    rw [← chooseRep_eq (a i),translate_cast]
  obtain ⟨s,hs⟩ := tuple_depends f hf (fun w => p.Realize w)
  have hl := hull_los p f hf
  have hr := hull_los p (fun i => f i ∘ move k) (fun i => finiteSupport_move (hf i) k)
  rw [he] at hl
  rw [ht] at hr
  exact hl.trans ((eventually_move (ChosenPattern.data (I := I)) hs k).trans hr.symm)

/-- The ground structure embeds elementarily via constant representatives.
Unlike the generated Skolem hull, this construction retains the entire
ground diagram. Its size may be reduced separately if needed. -/
noncomputable def groundEmbedding : L.ElementaryEmbedding A (Hull (I := I) A) where
  toFun a := hullCast (fun _ => a) (constant_support a)
  map_formula' _ p w := by
    have he := (supportHull (I := I) A).subtype.map_formula p (fun i => hullCast (fun _ => w i) (constant_support (w i)))
    refine he.symm.trans ((Ultraproduct.realize_formula_cast (u := chosenUF (I := I)) p (fun i _ => w i)).trans ?_)
    exact ⟨fun h => by obtain ⟨_,hh⟩ := h.exists; exact hh,fun h => Filter.Eventually.of_forall (fun _ => h)⟩

theorem translate_ground (k : Int) (a : A) :
    translate k (groundEmbedding (I := I) a) = groundEmbedding (I := I) a := by
  change translate k (hullCast (fun _ => a) (constant_support a)) =
    hullCast (fun _ => a) (constant_support a)
  rw [translate_cast]
  rfl

def point (q : I → A) (i : Int) : Hull (I := I) A := hullCast (fun v => q (v i)) (coordinate_support q i)

theorem translate_point (q : I → A) (i k : Int) : translate k (point q i) = point q (i+k) := by
  unfold point
  rw [translate_cast]
  rfl

theorem point_injective {q : I → A} (hq : Function.Injective q) : Function.Injective (point q) := by
  intro i j he
  by_contra hne
  have hEq := (castFun_eq _ _).mp (congrArg Subtype.val he)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨v,he',hlt⟩ := (hEq.and (coordinate_order (ChosenPattern.data (I := I)) i j h)).exists
    exact (ne_of_lt hlt) (hq he')
  · obtain ⟨v,he',hlt⟩ := (hEq.and (coordinate_order (ChosenPattern.data (I := I)) j i h)).exists
    exact (ne_of_gt hlt) (hq he')

theorem point_unary (p : L.Formula (Fin 1)) (q : I → A)
    (hq : ∀ n, p.Realize (fun _ => q n)) (i : Int) : p.Realize (fun _ => point q i) := by
  exact (hull_los p (fun _ v => q (v i)) (fun _ => coordinate_support q i)).mpr
    (Filter.Eventually.of_forall (fun v => hq (v i)))

theorem point_ordered_pair (p : L.Formula (Fin 2)) (q : I → A)
    (hq : ∀ n m, n < m → p.Realize ![q n,q m]) {i j : Int} (h : i < j) :
    p.Realize ![point q i,point q j] := by
  let f : Fin 2 → Assign I → A := ![fun v => q (v i),fun v => q (v j)]
  have hf (k : Fin 2) : FiniteSupport (f k) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · exact coordinate_support q i
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact coordinate_support q _
  have he : (fun k => hullCast (f k) (hf k)) = ![point q i,point q j] := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [← he]
  apply (hull_los p f hf).mpr
  apply (coordinate_order (ChosenPattern.data (I := I)) i j h).mono
  intro v hv
  have hw : (fun k => f k v) = ![q (v i),q (v j)] := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [hw]
  exact hq _ _ hv

/-- Fixedness of a class whose representative lies almost everywhere in a
countable ground subset. The class itself need not be a constant class.
This is the replacement for countable completeness of a measurable
ultrafilter. -/
theorem translate_fixed_countable {S : Set A} (hS : S.Countable)
    (f : Assign I → A) (hf : FiniteSupport f)
    (hm : ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)), f v ∈ S)
    (k : Int) : translate k (hullCast f hf) = hullCast f hf := by
  classical
  letI : Countable ↥S := hS.to_subtype
  obtain ⟨encode,he⟩ := Countable.exists_injective_nat ↥S
  let code (a : A) : Nat := if h : a ∈ S then Nat.succ (encode ⟨a,h⟩) else 0
  let s := Classical.choose hf
  have hs : Supports s f := Classical.choose_spec hf
  have hsupport : ValueSupport s (code ∘ f) := by
    intro v w h
    exact congrArg code (hs v w h)
  have hcolor := color_move (ChosenPattern.data (I := I)) hsupport k
  have heq : ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)), f v = f (move k v) := by
    filter_upwards [hm,hcolor] with v hv hc
    change code (f v) = code (f (move k v)) at hc
    have hw : f (move k v) ∈ S := by
      by_contra hn
      simp [code,hv,hn] at hc
    have hcodes : encode ⟨f v,hv⟩ = encode ⟨f (move k v),hw⟩ := by
      simpa [code,hv,hw] using hc
    exact congrArg Subtype.val (he hcodes)
  rw [translate_cast]
  apply (hullCast_eq _ _ _ _).mpr
  exact (castFun_eq _ _).mpr (heq.mono (fun _ h => h.symm))

/-- A definable countable ground fiber has only fixed elements in the
shifted hull, including its new nonstandard elements. Parameters are
constant ground representatives, not restricted to a parameter-free
unary predicate. -/
theorem fixed_fiber {n : Nat} (p : L.Formula (Fin (n+1))) (a : Fin n → A)
    (hsmall : ({y : A | p.Realize (Fin.snoc a y)} : Set A).Countable)
    (x : Hull (I := I) A)
    (hx : p.Realize (Fin.snoc (groundEmbedding ∘ a) x)) (k : Int) :
    translate k x = x := by
  obtain ⟨f,hf,rfl⟩ := hull_cover x
  let g : Fin (n+1) → Assign I → A := Fin.snoc (fun i _ => a i) f
  have hg (i : Fin (n+1)) : FiniteSupport (g i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [g] using hf
    · simpa [g] using (constant_support (I := I) (a j))
  have hv : (fun i => hullCast (g i) (hg i)) =
      Fin.snoc (groundEmbedding ∘ a) (hullCast f hf) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [g]
    · simp only [g,Fin.snoc_castSucc,Function.comp_apply]
      rfl
  have hreal : p.Realize (fun i => hullCast (g i) (hg i)) := by
    rw [hv]
    exact hx
  have hm := (hull_los p g hg).mp hreal
  have hm' : ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)),
      f v ∈ ({y : A | p.Realize (Fin.snoc a y)} : Set A) := by
    apply hm.mono
    intro v h
    have he : (fun i => g i v) = Fin.snoc a (f v) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [g]
    simpa only [he,Set.mem_setOf_eq] using h
  exact translate_fixed_countable hsmall f hf hm' k

/-- The actual shift is constructed, rather than supplied as a field.
The sole partition-theoretic input for this generic construction is
`SingleER I`. No countably complete ultrafilter or model-existence
hypothesis occurs. -/
structure ShiftResult (I A : Type) [LinearOrder I] [L.Structure A] (q : I → A) where
  B : Type
  str : L.Structure B
  embedding : @L.ElementaryEmbedding A B inferInstance str
  j : B ≃ B
  c : Int → B
  distinct : Function.Injective c
  groundFixed : ∀ a, j (embedding a) = embedding a
  step : ∀ i, j (c i) = c (i-1)
  preserves : ∀ (n : Nat) (p : L.Formula (Fin n)) (v : Fin n → B),
    @FirstOrder.Language.Formula.Realize L B str (Fin n) p v ↔
    @FirstOrder.Language.Formula.Realize L B str (Fin n) p (j ∘ v)
  pointUnary : ∀ (p : L.Formula (Fin 1)),
    (∀ i, p.Realize (fun _ => q i)) → ∀ k,
    @FirstOrder.Language.Formula.Realize L B str (Fin 1) p (fun _ => c k)
  pointOrdered : ∀ (p : L.Formula (Fin 2)),
    (∀ i k, i < k → p.Realize ![q i,q k]) → ∀ i k, i < k →
    @FirstOrder.Language.Formula.Realize L B str (Fin 2) p ![c i,c k]
  fixedFiber : ∀ (n : Nat) (p : L.Formula (Fin (n+1))) (a : Fin n → A),
    ({y : A | p.Realize (Fin.snoc a y)} : Set A).Countable → ∀ x,
    @FirstOrder.Language.Formula.Realize L B str (Fin (n+1)) p
      (Fin.snoc (embedding ∘ a) x) → j x = x

omit [ChosenPattern I] in
theorem exists_ER_shift (H : SingleER I) (q : I → A) (hq : Function.Injective q) :
    Nonempty (ShiftResult I A q) := by
  letI : ChosenPattern I := ⟨patternFilter H⟩
  refine ⟨⟨Hull (I := I) A,inferInstance,groundEmbedding,shiftEquiv (-1),point q,
    point_injective hq,translate_ground (-1),?_,?_,?_,?_,?_⟩⟩
  · intro i
    simpa [shiftEquiv,sub_eq_add_neg] using translate_point q i (-1)
  · intro n p v
    exact translate_formula p v (-1)
  · intro p hp k
    exact point_unary p q hp k
  · intro p hp i k hik
    exact point_ordered_pair p q hp hik
  · intro n p a hs x hx
    exact fixed_fiber p a hs x hx (-1)

end MLEST.HUInfinity.ER
