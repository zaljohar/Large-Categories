import MLEST.Feferman.Reservoir
import MLEST.FinalArithmetic
import MLEST.NamedPreservation

/-! A successor reservoir can be obtained without a new two-sorted
ultrapower implementation. Temporarily interpret the NEXT membership
symbol as an order on the old countable carrier. The enlarged structure
preserves definable least elements and freshness. Use its definable subsets
as the reservoir, then discard the temporary interpretation by matching.
The temporary order is not a symbol/axiom added to the target theory. -/
namespace MLEST.Feferman
open MLEST.Reference MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type}

-- Local substitution of a unary template at an arbitrary term. Its
-- lexical binders are shifted above the argument's variable slot.
def termBound : Term A → Nat
  | .var i => i+1
  | .par _ => 1

def instantiateUnary (q : Formula A) (t : Term A) : Formula A :=
  plug (termBound t) (fun _ => t) q

theorem instantiateUnary_low (q : Formula A) (t : Term A) (k : Nat) :
    (instantiateUnary q t).belowLevel k ↔ q.belowLevel k :=
  plug_low _ _ _ _

theorem instantiateUnary_eval (m : Membership A) (q : Formula A) (t : Term A)
    (w : Nat → A) : (instantiateUnary q t).eval m w ↔ q.sat m (t.eval w) := by
  have hg : MLEST.Reference.FinalArithmetic.Good (termBound t) (fun _ => t) := by
    intro i
    left
    cases t <;> simp [Bounded,termBound]
  have h := plug_correct m id w (termBound t) (fun _ => t) hg q
  cases t <;> simpa [instantiateUnary,sat,val,map_id,mapTerm,Formula.sat] using h

-- The variable-container case is unreachable on FixedAt inputs.
def replaceFixed (r : Nat) (q : A → Formula A) : Formula A → Formula A
  | .eq a b => .eq a b
  | .mem i a (.par b) => if i=r then instantiateUnary (q b) a else .mem i a (.par b)
  | .mem i a (.var b) => .mem i a (.var b)
  | .neg p => .neg (replaceFixed r q p)
  | .conj p s => .conj (replaceFixed r q p) (replaceFixed r q s)
  | .disj p s => .disj (replaceFixed r q p) (replaceFixed r q s)
  | .impl p s => .impl (replaceFixed r q p) (replaceFixed r q s)
  | .iff p s => .iff (replaceFixed r q p) (replaceFixed r q s)
  | .all i p => .all i (replaceFixed r q p)
  | .ex i p => .ex i (replaceFixed r q p)

theorem replaceFixed_low {r k : Nat} (hrk : r ≤ k) (q : A → Formula A)
    (hq : ∀ a, (q a).belowLevel k) (p : Formula A) (hp : FixedAt r p) :
    (replaceFixed r q p).belowLevel k := by
  induction p with
  | eq a b => trivial
  | mem i a b =>
    cases b with
    | var b =>
      change 1 ≤ i ∧ (i < r ∨ (i=r ∧ False)) at hp
      exact ⟨hp.1, (hp.2.resolve_right fun h => h.2).trans_le hrk⟩
    | par b =>
      by_cases hi : i=r
      · simpa [replaceFixed,hi,instantiateUnary_low] using hq b
      · simp only [replaceFixed,if_neg hi,Formula.belowLevel]
        exact ⟨hp.1,by have := hp.2; omega⟩
  | neg p ih | all _ p ih | ex _ p ih => exact ih hp
  | conj p s ihp ihs | disj p s ihp ihs | impl p s ihp ihs | iff p s ihp ihs =>
    exact ⟨ihp hp.1,ihs hp.2⟩

theorem replaceFixed_eval (m : Membership A) (r : Nat) (E : A → Set A)
    (q : A → Formula A) (hq : ∀ a x, (q a).sat m x ↔ x ∈ E a)
    (p : Formula A) (hp : FixedAt r p) (w : Nat → A) :
    (replaceFixed r q p).eval m w ↔ p.eval (update m r E) w := by
  induction p generalizing w with
  | eq a b => rfl
  | mem i a b =>
    cases b with
    | var b =>
      change 1 ≤ i ∧ (i < r ∨ (i=r ∧ False)) at hp
      have hi : i ≠ r := (hp.2.resolve_right fun h => h.2).ne
      exact (update_other m r i E hi _ _).symm
    | par b =>
      by_cases hi : i=r
      · subst i
        simp only [replaceFixed,if_pos rfl,Formula.eval,Term.eval,update_same]
        exact (instantiateUnary_eval m (q b) a w).trans (hq b _)
      · simp only [replaceFixed,if_neg hi,Formula.eval,Term.eval]
        exact (update_other m r i E hi _ _).symm
  | neg p ih => exact not_congr (ih hp w)
  | conj p s ihp ihs => exact and_congr (ihp hp.1 w) (ihs hp.2 w)
  | disj p s ihp ihs => exact or_congr (ihp hp.1 w) (ihs hp.2 w)
  | impl p s ihp ihs => exact imp_congr (ihp hp.1 w) (ihs hp.2 w)
  | iff p s ihp ihs => exact iff_congr (ihp hp.1 w) (ihs hp.2 w)
  | all i p ih => exact forall_congr' (fun a => ih hp (put w i a))
  | ex i p ih => exact exists_congr (fun a => ih hp (put w i a))

theorem defFamily_fixedClosed (m : Membership A) {r k : Nat} (hrk : r ≤ k) :
    FixedClosed m r (DefFamily m k) := by
  classical
  intro E hE p hp
  choose q hq hrep using hE
  exact ⟨replaceFixed r q p,replaceFixed_low hrk q hq p hp,
    fun x => replaceFixed_eval m r E q hrep p hp (fun _ => x)⟩

-- A property of the TEMPORARY order at index n, not a well-foundedness
-- claim about the ultrapower. Only nonempty definable sets have minima.
def DefMin (m : Membership A) (n : Nat) : Prop :=
  ∀ R ∈ DefFamily m (n+1), (∃ x, x ∈ R) →
    ∃ y ∈ R, ∀ z ∈ R, ¬ m n z y

def OrderSeparates (m : Membership A) (n : Nat) : Prop :=
  ∀ y z, ¬ m n y z → ¬ m n z y → y=z

-- Choice for arbitrary definable relations. To insert an arbitrary
-- unary defining formula, use the already-proved fixed substitution
-- theorem with a scratch symbol n+1 and a constant extension R.
theorem defFamily_selectorClosed (m : Membership A) [Nonempty A]
    {n : Nat} (hn : 2 ≤ n) (hmin : DefMin m n) (hord : OrderSeparates m n) :
    SelectorClosed m (DefFamily m (n+1)) := by
  classical
  intro R hR
  let d : A := Classical.choice inferInstance
  let E : A → Set A := fun _ => R
  let m' := update m (n+1) E
  have hp (x y p : A) : Pair1 m' x y p ↔ Pair1 m x y p := pair_update (by omega) E x y p
  have hm (z : A) : m' (n+1) z d ↔ z ∈ R := update_same m _ E _ _
  have ho (x y : A) : m' n x y ↔ m n x y := update_other m _ _ E (by omega) _ _
  let S : Set A := {p | ∃ x y, Pair1 m x y p ∧ p ∈ R ∧
    ∀ z, SetBin m R x z → ¬ m n z y}
  have hS : S ∈ DefFamily m (n+1) := by
    have hf : FixedDefAt m' (n+1) (fun p => ∃ x y, Pair1 m' x y p ∧ m' (n+1) p d ∧
        ∀ z, (∃ w, Pair1 m' x z w ∧ m' (n+1) w d) → ¬ m' n z y) := by
      fo_fixed
    obtain ⟨p,hp',he⟩ := hf
    have h := defFamily_fixedClosed m (le_refl (n+1)) E (fun _ => hR) p hp'
    have eq : {x | p.sat m' x} = S := by
      ext x
      rw [Set.mem_setOf_eq,he]
      simp only [S,Set.mem_setOf_eq,hp,hm,ho,SetBin]
    exact eq ▸ h
  refine ⟨S,hS,?_,?_⟩
  · rintro p ⟨x,y,hp,hm,_⟩
    exact ⟨hm,x,y,hp⟩
  · intro x hx
    let D : Set A := {y | SetBin m R x y}
    have hD : D ∈ DefFamily m (n+1) := by
      have hf : FixedDefAt m' (n+1) (fun y => ∃ p, Pair1 m' x y p ∧ m' (n+1) p d) := by
        fo_fixed
      obtain ⟨p,hp',he⟩ := hf
      have h := defFamily_fixedClosed m (le_refl (n+1)) E (fun _ => hR) p hp'
      have eq : {y | p.sat m' y} = D := by
        ext y
        rw [Set.mem_setOf_eq,he]
        simp only [D,Set.mem_setOf_eq,SetBin,hp,hm]
      exact eq ▸ h
    obtain ⟨y,hy,hym⟩ := hmin D hD hx
    obtain ⟨p,hpy,hpR⟩ := hy
    refine ⟨y,⟨p,hpy,x,y,hpy,hpR,hym⟩,?_⟩
    rintro z ⟨p',hpz,a,b,hab,hpR',hmin'⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates hpz hab
    exact hord z y (hym z ⟨p',hpz,hpR'⟩) (hmin' y ⟨p,hpy,hpR⟩)

end MLEST.Feferman
