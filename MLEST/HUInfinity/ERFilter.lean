import MLEST.OrderedCylinder
import Mathlib.Tactic

/-! A finite-pattern ultrafilter for the Erdős–Rado route.

The explicit input `SingleER I` is the ordinary finite-target,
countable-color partition theorem on a sufficiently large ordered index
set. It is NOT an assumption about MLEST, a shift, or the desired model.
The cardinal partition theorem itself has not yet been implemented in
this repository. The rest of this module constructs the ultrafilter
from that input, including the simultaneous-color reduction and FIP.
No countably complete ultrafilter is used. -/
noncomputable section
namespace MLEST.HUInfinity.ER
open Filter
open scoped Filter

variable {I : Type} [LinearOrder I]

abbrev Assign (I : Type) := Int → I

def move (k : Int) (v : Assign I) : Assign I := fun i => v (i+k)
def moveEmb (k : Int) : Int ↪ Int :=
  ⟨fun i => i+k, by intro a b h; exact add_right_cancel h⟩

def Depends (s : Finset Int) (P : Assign I → Prop) : Prop :=
  ∀ v w, (∀ i ∈ s, v i = w i) → (P v ↔ P w)

def ValueSupport {X : Type} (s : Finset Int) (f : Assign I → X) : Prop :=
  ∀ v w, (∀ i ∈ s, v i = w i) → f v = f w

structure Coloring (I : Type) where
  arity : Nat
  color : (Fin arity → I) → Nat

def Homogeneous {N : Nat} (a : Fin N → I) (c : Coloring I) : Prop :=
  ∀ (p q : Fin c.arity → Fin N), StrictMono p → StrictMono q →
    c.color (a ∘ p) = c.color (a ∘ q)

/-- Finite-target form of the standard Erdős–Rado partition relation.
For `I` the initial ordinal of `(beth omega).succ`, the classical
Erdős–Rado theorem proves this proposition. -/
def SingleER (I : Type) [LinearOrder I] : Prop :=
  ∀ (c : Coloring I) (N : Nat), ∃ a : Fin N → I,
    StrictMono a ∧ Homogeneous a c

/-- Simultaneous finite countable-color homogeneity, not a new
partition-theoretic hypothesis. It follows from `SingleER`. -/
def FiniteER (I : Type) [LinearOrder I] : Prop :=
  ∀ (cs : Finset (Coloring I)) (N : Nat), ∃ a : Fin N → I,
    StrictMono a ∧ ∀ c ∈ cs, Homogeneous a c

private def pad {d r N : Nat} (p : Fin d → Fin N) : Fin r → Fin (N+r) :=
  fun j => if h : j.val < d then
    ⟨(p ⟨j.val,h⟩).val, by have := (p ⟨j.val,h⟩).isLt; omega⟩
  else ⟨N+j.val, by have := j.isLt; omega⟩

private theorem pad_mono {d r N : Nat} {p : Fin d → Fin N} (hp : StrictMono p) :
    StrictMono (pad (r := r) p) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  unfold pad
  split <;> split
  · rename_i hi hj
    exact hp (show (⟨i.val,hi⟩ : Fin d) < ⟨j.val,hj⟩ from hij')
  · rename_i hi hj
    change (p ⟨i.val,hi⟩).val < N+j.val
    have := (p ⟨i.val,hi⟩).isLt
    omega
  · rename_i hi hj
    omega
  · change N+i.val < N+j.val
    omega

private theorem pad_prefix {d r N : Nat} (p : Fin d → Fin N) (h : d ≤ r) (i : Fin d) :
    pad (r := r) p (Fin.castLE h i) = Fin.castLE (by omega : N ≤ N+r) (p i) := by
  apply Fin.ext
  have hi : i.val < d := i.isLt
  simp [pad,hi]

/-- Combine finitely many colors into a single countable color and pad
all lower-arity tuples using a tail. This is why the finite pattern
argument does not require a simultaneous infinite homogeneous set. -/
theorem finiteER_of_singleER (H : SingleER I) : FiniteER I := by
  classical
  intro cs N
  let r := cs.sup Coloring.arity
  have hr (c : ↥cs) : c.val.arity ≤ r := Finset.le_sup c.property
  obtain ⟨encode,hinj⟩ := Countable.exists_injective_nat (↥cs → Nat)
  let combined : Coloring I := ⟨r,fun a => encode (fun c =>
    c.val.color (a ∘ Fin.castLE (hr c)))⟩
  obtain ⟨a,ha,hh⟩ := H combined (N+r)
  let b : Fin N → I := a ∘ Fin.castLE (by omega : N ≤ N+r)
  have hbmono : StrictMono b := by
    intro i j hij
    apply ha
    exact hij
  refine ⟨b,hbmono,?_⟩
  intro c hc p q hp hq
  have h := hh (pad (r := r) p) (pad (r := r) q) (pad_mono hp) (pad_mono hq)
  change encode (fun t : ↥cs => t.val.color ((a ∘ pad (r := r) p) ∘ Fin.castLE (hr t))) =
    encode (fun t : ↥cs => t.val.color ((a ∘ pad (r := r) q) ∘ Fin.castLE (hr t))) at h
  have he := congrFun (hinj h) (⟨c,hc⟩ : ↥cs)
  have ep : ((a ∘ pad (r := r) p) ∘ Fin.castLE (hr ⟨c,hc⟩)) = b ∘ p := by
    funext i
    simp only [Function.comp_apply,b]
    rw [pad_prefix]
  have eq : ((a ∘ pad (r := r) q) ∘ Fin.castLE (hr ⟨c,hc⟩)) = b ∘ q := by
    funext i
    simp only [Function.comp_apply,b]
    rw [pad_prefix]
  rw [ep,eq] at he
  exact he

inductive Request (I : Type)
  | order (i j : Int)
  | same (c : Coloring I) (i j : Int)

namespace Request

def holds : Request I → Assign I → Prop
  | .order i j,v => i < j → v i < v j
  | .same c i j,v => c.color (fun t => v (i+(t.val : Int))) =
      c.color (fun t => v (j+(t.val : Int)))

def span : Request I → Nat
  | .order i j => i.natAbs+j.natAbs+1
  | .same c i j => i.natAbs+j.natAbs+c.arity+1

noncomputable def colors : Request I → Finset (Coloring I)
  | .order _ _ => ∅
  | .same c _ _ => {c}

end Request

private theorem abs_bounds (i : Int) {b : Nat} (h : i.natAbs ≤ b) :
    -(b : Int) ≤ i ∧ i ≤ (b : Int) := by
  cases i <;> simp_all [Int.natAbs] <;> omega

private def slot (b : Nat) (i : Int) : Fin (2*b+1) :=
  ⟨(i+(b:Int)).toNat % (2*b+1),Nat.mod_lt _ (by omega)⟩

private theorem slot_val (b : Nat) (i : Int) (hl : -(b:Int) ≤ i) (hu : i ≤ (b:Int)) :
    ((slot b i).val : Int) = i+(b:Int) := by
  have hh : (i+(b:Int)).toNat < 2*b+1 := by omega
  simp only [slot,Nat.mod_eq_of_lt hh]
  omega

private theorem slot_lt (b : Nat) {i j : Int}
    (hi : -(b:Int) ≤ i ∧ i ≤ (b:Int)) (hj : -(b:Int) ≤ j ∧ j ≤ (b:Int))
    (h : i < j) : slot b i < slot b j := by
  have h₁ := slot_val b i hi.1 hi.2
  have h₂ := slot_val b j hj.1 hj.2
  change (slot b i).val < (slot b j).val
  omega

private theorem window_bounds (i : Int) {b r : Nat} (h : i.natAbs+r ≤ b) (t : Fin r) :
    -(b:Int) ≤ i+(t.val:Int) ∧ i+(t.val:Int) ≤ (b:Int) := by
  have hh := abs_bounds i (b := i.natAbs) le_rfl
  have ht := t.isLt
  omega

/-- Every finite set of order and color-equality requests has one common
assignment. The requests use contiguous windows; every finite support
is contained in such a window. -/
theorem requests_satisfiable (H : FiniteER I) (T : Finset (Request I)) :
    ∃ v : Assign I, ∀ r ∈ T, r.holds v := by
  classical
  let b := T.sup Request.span
  let cs := T.biUnion Request.colors
  obtain ⟨a,ha,hc⟩ := H cs (2*b+1)
  let v : Assign I := fun i => a (slot b i)
  refine ⟨v,?_⟩
  intro r hr
  have hb : r.span ≤ b := Finset.le_sup hr
  cases r with
  | order i j =>
    simp only [Request.span] at hb
    intro hij
    exact ha (slot_lt b (abs_bounds i (by omega)) (abs_bounds j (by omega)) hij)
  | same c i j =>
    simp only [Request.span] at hb
    have hci : c ∈ cs := Finset.mem_biUnion.mpr ⟨.same c i j,hr,by simp [Request.colors]⟩
    let p : Fin c.arity → Fin (2*b+1) := fun t => slot b (i+(t.val:Int))
    let q : Fin c.arity → Fin (2*b+1) := fun t => slot b (j+(t.val:Int))
    have hp : StrictMono p := by
      intro x y h
      have h' : x.val < y.val := h
      exact slot_lt b (window_bounds i (by omega) x) (window_bounds i (by omega) y) (by omega)
    have hq : StrictMono q := by
      intro x y h
      have h' : x.val < y.val := h
      exact slot_lt b (window_bounds j (by omega) x) (window_bounds j (by omega) y) (by omega)
    exact hc c hci p q hp hq

def generators (I : Type) [LinearOrder I] : Set (Set (Assign I)) :=
  Set.range (fun r : Request I => {v | r.holds v})

theorem generators_fip (H : FiniteER I) (T : Finset (Set (Assign I)))
    (hT : (↑T : Set (Set (Assign I))) ⊆ generators I) :
    (⋂₀ (↑T : Set (Set (Assign I)))).Nonempty := by
  classical
  have hx (q : ↥T) : ∃ r : Request I, {v | r.holds v} = q.val := hT q.property
  let pick (q : ↥T) := Classical.choose (hx q)
  obtain ⟨v,hv⟩ := requests_satisfiable H (T.attach.image pick)
  refine ⟨v,?_⟩
  apply Set.mem_sInter.mpr
  intro q hq
  let t : ↥T := ⟨q,hq⟩
  have hh := hv (pick t) (Finset.mem_image.mpr ⟨t,(by simp : t ∈ T.attach),rfl⟩)
  change v ∈ {v | (pick t).holds v} at hh
  rw [Classical.choose_spec (hx t)] at hh
  exact hh

theorem exists_pattern_ultrafilter (H : SingleER I) : ∃ U : Ultrafilter (Assign I),
    generators I ⊆ (↑U : Filter (Assign I)).sets :=
  Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (generators I)
    (generators_fip (finiteER_of_singleER H))

/-- An ordinary ultrafilter together with the exact finite-coordinate
laws used in the subsequent ultrapower. -/
structure PatternFilter (I : Type) [LinearOrder I] where
  uf : Ultrafilter (Assign I)
  contains : generators I ⊆ (↑uf : Filter (Assign I)).sets

noncomputable def patternFilter (H : SingleER I) : PatternFilter I :=
  ⟨Classical.choose (exists_pattern_ultrafilter H),Classical.choose_spec (exists_pattern_ultrafilter H)⟩

theorem request_eventually (D : PatternFilter I) (r : Request I) :
    ∀ᶠ v in (↑D.uf : Filter (Assign I)), r.holds v := D.contains ⟨r,rfl⟩

theorem coordinate_order (D : PatternFilter I) (i j : Int) (h : i < j) :
    ∀ᶠ v in (↑D.uf : Filter (Assign I)), v i < v j :=
  (request_eventually D (.order i j)).mono (fun _ hv => hv h)

theorem color_move (D : PatternFilter I) {s : Finset Int} {f : Assign I → Nat}
    (hf : ValueSupport s f) (k : Int) :
    ∀ᶠ v in (↑D.uf : Filter (Assign I)), f v = f (move k v) := by
  classical
  let b := s.sup Int.natAbs
  let start : Int := -(b:Int)
  let c : Coloring I := ⟨2*b+1,fun a => f (fun i => a (slot b i))⟩
  have read (v : Assign I) : c.color (fun t => v (start+(t.val:Int))) = f v := by
    apply hf
    intro i hi
    have hb : i.natAbs ≤ b := Finset.le_sup hi
    have ha := abs_bounds i hb
    have he : start+((slot b i).val:Int)=i := by
      dsimp [start]
      have h := slot_val b i ha.1 ha.2
      omega
    change v (start+((slot b i).val:Int))=v i
    rw [he]
  apply (request_eventually D (.same c start (start+k))).mono
  intro v hv
  change c.color (fun t => v (start+(t.val:Int))) =
    c.color (fun t => v (start+k+(t.val:Int))) at hv
  have e : (fun t : Fin c.arity => v (start+k+(t.val:Int))) =
      (fun t : Fin c.arity => move k v (start+(t.val:Int))) := by
    funext t
    unfold move
    congr 1
    omega
  rw [e,read v,read (move k v)] at hv
  exact hv

theorem eventually_move {s : Finset Int} {P : Assign I → Prop}
    (D : PatternFilter I) (h : Depends s P) (k : Int) :
    (∀ᶠ v in (↑D.uf : Filter (Assign I)), P v) ↔
    ∀ᶠ v in (↑D.uf : Filter (Assign I)), P (move k v) := by
  classical
  let f : Assign I → Nat := fun v => if P v then 1 else 0
  have hf : ValueSupport s f := by
    intro v w hw
    have he := h v w hw
    by_cases hp : P v
    · simp [f,hp,he.mp hp]
    · have hn : ¬ P w := fun hq => hp (he.mpr hq)
      simp [f,hp,hn]
  have he := color_move D hf k
  have equiv : ∀ᶠ v in (↑D.uf : Filter (Assign I)), P v ↔ P (move k v) := by
    apply he.mono
    intro v hv
    by_cases hp : P v <;> by_cases hq : P (move k v) <;> simp_all [f]
  exact ⟨fun H => (H.and equiv).mono (fun _ h => h.2.mp h.1),
    fun H => (H.and equiv).mono (fun _ h => h.2.mpr h.1)⟩

end MLEST.HUInfinity.ER
