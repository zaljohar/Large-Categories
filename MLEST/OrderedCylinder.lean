import MLEST.Ultrapower
import Mathlib.Data.Finset.Sort

/-! Ordered finite-coordinate ultrafilter.  This is a direct substitute for
Ramsey/compactness/Skolemization: the Fubini decisions on finite cylinders
extend to an ultrafilter on all assignments. Only the restriction to
finite-support predicates is shift invariant; no claim is made about an
invariant ultrafilter on the full power set. -/
noncomputable section
namespace MLEST.OrderedCylinder
open Filter
open scoped Filter

abbrev Assign := Int → Nat
abbrev U := MLEST.Reference.UF

def Depends (s : Finset Int) (P : Assign → Prop) : Prop :=
  ∀ v w, (∀ i ∈ s, v i = w i) → (P v ↔ P w)

def iter : List Int → (Assign → Prop) → Assign → Prop
  | [], P, v => P v
  | i::l, P, v => ∀ᶠ n in (↑U : Filter Nat), iter l P (Function.update v i n)

theorem iter_mono (l : List Int) {P Q : Assign → Prop} (h : ∀ v, P v → Q v) (v : Assign) :
    iter l P v → iter l Q v := by
  induction l generalizing v with
  | nil => exact h v
  | cons i l ih => exact fun H => H.mono (fun n hn => ih _ hn)

theorem iter_congr (l : List Int) {P Q : Assign → Prop} (h : ∀ v, P v ↔ Q v) (v : Assign) :
    iter l P v ↔ iter l Q v :=
  ⟨iter_mono l (fun v => (h v).mp) v, iter_mono l (fun v => (h v).mpr) v⟩

theorem iter_and (l : List Int) (P Q : Assign → Prop) (v : Assign) :
    iter l (fun v => P v ∧ Q v) v ↔ iter l P v ∧ iter l Q v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    change (∀ᶠ n in (↑U : Filter Nat), iter l (fun v => P v ∧ Q v) (Function.update v i n)) ↔ _
    simp only [ih, iter, Filter.eventually_and]

theorem iter_not (l : List Int) (P : Assign → Prop) (v : Assign) :
    iter l (fun v => ¬ P v) v ↔ ¬ iter l P v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    change (∀ᶠ n in (↑U : Filter Nat), iter l (fun v => ¬ P v) (Function.update v i n)) ↔ _
    simp only [ih, iter, Ultrafilter.eventually_not]

theorem iter_const (l : List Int) (p : Prop) (v : Assign) :
    iter l (fun _ => p) v ↔ p := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp only [iter, ih, Filter.eventually_const]

/-- Updating the same coordinates to the same values erases all initial
assignment differences on those coordinates. -/
theorem iter_agree {s : Finset Int} {P : Assign → Prop} (h : Depends s P)
    (l : List Int) (v w : Assign)
    (hw : ∀ i ∈ s, i ∉ l → v i = w i) : iter l P v ↔ iter l P w := by
  induction l generalizing v w with
  | nil => exact h v w (fun i hi => hw i hi (by simp))
  | cons i l ih =>
    change (∀ᶠ n in (↑U : Filter Nat), iter l P (Function.update v i n)) ↔
      (∀ᶠ n in (↑U : Filter Nat), iter l P (Function.update w i n))
    have hh (n : Nat) : iter l P (Function.update v i n) ↔ iter l P (Function.update w i n) := by
      apply ih
      intro j hj hjl
      by_cases he : j = i
      · subst j; simp
      · simp only [Function.update_of_ne he]
        exact hw j hj (by simp [he,hjl])
    exact ⟨fun H => H.mono (fun n hn => (hh n).mp hn),
      fun H => H.mono (fun n hn => (hh n).mpr hn)⟩

/-- Fubini integration ignores coordinates outside the finite support. -/
theorem iter_filter {s : Finset Int} {P : Assign → Prop} (h : Depends s P)
    (l : List Int) (v : Assign) :
    iter l P v ↔ iter (l.filter (fun i => decide (i ∈ s))) P v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i ∈ s
    · rw [List.filter_cons]
      simp only [decide_eq_true hi, if_true, iter]
      exact ⟨fun H => H.mono (fun n hn => (ih _).mp hn),
        fun H => H.mono (fun n hn => (ih _).mpr hn)⟩
    · rw [List.filter_cons]
      simp only [decide_eq_false hi, if_false, iter]
      have he (n : Nat) : iter l P (Function.update v i n) ↔ iter l P v := by
        apply iter_agree h
        intro j hj _
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        simp [Function.update_of_ne hne]
      constructor
      · intro H
        obtain ⟨n,hn⟩ := H.exists
        exact (ih v).mp ((he n).mp hn)
      · intro H
        exact Filter.Eventually.of_forall (fun n => (he n).mpr ((ih v).mpr H))

def ordered (s : Finset Int) : List Int := s.sort (· ≤ ·)

theorem ordered_filter {s t : Finset Int} (h : s ⊆ t) :
    (ordered t).filter (fun i => decide (i ∈ s)) = ordered s := by
  classical
  let l := (ordered t).filter (fun i => decide (i ∈ s))
  have hc : l.toFinset = s := by
    ext i
    simp only [l,List.mem_toFinset,List.mem_filter,ordered,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨fun hi => hi.2, fun hi => ⟨h hi,hi⟩⟩
  have hn : l.Nodup := (Finset.sort_nodup t (· ≤ ·)).filter _
  have hp : l.Pairwise (· ≤ ·) := (Finset.pairwise_sort t (· ≤ ·)).filter _
  have he := (List.toFinset_sort (· ≤ ·) hn).mpr hp
  rw [hc] at he
  exact he.symm

def Good (s : Finset Int) (P : Assign → Prop) : Prop :=
  Depends s P ∧ ∀ v, iter (ordered s) P v

theorem good_enlarge {s t : Finset Int} {P : Assign → Prop} (h : s ⊆ t) (H : Good s P) : Good t P := by
  refine ⟨fun v w hv => H.1 v w (fun i hi => hv i (h hi)),fun v => ?_⟩
  apply (iter_filter H.1 (ordered t) v).mpr
  rw [ordered_filter h]
  exact H.2 v

theorem good_decides {s : Finset Int} {P : Assign → Prop} (h : Depends s P) :
    Good s P ∨ Good s (fun v => ¬ P v) := by
  classical
  let v₀ : Assign := fun _ => 0
  have he (v : Assign) : iter (ordered s) P v ↔ iter (ordered s) P v₀ :=
    iter_agree h _ _ _ (fun i hi hn => False.elim (hn ((Finset.mem_sort (· ≤ ·)).mpr hi)))
  by_cases H : iter (ordered s) P v₀
  · exact Or.inl ⟨h,fun v => (he v).mpr H⟩
  · exact Or.inr ⟨fun v w hw => not_congr (h v w hw),fun v =>
      (iter_not _ _ _).mpr (fun hv => H ((he v).mp hv))⟩

def cylinders : Set (Set Assign) := {q | ∃ s, Good s (fun v => v ∈ q)}

theorem cyl_univ : Set.univ ∈ cylinders := by
  refine ⟨∅,fun _ _ _ => Iff.rfl,fun v => ?_⟩
  simp [ordered,iter]

theorem cyl_inter {q r : Set Assign} (hq : q ∈ cylinders) (hr : r ∈ cylinders) : q ∩ r ∈ cylinders := by
  obtain ⟨s,hs⟩ := hq
  obtain ⟨t,ht⟩ := hr
  have hs' := good_enlarge (t := s ∪ t) Finset.subset_union_left hs
  have ht' := good_enlarge (t := s ∪ t) Finset.subset_union_right ht
  refine ⟨s ∪ t, fun v w h => and_congr (hs'.1 v w h) (ht'.1 v w h),fun v => ?_⟩
  exact (iter_and _ _ _ _).mpr ⟨hs'.2 v,ht'.2 v⟩

theorem iter_exists (l : List Int) (P : Assign → Prop) (v : Assign) (h : iter l P v) : ∃ w, P w := by
  induction l generalizing v with
  | nil => exact ⟨v,h⟩
  | cons i l ih =>
    obtain ⟨n,hn⟩ := h.exists
    exact ih _ hn

theorem cyl_nonempty {q : Set Assign} (hq : q ∈ cylinders) : q.Nonempty := by
  obtain ⟨s,hs⟩ := hq
  exact iter_exists _ _ _ (hs.2 (fun _ => 0))

theorem cylinders_fip (T : Finset (Set Assign)) (h : ↑T ⊆ cylinders) : (⋂₀ (↑T : Set (Set Assign))).Nonempty := by
  classical
  apply cyl_nonempty
  induction T using Finset.induction_on with
  | empty => simpa using cyl_univ
  | insert q T hn ih =>
    rw [Finset.coe_insert,Set.sInter_insert]
    exact cyl_inter (h (by simp)) (ih (fun r hr => h (by simp [hr])))

/-- One single ultrafilter simultaneously realizes every finite ordered
cylinder decision; this is not a separate hypothesis. -/
theorem exists_ordered_ultrafilter : ∃ F : Ultrafilter Assign, cylinders ⊆ (↑F : Filter Assign).sets :=
  Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty cylinders cylinders_fip

noncomputable def orderedUF : Ultrafilter Assign := Classical.choose exists_ordered_ultrafilter

theorem orderedUF_contains : cylinders ⊆ (↑orderedUF : Filter Assign).sets :=
  Classical.choose_spec exists_ordered_ultrafilter

theorem eventually_good {s : Finset Int} {P : Assign → Prop} (h : Depends s P) :
    (∀ᶠ v in (↑orderedUF : Filter Assign), P v) ↔ Good s P := by
  constructor
  · intro H
    rcases good_decides h with hg | hg
    · exact hg
    · have hn : ∀ᶠ v in (↑orderedUF : Filter Assign), ¬ P v := orderedUF_contains ⟨s,hg⟩
      obtain ⟨v,hv,hnv⟩ := (H.and hn).exists
      exact False.elim (hnv hv)
  · intro H
    exact orderedUF_contains ⟨s,H⟩

def move (k : Int) (v : Assign) : Assign := fun i => v (i+k)
def moveEmb (k : Int) : Int ↪ Int := ⟨fun i => i+k,by intro a b h; change a + k = b + k at h; omega⟩

theorem move_update (k i : Int) (v : Assign) (n : Nat) :
    move k (Function.update v (i+k) n) = Function.update (move k v) i n := by
  funext j
  by_cases hj : j = i
  · subst j; simp [move]
  · have hne : j+k ≠ i+k := by omega
    simp [move,Function.update_of_ne hj,Function.update_of_ne hne]

theorem iter_move (l : List Int) (P : Assign → Prop) (k : Int) (v : Assign) :
    iter (l.map (fun i => i+k)) (fun v => P (move k v)) v ↔ iter l P (move k v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,iter,ih,move_update]

theorem ordered_move (s : Finset Int) (k : Int) :
    ordered (s.map (moveEmb k)) = (ordered s).map (fun i => i+k) := by
  symm
  apply Finset.map_sort (moveEmb k) s (· ≤ ·) (· ≤ ·)
  intro a _ b _
  change a ≤ b ↔ a+k ≤ b+k
  omega

theorem depends_move {s : Finset Int} {P : Assign → Prop} (h : Depends s P) (k : Int) :
    Depends (s.map (moveEmb k)) (fun v => P (move k v)) := by
  intro v w hv
  apply h
  intro i hi
  exact hv (i+k) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)

theorem good_move {s : Finset Int} {P : Assign → Prop} (h : Depends s P) (k : Int) :
    Good s P ↔ Good (s.map (moveEmb k)) (fun v => P (move k v)) := by
  constructor
  · intro H
    refine ⟨depends_move h k,fun v => ?_⟩
    rw [ordered_move]
    exact (iter_move _ _ _ _).mpr (H.2 _)
  · intro H
    refine ⟨h,fun v => ?_⟩
    have he := H.2 (move (-k) v)
    rw [ordered_move] at he
    have hh := (iter_move _ _ _ _).mp he
    have hv : move k (move (-k) v) = v := by funext i; simp only [move]; congr 1; omega
    simpa only [hv] using hh

/-- The key replacement for the compactness/indiscernibility assertion. -/
theorem eventually_move {s : Finset Int} {P : Assign → Prop} (h : Depends s P) (k : Int) :
    (∀ᶠ v in (↑orderedUF : Filter Assign), P v) ↔
    ∀ᶠ v in (↑orderedUF : Filter Assign), P (move k v) :=
  (eventually_good h).trans ((good_move h k).trans (eventually_good (depends_move h k)).symm)

/-- Coordinates respect the strict order of their integer indices. -/
theorem coordinate_order (i j : Int) (h : i < j) :
    ∀ᶠ v in (↑orderedUF : Filter Assign), v i < v j := by
  let s : Finset Int := {i,j}
  have hd : Depends s (fun v => v i < v j) := by
    intro v w hw
    change v i < v j ↔ w i < w j
    rw [hw i (by simp [s]),hw j (by simp [s])]
  apply (eventually_good hd).mpr
  refine ⟨hd,fun v => ?_⟩
  have hs : ordered s = [i,j] := by
    unfold ordered s
    rw [Finset.sort_insert (· ≤ ·) (by simp [h.le]) (by simp [h.ne]),Finset.sort_singleton]
  rw [hs]
  change ∀ᶠ n in (↑U : Filter Nat), ∀ᶠ m in (↑U : Filter Nat),
    Function.update (Function.update v i n) j m i < Function.update (Function.update v i n) j m j
  apply Filter.Eventually.of_forall
  intro n
  apply (MLEST.Reference.eventual_tail (n+1)).mono
  intro m hm
  simpa [Function.update_of_ne h.ne] using (show n < m by omega)

end MLEST.OrderedCylinder
