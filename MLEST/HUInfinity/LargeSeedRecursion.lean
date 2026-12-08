import MLEST.HUInfinity.LargeSeed
import MLEST.HUInfinity.NNO

/-! Actual first-recursion graphs in the rank seed.  Their extensions are
countable, so their representatives follow from the cofinality bound.
The recursion property is proved for every represented endomorphism.
-/
noncomputable section
namespace MLEST.HUInfinity.LargeSeed

open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

private theorem firstGraph_endpoints {A : Type} {m : Membership A} {g d c x y : A}
    (h : FirstMapOn m g d c) (hg : FirstGraph2 m g x y) : m 1 x d ∧ m 1 y c := by
  obtain ⟨p,hp,hm⟩ := hg
  obtain ⟨a,b,hp',ha,hb⟩ := h.1 p hm
  obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
  exact ⟨ha,hb⟩

private theorem firstGraph_functional {A : Type} {m : Membership A} {g d c x y z : A}
    (h : FirstMapOn m g d c) (hy : FirstGraph2 m g x y) (hz : FirstGraph2 m g x z) : y = z := by
  have hxy := firstGraph_endpoints h hy
  have hxz := firstGraph_endpoints h hz
  obtain ⟨w,_,hw⟩ := h.2 x hxy.1
  exact (hw y ⟨hxy.2,hy⟩).trans (hw z ⟨hxz.2,hz⟩).symm

private theorem firstMap_ext {A : Type} {m : Membership A} (e : Ext m 1)
    {g h d c : A} (hg : FirstMapOn m g d c) (hh : FirstMapOn m h d c)
    (he : ∀ x y, FirstGraph2 m g x y ↔ FirstGraph2 m h x y) : g = h := by
  apply e
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,hp',_,_⟩ := hg.1 p hp
    obtain ⟨q,hq,hqmem⟩ := (he x y).mp ⟨p,hp',hp⟩
    exact (pair_code_unique e hq hp') ▸ hqmem
  · intro hp
    obtain ⟨x,y,hp',_,_⟩ := hh.1 p hp
    obtain ⟨q,hq,hqmem⟩ := (he x y).mpr ⟨p,hp',hp⟩
    exact (pair_code_unique e hq hp') ▸ hqmem

theorem represent_countable (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (hcof : Cardinal.aleph0 < beta.cof)
    (s : Set (Carrier beta)) (hs : s.Countable) :
    ∃ a, Rep (membership beta) 1 a (fun x => x ∈ s) :=
  represent_small beta hbeta s (hs.le_aleph0.trans_lt hcof)

/-- Every actual sequence of target members has an exact first graph on
the named number object. -/
theorem sequence_graph (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (hcof : Cardinal.aleph0 < beta.cof)
    (X : Carrier beta) (f : Nat → Carrier beta)
    (hf : ∀ n, membership beta 1 (f n) X) :
    ∃ g, FirstMapOn (membership beta) g (numbers beta hbeta) X ∧
      ∀ x y, FirstGraph2 (membership beta) g x y ↔
        ∃ n, numeral beta hbeta n = x ∧ f n = y := by
  let finite := first_finite_sets beta hbeta hcof
  let code : Nat → Carrier beta := fun n => pairLabel finite (numeral beta hbeta n) (f n)
  obtain ⟨g,hg⟩ := represent_countable beta hbeta hcof (Set.range code) (Set.countable_range code)
  have graph (x y : Carrier beta) : FirstGraph2 (membership beta) g x y ↔
      ∃ n, numeral beta hbeta n = x ∧ f n = y := by
    constructor
    · rintro ⟨p,hp,hm⟩
      obtain ⟨n,hn⟩ := (hg p).mp hm
      have hc : Pair1 (membership beta) (numeral beta hbeta n) (f n) p :=
        hn ▸ pairLabel_spec finite _ _
      exact ⟨n,pair_coordinates hc hp⟩
    · rintro ⟨n,rfl,rfl⟩
      exact ⟨code n,pairLabel_spec finite _ _,(hg _).mpr ⟨n,rfl⟩⟩
  refine ⟨g,⟨?_,?_⟩,graph⟩
  · intro p hp
    obtain ⟨n,rfl⟩ := (hg p).mp hp
    exact ⟨numeral beta hbeta n,f n,pairLabel_spec finite _ _,
      (numbers_members beta hbeta _).mpr ⟨n,rfl⟩,hf n⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (numbers_members beta hbeta x).mp hx
    refine ⟨f n,⟨hf n,(graph _ _).mpr ⟨n,rfl,rfl⟩⟩,?_⟩
    intro y hy
    obtain ⟨k,hk,hky⟩ := (graph _ _).mp hy.2
    have hkn := numeral_injective beta hbeta hk
    exact hky.symm.trans (congrArg f hkn)

theorem numbers_transitive (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta) :
    Trans (membership beta) (numbers beta hbeta) := by
  intro x y hxy hy
  obtain ⟨n,rfl⟩ := (numbers_members beta hbeta y).mp hy
  obtain ⟨k,_,hk⟩ := (standardNumerals beta hbeta).members n x |>.mp hxy
  exact (numbers_members beta hbeta x).mpr ⟨k,hk⟩

theorem exists_first_nno (beta : Ordinal.{0})
    (hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta)
    (hcof : Cardinal.aleph0 < beta.cof) :
    ∃ s, FirstNNOAt (membership beta) (numbers beta hbeta) (numeral beta hbeta 0) s := by
  obtain ⟨s,hs,hsg⟩ := sequence_graph beta hbeta hcof (numbers beta hbeta)
    (fun n => numeral beta hbeta (n+1))
    (fun n => (numbers_members beta hbeta _).mpr ⟨n+1,rfl⟩)
  refine ⟨s,(numbers_members beta hbeta _).mpr ⟨0,rfl⟩,hs,?_⟩
  intro X _ f hf x hx
  let act : {y : Carrier beta // membership beta 1 y X} →
      {y : Carrier beta // membership beta 1 y X} := fun y =>
    ⟨Classical.choose (hf.2 y.val y.property),
      (Classical.choose_spec (hf.2 y.val y.property)).1.1⟩
  have act_graph (y : {y : Carrier beta // membership beta 1 y X}) :
      FirstGraph2 (membership beta) f y.val (act y).val :=
    (Classical.choose_spec (hf.2 y.val y.property)).1.2
  let v : Nat → {y : Carrier beta // membership beta 1 y X} :=
    fun n => Nat.rec ⟨x,hx⟩ (fun _ y => act y) n
  have v_zero : (v 0).val = x := rfl
  have v_succ (n : Nat) : v (n+1) = act (v n) := rfl
  obtain ⟨g,hg,hgg⟩ := sequence_graph beta hbeta hcof X (fun n => (v n).val)
    (fun n => (v n).property)
  have hgRec : FirstRecAt (membership beta) (numbers beta hbeta) (numeral beta hbeta 0) s X f x g := by
    refine ⟨hg,(hgg _ _).mpr ⟨0,rfl,v_zero⟩,?_⟩
    intro i j u z hij hiu huz
    obtain ⟨n,rfl,rfl⟩ := (hsg _ _).mp hij
    obtain ⟨k,hkn,hku⟩ := (hgg _ _).mp hiu
    have hkn' := numeral_injective beta hbeta hkn
    subst k
    have hu : u = (v n).val := hku.symm
    subst u
    have hz : z = (v (n+1)).val :=
      firstGraph_functional hf huz (by simpa only [v_succ] using act_graph (v n))
    exact (hgg _ _).mpr ⟨n+1,rfl,hz.symm⟩
  refine ⟨g,hgRec,?_⟩
  intro g' hg'
  have hvalues (n : Nat) :
      FirstGraph2 (membership beta) g' (numeral beta hbeta n) (v n).val := by
    induction n with
    | zero => simpa only [v_zero] using hg'.2.1
    | succ n ih =>
      exact hg'.2.2 _ _ _ _ ((hsg _ _).mpr ⟨n,rfl,rfl⟩) ih
        (by simpa only [v_succ] using act_graph (v n))
  apply firstMap_ext (ext_one beta) hg'.1 hg
  intro a b
  constructor
  · intro hab
    have ha := (firstGraph_endpoints hg'.1 hab).1
    obtain ⟨n,rfl⟩ := (numbers_members beta hbeta a).mp ha
    have hb := firstGraph_functional hg'.1 hab (hvalues n)
    exact (hgg _ _).mpr ⟨n,rfl,hb.symm⟩
  · intro hab
    obtain ⟨n,rfl,rfl⟩ := (hgg _ _).mp hab
    exact hvalues n

end MLEST.HUInfinity.LargeSeed
