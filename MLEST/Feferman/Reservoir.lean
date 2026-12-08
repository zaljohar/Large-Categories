import MLEST.Feferman.FixedLanguage
import MLEST.Pool

/-! Enlarged reservoir matching using the EXISTING Frame, build_map,
Protected, DefFamily, update and EnlargementData. Only the existence of
an elementary two-sorted reservoir with the extra closure is outstanding.
The matching theorem below does not assume the new membership axioms. -/
namespace MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type}

def SetBin (m : Membership A) (R : Set A) (x y : A) : Prop :=
  ∃ p, Pair1 m x y p ∧ p ∈ R

def IsSelector (m : Membership A) (R S : Set A) : Prop :=
  (∀ z ∈ S, z ∈ R ∧ ∃ x y, Pair1 m x y z) ∧
    ∀ x, (∃ y, SetBin m R x y) → ∃! y, SetBin m S x y

def SelectorClosed (m : Membership A) (D : Set (Set A)) : Prop :=
  ∀ R ∈ D, ∃ S ∈ D, IsSelector m R S

def FixedClosed (m : Membership A) (n : Nat) (D : Set (Set A)) : Prop :=
  ∀ E : A → Set A, (∀ a, E a ∈ D) → ∀ p : Formula A, FixedAt n p →
    {x | p.sat (update m n E) x} ∈ D

structure ReservoirData (m : Membership A) (n : Nat) (small : Set A) where
  family : Set (Set A)
  contains : DefFamily m n ⊆ family
  fresh : ∀ s ∈ family, ¬ Covered s → Fresh (fun a => a ∉ small ∧ a ∈ s)
  enum : Enumeration {s : Set A // s ∈ family}
  fixedClosed : FixedClosed m n family
  selectorClosed : SelectorClosed m family

-- External choice on the full powerset, not a claim about a countable hull.
theorem full_selector (m : Membership A) (R : Set A) : ∃ S : Set A, IsSelector m R S := by
  classical
  let pick (x : A) (h : ∃ y, SetBin m R x y) := Classical.choose h
  let S : Set A := {z | ∃ (x : A) (h : ∃ y, SetBin m R x y), Pair1 m x (pick x h) z ∧ z ∈ R}
  refine ⟨S,?_,?_⟩
  · rintro z ⟨x,h,hp,hz⟩
    exact ⟨hz,x,pick x h,hp⟩
  · intro x hx
    have hh : SetBin m R x (pick x hx) := Classical.choose_spec hx
    obtain ⟨p,hp,hm⟩ := hh
    refine ⟨pick x hx,⟨p,hp,x,hx,hp,hm⟩,?_⟩
    rintro y ⟨q,hq,a,ha,hq',_⟩
    obtain ⟨e,e'⟩ := pair_coordinates hq hq'
    subst a
    exact e'

-- Pair coding depends only on the unchanged first membership.
theorem pair_update {m : Membership A} {n : Nat} (hn : 2 ≤ n) (E : A → Set A) (x y z : A) :
    Pair1 (update m n E) x y z ↔ Pair1 m x y z := by
  simp [Pair1,Singleton1,Doubleton1,Rep,update,show (1 : Nat) ≠ n by omega]

theorem bin_update {m : Membership A} {n : Nat} (hn : 2 ≤ n) (E : A → Set A) (R x y : A) :
    Bin (update m n E) n R x y ↔ SetBin m (E R) x y := by
  unfold Bin SetBin
  simp [pair_update hn,update_same]

noncomputable def frame_of_reservoir (m : Membership A) (n : Nat) (hn : 2 ≤ n)
    (small : Set A) (H : EnlargementData m n small) (R : ReservoirData m n small) :
    Frame (oldMap m n) R.family (Protected m n (finitePool m n small))
      (finitePool m n small) := by
  classical
  let pool := finitePool m n small
  have hps : pool ⊆ small := fun _ h => h.1
  have hOut : Fresh (fun a => a ∉ small) := by
    intro l
    obtain ⟨a,ha,hl⟩ := R.fresh Set.univ (R.contains (univ_def m n)) H.univInfinite l
    exact ⟨a,ha.1,hl⟩
  have hFinite : ∀ s : Set A, Covered s → s ⊆ small →
      ∃ a ∈ pool, oldMap m n a = s := by
    intro s hf hs
    obtain ⟨a,ha,he⟩ := H.finiteRep s hf hs
    have hc : Covered (oldMap m n a) := by rw [he]; exact hf
    exact ⟨a,⟨ha,Or.inl hc⟩,he⟩
  refine { oldInj := H.oldInj
           fixedInD := fun a _ => R.contains (old_def m n hn a)
           collection := ?_
           universal := ?_
           power := ?_
           outsideFresh := ?_
           protectedFresh := ?_
           singletonFresh := ?_
           leftEnum := H.carrierEnum.restrict (fun a => a ∉ pool)
           rightEnum := ?_ }
  · intro s hsD hs
    have hf : Covered s := by
      by_contra hnf
      obtain ⟨a,ha,_⟩ := R.fresh s hsD hnf []
      exact ha.1 (hps (hs ha.2))
    exact hFinite s hf (fun a ha => hps (hs ha))
  · obtain ⟨v,hv,he⟩ := H.universal
    exact ⟨v,⟨hv,Or.inr he⟩,he⟩
  · intro a ha
    rcases ha.2 with hf | hu
    · let s : Set A := {x | oldMap m n x ⊆ oldMap m n a}
      have hs : Covered s := power_covered H.oldInj hf
      have hsub : s ⊆ small := H.finiteProtected s hs (power_protected m n hn small ha.1)
      exact hFinite s hs hsub
    · refine ⟨a,ha,?_⟩
      rw [hu]
      ext x
      simp
  · intro l
    obtain ⟨a,ha,hl⟩ := hOut l
    exact ⟨a,fun hp => ha (hps hp),hl⟩
  · intro s hs hp hnot l
    have hf : ¬ Covered s := by
      intro hc
      have hsub := H.finiteProtected s hc (protected_mono m n hps hp)
      obtain ⟨a,ha,he⟩ := hFinite s hc hsub
      exact hnot a ha he
    obtain ⟨a,ha,hl⟩ := R.fresh s hs hf l
    exact ⟨a,⟨fun hb => ha.1 (hps hb),ha.2⟩,hl⟩
  · intro l
    obtain ⟨b,hb,hl⟩ := hOut l
    refine ⟨b,⟨R.contains (singleton_def m n b),?_,?_⟩,hl⟩
    · intro hp
      have hsub := H.finiteProtected {b} (covered_singleton b) (protected_mono m n hps hp)
      exact hb (hsub (by simp))
    · intro a ha he
      have hf : Covered (oldMap m n a) := by rw [he]; exact covered_singleton b
      have hm := H.finiteMembers a ha.1 hf
      exact hb (hm (by rw [he]; simp))
  · let e := R.enum.restrict (fun s => ∀ a ∈ pool, oldMap m n a ≠ s.val)
    exact e.image (fun s => ⟨s.val.val,s.val.property,s.property⟩)
      (fun s => ⟨⟨⟨s.val,s.property.1⟩,s.property.2⟩,Subtype.ext rfl⟩)


theorem extend_at_level_with_reservoir (m : Membership A) (n : Nat) (hn : 2 ≤ n)
    (small : Set A) (H : EnlargementData m n small) (D : ReservoirData m n small) :
    ∃ m' : Membership A, (∀ i, i < n → m' i = m i) ∧ AtLevel m' n ∧ FixedCompAt m' n ∧ ChoiceAt m' n := by
  classical
  let pool := finitePool m n small
  let F := frame_of_reservoir m n hn small H D
  obtain ⟨r⟩ := build_map F
  let m' := update m n r.E
  have hlow : ∀ i, 1 ≤ i → i < n → ∀ x y, m i x y ↔ m' i x y :=
    update_lower m n r.E
  have hpred : ∀ x y, m' (n-1) x y ↔ m (n-1) x y :=
    update_other m n (n-1) r.E (by omega)
  have hnew : ∀ x y, m' n x y ↔ x ∈ r.E y := update_same m n r.E
  have hU : ∀ a, U m' n a ↔ a ∈ pool :=
    fun a => (update_uniform hn r.E a).trans (r.fixed_iff a)
  have hs : ∀ (p : Formula A), p.belowLevel n → ∀ a, p.sat m a ↔ p.sat m' a := by
    intro p hp a
    exact Formula.eval_congr hlow p (fun _ => a) hp
  refine ⟨m',?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    funext x y
    exact propext (update_other m n i r.E (by omega) x y)
  · intro a b h
    apply r.injective
    apply Set.ext
    intro y
    exact (hnew y a).symm.trans ((h y).trans (hnew y b))
  · intro p hp
    let s : Set A := {y | p.sat m y}
    have hD : s ∈ DefFamily m n := ⟨p,hp,fun _ => Iff.rfl⟩
    have hR : s ∈ Set.range r.E := by rw [r.range_eq]; exact D.contains hD
    obtain ⟨a,ha⟩ := hR
    refine ⟨a,?_⟩
    intro y
    exact (hnew y a).trans (by rw [ha]; exact hs p hp y)
  · intro p hp hg a ha hnself
    have hP : Protected m n pool (r.E a) := by
      refine ⟨p,hp,(Formula.good_congr hU p).mp hg,?_⟩
      intro y
      exact (hs p hp y).trans ((ha y).symm.trans (hnew y a))
    exact (update_uniform hn r.E a).mpr
      (r.protected_ok a hP (fun h => hnself ((hnew a a).mpr h)))
  · obtain ⟨v,hv,he⟩ := F.universal
    refine ⟨v,?_,(hU v).mpr hv⟩
    intro y
    apply (hpred y v).mpr
    change y ∈ oldMap m n v
    rw [he]
    trivial
  · intro a ha
    obtain ⟨b,hb,he⟩ := F.power a ((hU a).mp ha)
    refine ⟨b,?_,(hU b).mpr hb⟩
    intro x
    constructor
    · intro hx y hy
      have hx' : x ∈ oldMap m n b := (hpred x b).mp hx
      rw [he] at hx'
      exact (hpred y a).mpr (hx' ((hpred y x).mp hy))
    · intro hx
      apply (hpred x b).mpr
      change x ∈ oldMap m n b
      rw [he]
      intro y hy
      exact (hpred y a).mp (hx y ((hpred y x).mpr hy))
  · intro a ha
    apply (update_uniform hn r.E a).mpr
    apply r.uc a
    intro y hy
    exact (hU y).mp (ha y ((hnew y a).mpr hy))

  · intro p hp
    have hED : ∀ a, r.E a ∈ D.family := by
      intro a
      exact (congrArg (fun d : Set (Set A) => r.E a ∈ d) r.range_eq).mp ⟨a,rfl⟩
    have hd : {x | p.sat m' x} ∈ D.family := D.fixedClosed r.E hED p hp
    have hr : {x | p.sat m' x} ∈ Set.range r.E := by rw [r.range_eq]; exact hd
    obtain ⟨a,ha⟩ := hr
    refine ⟨a,?_⟩
    intro x
    exact (hnew x a).trans (by rw [ha]; rfl)
  · intro R
    have hr : r.E R ∈ D.family := (congrArg (fun d : Set (Set A) => r.E R ∈ d) r.range_eq).mp ⟨R,rfl⟩
    obtain ⟨s,hs,hsel⟩ := D.selectorClosed (r.E R) hr
    have hs' : s ∈ Set.range r.E := by rw [r.range_eq]; exact hs
    obtain ⟨a,ha⟩ := hs'
    refine ⟨a,?_,?_⟩
    · intro z hz
      have hz' : z ∈ s := by rw [← ha]; exact (hnew z a).mp hz
      obtain ⟨hR,x,y,hp⟩ := hsel.1 z hz'
      exact ⟨(hnew z R).mpr hR,x,y,(pair_update hn r.E x y z).mpr hp⟩
    · intro x hx
      have hx' : ∃ y, SetBin m (r.E R) x y := by
        obtain ⟨y,hy⟩ := hx
        exact ⟨y,(bin_update hn r.E R x y).mp hy⟩
      obtain ⟨y,hy,hu⟩ := hsel.2 x hx'
      have eq : ∀ t, Bin m' n a x t ↔ SetBin m s x t := by
        intro t
        change Bin (update m n r.E) n a x t ↔ _
        rw [bin_update hn,ha]
      exact ⟨y,(eq y).mpr hy,fun t ht => hu t ((eq t).mp ht)⟩

end MLEST.Feferman
