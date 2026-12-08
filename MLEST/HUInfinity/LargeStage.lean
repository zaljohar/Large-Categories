import MLEST.HUInfinity.LargeElementaryClosure
import MLEST.HUInfinity.LargeReservoir

/-!
# Elementary stages closed under small subsets

The ambient relation must represent every subset of cardinal at most κ.
`LargeSeed.represent_small` supplies this from an actual bounded rank
hierarchy. The construction below proves existence of the elementary
stage and its two closure properties; these are not assumed as fields of
the output model.
-/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference FirstOrder FirstOrder.Language Cardinal Set Function

variable {A : Type} [Nonempty A]

/-- Sample every member of a small set, or choose δ distinct members of
a large set. The empty set uses an irrelevant default value. -/
theorem exists_sampler (δ : Cardinal.{0}) (s : Set A) :
    ∃ f : δ.ord.ToType → A,
      (#s < δ → ∀ x ∈ s, ∃ i, f i = x) ∧
      (δ ≤ #s → (∀ i, f i ∈ s) ∧ Injective f) := by
  classical
  let I := δ.ord.ToType
  have hI : #I = δ := Cardinal.mk_ord_toType δ
  by_cases hsmall : #s < δ
  · by_cases hn : s.Nonempty
    · letI : Nonempty s := hn.to_subtype
      have he : #s ≤ #I := hsmall.le.trans_eq hI.symm
      obtain ⟨e⟩ := (Cardinal.le_def s I).mp he
      let f : I → A := fun i => (Function.invFun e i).val
      refine ⟨f,?_,fun h => False.elim (hsmall.not_ge h)⟩
      intro _ x hx
      obtain ⟨i,hi⟩ := Function.invFun_surjective e.injective (⟨x,hx⟩ : s)
      exact ⟨i,congrArg Subtype.val hi⟩
    · refine ⟨fun _ => Classical.choice inferInstance,?_,
        fun h => False.elim (hsmall.not_ge h)⟩
      intro _ x hx
      exact False.elim (hn ⟨x,hx⟩)
  · have he : #I ≤ #s := hI.le.trans (le_of_not_gt hsmall)
    obtain ⟨e⟩ := (Cardinal.le_def I s).mp he
    refine ⟨fun i => (e i).val,fun h => False.elim (hsmall h),?_⟩
    intro _
    exact ⟨fun i => (e i).property,fun i j h => e.injective (Subtype.ext h)⟩

/-- The stage is an actual elementary substructure of the supplied
ambient structure. Small extensions are complete; larger ones have at
least δ visible members. Every small subset has its ambient representative
inside the same stage. -/
structure ClosedStage (m : Membership A) (κ δ : Cardinal.{0}) where
  hull : letI : L.Structure A := structureOf m; L.ElementarySubstructure A
  card : #hull = κ
  smallRep : ∀ s : Set A, s ⊆ hull → #s < δ →
    ∃ a, a ∈ hull ∧ Rep m 1 a (fun x => x ∈ s)
  smallMembers : ∀ a, a ∈ hull → #{x : A // m 1 x a} < δ →
    ∀ x, m 1 x a → x ∈ hull
  largeMembers : ∀ a, a ∈ hull → δ ≤ #{x : A // m 1 x a} →
    δ ≤ #{x : hull // m 1 x.val a}

/-- Construct a closed elementary stage with any prescribed seed of
cardinal at most κ. No regularity of δ or κ is needed: closure is built
by the W-type cardinal theorem. -/
theorem exists_closed_stage (m : Membership A) (κ δ : Cardinal.{0})
    (hκ : aleph0 ≤ κ) (hδ : aleph0 ≤ δ) (hδκ : δ ≤ κ)
    (hpow : κ ^ δ ≤ κ) (hA : κ ≤ #A)
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s))
    (seed : Set A) (hseed : #seed ≤ κ) :
    ∃ S : ClosedStage m κ δ, seed ⊆ S.hull := by
  classical
  let I := δ.ord.ToType
  have hI : #I = δ := Cardinal.mk_ord_toType δ
  let chooseRep (s : Set A) (hs : #s ≤ κ) : A := Classical.choose (rep s hs)
  have chooseRep_spec (s : Set A) (hs : #s ≤ κ) :
      Rep m 1 (chooseRep s hs) (fun x => x ∈ s) := Classical.choose_spec (rep s hs)
  let rangeRep (f : I → A) : A :=
    chooseRep (Set.range f) ((Cardinal.mk_range_le.trans hI.le).trans hδκ)
  let emptyRep : A := chooseRep ∅ (by simp)
  choose sample hsSmall hsLarge using (fun a : A => exists_sampler δ {x | m 1 x a})
  let Sig := Unit ⊕ (I ⊕ Unit)
  let arity : Sig → Type
    | .inl _ => I
    | .inr (.inl _) => Unit
    | .inr (.inr _) => Empty
  let op : (i : Sig) → (arity i → A) → A
    | .inl _ => rangeRep
    | .inr (.inl i) => fun f => sample (f ()) i
    | .inr (.inr _) => fun _ => emptyRep
  have hSig : #Sig ≤ κ := by
    simp only [Sig,mk_sum,lift_id,mk_unit,hI]
    exact add_le_of_le hκ (one_le_aleph0.trans hκ)
      (add_le_of_le hκ hδκ (one_le_aleph0.trans hκ))
  have hAr : ∀ i, #(arity i) ≤ δ := by
    rintro (i | i)
    · exact hI.le
    · cases i with
      | inl i => simpa [arity] using one_le_aleph0.trans hδ
      | inr i => simp [arity]
  letI : L.Structure A := structureOf m
  obtain ⟨H,hseedH,hcard,hclose⟩ := exists_elementary_algebra_hull L arity op κ δ
    hκ hδ hpow hSig hAr (language_countable.trans hκ) hA seed hseed
  have hempty : emptyRep ∈ H := hclose (.inr (.inr ())) Empty.elim (by intro j; exact j.elim)
  have hsample (a : A) (ha : a ∈ H) (i : I) : sample a i ∈ H :=
    hclose (.inr (.inl i)) (fun _ => a) (fun _ => ha)
  refine ⟨⟨H,hcard,?_,?_,?_⟩,hseedH⟩
  · intro s hs hsmall
    by_cases hn : s.Nonempty
    · letI : Nonempty s := hn.to_subtype
      have he : #s ≤ #I := hsmall.le.trans_eq hI.symm
      obtain ⟨e⟩ := (Cardinal.le_def s I).mp he
      let f : I → A := fun i => (Function.invFun e i).val
      have hf : Set.range f = s := by
        ext x
        constructor
        · rintro ⟨i,rfl⟩
          exact (Function.invFun e i).property
        · intro hx
          obtain ⟨i,hi⟩ := Function.invFun_surjective e.injective (⟨x,hx⟩ : s)
          exact ⟨i,congrArg Subtype.val hi⟩
      refine ⟨rangeRep f,hclose (.inl ()) f (fun i => hs (by rw [← hf]; exact ⟨i,rfl⟩)),?_⟩
      intro x
      exact (chooseRep_spec (Set.range f)
        ((Cardinal.mk_range_le.trans hI.le).trans hδκ) x).trans (by rw [hf])
    · have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      refine ⟨emptyRep,hempty,?_⟩
      rw [he]
      exact chooseRep_spec ∅ (by simp)
  · intro a ha hsmall x hx
    obtain ⟨i,hi⟩ := hsSmall a hsmall x hx
    exact hi ▸ hsample a ha i
  · intro a ha hlarge
    let f : I → {x : H // m 1 x.val a} :=
      fun i => ⟨⟨sample a i,hsample a ha i⟩,(hsLarge a hlarge).1 i⟩
    have hf : Injective f := by
      intro i j hij
      apply (hsLarge a hlarge).2
      exact congrArg (fun x : {x : H // m 1 x.val a} => x.val.val) hij
    exact hI.symm.le.trans (Cardinal.mk_le_of_injective hf)

namespace ClosedStage

variable {m : Membership A} {κ δ : Cardinal.{0}}

/-- A small trace is the entire ambient extension. This is the precise
reason its representative does not acquire members in later stages. -/
theorem small_trace_complete (S : ClosedStage m κ δ) (a : S.hull)
    (h : #{x : S.hull // m 1 x.val a.val} < δ) :
    ∀ x, m 1 x a.val → x ∈ S.hull := by
  have hs : #{x : A // m 1 x a.val} < δ := by
    by_contra hn
    exact h.not_ge (S.largeMembers a.val a.property (le_of_not_gt hn))
  exact S.smallMembers a.val a.property hs

/-- Stable readout for any later containing stage. -/
theorem extension_stable (S T : ClosedStage m κ δ) (a : S.hull)
    (hst : (S.hull : Set A) ⊆ T.hull)
    (h : #{x : S.hull // m 1 x.val a.val} < δ) :
    {x : A | x ∈ T.hull ∧ m 1 x a.val} =
      {x : A | x ∈ S.hull ∧ m 1 x a.val} := by
  ext x
  exact ⟨fun hx => ⟨S.small_trace_complete a h x hx.2,hx.2⟩,
    fun hx => ⟨hst hx.1,hx.2⟩⟩

end ClosedStage
end MLEST.HUInfinity
