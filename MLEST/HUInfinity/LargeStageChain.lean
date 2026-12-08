import MLEST.HUInfinity.LargeStage

/-!
Large elementary links and well-ordered chains.

Fresh witnesses are chosen from the actual ambient definable collections.
Elementarity and ambient small-set representation imply that an
unrepresented stage definition has more than κ ambient realizations.
-/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference FirstOrder FirstOrder.Language Cardinal Set Function

variable {A : Type} [Nonempty A] {m : Membership A} {κ δ : Cardinal.{0}}

def stageMembership (S : ClosedStage m κ δ) : Membership S.hull :=
  fun n x y => m n x.val y.val

namespace ClosedStage

theorem stage_sat (S : ClosedStage m κ δ) (p : MLEST.Formula S.hull) (x : S.hull) :
    (mapFormula Subtype.val p).sat m x.val ↔ p.sat (stageMembership S) x := by
  letI : L.Structure A := structureOf m
  exact elem_sat S.hull.subtype p x

theorem stage_all_sat (S : ClosedStage m κ δ) (p : MLEST.Formula S.hull) :
    (∀ x : A, (mapFormula Subtype.val p).sat m x) ↔
      ∀ x : S.hull, p.sat (stageMembership S) x := by
  letI : L.Structure A := structureOf m
  exact elem_all_sat S.hull.subtype p

/-- Representation of a stage definition is reflected by the actual
elementary embedding, using the frozen `compF` syntax. -/
theorem stage_rep_iff (S : ClosedStage m κ δ) (p : MLEST.Formula S.hull) :
    (∃ a : A, Rep m 1 a ((mapFormula Subtype.val p).sat m)) ↔
      ∃ a : S.hull, Rep (stageMembership S) 1 a (p.sat (stageMembership S)) := by
  letI : L.Structure A := structureOf m
  let e := S.hull.subtype
  let w : S.hull ⊕ Nat → S.hull := ownVal
  have hw : w ∘ prm = id := rfl
  have he : (e ∘ w) ∘ prm = e := rfl
  have h := e.map_formula (compF 1 p) w
  simp only [compF_realize] at h
  rw [hw,he,map_id,membership_structure] at h
  exact h

theorem unrepresented_card_gt (S : ClosedStage m κ δ)
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s))
    (p : MLEST.Formula S.hull)
    (hunrep : ∀ a : S.hull, ¬ Rep (stageMembership S) 1 a (p.sat (stageMembership S))) :
    κ < #({x : A | (mapFormula Subtype.val p).sat m x} : Set A) := by
  by_contra h
  obtain ⟨a,ha⟩ := rep {x | (mapFormula Subtype.val p).sat m x} (le_of_not_gt h)
  obtain ⟨b,hb⟩ := (S.stage_rep_iff p).mp ⟨a,ha⟩
  exact hunrep b hb

theorem unrepresented_fresh_card (S : ClosedStage m κ δ) (hκ : aleph0 ≤ κ)
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s))
    (p : MLEST.Formula S.hull)
    (hunrep : ∀ a : S.hull, ¬ Rep (stageMembership S) 1 a (p.sat (stageMembership S))) :
    κ ≤ #({x : A | x ∉ S.hull ∧ (mapFormula Subtype.val p).sat m x} : Set A) := by
  let s : Set A := {x | (mapFormula Subtype.val p).sat m x}
  have hbig : κ < #s := S.unrepresented_card_gt rep p hunrep
  have hinf : s.Infinite := Cardinal.aleph0_le_mk_set.mp (hκ.trans hbig.le)
  have hdiff : #(s \ (S.hull : Set A) : Set A) = #s :=
    Cardinal.mk_sdiff_eq_left hinf (S.card.trans_lt hbig)
  have he : {x : A | x ∉ S.hull ∧ (mapFormula Subtype.val p).sat m x} =
      s \ (S.hull : Set A) := by ext x; exact and_comm
  rw [he,hdiff]
  exact hbig.le

end ClosedStage

/-- Ambient small-set representation forces the ambient carrier to be
strictly larger than κ, by Cantor's theorem. -/
theorem ambient_card_gt
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s)) : κ < #A := by
  by_contra h
  have hA : #A ≤ κ := le_of_not_gt h
  let ext : A → Set A := fun a => {x | m 1 x a}
  have hsurj : Surjective ext := by
    intro s
    obtain ⟨a,ha⟩ := rep s ((Cardinal.mk_set_le s).trans hA)
    exact ⟨a,Set.ext ha⟩
  have h := Cardinal.mk_le_of_surjective hsurj
  rw [Cardinal.mk_set] at h
  exact (Cardinal.cantor #A).not_ge h

structure LargeLink (S T : ClosedStage m κ δ) : Prop where
  subset : (S.hull : Set A) ⊆ T.hull
  freshLabels : κ ≤ #({y : T.hull | y.val ∉ S.hull} : Set T.hull)
  fresh : ∀ p : MLEST.Formula S.hull, p.belowLevel 2 →
    (∀ a : S.hull, ¬ Rep (stageMembership S) 1 a (p.sat (stageMembership S))) →
    κ ≤ #({y : T.hull | y.val ∉ S.hull ∧
      (mapFormula Subtype.val p).sat m y.val} : Set T.hull)

namespace LargeLink
variable {S T : ClosedStage m κ δ} (e : LargeLink S T)

def inc (x : S.hull) : T.hull := ⟨x.val,e.subset x.property⟩

theorem inc_range_iff (y : T.hull) : y ∈ Set.range e.inc ↔ y.val ∈ S.hull := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hy
    exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩

def copy : Copy (stageMembership S) (stageMembership T) 2 where
  f := e.inc
  inj := fun _ _ h => Subtype.ext (congrArg (fun y : T.hull => y.val) h)
  sat := by
    intro p _ x
    have ht := T.stage_sat (mapFormula e.inc p) (e.inc x)
    rw [map_comp] at ht
    exact ht.symm.trans (S.stage_sat p x)
  all := by
    intro p _ hp y
    have ht := T.stage_sat (mapFormula e.inc p) y
    rw [map_comp] at ht
    exact ht.mp ((S.stage_all_sat p).mpr hp y.val)

theorem lifted_sat (p : MLEST.Formula S.hull) (y : T.hull) :
    (mapFormula e.copy.f p).sat (stageMembership T) y ↔
      (mapFormula Subtype.val p).sat m y.val := by
  have ht := T.stage_sat (mapFormula e.inc p) y
  rw [map_comp] at ht
  exact ht.symm

theorem freshLabels_copy :
    κ ≤ #({y : T.hull | y ∉ Set.range e.copy.f} : Set T.hull) := by
  have he : {y : T.hull | y ∉ Set.range e.copy.f} = {y : T.hull | y.val ∉ S.hull} := by
    ext y
    exact not_congr (e.inc_range_iff y)
  rw [he]
  exact e.freshLabels

theorem fresh_copy (p : MLEST.Formula S.hull) (hp : p.belowLevel 2)
    (hunrep : ∀ a : S.hull, ¬ Rep (stageMembership S) 1 a (p.sat (stageMembership S))) :
    κ ≤ #({y : T.hull | y ∉ Set.range e.copy.f ∧
      (mapFormula e.copy.f p).sat (stageMembership T) y} : Set T.hull) := by
  have he : {y : T.hull | y ∉ Set.range e.copy.f ∧
      (mapFormula e.copy.f p).sat (stageMembership T) y} =
      {y : T.hull | y.val ∉ S.hull ∧ (mapFormula Subtype.val p).sat m y.val} := by
    ext y
    exact and_congr (not_congr (e.inc_range_iff y)) (e.lifted_sat p y)
  rw [he]
  exact e.fresh p hp hunrep

end LargeLink

/-- A concrete seed of cardinal at most κ enforces all fresh-witness
requirements for one old stage simultaneously.  Its points are chosen
from actual ambient collections; no matching or freshness premise is
supplied by the caller. -/
theorem exists_link_seed (S : ClosedStage m κ δ) (hκ : aleph0 ≤ κ)
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s)) :
    ∃ seed : Set A, #seed ≤ κ ∧ (S.hull : Set A) ⊆ seed ∧
      ∀ T : ClosedStage m κ δ, seed ⊆ T.hull → LargeLink S T := by
  classical
  let J := κ.ord.ToType
  have hJ : #J = κ := Cardinal.mk_ord_toType κ
  letI : Infinite S.hull := Cardinal.infinite_iff.mpr (by rw [S.card]; exact hκ)
  let P := {p : MLEST.Formula S.hull // p.belowLevel 2 ∧
    ∀ a : S.hull, ¬ Rep (stageMembership S) 1 a (p.sat (stageMembership S))}
  have hP : #P ≤ κ := (Cardinal.mk_subtype_le _).trans
    ((mk_formula_le (X := S.hull)).trans S.card.le)
  have hpick (p : P) : ∃ f : J → A, Injective f ∧
      ∀ i, f i ∉ S.hull ∧ (mapFormula Subtype.val p.val).sat m (f i) := by
    have hc := S.unrepresented_fresh_card hκ rep p.val p.property.2
    obtain ⟨e⟩ := (Cardinal.le_def J
      {x : A | x ∉ S.hull ∧ (mapFormula Subtype.val p.val).sat m x}).mp (hJ.le.trans hc)
    exact ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),
      fun i => (e i).property⟩
  choose pick hpickInj hpickMem using hpick
  have hA : κ < #A := ambient_card_gt rep
  letI : Infinite A := Cardinal.infinite_iff.mpr (hκ.trans hA.le)
  have hcomp : #((S.hull : Set A)ᶜ : Set A) = #A :=
    Cardinal.mk_compl_of_infinite (S.hull : Set A) (S.card.trans_lt hA)
  have hc : #J ≤ #((S.hull : Set A)ᶜ : Set A) := by rw [hJ,hcomp]; exact hA.le
  obtain ⟨e⟩ := (Cardinal.le_def J ↥((S.hull : Set A)ᶜ)).mp hc
  let labels : J → A := fun i => (e i).val
  have hlabelsInj : Injective labels := fun _ _ h => e.injective (Subtype.ext h)
  have hlabelsMem : ∀ i, labels i ∉ S.hull := fun i => (e i).property
  let witnesses : P × J → A := fun z => pick z.1 z.2
  let seed : Set A := (S.hull : Set A) ∪ (Set.range labels ∪ Set.range witnesses)
  have hprod : #(P × J) ≤ κ := by
    simp only [mk_prod,lift_id]
    exact mul_le_of_le hκ hP hJ.le
  have hseed : #seed ≤ κ := (mk_union_le _ _).trans
    (add_le_of_le hκ S.card.le ((mk_union_le _ _).trans
      (add_le_of_le hκ (mk_range_le.trans hJ.le) (mk_range_le.trans hprod))))
  refine ⟨seed,hseed,fun x hx => Or.inl hx,?_⟩
  intro T hT
  refine ⟨fun x hx => hT (Or.inl hx),?_,?_⟩
  · let f : J → {y : T.hull | y.val ∉ S.hull} :=
      fun i => ⟨⟨labels i,hT (Or.inr (Or.inl ⟨i,rfl⟩))⟩,hlabelsMem i⟩
    have hf : Injective f := fun _ _ h => hlabelsInj
      (congrArg (fun y : {y : T.hull | y.val ∉ S.hull} => y.val.val) h)
    exact hJ.symm.le.trans (Cardinal.mk_le_of_injective hf)
  · intro p hp hu
    let q : P := ⟨p,hp,hu⟩
    let f : J → {y : T.hull | y.val ∉ S.hull ∧
        (mapFormula Subtype.val p).sat m y.val} :=
      fun i => ⟨⟨pick q i,hT (Or.inr (Or.inr ⟨(q,i),rfl⟩))⟩,hpickMem q i⟩
    have hf : Injective f := fun _ _ h => hpickInj q
      (congrArg (fun y : {y : T.hull | y.val ∉ S.hull ∧
        (mapFormula Subtype.val p).sat m y.val} => y.val.val) h)
    exact hJ.symm.le.trans (Cardinal.mk_le_of_injective hf)

/-- Construct the entire large elementary chain by well-founded
recursion. Every later stage contains the actual witness seeds of all
earlier stages, so fresh links exist for every ordered pair. The index
type need only have a well-founded order and cardinal at most κ. -/
theorem exists_large_stage_chain {I : Type} [LT I] [WellFoundedLT I]
    (hI : #I ≤ κ) (hκ : aleph0 ≤ κ) (hδ : aleph0 ≤ δ) (hδκ : δ ≤ κ)
    (hpow : κ ^ δ ≤ κ)
    (rep : ∀ s : Set A, #s ≤ κ → ∃ a, Rep m 1 a (fun x => x ∈ s))
    (seed : Set A) (hseed : #seed ≤ κ) :
    ∃ stages : I → ClosedStage m κ δ,
      (∀ i, seed ⊆ (stages i).hull) ∧
      ∀ i k, i < k → LargeLink (stages i) (stages k) := by
  classical
  choose witness hwcard hwold hwlink using
    (fun S : ClosedStage m κ δ => exists_link_seed S hκ rep)
  have step (i : I) (prior : ∀ j, j < i → ClosedStage m κ δ) :
      ∃ S : ClosedStage m κ δ, seed ⊆ S.hull ∧
        ∀ j (hj : j < i), LargeLink (prior j hj) S := by
    let W : {j : I // j < i} → Set A := fun j => witness (prior j.val j.property)
    have hW : #(⋃ j, W j) ≤ κ :=
      (mk_iUnion_le W).trans (mul_le_of_le hκ
        ((mk_subtype_le _).trans hI) (ciSup_le' (fun j => hwcard _)))
    have htotal : #(seed ∪ ⋃ j, W j : Set A) ≤ κ :=
      (mk_union_le _ _).trans (add_le_of_le hκ hseed hW)
    obtain ⟨S,hS⟩ := exists_closed_stage m κ δ hκ hδ hδκ hpow
      (ambient_card_gt rep).le rep (seed ∪ ⋃ j, W j) htotal
    refine ⟨S,fun x hx => hS (Or.inl hx),?_⟩
    intro j hj
    apply hwlink (prior j hj) S
    intro x hx
    exact hS (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩))
  let next (i : I) (prior : ∀ j, j < i → ClosedStage m κ δ) : ClosedStage m κ δ :=
    Classical.choose (step i prior)
  have next_spec (i : I) (prior : ∀ j, j < i → ClosedStage m κ δ) :
      seed ⊆ (next i prior).hull ∧
        ∀ j (hj : j < i), LargeLink (prior j hj) (next i prior) :=
    Classical.choose_spec (step i prior)
  let stages : I → ClosedStage m κ δ := wellFounded_lt.fix next
  have heq (i : I) : stages i = next i (fun j _ => stages j) :=
    wellFounded_lt.fix_eq next i
  refine ⟨stages,?_,?_⟩
  · intro i
    rw [heq i]
    exact (next_spec i (fun j _ => stages j)).1
  · intro i k hik
    rw [heq k]
    exact (next_spec k (fun j _ => stages j)).2 i hik

end MLEST.HUInfinity
