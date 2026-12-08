import MLEST.EnlargementWithRange
import MLEST.Feferman.DefinableReservoir

/-! The existing enlargement proof with one additional positive symbol
retained. Freshness is now proved for all definitions using that symbol,
while the core and finite-pool matching still concern the original depth d. -/
noncomputable section
namespace MLEST.Reference
open FirstOrder FirstOrder.Language Filter
open scoped Filter

theorem enlarge_stage_with_extra_symbol (d : Nat) (hd : 1 ≤ d) (S : FiniteStage d) :
    ∃ I : StepInput d, ∃ C : Copy S.m I.previous.m (d+2), Set.range C.f = I.small ∧
      ∀ s ∈ DefFamily I.previous.m (d+2), ¬ Covered s →
        Fresh (fun a => a ∉ I.small ∧ a ∈ s) := by
  classical
  let A := S.A
  letI : Nonempty A := S.inhabited
  letI : Countable A := countable_of_enum S.enum
  letI : Infinite A := finite_not_covered_infinite (core_not_covered hd (coreOf S))
  letI : L.Structure A := structureOf S.m
  have HA : Core (membershipOf A) d := by simpa using coreOf S
  let B := Power A
  let old : L.Structure B := inferInstance
  let m : Membership B := @membershipOf B old
  let D : @FirstOrder.Language.ElementaryEmbedding L A B (structureOf S.m) old := diagonalEmbedding A
  have HB : Core m d := by
    -- The ultraproduct of a constant family satisfies every reified schema.
    change @Core B (@membershipOf B old) d
    letI : L.Structure B := old
    apply core_of_valid hd
    intro P c hc w
    exact product_valid c.formula (Filter.Eventually.of_forall (fun _ => core_valid HA c hc)) w
  have hmarked : Core (marked m) d := by
    apply core_congr (m := m) (m' := marked m) _ HB
    intro i hi
    funext x y
    simp [marked,show i ≠ 0 by omega]
  -- Change only the unused index 0, then take a countable elementary hull.
  letI : L.Structure B := structureOf (marked m)
  have hsmall : Cardinal.mk ↥(Set.range (@diagonal A)) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range (@diagonal A))
  letI : Infinite B := Infinite.of_injective (@diagonal A) diagonal_inj
  obtain ⟨H,hH,hcard⟩ := L.exists_elementarySubstructure_card_eq
    (Set.range (@diagonal A)) (Cardinal.aleph0 : Cardinal.{0})
    le_rfl (by simpa using hsmall) (by simpa using language_countable)
    (by simpa using Cardinal.aleph0_le_mk B)
  let C := ↥H
  letI : Countable C := by
    have h : (H : Set B).Countable := by simpa using hcard.le
    exact h.to_subtype
  let j : L.ElementaryEmbedding C B := H.subtype
  let e : A → C := fun a => ⟨diagonal a,hH ⟨a,rfl⟩⟩
  letI : Nonempty C := ⟨e (Classical.choice inferInstance)⟩
  let mC := membershipOf C
  have HC : Core mC d := core_down hd j (by simpa using hmarked)
  have hej : (j ∘ e : A → B) = diagonal := by funext a; rfl
  have hinj : Function.Injective e := by
    intro a b h
    apply diagonal_inj
    exact congrArg j h
  have hmark (p : MLEST.Formula B) (hp : p.belowLevel (d+2)) (x : B) :
      p.sat (marked m) x ↔ p.sat m x := by
    apply Formula.eval_congr (n := d+2) (p := p) (e := fun _ => x) (hp := hp)
    intro i hi _ a b
    simp [marked,show i ≠ 0 by omega]
  have hjSat (p : MLEST.Formula C) (a : C) :
      (mapFormula j p).sat (marked m) (j a) ↔ p.sat mC a := by
    simpa using elem_sat j p a
  have hDsat (p : MLEST.Formula A) (a : A) :
      (mapFormula diagonal p).sat m (diagonal a) ↔ p.sat S.m a := by
    have h := @elem_sat A B (structureOf S.m) old D p a
    rw [membership_structure] at h
    exact h
  have hDall (p : MLEST.Formula A) :
      (∀ b, (mapFormula diagonal p).sat m b) ↔ ∀ a, p.sat S.m a := by
    have h := @elem_all_sat A B (inferInstance : Nonempty A) (structureOf S.m) old D p
    rw [membership_structure] at h
    exact h
  let cp : Copy S.m mC (d+2) := {
    f := e
    inj := hinj
    sat := by
      intro p hp a
      have hh := hjSat (mapFormula e p) (e a)
      rw [map_comp,hej] at hh
      have hb := (map_below diagonal p (d+2)).mpr hp
      exact hh.symm.trans ((hmark _ hb _).trans (hDsat p a))
    all := by
      intro p hp hall b
      have hh := hjSat (mapFormula e p) b
      rw [map_comp,hej] at hh
      apply hh.mp
      exact (hmark _ ((map_below diagonal p (d+2)).mpr hp) _).mpr ((hDall p).mpr hall (j b)) }
  have hmarker (b : C) : mC 0 b b ↔ b ∈ Set.range e := by
    have hh := hjSat (.mem 0 (.var 0) (.var 0)) b
    change marked m 0 (j b) (j b) ↔ mC 0 b b at hh
    rw [← hh]
    change (if (0 : Nat) = 0 then j b ∈ Set.range (@diagonal A) else m 0 (j b) (j b)) ↔ _
    simp only [if_pos rfl]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,j.injective ha⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,rfl⟩
  have hfresh (s : Set C) (hs : s ∈ DefFamily mC (d+2)) (hinf : ¬ Covered s) :
      Fresh (fun a => a ∉ Set.range e ∧ a ∈ s) := by
    obtain ⟨p,hp,he⟩ := hs
    intro l
    let p' : MLEST.Formula C := .conj p (.neg (finiteFormula l))
    have hp' : p'.belowLevel (d+2) := ⟨hp,finiteFormula_below _ l⟩
    have hf : Fresh (p'.sat mC) := by
      intro t
      have hex : ∃ a ∈ s, a ∉ l ++ t := by
        by_contra h
        apply hinf
        exact ⟨l ++ t,fun a ha => by by_contra hn; exact h ⟨a,ha,hn⟩⟩
      obtain ⟨a,ha,han⟩ := hex
      refine ⟨a,?_,fun h => han (List.mem_append.mpr (Or.inr h))⟩
      exact ⟨(he a).mpr ha,fun h => han (List.mem_append.mpr (Or.inl ((finiteFormula_sat mC l a).mp h)))⟩
    let q := mapFormula j p'
    have hq : q.belowLevel (d+2) := (map_below j p' _).mpr hp'
    have hqfresh : Fresh (q.sat m) := by
      intro t
      obtain ⟨a,ha,_,hn⟩ := fresh_avoid_image j.injective hf [] t
      exact ⟨j a,(hmark q hq _).mp ((hjSat p' a).mpr ha),hn⟩
    let enumA : Nat → A := fun k => (S.enum.get k).getD (Classical.choice inferInstance)
    have henum : Function.Surjective enumA := by
      intro a
      obtain ⟨k,hk⟩ := S.enum.covers a
      exact ⟨k,by simp [enumA,hk]⟩
    have hav : ∃ z : B, q.sat m z ∧ ∀ k, z ≠ diagonal (enumA k) := by
      exact @sat_avoid_in_power A (inferInstance : Nonempty A) (structureOf S.m) q hqfresh (diagonal ∘ enumA)
    obtain ⟨z,hz,hnz⟩ := hav
    have hzout : z ∉ Set.range (@diagonal A) := by
      rintro ⟨a,ha⟩
      obtain ⟨k,rfl⟩ := henum a
      exact hnz k ha.symm
    -- Reflect the witness back into the marked hull, including nonmembership
    -- in the diagonal. The formula uses 0 only in this metatheoretic test.
    let r : MLEST.Formula C := .conj p' (.neg (.mem 0 (.var 0) (.var 0)))
    have hR : ∃ b : B, (mapFormula j r).sat (membershipOf B) b := by
      refine ⟨z,?_⟩
      rw [membership_structure]
      change q.sat (marked m) z ∧ ¬ marked m 0 z z
      exact ⟨(hmark q hq z).mpr hz,by simpa [marked] using hzout⟩
    obtain ⟨b,hb⟩ := (elem_exists_sat j r).mp hR
    change (p.sat mC b ∧ ¬ (finiteFormula l).sat mC b) ∧ ¬ mC 0 b b at hb
    exact ⟨b,⟨fun h => hb.2 ((hmarker b).mpr h),(he b).mp hb.1.1⟩,
      fun h => hb.1.2 ((finiteFormula_sat mC l b).mpr h)⟩
  let cp0 : Copy S.m mC (d+1) := {
    f := cp.f
    inj := cp.inj
    sat := fun p hp x => cp.sat p (below_mono (by omega : d+1 ≤ d+2) p hp) x
    all := fun p hp => cp.all p (below_mono (by omega : d+1 ≤ d+2) p hp) }
  have hext : Ext mC d := by
    by_cases h : d = 1
    · simpa [h] using HC.ext1
    · exact (HC.levels d (by omega) le_rfl).ext
  have hprev : FiniteRepAt S.m ((d+1)-1) := by
    simpa using S.finiteSets d hd le_rfl
  let T : FiniteStage d := {
    A := C
    inhabited := inferInstance
    enum := Base.enumerationOfCountable C
    m := mC
    ext1 := HC.ext1
    levels := HC.levels
    finiteSets := HC.finiteSets
    universal := HC.universal
    induction := HC.induction }
  refine ⟨{ previous := T
            small := Set.range e
            enlargement := ?_ }, cp, rfl, hfresh⟩
  change EnlargementData mC (d+1) (Set.range e)
  refine { oldInj := ?_
           universal := ?_
           finiteRep := cp0.finiteRep (by omega) hprev
           finiteMembers := ?_
           finiteProtected := cp0.finiteProtected
           infiniteOutside := fun s hs => hfresh s (by
             obtain ⟨p,hp,he⟩ := hs
             exact ⟨p,below_mono (by omega : d+1 ≤ d+2) p hp,he⟩)
           univInfinite := core_not_covered hd HC
           carrierEnum := Base.enumerationOfCountable C
           definableEnum := definableEnumeration mC (d+1) }
  · intro a b h
    apply hext a b
    intro x
    have he : (x ∈ oldMap mC (d+1) a) ↔ x ∈ oldMap mC (d+1) b := by rw [h]
    simpa [oldMap] using he
  · obtain ⟨v,hv⟩ := S.universal
    have hvd := common_universal (coreOf S) v hv d hd le_rfl
    let p : MLEST.Formula A := .mem d (.var 0) (.par v)
    have hall := cp.all p (by exact ⟨hd,by omega⟩) hvd
    refine ⟨e v,⟨v,rfl⟩,?_⟩
    ext x
    exact ⟨fun _ => trivial,fun _ => by exact hall x⟩
  · intro a ha hfin
    apply cp0.finiteProtected _ hfin
    refine ⟨.mem d (.var 0) (.par a),⟨hd,by omega⟩,?_,?_⟩
    · exact ⟨trivial,ha⟩
    · intro y; rfl


end MLEST.Reference
