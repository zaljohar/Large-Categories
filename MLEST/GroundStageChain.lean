import MLEST.EnlargementWithRange
import MLEST.FiniteUniversalSeed
import MLEST.TwoLevelCompletion

/-! Ground first-language elementary chain, before taking indiscernibles.
The fresh witness law is derived from the original enlargement theorem.
The chain uses typed carriers and embeddings, not literal inclusions into
one ordinal; an auxiliary many-sorted presentation must still be built. -/
noncomputable section
namespace MLEST.Reference

structure GroundLink (S T : FiniteStage 1) where
  copy : Copy S.m T.m 2
  fresh : ∀ p : MLEST.Formula S.A, p.belowLevel 2 →
    ¬ Covered {x | p.sat S.m x} →
    Fresh (fun y => y ∉ Set.range copy.f ∧ (mapFormula copy.f p).sat T.m y)

/-- An infinite old class stays infinite in an elementary copy. -/
theorem Copy.lift_not_covered {A B : Type} {m : Membership A} {m' : Membership B}
    (C : Copy m m' 2) (p : MLEST.Formula A) (hp : p.belowLevel 2)
    (hi : ¬ Covered {x | p.sat m x}) :
    ¬ Covered {y | (mapFormula C.f p).sat m' y} := by
  rintro ⟨l,hl⟩
  obtain ⟨xs,hxs⟩ := preimage_list C.inj l
  apply hi
  refine ⟨xs,fun x hx => hxs x (hl (C.f x) ?_)⟩
  exact (C.sat p hp x).mpr hx

/-- Truth agreement of two old unary definitions holds in the entire
larger stage, not just on the old copy. -/
theorem Copy.lift_same_class {A B : Type} {m : Membership A} {m' : Membership B}
    (C : Copy m m' 2) (p q : MLEST.Formula A) (hp : p.belowLevel 2)
    (hq : q.belowLevel 2) (he : ∀ x, p.sat m x ↔ q.sat m x) (y : B) :
    (mapFormula C.f p).sat m' y ↔ (mapFormula C.f q).sat m' y := by
  exact C.all (.iff p q) ⟨hp,hq⟩ he y

/-- An externally finite extension at a ground stage does not acquire
new members. This is the assertion to be internalized in the auxiliary
stage-array language; it is not a claim of external finiteness after shift. -/
theorem Copy.finite_extension_stable {A B : Type} {m : Membership A} {m' : Membership B}
    (C : Copy m m' 2) (a : A) (hf : Covered (oldMap m 2 a)) :
    oldMap m' 2 (C.f a) = C.f '' oldMap m 2 a := by
  classical
  obtain ⟨l,hl⟩ := hf
  let t := l.filter (fun x => decide (m 1 x a))
  have ht : ∀ x, m 1 x a ↔ x ∈ t := by
    intro x
    constructor
    · intro hx
      have hm : x ∈ l := hl x hx
      simp [t,hm,hx]
    · intro hx
      have hh : x ∈ l ∧ m 1 x a := by simpa [t,List.mem_filter] using hx
      exact hh.2
  let p : MLEST.Formula A := .iff (.mem 1 (.var 0) (.par a)) (finiteFormula t)
  have hp : p.belowLevel 2 := ⟨⟨by omega,by omega⟩,finiteFormula_below 2 t⟩
  have hall : ∀ x, p.sat m x := fun x => (ht x).trans (finiteFormula_sat m t x).symm
  ext y
  have h := C.all p hp hall y
  change m' 1 y (C.f a) ↔ (mapFormula C.f (finiteFormula t)).sat m' y at h
  rw [map_finite,finiteFormula_sat] at h
  change m' 1 y (C.f a) ↔ y ∈ C.f '' oldMap m 2 a
  rw [h]
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := List.mem_map.mp hy
    exact ⟨x,(ht x).mpr hx,hxy⟩
  · rintro ⟨x,hx,rfl⟩
    exact List.mem_map.mpr ⟨x,(ht x).mp hx,rfl⟩

/-- The original enlargement supplies the stronger cross-stage link. -/
theorem exists_ground_link (S : FiniteStage 1) : ∃ T : FiniteStage 1, Nonempty (GroundLink S T) := by
  obtain ⟨I,C,hRange⟩ := enlarge_stage_with_range 1 le_rfl S
  refine ⟨I.previous,⟨⟨C,?_⟩⟩⟩
  intro p hp hi
  let s : Set I.previous.A := {y | (mapFormula C.f p).sat I.previous.m y}
  have hd : s ∈ DefFamily I.previous.m 2 :=
    ⟨mapFormula C.f p,(map_below _ _ _).mpr hp,fun _ => Iff.rfl⟩
  have h := I.enlargement.infiniteOutside s hd (C.lift_not_covered p hp hi)
  rw [hRange]
  exact h

/-- Composition of positive-language elementary copies. -/
def Copy.composeGround {A B C : Type} {m : Membership A} {m' : Membership B}
    {m'' : Membership C} (e : Copy m m' 2) (f : Copy m' m'' 2) : Copy m m'' 2 where
  f := f.f ∘ e.f
  inj := f.inj.comp e.inj
  sat := by
    intro p hp a
    rw [← map_comp]
    exact (f.sat _ ((map_below _ _ _).mpr hp) (e.f a)).trans (e.sat p hp a)
  all := by
    intro p hp h b
    rw [← map_comp]
    exact f.all _ ((map_below _ _ _).mpr hp) (e.all p hp h) b

/-- Fresh witnesses survive further enlargement. -/
def GroundLink.compose {S T V : FiniteStage 1} (e : GroundLink S T)
    (f : GroundLink T V) : GroundLink S V where
  copy := e.copy.composeGround f.copy
  fresh := by
    intro p hp hi l
    obtain ⟨y,hy,_,hn⟩ := fresh_avoid_image f.copy.inj (e.fresh p hp hi) [] l
    refine ⟨f.copy.f y,⟨?_,?_⟩,hn⟩
    · rintro ⟨x,hx⟩
      exact hy.1 ⟨x,f.copy.inj hx⟩
    · change (mapFormula (f.copy.f ∘ e.copy.f) p).sat V.m (f.copy.f y)
      rw [← map_comp]
      exact (f.copy.sat _ ((map_below _ _ _).mpr hp) y).mpr hy.2

structure GroundNext (S : FiniteStage 1) where
  target : FiniteStage 1
  link : GroundLink S target

noncomputable def groundNext (S : FiniteStage 1) : GroundNext S :=
  let h := Classical.choose_spec (exists_ground_link S)
  ⟨Classical.choose (exists_ground_link S), Classical.choice h⟩

/-- An actual sequence of ground first-membership stages. -/
noncomputable def groundStage (S : FiniteStage 1) : Nat → FiniteStage 1
  | 0 => S
  | n+1 => (groundNext (groundStage S n)).target

noncomputable def groundStep (S : FiniteStage 1) (i : Nat) :
    GroundLink (groundStage S i) (groundStage S (i+1)) :=
  (groundNext (groundStage S i)).link

/-- Canonical path through consecutive links. In particular, the later
matching can use ANY pair of indices, not just consecutive ones. -/
noncomputable def groundPath (S : FiniteStage 1) (i : Nat) :
    (n : Nat) → GroundLink (groundStage S i) (groundStage S (i+n+1))
  | 0 => groundStep S i
  | n+1 => (groundPath S i n).compose (groundStep S (i+n+1))

theorem groundLink_all_pairs (S : FiniteStage 1) (i k : Nat) (h : i < k) :
    Nonempty (GroundLink (groundStage S i) (groundStage S k)) := by
  have he : i+(k-i-1)+1 = k := by omega
  rw [← he]
  exact ⟨groundPath S i (k-i-1)⟩

/-- The seed's first powerset assertion is an L1 sentence and survives
all the ground-stage elementary embeddings. -/
theorem GroundLink.powersets {S T : FiniteStage 1} (e : GroundLink S T)
    (h : CompositionArithmetic.FirstPowersets S.m) :
    CompositionArithmetic.FirstPowersets T.m := by
  let p := CompositionArithmetic.firstPowersLaw Empty
  have hp : p.belowLevel 2 := by
    simp [p,CompositionArithmetic.firstPowersLaw,Formula.belowLevel]
  let t : Empty → S.A := Empty.elim
  let t' : Empty → T.A := Empty.elim
  have hall : ∀ x, (mapFormula t p).sat S.m x := fun x =>
    (CompositionArithmetic.firstPowersLaw_correct t x).mpr h
  have hb := e.copy.all (mapFormula t p) ((map_below _ _ _).mpr hp) hall
  have ht : e.copy.f ∘ t = t' := by funext x; exact x.elim
  have hlarge := hb (Classical.choice T.inhabited)
  rw [map_comp,ht] at hlarge
  exact (CompositionArithmetic.firstPowersLaw_correct t' (Classical.choice T.inhabited)).mp hlarge

theorem ground_powersets (S : FiniteStage 1) (h : CompositionArithmetic.FirstPowersets S.m) :
    ∀ k, CompositionArithmetic.FirstPowersets (groundStage S k).m := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact (groundStep S k).powersets ih

end MLEST.Reference
