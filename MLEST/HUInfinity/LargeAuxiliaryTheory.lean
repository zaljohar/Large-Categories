import MLEST.HUInfinity.LargeAuxiliary
import MLEST.HUInfinity.ERFullReadout

/-! Actual remaining ground laws of the large array.  First-language
properties are reflected through the constructed elementary stages;
small-code closure uses the proved cardinal closure of those stages. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic Cardinal
open FirstOrder FirstOrder.Language
variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}

namespace LargeArrayData
variable (G : LargeArrayData I m κ δ)
local notation "r" => G.auxiliaryMembership

theorem stage_universal (hu : ∃ a, ∀ x, m 1 x a) (i : I) :
    ∃ a, ∀ x, G.first i 1 x a := by
  letI : L.Structure A := structureOf m
  let e := (G.stage i).hull.subtype
  let w : Empty ⊕ Nat → G.Stage i := fun _ => Classical.choice inferInstance
  have h := e.map_formula (univF : F Empty) w
  simp only [univF_realize,membership_structure] at h
  exact h.mp hu

theorem stage_powers (hp : FirstPowersets m) (i : I) : FirstPowersets (G.first i) := by
  intro a
  let p : MLEST.Formula (G.Stage i) :=
    .all 1 (.impl (.mem 1 (.var 1) (.var 0)) (.mem 1 (.var 1) (.par a)))
  have hsat (x : G.Stage i) : p.sat (G.first i) x ↔ Sub (G.first i) 1 x a := by
    simp [p,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put,Sub]
  have hsat' (x : A) : (mapFormula Subtype.val p).sat m x ↔ Sub m 1 x a.val := by
    simp [p,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put,Sub]
  obtain ⟨b,hb⟩ := hp a.val
  obtain ⟨q,hq⟩ := ((G.stage i).stage_rep_iff p).mp ⟨b,fun x => (hb x).trans (hsat' x).symm⟩
  exact ⟨q,fun x => (hq x).trans (hsat x)⟩

theorem stage_induction (hind : IndL1 m) (i : I) : IndL1 (G.first i) := by
  intro p hp
  letI : L.Structure A := structureOf m
  let e := (G.stage i).hull.subtype
  let w : G.Stage i ⊕ Nat → G.Stage i := ownVal
  have hw : w ∘ prm = id := rfl
  have he : (e ∘ w) ∘ prm = e := rfl
  have h := e.map_formula (indF p) w
  simp only [indF_realize] at h
  rw [hw,he,map_id,membership_structure] at h
  exact h.mp (hind _ ((map_below _ _ _).mpr hp))

theorem atNode_stage (i : I) (a : G.Stage i) : r 5 (G.indexNode i) (G.atNode i a) :=
  a.property

theorem atNode_view {i : I} {x : G.Node} (hx : r 5 (G.indexNode i) x) :
    ∃ a : G.Stage i, x = G.atNode i a := by
  obtain ⟨a,ha⟩ := (G.atNode_guard i x).mp hx
  exact ⟨a,ha.symm⟩

theorem atNode_between (i k : I) (h : i < k) (a : G.Stage i) :
    G.atNode k ((G.link i k h).copy.f a) = G.atNode i a := rfl

theorem atNode_universal (i : I) (a : G.Stage i) :
    AuxUniversal r (G.indexNode i) (G.atNode i a) ↔ ∀ x, G.first i 1 x a := by
  constructor
  · intro h x
    exact (G.atNode_mem i x a).mp (h _ (G.atNode_stage i x))
  · intro h x hx
    obtain ⟨b,rfl⟩ := G.atNode_view hx
    exact (G.atNode_mem i b a).mpr (h b)

theorem atNode_power (i : I) (a p : G.Stage i) :
    AuxPower r (G.indexNode i) (G.atNode i a) (G.atNode i p) ↔
      Rep (G.first i) 1 p (fun x => Sub (G.first i) 1 x a) := by
  constructor
  · intro h x
    have hx := h (G.atNode i x) (G.atNode_stage i x)
    apply (G.atNode_mem i x p).symm.trans
    apply hx.trans
    constructor
    · intro H y hy
      exact (G.atNode_mem i y a).mp (H _ (G.atNode_stage i y) ((G.atNode_mem i y x).mpr hy))
    · intro H y hy hyx
      obtain ⟨b,rfl⟩ := G.atNode_view hy
      exact (G.atNode_mem i b a).mpr (H b ((G.atNode_mem i b x).mp hyx))
  · intro h x hx
    obtain ⟨b,rfl⟩ := G.atNode_view hx
    apply (G.atNode_mem i b p).trans
    apply (h b).trans
    constructor
    · intro H y hy hyb
      obtain ⟨c,rfl⟩ := G.atNode_view hy
      exact (G.atNode_mem i c a).mpr (H c ((G.atNode_mem i c b).mp hyb))
    · intro H y hy
      exact (G.atNode_mem i y a).mp (H _ (G.atNode_stage i y) ((G.atNode_mem i y b).mpr hy))

theorem ground_universal_exists (hu : ∃ a, ∀ x, m 1 x a) : AuxValid r AuxLaw.universalExists := by
  apply (AuxLaw.universalExists_correct r).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := G.index_view hi
  obtain ⟨a,ha⟩ := G.stage_universal hu n
  exact ⟨G.atNode n a,G.atNode_stage n a,(G.atNode_universal n a).mpr ha⟩

theorem ground_universal_up : AuxValid r AuxLaw.universalUp := by
  apply (AuxLaw.universalUp_correct r).mpr
  intro i k a hik ha h
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨x,rfl⟩ := G.atNode_view ha
  have hu := (G.atNode_universal n x).mp h
  have hv := (G.link n l hnl).copy.lift_universal x hu
  have hh := (G.atNode_universal l _).mpr hv
  rw [G.atNode_between n l hnl x] at hh
  exact hh

theorem ground_power_exists (hp : FirstPowersets m) : AuxValid r AuxLaw.powerExists := by
  apply (AuxLaw.powerExists_correct r).mpr
  intro i a ha
  obtain ⟨n,x,rfl,rfl⟩ := G.stage_view ha
  obtain ⟨p,hp⟩ := G.stage_powers hp n x
  exact ⟨G.atNode n p,G.atNode_stage n p,(G.atNode_power n x p).mpr hp⟩

theorem ground_power_up : AuxValid r AuxLaw.powerUp := by
  apply (AuxLaw.powerUp_correct r).mpr
  intro i k a p hik ha hp h
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨x,rfl⟩ := G.atNode_view ha
  obtain ⟨y,rfl⟩ := G.atNode_view hp
  have h₀ := (G.atNode_power n x y).mp h
  have h₁ := (G.link n l hnl).copy.lift_power x y h₀
  have h₂ := (G.atNode_power l _ _).mpr h₁
  rw [G.atNode_between n l hnl x,G.atNode_between n l hnl y] at h₂
  exact h₂

theorem firstExtension_at (i : I) (a : G.Stage i) :
    G.hasCodeAt i (G.firstExtension i a) :=
  ⟨oldMap (G.first i) 2 a,(G.reservoir i).allDef (old_def _ _ le_rfl a),rfl⟩

theorem firstExtension_eq (i : I) (s : Set A) (hs : s ⊆ (G.stage i).hull)
    (a : G.Stage i) (ha : Rep m 1 a.val (fun x => x ∈ s)) :
    (G.firstExtension i a).val = s := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (ha y.val).mp hy
  · intro hx
    exact ⟨⟨x,hs hx⟩,(ha x).mpr hx,rfl⟩

theorem ground_finite_empty (hδ : ℵ₀ ≤ δ) : AuxValid r AuxLaw.finiteEmpty := by
  apply (AuxLaw.finiteEmpty_correct r).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := G.index_view hi
  have hzero : #(∅ : Set A) < δ := by simpa using (aleph0_pos.trans_le hδ)
  obtain ⟨a,ha,hrep⟩ := (G.stage n).smallRep ∅ (Set.empty_subset _) hzero
  let b : G.Stage n := ⟨a,ha⟩
  let s := G.firstExtension n b
  have hs : s.val = ∅ := G.firstExtension_eq n ∅ (Set.empty_subset _) b hrep
  refine ⟨G.codeNode s,G.firstExtension_at n b,?_,?_⟩
  · change #s.val < δ
    rw [hs]
    exact hzero
  · intro x h
    obtain ⟨y,_,hy⟩ := G.incident_view h
    rw [hs] at hy
    exact hy

theorem ground_finite_insert (hδ : ℵ₀ ≤ δ) : AuxValid r AuxLaw.finiteInsert := by
  apply (AuxLaw.finiteInsert_correct r).mpr
  intro i s a hi hs ha
  obtain ⟨n,t,rfl,rfl,ht⟩ := G.reservoir_view hi
  obtain ⟨y,rfl⟩ := G.atNode_view ha
  have hsmall : #t.val < δ := hs
  let v : Set A := insert y.val t.val
  have hvsub : v ⊆ (G.stage n).hull :=
    Set.insert_subset_iff.mpr ⟨y.property,G.code_subset_stage n t ht⟩
  have hvsmall : #v < δ := Cardinal.mk_insert_le.trans_lt (Cardinal.add_one_lt_of_lt hδ hsmall)
  obtain ⟨a,ha,hrep⟩ := (G.stage n).smallRep v hvsub hvsmall
  let b : G.Stage n := ⟨a,ha⟩
  let q := G.firstExtension n b
  have hq : q.val = insert y.val t.val := G.firstExtension_eq n v hvsub b hrep
  refine ⟨G.codeNode q,G.firstExtension_at n b,?_,?_⟩
  · change #q.val < δ
    rw [hq]
    exact hvsmall
  · intro x
    cases x with
    | inr l => simp [auxiliaryMembership,codeNode,atNode,labelNode]
    | inl x =>
      cases x <;> simp [auxiliaryMembership,codeNode,atNode,labelNode,hq,Set.mem_insert_iff,or_comm,eq_comm]

end LargeArrayData
end MLEST.HUInfinity
