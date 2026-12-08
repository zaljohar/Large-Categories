import MLEST.HUInfinity.LargeArrayData
import MLEST.HUInfinity.ERReadout

/-! Concrete auxiliary presentation of the constructed large array.
Individual labels are literal members of the common ambient carrier;
codes are actual ambient subsets. Relation 9 records cardinality < delta.
-/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic Cardinal
open MLEST.Reference.MixedTableSyntax
open FirstOrder FirstOrder.Language

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}

namespace LargeArrayData
variable (G : LargeArrayData I m κ δ)

abbrev Stage (i : I) := (G.stage i).hull
abbrev first (i : I) := stageMembership (G.stage i)

def labelSet (i : I) (s : Set (G.Stage i)) : Set A := Subtype.val '' s

theorem labelSet_injective (i : I) : Function.Injective (G.labelSet i) :=
  Set.image_injective.mpr Subtype.val_injective

@[simp] theorem labelSet_mem (i : I) (s : Set (G.Stage i)) (x : G.Stage i) :
    x.val ∈ G.labelSet i s ↔ x ∈ s := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Subtype.ext he : y = x) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

def allCodes : Set (Set A) := ⋃ i, G.labelSet i '' (G.reservoir i).R
abbrev Code := ↥G.allCodes

def code (i : I) (s : Set (G.Stage i)) (hs : s ∈ (G.reservoir i).R) : G.Code :=
  ⟨G.labelSet i s,Set.mem_iUnion.mpr ⟨i,⟨s,hs,rfl⟩⟩⟩

def hasCodeAt (i : I) (s : G.Code) : Prop :=
  ∃ t ∈ (G.reservoir i).R, G.labelSet i t = s.val

def firstExtension (i : I) (a : G.Stage i) : G.Code :=
  G.code i (oldMap (G.first i) 2 a) ((G.reservoir i).allDef (old_def _ _ le_rfl a))

def assignedCode (i k : I) (h : i < k) (a : G.Stage k) : G.Code :=
  G.code i ((G.b i k h).b a)
    (Set.range_subset_iff.mp (le_of_eq (G.b i k h).range_eq) a)

def tableCode (i k : I) (h : i < k) : G.Code :=
  G.code k ((StageTableData.mk (G.first k) (G.first i) (G.b i k h).b).mixedTable)
    (G.tables i k h)

theorem code_ext (s t : G.Code) (h : ∀ x, x ∈ s.val ↔ x ∈ t.val) : s = t :=
  Subtype.ext (Set.ext h)

theorem code_subset_stage (i : I) (s : G.Code) (hs : G.hasCodeAt i s) :
    s.val ⊆ (G.stage i).hull := by
  obtain ⟨t,_,ht⟩ := hs
  rw [← ht]
  rintro x ⟨y,_,rfl⟩
  exact y.property

theorem assigned_injective (i k : I) (h : i < k) :
    Function.Injective (G.assignedCode i k h) := by
  intro a b hab
  exact (G.b i k h).injective (G.labelSet_injective i (congrArg Subtype.val hab))

theorem assigned_surjective (i k : I) (h : i < k) (s : G.Code) (hs : G.hasCodeAt i s) :
    ∃ a, G.assignedCode i k h a = s := by
  obtain ⟨t,ht,he⟩ := hs
  rw [← (G.b i k h).range_eq] at ht
  obtain ⟨a,rfl⟩ := ht
  exact ⟨a,Subtype.ext he⟩

theorem assigned_reserved (i k : I) (h : i < k) (a : G.Stage i) :
    G.assignedCode i k h ((G.link i k h).inc a) = G.firstExtension i a := by
  apply Subtype.ext
  change G.labelSet i ((G.b i k h).b ((G.link i k h).toCardinalLink.copy.f a)) = _
  rw [(G.b i k h).reserved]
  rfl

def enumLarge (s : G.Code) (h : δ ≤ #s.val) : I ↪ s.val :=
  Classical.choice ((Cardinal.le_def I s.val).mp (G.index_card.le.trans h))

def enumTest (s : G.Code) (i : I) (x : A) : Prop :=
  ∃ h : δ ≤ #s.val, (G.enumLarge s h i).val = x

theorem enum_total (s : G.Code) (h : ¬ #s.val < δ) (i : I) : ∃ x, G.enumTest s i x :=
  ⟨(G.enumLarge s (le_of_not_gt h) i).val,le_of_not_gt h,rfl⟩

theorem enum_mem (s : G.Code) (i : I) (x : A) (h : G.enumTest s i x) : x ∈ s.val := by
  obtain ⟨hi,rfl⟩ := h
  exact (G.enumLarge s hi i).property

theorem enum_inj (s : G.Code) (i k : I) (x : A)
    (hi : G.enumTest s i x) (hk : G.enumTest s k x) : i = k := by
  obtain ⟨h,hi⟩ := hi
  obtain ⟨h',hk⟩ := hk
  exact (G.enumLarge s h).injective (Subtype.ext (hi.trans hk.symm))

inductive Atom where
  | index : I → Atom
  | label : A → Atom
  | code : G.Code → Atom

abbrev Node := G.Atom ⊕ List G.Atom
def indexNode (i : I) : G.Node := .inl (.index i)
def labelNode (x : A) : G.Node := .inl (.label x)
def codeNode (s : G.Code) : G.Node := .inl (.code s)
def atNode (i : I) (a : G.Stage i) : G.Node := G.labelNode a.val

instance nodeNonempty : Nonempty G.Node := ⟨G.labelNode (Classical.choice inferInstance)⟩

theorem indexNode_inj : Function.Injective G.indexNode := by
  intro i k h
  exact Atom.index.inj (Sum.inl.inj h)

theorem atNode_injective (i : I) : Function.Injective (G.atNode i) := by
  intro a b h
  exact Subtype.ext (Atom.label.inj (Sum.inl.inj h))

def assignTest (i k : I) (a : A) (s : G.Code) : Prop :=
  ∃ (h : i < k) (x : G.Stage k), x.val = a ∧ G.assignedCode i k h x = s

def firstExtTest (i : I) (a : A) (s : G.Code) : Prop :=
  ∃ x : G.Stage i, x.val = a ∧ G.firstExtension i x = s

def tableTest (i k : I) (s : G.Code) : Prop := ∃ h : i < k, G.tableCode i k h = s

def auxiliaryMembership : Membership G.Node
  | 1, .inl (.index _), .inl (.index _) => True
  | 2, .inl (.label _), .inl (.label _) => True
  | 3, .inl (.code _), .inl (.code _) => True
  | 4, .inl (.index i), .inl (.index k) => i < k
  | 5, .inl (.index i), .inl (.label x) => x ∈ (G.stage i).hull
  | 6, .inl (.index i), .inl (.code s) => G.hasCodeAt i s
  | 7, .inl (.label x), .inl (.label y) => m 1 x y
  | 8, .inl (.label x), .inl (.code s) => x ∈ s.val
  | 9, .inl (.code s), .inl (.code _) => #s.val < δ
  | 10, .inr [.index i,.index k,.label a,.code s], .inr _ => G.assignTest i k a s
  | 11, .inr [.index i,.label a,.code s], .inr _ => G.firstExtTest i a s
  | 12, .inr [.index i,.index k,.code s], .inr _ => G.tableTest i k s
  | 13, .inr [.code s,.index i,.label x], .inr _ => G.enumTest s i x
  | n, .inr xs, .inl a => 100 ≤ n ∧ xs[n-100]? = some a
  | _, _, _ => False

local notation "r" => G.auxiliaryMembership

theorem stage_ext (i : I) : Ext (G.first i) 1 := by
  letI : L.Structure A := structureOf m
  let e := (G.stage i).hull.subtype
  let w : Empty ⊕ Nat → G.Stage i := fun _ => Classical.choice inferInstance
  have h := e.map_formula (extF 1) w
  simp only [extF_realize,membership_structure] at h
  exact h.mp G.ext1

theorem atNode_mem (i : I) (a b : G.Stage i) :
    r 7 (G.atNode i a) (G.atNode i b) ↔ G.first i 1 a b := Iff.rfl

theorem atNode_guard (i : I) (y : G.Node) :
    r 5 (G.indexNode i) y ↔ ∃ a : G.Stage i, G.atNode i a = y := by
  cases y with
  | inr l => simp [auxiliaryMembership,indexNode,atNode,labelNode]
  | inl a =>
    cases a with
    | index k => simp [auxiliaryMembership,indexNode,atNode,labelNode]
    | code s => simp [auxiliaryMembership,indexNode,atNode,labelNode]
    | label x =>
      constructor
      · intro h
        exact ⟨⟨x,h⟩,rfl⟩
      · rintro ⟨a,ha⟩
        have he : a.val = x := Atom.label.inj (Sum.inl.inj ha)
        exact he ▸ a.property

theorem stage_view {i x : G.Node} (h : r 5 i x) :
    ∃ (n : I) (a : G.Stage n),
      i = G.indexNode n ∧ x = G.labelNode (a.val) := by
  cases i with
  | inr l =>
    cases x <;> simp [auxiliaryMembership] at h
  | inl i =>
    cases i with
    | index n =>
      cases x with
      | inr l => simp [auxiliaryMembership] at h
      | inl x =>
        cases x with
        | index k => simp [auxiliaryMembership] at h
        | code s => simp [auxiliaryMembership] at h
        | label x =>
          exact ⟨n,⟨x,h⟩,rfl,rfl⟩
    | label a => cases x <;> simp [auxiliaryMembership] at h
    | code s => cases x <;> simp [auxiliaryMembership] at h

/-- Sort tests used by the code and index laws. -/
theorem index_view {i : G.Node} (h : r 1 i i) : ∃ n, i = G.indexNode n := by
  cases i with
  | inr l => simp [auxiliaryMembership] at h
  | inl a => cases a with
    | index n => exact ⟨n,rfl⟩
    | label x => simp [auxiliaryMembership] at h
    | code s => simp [auxiliaryMembership] at h

theorem code_view {s : G.Node} (h : r 3 s s) : ∃ t, s = G.codeNode t := by
  cases s with
  | inr l => simp [auxiliaryMembership] at h
  | inl a => cases a with
    | index n => simp [auxiliaryMembership] at h
    | label x => simp [auxiliaryMembership] at h
    | code t => exact ⟨t,rfl⟩

theorem order_view {i k : G.Node} (h : r 4 i k) :
    ∃ n l, i = G.indexNode n ∧ k = G.indexNode l ∧ n < l := by
  cases i with
  | inr l => cases k <;> simp [auxiliaryMembership] at h
  | inl a =>
    cases a with
    | index n =>
      cases k with
      | inr l => simp [auxiliaryMembership] at h
      | inl k => cases k with
        | index l => exact ⟨n,l,rfl,rfl,h⟩
        | label x => simp [auxiliaryMembership] at h
        | code s => simp [auxiliaryMembership] at h
    | label x => cases k <;> simp [auxiliaryMembership] at h
    | code s => cases k <;> simp [auxiliaryMembership] at h

theorem reservoir_view {i s : G.Node} (h : r 6 i s) :
    ∃ n t, i = G.indexNode n ∧ s = G.codeNode t ∧ G.hasCodeAt n t := by
  cases i with
  | inr l => cases s <;> simp [auxiliaryMembership] at h
  | inl a =>
    cases a with
    | index n =>
      cases s with
      | inr l => simp [auxiliaryMembership] at h
      | inl s => cases s with
        | index k => simp [auxiliaryMembership] at h
        | label x => simp [auxiliaryMembership] at h
        | code t => exact ⟨n,t,rfl,rfl,h⟩
    | label x => cases s <;> simp [auxiliaryMembership] at h
    | code t => cases s <;> simp [auxiliaryMembership] at h

theorem incident_view {x : G.Node} {s : G.Code} (h : r 8 x (G.codeNode s)) :
    ∃ a, x = G.labelNode a ∧ a ∈ s.val := by
  cases x with
  | inr l => simp [codeNode,auxiliaryMembership] at h
  | inl a => cases a with
    | index n => simp [codeNode,auxiliaryMembership] at h
    | label x => exact ⟨x,rfl,h⟩
    | code t => simp [codeNode,auxiliaryMembership] at h


theorem ground_nested : AuxValid r AuxLaw.nested := by
  apply (AuxLaw.nested_correct r).mpr
  intro i k x hik hx
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨i,a,hi,rfl⟩ := G.stage_view hx
  have he : n = i := G.indexNode_inj hi
  subst i
  exact (G.link n l hnl).subset a.property

theorem ground_nonempty_stage : AuxValid r AuxLaw.nonemptyStage := by
  letI : L.Structure A := structureOf m
  apply (AuxLaw.nonemptyStage_correct r).mpr
  intro i hi
  obtain ⟨n,rfl⟩ := G.index_view hi
  let a : G.Stage n := Classical.choice inferInstance
  exact ⟨G.atNode n a,a.property⟩

theorem ground_ext_stage : AuxValid r AuxLaw.extStage := by
  apply (AuxLaw.extStage_correct r).mpr
  intro i a b ha hb h
  obtain ⟨n,a',rfl,rfl⟩ := G.stage_view ha
  obtain ⟨k,b',hk,rfl⟩ := G.stage_view hb
  have he : n = k := G.indexNode_inj hk
  subst k
  have hab : a' = b' := G.stage_ext n a' b' (fun x => h (G.atNode n x) x.property)
  rw [hab]

theorem ground_code_ext : AuxValid r AuxLaw.codeExt := by
  apply (AuxLaw.codeExt_correct r).mpr
  intro s t hs ht h
  obtain ⟨s',rfl⟩ := G.code_view hs
  obtain ⟨t',rfl⟩ := G.code_view ht
  have he : s' = t' := G.code_ext s' t' (fun x => h (G.labelNode x))
  rw [he]

theorem ground_code_subset : AuxValid r AuxLaw.codeSubset := by
  apply (AuxLaw.codeSubset_correct r).mpr
  intro i s x hs hx
  obtain ⟨n,t,rfl,rfl,ht⟩ := G.reservoir_view hs
  obtain ⟨a,rfl,ha⟩ := G.incident_view hx
  exact G.code_subset_stage n t ht ha

theorem firstExtension_incidence (i : I) (a : G.Stage i) (x : G.Node) :
    r 8 x (G.codeNode (G.firstExtension i a)) ↔
      r 5 (G.indexNode i) x ∧ r 7 x (G.atNode i a) := by
  constructor
  · intro hx
    obtain ⟨y,rfl,hy⟩ := G.incident_view hx
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨z.property,hz⟩
  · rintro ⟨hs,hm⟩
    obtain ⟨z,rfl⟩ := (G.atNode_guard i x).mp hs
    exact ⟨z,hm,rfl⟩

set_option maxHeartbeats 1000000 in
/-- The positive tag 10 can only be true of an exact four-atom tuple. -/
theorem assign_tag_view {t : G.Node} (ht : r 10 t t) :
    ∃ (i k : I) (a : A) (s : G.Code),
      t = .inr [.index i,.index k,.label a,.code s] ∧ G.assignTest i k a s := by
  cases t with
  | inl a => cases a <;> simp [auxiliaryMembership] at ht
  | inr l =>
    rcases l with _ | ⟨a,l⟩
    · simp [auxiliaryMembership] at ht
    rcases l with _ | ⟨b,l⟩
    · cases a <;> simp [auxiliaryMembership] at ht
    rcases l with _ | ⟨c,l⟩
    · cases a <;> cases b <;> simp [auxiliaryMembership] at ht
    rcases l with _ | ⟨d,l⟩
    · cases a <;> cases b <;> cases c <;> simp [auxiliaryMembership] at ht
    cases l with
    | nil =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [auxiliaryMembership] at ht
      exact ⟨_,_,_,_,rfl,ht⟩
    | cons e l =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [auxiliaryMembership] at ht

theorem assign_view {i k a s : G.Node} (h : AuxAssign r i k a s) :
    ∃ (n l : I) (x : A) (t : G.Code),
      i = G.indexNode n ∧ k = G.indexNode l ∧ a = G.labelNode x ∧
      s = G.codeNode t ∧ G.assignTest n l x t := by
  obtain ⟨q,hq,hi,hk,ha,hs⟩ := h
  obtain ⟨n,l,x,t,rfl,ht⟩ := G.assign_tag_view hq
  have hi' : i = G.indexNode n := by
    cases i with
    | inr xs => simp [auxiliaryMembership] at hi
    | inl i => simpa [auxiliaryMembership,indexNode,eq_comm] using hi
  have hk' : k = G.indexNode l := by
    cases k with
    | inr xs => simp [auxiliaryMembership] at hk
    | inl k => simpa [auxiliaryMembership,indexNode,eq_comm] using hk
  have ha' : a = G.labelNode x := by
    cases a with
    | inr xs => simp [auxiliaryMembership] at ha
    | inl a => simpa [auxiliaryMembership,labelNode,eq_comm] using ha
  have hs' : s = G.codeNode t := by
    cases s with
    | inr xs => simp [auxiliaryMembership] at hs
    | inl s => simpa [auxiliaryMembership,codeNode,eq_comm] using hs
  exact ⟨n,l,x,t,hi',hk',ha',hs',ht⟩

theorem assign_nodes (i k : I) (a : A) (s : G.Code) :
    AuxAssign r (G.indexNode i) (G.indexNode k) (G.labelNode a) (G.codeNode s) ↔
      G.assignTest i k a s := by
  constructor
  · intro h
    obtain ⟨n,l,x,t,hi,hk,ha,hs,ht⟩ := G.assign_view h
    simp [indexNode,labelNode,codeNode] at hi hk ha hs
    subst n; subst l; subst x; subst t
    exact ht
  · intro h
    refine ⟨.inr [.index i,.index k,.label a,.code s],?_⟩
    simp [auxiliaryMembership,indexNode,labelNode,codeNode,h]


set_option maxHeartbeats 1000000 in
theorem enum_tag_view {t : G.Node} (ht : r 13 t t) :
    ∃ (s : G.Code) (n : I) (x : A),
      t = .inr [.code s,.index n,.label x] ∧ G.enumTest s n x := by
  cases t with
  | inl a => cases a <;> simp [auxiliaryMembership] at ht
  | inr l =>
    rcases l with _ | ⟨a,l⟩
    · simp [auxiliaryMembership] at ht
    rcases l with _ | ⟨b,l⟩
    · cases a <;> simp [auxiliaryMembership] at ht
    rcases l with _ | ⟨c,l⟩
    · cases a <;> cases b <;> simp [auxiliaryMembership] at ht
    cases l with
    | nil =>
      cases a <;> cases b <;> cases c <;> simp [auxiliaryMembership] at ht
      exact ⟨_,_,_,rfl,ht⟩
    | cons d l =>
      cases a <;> cases b <;> cases c <;> simp [auxiliaryMembership] at ht

theorem enum_view {s i x : G.Node} (h : AuxEnum r s i x) :
    ∃ (t : G.Code) (n : I) (y : A),
      s = G.codeNode t ∧ i = G.indexNode n ∧ x = G.labelNode y ∧ G.enumTest t n y := by
  obtain ⟨q,hq,hs,hi,hx⟩ := h
  obtain ⟨t,n,y,rfl,ht⟩ := G.enum_tag_view hq
  have hs' : s = G.codeNode t := by
    cases s with
    | inr l => simp [auxiliaryMembership] at hs
    | inl s => simpa [auxiliaryMembership,codeNode,eq_comm] using hs
  have hi' : i = G.indexNode n := by
    cases i with
    | inr l => simp [auxiliaryMembership] at hi
    | inl i => simpa [auxiliaryMembership,indexNode,eq_comm] using hi
  have hx' : x = G.labelNode y := by
    cases x with
    | inr l => simp [auxiliaryMembership] at hx
    | inl x => simpa [auxiliaryMembership,labelNode,eq_comm] using hx
  exact ⟨t,n,y,hs',hi',hx',ht⟩

theorem enum_nodes (s : G.Code) (n : I) (x : A) (h : G.enumTest s n x) :
    AuxEnum r (G.codeNode s) (G.indexNode n) (G.labelNode x) := by
  refine ⟨.inr [.code s,.index n,.label x],?_⟩
  simp [auxiliaryMembership,codeNode,indexNode,labelNode,h]


theorem assigned_at (i k : I) (h : i < k) (a : G.Stage k) :
    G.hasCodeAt i (G.assignedCode i k h a) :=
  ⟨(G.b i k h).b a,Set.range_subset_iff.mp (le_of_eq (G.b i k h).range_eq) a,rfl⟩

theorem ground_assign_total : AuxValid r AuxLaw.assignTotal := by
  apply (AuxLaw.assignTotal_correct r).mpr
  intro i k a hik ha
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨k,x,hk,rfl⟩ := G.stage_view ha
  have he : l = k := G.indexNode_inj hk
  subst k
  let s := G.assignedCode n l hnl x
  refine ⟨G.codeNode s,G.assigned_at n l hnl x,True.intro,?_⟩
  exact (G.assign_nodes _ _ _ _).mpr ⟨hnl,x,rfl,rfl⟩

theorem ground_assign_single : AuxValid r AuxLaw.assignSingle := by
  apply (AuxLaw.assignSingle_correct r).mpr
  intro i k a s t h₁ h₂
  obtain ⟨n,l,x,s',rfl,rfl,rfl,rfl,hs⟩ := G.assign_view h₁
  obtain ⟨n',l',x',t',hi,hk,ha,rfl,ht⟩ := G.assign_view h₂
  simp [indexNode,labelNode] at hi hk ha
  subst n'; subst l'; subst x'
  obtain ⟨h,as,has,hs'⟩ := hs
  obtain ⟨h',at',hat,ht'⟩ := ht
  have he : as = at' := Subtype.ext (has.trans hat.symm)
  subst at'
  rw [← hs',← ht']

theorem ground_assign_injective : AuxValid r AuxLaw.assignInjective := by
  apply (AuxLaw.assignInjective_correct r).mpr
  intro i k a b s h₁ h₂
  obtain ⟨n,l,x,t,rfl,rfl,rfl,rfl,hs⟩ := G.assign_view h₁
  obtain ⟨n',l',y,t',hi,hk,rfl,ht',ht⟩ := G.assign_view h₂
  simp [indexNode,codeNode] at hi hk ht'
  subst n'; subst l'; subst t'
  obtain ⟨h,ax,hax,hx⟩ := hs
  obtain ⟨h',ay,hay,hy⟩ := ht
  have he : ax = ay := G.assigned_injective n l h (hx.trans hy.symm)
  exact congrArg G.labelNode (hax.symm.trans ((congrArg Subtype.val he).trans hay))

theorem ground_assign_onto : AuxValid r AuxLaw.assignOnto := by
  apply (AuxLaw.assignOnto_correct r).mpr
  intro i k s hik hs
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨k,t,hk,rfl,ht⟩ := G.reservoir_view hs
  have he : n = k := G.indexNode_inj hk
  subst k
  obtain ⟨a,ha⟩ := G.assigned_surjective n l hnl t ht
  exact ⟨G.atNode l a,a.property,(G.assign_nodes _ _ _ _).mpr ⟨hnl,a,rfl,ha⟩⟩

theorem ground_assign_reserved : AuxValid r AuxLaw.assignReserved := by
  apply (AuxLaw.assignReserved_correct r).mpr
  intro i k a s ha h x
  obtain ⟨n,l,y,t,rfl,rfl,rfl,rfl,ht⟩ := G.assign_view h
  obtain ⟨i,a',hi,ha'⟩ := G.stage_view ha
  have he : n = i := G.indexNode_inj hi
  subst i
  simp [labelNode] at ha'
  obtain ⟨hnl,b,hb,ht'⟩ := ht
  have he' : b = (G.link n l hnl).inc a' := Subtype.ext (hb.trans ha')
  subst b
  rw [G.assigned_reserved] at ht'
  subst t
  subst y
  exact G.firstExtension_incidence n a' x

theorem ground_small_rep : AuxValid r AuxLaw.finiteRep := by
  apply (AuxLaw.finiteRep_correct r).mpr
  intro i s hi hf
  obtain ⟨n,t,rfl,rfl,ht⟩ := G.reservoir_view hi
  have hsmall : #t.val < δ := hf
  obtain ⟨a,ha,hrep⟩ := (G.stage n).smallRep t.val (G.code_subset_stage n t ht) hsmall
  refine ⟨G.labelNode a,ha,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y,rfl,hy⟩ := G.incident_view hx
    exact ⟨G.code_subset_stage n t ht hy,(hrep y).mpr hy⟩
  · rintro ⟨hx,hm⟩
    obtain ⟨y,rfl⟩ := (G.atNode_guard n x).mp hx
    exact (hrep y.val).mp hm

theorem ground_small_stable : AuxValid r AuxLaw.finiteStable := by
  apply (AuxLaw.finiteStable_correct r).mpr
  intro i k a s hik ha hs hf hexact
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨n',a',hn,rfl⟩ := G.stage_view ha
  have hn' : n = n' := G.indexNode_inj hn
  subst n'
  obtain ⟨t,rfl⟩ := G.code_view hs
  have hsmall : #t.val < δ := hf
  let f : {x : G.Stage n // m 1 x.val a'.val} → t.val :=
    fun x => ⟨x.val.val,(hexact (G.atNode n x.val)).mpr ⟨x.val.property,x.property⟩⟩
  have hfInj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : t.val => z.val) h
  have htrace : #{x : G.Stage n // m 1 x.val a'.val} < δ :=
    (Cardinal.mk_le_of_injective hfInj).trans_lt hsmall
  intro x
  constructor
  · intro hx
    obtain ⟨hx',hm⟩ := (hexact x).mp hx
    have hnested := (AuxLaw.nested_correct r).mp G.ground_nested
    exact ⟨hnested (G.indexNode n) (G.indexNode l) x hnl hx',hm⟩
  · rintro ⟨hx,hm⟩
    obtain ⟨y,rfl⟩ := (G.atNode_guard l x).mp hx
    have hy : y.val ∈ (G.stage n).hull :=
      (G.stage n).small_trace_complete a' htrace y.val hm
    exact (hexact (G.atNode l y)).mpr ⟨hy,hm⟩

theorem ground_enum_total : AuxValid r AuxLaw.enumTotal := by
  apply (AuxLaw.enumTotal_correct r).mpr
  intro s i hs hn hi
  obtain ⟨t,rfl⟩ := G.code_view hs
  obtain ⟨n,rfl⟩ := G.index_view hi
  obtain ⟨x,hx⟩ := G.enum_total t hn n
  exact ⟨G.labelNode x,G.enum_mem t n x hx,G.enum_nodes t n x hx⟩

theorem ground_enum_injective : AuxValid r AuxLaw.enumInjective := by
  apply (AuxLaw.enumInjective_correct r).mpr
  intro s i k x h₁ h₂
  obtain ⟨t,n,y,rfl,rfl,rfl,ht⟩ := G.enum_view h₁
  obtain ⟨t',l,y',hs,rfl,hx,ht'⟩ := G.enum_view h₂
  simp [codeNode,labelNode] at hs hx
  subst t'; subst y'
  exact congrArg G.indexNode (G.enum_inj t n l y ht ht')

theorem codeNode_at (i : I) (s : Set (G.Stage i)) (hs : s ∈ (G.reservoir i).R) :
    r 6 (G.indexNode i) (G.codeNode (G.code i s hs)) := ⟨s,hs,rfl⟩

def groundTableData (i k : I) (h : i < k) : StageTableData (G.Stage k) (G.Stage i) :=
  ⟨G.first k,G.first i,(G.b i k h).b⟩

theorem ground_table_test (i k : I) (h : i < k)
    (a : G.Stage k) (b : G.Stage i) :
    (∃ s, AuxAssign r (G.indexNode i) (G.indexNode k) (G.atNode k a) s ∧
      r 8 (G.atNode i b) s) ↔ b ∈ (G.b i k h).b a := by
  let s := G.codeNode (G.assignedCode i k h a)
  have ha : AuxAssign r (G.indexNode i) (G.indexNode k) (G.atNode k a) s :=
    (G.assign_nodes _ _ _ _).mpr ⟨h,a,rfl,rfl⟩
  have hh : r 8 (G.atNode i b) s ↔ b ∈ (G.b i k h).b a := G.labelSet_mem i _ b
  have hu := (AuxLaw.assignSingle_correct r).mp G.ground_assign_single
  constructor
  · rintro ⟨t,ht,hm⟩
    have he := hu _ _ _ _ _ ht ha
    exact hh.mp (he ▸ hm)
  · intro hb
    exact ⟨s,ha,hh.mpr hb⟩

def groundReading (i k : I) (h : i < k) (ρ : P → G.Node)
    (h0 : ρ 0 = G.indexNode i) (h1 : ρ 1 = G.indexNode k) :
    Reading (G.groundTableData i k h) r ρ where
  upper := G.atNode k
  lower := G.atNode i
  upper_inj := G.atNode_injective k
  lower_inj := G.atNode_injective i
  upper_guard := fun y => by rw [h1]; exact G.atNode_guard k y
  lower_guard := fun y => by rw [h0]; exact G.atNode_guard i y
  firstU := G.atNode_mem k
  firstL := G.atNode_mem i
  assigned := fun a b => by rw [h0,h1]; exact G.ground_table_test i k h a b

/-- The finite table law is true because the actual row constructor
inserted this exact mixed-table subset into the upper reservoir. -/
theorem ground_tableLaw : SchemaValid r tableLaw := by
  intro ρ w
  apply (tableLaw_correct r ρ w).mpr
  intro hord b hb
  obtain ⟨i,k,h0,h1,hik⟩ := G.order_view hord
  have hb' : r 5 (G.indexNode i) b := by simpa only [h0] using hb
  obtain ⟨d,hd⟩ := (G.atNode_guard i b).mp hb'
  let s := G.codeNode (G.tableCode i k hik)
  have hs : r 6 (G.indexNode k) s := G.codeNode_at k _ (G.tables i k hik)
  refine ⟨s,by simpa only [h1] using hs,?_⟩
  intro z hz
  have hz' : r 5 (G.indexNode k) z := by simpa only [h1] using hz
  obtain ⟨a,ha⟩ := (G.atNode_guard k z).mp hz'
  let R := G.groundReading i k hik ρ h0 h1
  have hdef : r 8 z s ↔ a ∈ (G.groundTableData i k hik).mixedTable := by
    rw [← ha]
    exact G.labelSet_mem k _ a
  refine hdef.trans (R.table_correct (put (put (put w 5 b) 0 s) 4 z) a d ?_ ?_).symm
  · simpa [put,R,groundReading] using ha.symm
  · simpa [put,R,groundReading] using hd.symm

theorem collectionLaws : ER.CollectionLaws r :=
  ⟨G.ground_nested,G.ground_ext_stage,G.ground_code_ext,G.ground_small_rep,
    G.ground_small_stable,G.ground_enum_total,G.ground_enum_injective⟩

theorem readoutLaws : ER.ReadoutLaws r :=
  ⟨G.collectionLaws,G.ground_nonempty_stage,G.ground_code_subset,G.ground_assign_total,
    G.ground_assign_single,G.ground_assign_injective,G.ground_assign_onto,
    G.ground_assign_reserved,G.ground_tableLaw⟩

end LargeArrayData
end MLEST.HUInfinity
