import MLEST.AuxiliaryStageLaws

/-! The reserved assignments are relations of the auxiliary language.
This module reifies their functionality, totality, injectivity,
surjectivity, and old-representative reservation. It then extracts a
ShiftFrame from the countable stage diagram. It does not yet prove
separation, the unrepresented self-member clause, or internal UC. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic

variable {A : Type}

/-- Exact four-place relation decoded from the tuple tests at 10. -/
def AuxAssign (m : Membership A) (i k a s : A) : Prop :=
  ∃ t, m 10 t t ∧ m 100 t i ∧ m 101 t k ∧ m 102 t a ∧ m 103 t s

namespace AuxLaw

-- The witness variable 8 is fresh for every call in this module.
def assign (i k a s : Nat) : MLEST.Formula Empty :=
  .ex 8 (.conj (atom 10 8 8) (.conj (atom 100 8 i)
    (.conj (atom 101 8 k) (.conj (atom 102 8 a) (atom 103 8 s)))))

def assignTotal : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.impl (atom 4 0 1) (.impl (atom 5 1 2)
    (.ex 3 (.conj (atom 6 0 3) (.conj (atom 3 3 3) (assign 0 1 2 3))))))))

def assignSingle : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.impl (assign 0 1 2 3)
    (.impl (assign 0 1 2 4) (equal 3 4)))))))

def assignInjective : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.impl (assign 0 1 2 4)
    (.impl (assign 0 1 3 4) (equal 2 3)))))))

def assignOnto : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.impl (atom 4 0 1) (.impl (atom 6 0 2)
    (.ex 3 (.conj (atom 5 1 3) (assign 0 1 3 2)))))))

def assignReserved : MLEST.Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.impl (atom 5 0 2)
    (.impl (assign 0 1 2 3) (.all 4 (.iff (atom 8 4 3)
      (.conj (atom 5 0 4) (atom 7 4 2)))))))))

theorem assignTotal_low : assignTotal.belowLevel 104 := by
  simp [assignTotal,assign,atom,MLEST.Formula.belowLevel]
theorem assignSingle_low : assignSingle.belowLevel 104 := by
  simp [assignSingle,assign,atom,equal,MLEST.Formula.belowLevel]
theorem assignInjective_low : assignInjective.belowLevel 104 := by
  simp [assignInjective,assign,atom,equal,MLEST.Formula.belowLevel]
theorem assignOnto_low : assignOnto.belowLevel 104 := by
  simp [assignOnto,assign,atom,MLEST.Formula.belowLevel]
theorem assignReserved_low : assignReserved.belowLevel 104 := by
  simp [assignReserved,assign,atom,MLEST.Formula.belowLevel]

variable (m : Membership A) [Nonempty A]

theorem assignTotal_correct : AuxValid m assignTotal ↔
    ∀ i k a, m 4 i k → m 5 k a → ∃ s, m 6 i s ∧ m 3 s s ∧ AuxAssign m i k a s := by
  constructor
  · intro h
    simpa [assignTotal,assign,atom,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [assignTotal,assign,atom,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem assignSingle_correct : AuxValid m assignSingle ↔
    ∀ i k a s t, AuxAssign m i k a s → AuxAssign m i k a t → s = t := by
  constructor
  · intro h
    simpa [assignSingle,assign,atom,equal,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [assignSingle,assign,atom,equal,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem assignInjective_correct : AuxValid m assignInjective ↔
    ∀ i k a b s, AuxAssign m i k a s → AuxAssign m i k b s → a = b := by
  constructor
  · intro h
    simpa [assignInjective,assign,atom,equal,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [assignInjective,assign,atom,equal,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem assignOnto_correct : AuxValid m assignOnto ↔
    ∀ i k s, m 4 i k → m 6 i s → ∃ a, m 5 k a ∧ AuxAssign m i k a s := by
  constructor
  · intro h
    simpa [assignOnto,assign,atom,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [assignOnto,assign,atom,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

theorem assignReserved_correct : AuxValid m assignReserved ↔
    ∀ i k a s, m 5 i a → AuxAssign m i k a s →
      ∀ x, m 8 x s ↔ m 5 i x ∧ m 7 x a := by
  constructor
  · intro h
    simpa [assignReserved,assign,atom,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [assignReserved,assign,atom,AuxAssign,mapFormula,mapTerm,MLEST.Formula.sat,
      MLEST.Formula.eval,MLEST.Term.eval,put] using h

end AuxLaw

namespace GroundArrayData
variable (G : GroundArrayData)
local notation "r" => G.auxiliaryMembership

set_option maxHeartbeats 1000000 in
/-- The positive tag 10 can only be true of an exact four-atom tuple. -/
theorem assign_tag_view {t : G.Node} (ht : r 10 t t) :
    ∃ (i k : Nat) (a : G.Labels) (s : G.Code),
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
    ∃ (n l : Nat) (x : G.Labels) (t : G.Code),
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

theorem assign_nodes (i k : Nat) (a : G.Labels) (s : G.Code) :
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

theorem assigned_at (k : Nat) (i : Fin k) (a : (groundStage G.seed k).A) :
    G.hasCodeAt i.val (G.assignedCode k i a) := by
  refine ⟨(G.b k i).b a,?_,rfl⟩
  exact Set.range_subset_iff.mp (le_of_eq (G.b k i).range_eq) a

theorem ground_assign_total : AuxValid r AuxLaw.assignTotal := by
  apply (AuxLaw.assignTotal_correct r).mpr
  intro i k a hik ha
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨k,x,hk,rfl⟩ := G.stage_view ha
  have he : l = k := G.indexNode_inj hk
  subst k
  let s := G.assignedCode l ⟨n,hnl⟩ x
  refine ⟨G.codeNode s,G.assigned_at l ⟨n,hnl⟩ x,True.intro,?_⟩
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
  have he := groundLabel_injective G.seed l (has.trans hat.symm)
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
  have he : ax = ay := G.assigned_injective l ⟨n,h⟩ (hx.trans hy.symm)
  exact congrArg G.labelNode (hax.symm.trans ((congrArg (groundLabel G.seed l) he).trans hay))

theorem ground_assign_onto : AuxValid r AuxLaw.assignOnto := by
  apply (AuxLaw.assignOnto_correct r).mpr
  intro i k s hik hs
  obtain ⟨n,l,rfl,rfl,hnl⟩ := G.order_view hik
  obtain ⟨k,t,hk,rfl,ht⟩ := G.reservoir_view hs
  have he : n = k := G.indexNode_inj hk
  subst k
  obtain ⟨a,ha⟩ := G.assigned_surjective l ⟨n,hnl⟩ t ht
  exact ⟨G.labelNode (groundLabel G.seed l a),⟨a,rfl⟩,
    (G.assign_nodes _ _ _ _).mpr ⟨hnl,a,rfl,ha⟩⟩

theorem firstExtension_incidence (i : Nat) (a : (groundStage G.seed i).A) (x : G.Node) :
    r 8 x (G.codeNode (G.firstExtension i a)) ↔
      r 5 (G.indexNode i) x ∧ r 7 x (G.labelNode (groundLabel G.seed i a)) := by
  constructor
  · intro hx
    obtain ⟨y,rfl,hy⟩ := G.incident_view hx
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨⟨z,rfl⟩,(labelledFirst_correct G.seed i z a).mpr hz⟩
  · rintro ⟨hs,hm⟩
    obtain ⟨k,z,hk,rfl⟩ := G.stage_view hs
    have he : i = k := G.indexNode_inj hk
    subst k
    exact ⟨z,(labelledFirst_correct G.seed i z a).mp hm,rfl⟩

theorem ground_assign_reserved : AuxValid r AuxLaw.assignReserved := by
  apply (AuxLaw.assignReserved_correct r).mpr
  intro i k a s ha h x
  obtain ⟨n,l,y,t,rfl,rfl,rfl,rfl,ht⟩ := G.assign_view h
  obtain ⟨i,a',hi,ha'⟩ := G.stage_view ha
  have he : n = i := G.indexNode_inj hi
  subst i
  simp [labelNode] at ha'
  obtain ⟨hnl,b,hb,ht'⟩ := ht
  have he' : b = (pathBetween G.seed n l hnl).copy.f a' :=
    groundLabel_injective G.seed l (hb.trans (ha'.trans (groundLabel_between G.seed n l hnl a').symm))
  subst b
  rw [G.assigned_reserved] at ht'
  subst t; subst y
  exact G.firstExtension_incidence n a' x

end GroundArrayData

namespace CountableStageDiagram
variable {G : GroundArrayData} (D : CountableStageDiagram G)

abbrev Upper := D.Stage 0
abbrev Lower := D.Stage (-1)

/-- For each upper-stage element choose its unique reservoir code. -/
theorem has_assigned (a : D.Upper) :
    ∃ s, D.m 6 (D.c (-1)) s ∧ D.m 3 s s ∧ AuxAssign D.m (D.c (-1)) (D.c 0) a.val s := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.assignTotal_correct D.m).mp
    ((D.transfer _ _ AuxLaw.assignTotal_low).mp G.ground_assign_total)
  exact h _ _ _ (D.ordered (-1) 0 (by decide)) a.property

noncomputable def assigned (a : D.Upper) : D.B := Classical.choose (D.has_assigned a)

theorem assigned_spec (a : D.Upper) : D.m 6 (D.c (-1)) (D.assigned a) ∧
    D.m 3 (D.assigned a) (D.assigned a) ∧
    AuxAssign D.m (D.c (-1)) (D.c 0) a.val (D.assigned a) :=
  Classical.choose_spec (D.has_assigned a)

def assignedSet (a : D.Upper) : Set D.Lower := {x | D.m 8 x.val (D.assigned a)}

theorem assignedSet_injective : Function.Injective D.assignedSet := by
  letI : Nonempty D.B := D.inhabited
  intro a b he
  have hcode : D.assigned a = D.assigned b := by
    apply D.code_ext _ _ (D.assigned_spec a).2.1 (D.assigned_spec b).2.1
    intro x
    constructor
    · intro hx
      have hstage := D.code_subset _ _ _ (D.assigned_spec a).1 hx
      have hm : (⟨x,hstage⟩ : D.Lower) ∈ D.assignedSet a := hx
      rw [he] at hm
      exact hm
    · intro hx
      have hstage := D.code_subset _ _ _ (D.assigned_spec b).1 hx
      have hm : (⟨x,hstage⟩ : D.Lower) ∈ D.assignedSet b := hx
      rw [← he] at hm
      exact hm
  have h := (AuxLaw.assignInjective_correct D.m).mp
    ((D.transfer _ _ AuxLaw.assignInjective_low).mp G.ground_assign_injective)
  apply Subtype.ext
  exact h _ _ _ _ _ (D.assigned_spec a).2.2 (hcode.symm ▸ (D.assigned_spec b).2.2)

theorem reservoir_represented (s : D.B) (hs : D.m 6 (D.c (-1)) s) :
    ∃ a : D.Upper, D.assigned a = s := by
  letI : Nonempty D.B := D.inhabited
  have h := (AuxLaw.assignOnto_correct D.m).mp
    ((D.transfer _ _ AuxLaw.assignOnto_low).mp G.ground_assign_onto)
  have hsingle := (AuxLaw.assignSingle_correct D.m).mp
    ((D.transfer _ _ AuxLaw.assignSingle_low).mp G.ground_assign_single)
  obtain ⟨x,hx,hxs⟩ := h _ _ _ (D.ordered (-1) 0 (by decide)) hs
  let a : D.Upper := ⟨x,hx⟩
  exact ⟨a,hsingle _ _ _ _ _ (D.assigned_spec a).2.2 hxs⟩

/-- The concrete extracted ShiftFrame. No abstract existence of its
bijection or reserved assignment is assumed. Remaining axioms still need
the separation, reservation, UC, arithmetic and table transfers. -/
noncomputable def frame : ShiftFrame D.Upper D.Lower where
  firstA := D.first 0
  firstB := D.first (-1)
  j := D.stageShift 0
  inc := D.inc (-1) 0 (by decide)
  b := D.assignedSet
  bInj := D.assignedSet_injective
  transport := D.first_transport 0
  reserved := by
    letI : Nonempty D.B := D.inhabited
    intro a
    let b := D.inc (-1) 0 (by decide) a
    have h := (AuxLaw.assignReserved_correct D.m).mp
      ((D.transfer _ _ AuxLaw.assignReserved_low).mp G.ground_assign_reserved)
    ext x
    change D.m 8 x.val (D.assigned b) ↔ (1 = 1 ∧ D.m 7 x.val a.val)
    exact (h _ _ _ _ a.property (D.assigned_spec b).2.2 x.val).trans
      ⟨fun hx => ⟨rfl,hx.2⟩,fun hx => ⟨x.property,hx.2⟩⟩

/-- Frame existence and first/second extensionality now follow from the
concrete array construction, conditional only on the upstream proofs
actually compiling. This is NOT the complete two-level endpoint. -/
theorem frame_extensional : Ext D.frame.membership 1 ∧ Ext D.frame.membership 2 := by
  refine ⟨?_,D.frame.ext2⟩
  intro a b h
  apply D.first_ext 0
  intro x
  exact (D.frame.mem1 x a).symm.trans ((h x).trans (D.frame.mem1 x b))

end CountableStageDiagram

/-- No extra mathematical hypothesis is present in the structural frame
existence statement. It does not assert comprehension or uniformity. -/
theorem exists_countable_extensional_frame :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ Ext F.membership 2 := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,
    D.stage_countable (-1),D.frame,D.frame_extensional⟩

end MLEST.Reference
