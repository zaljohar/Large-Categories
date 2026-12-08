import MLEST.Feferman.ModelAssembly
import MLEST.Feferman.Final

/-! Choice at the original two-level checkpoint. The selector is reflected
from the FULL reservoir structure into the existing elementary hull,
then transferred by the same auxiliary diagram and shift. -/
noncomputable section
namespace MLEST.Feferman
open MLEST.Reference MLEST.Reference.FinalExpanded MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
open FirstOrder FirstOrder.Language

inductive SelectorMode where
  | hull | stage

def SelectorMode.guard (mode : SelectorMode) (i : Nat) : MLEST.Formula P :=
  match mode with
  | .hull => memSlot 3 i i
  | .stage => memSlot 5 2 i

def SelectorMode.first : SelectorMode → Nat | .hull => 1 | .stage => 7
def SelectorMode.incidence : SelectorMode → Nat | .hull => 2 | .stage => 8

def labelAll (mode : SelectorMode) (i : Nat) (p : MLEST.Formula P) :=
  MLEST.Formula.all i (.impl (mode.guard i) p)
def labelEx (mode : SelectorMode) (i : Nat) (p : MLEST.Formula P) :=
  MLEST.Formula.ex i (.conj (mode.guard i) p)
def selSingleton (mode : SelectorMode) (a s : Nat) : MLEST.Formula P :=
  labelAll mode 12 (.iff (memSlot mode.first 12 s) (eqSlot 12 a))
def selDoubleton (mode : SelectorMode) (a b s : Nat) : MLEST.Formula P :=
  labelAll mode 12 (.iff (memSlot mode.first 12 s) (.disj (eqSlot 12 a) (eqSlot 12 b)))
def selPair (mode : SelectorMode) (a b z : Nat) : MLEST.Formula P :=
  labelEx mode 10 (labelEx mode 11 (.conj (selSingleton mode a 10)
    (.conj (selDoubleton mode a b 11) (selDoubleton mode 10 11 z))))
def selGraph (mode : SelectorMode) (R a b : Nat) : MLEST.Formula P :=
  labelEx mode 9 (.conj (selPair mode a b 9) (memSlot mode.incidence 9 R))

-- slots 0 and 1 are the two code parameters, slot 2 the stage;
-- every quantified label has its own slot.
def selBody (mode : SelectorMode) : MLEST.Formula P := .conj
  (labelAll mode 3 (.impl (memSlot mode.incidence 3 0)
    (.conj (memSlot mode.incidence 3 1) (labelEx mode 4 (labelEx mode 5 (selPair mode 4 5 3))))))
  (labelAll mode 4 (.impl (labelEx mode 5 (selGraph mode 1 4 5))
    (labelEx mode 5 (.conj (selGraph mode 0 4 5)
      (labelAll mode 6 (.impl (selGraph mode 0 4 6) (eqSlot 6 5)))))))

def readGuard (mode : SelectorMode) (M : Membership Y) (i y : Y) : Prop :=
  match mode with | .hull => M 3 y y | .stage => M 5 i y

private theorem label_all {f : X → Y} {G : Y → Prop} (hG : ∀ y, G y ↔ ∃ x, f x = y)
    (P : Y → Prop) : (∀ y, G y → P y) ↔ ∀ x, P (f x) := by
  constructor
  · intro h x; exact h _ ((hG _).mpr ⟨x,rfl⟩)
  · intro h y hy; obtain ⟨x,rfl⟩ := (hG _).mp hy; exact h x
private theorem label_ex {f : X → Y} {G : Y → Prop} (hG : ∀ y, G y ↔ ∃ x, f x = y)
    (P : Y → Prop) : (∃ y, G y ∧ P y) ↔ ∃ x, P (f x) := by
  constructor
  · rintro ⟨y,hy,hp⟩; obtain ⟨x,rfl⟩ := (hG _).mp hy; exact ⟨x,hp⟩
  · rintro ⟨x,hx⟩; exact ⟨f x,(hG _).mpr ⟨x,rfl⟩,hx⟩

set_option maxHeartbeats 1000000 in
theorem selBody_correct {X Y P : Type} (mode : SelectorMode) (m : Membership X)
    (M : Membership Y) (f : X → Y) (hf : Function.Injective f)
    (R S : Set X) (t : P → Y) (w : Nat → Y)
    (hG : ∀ y, readGuard mode M (w 2) y ↔ ∃ x, f x = y)
    (h1 : ∀ x y, M mode.first (f x) (f y) ↔ m 1 x y)
    (hR : ∀ x, M mode.incidence (f x) (w 1) ↔ x ∈ R)
    (hS : ∀ x, M mode.incidence (f x) (w 0) ↔ x ∈ S) :
    (mapFormula t (selBody mode)).eval M w ↔ IsSelector m R S := by
  cases mode <;>
    simp only [selBody,selGraph,selPair,selSingleton,selDoubleton,labelAll,labelEx,
      SelectorMode.guard,memSlot,eqSlot,mapFormula,mapTerm,MLEST.Formula.eval,
      MLEST.Term.eval,put,SelectorMode.first,SelectorMode.incidence,readGuard,Nat.reduceEqDiff, ↓reduceIte,eq_self,ite_true,ite_false] at hG h1 hR hS ⊢ <;>
    simp only [label_all hG,label_ex hG,h1,hR,hS,hf.eq_iff,IsSelector,SetBin,Pair1,
      Singleton1,Doubleton1,Rep,ExistsUnique]

-- Reflection into the actual elementary reservoir, with the old label
-- domain left intact. The candidate code is a unary free variable.
def hullSelector (r d : P) : MLEST.Formula P := .conj (.neg (memSlot 3 0 0))
  (.ex 1 (.conj (.eq (.var 1) (.par r))
    (.ex 2 (.conj (.eq (.var 2) (.par d)) (selBody .hull)))))

theorem hullSelector_correct {X P : Type} (m : Membership X) (t : P → ReservoirDomain X)
    (r d : P) (R : Set X) (hR : t r = .inr R) (y : ReservoirDomain X) :
    (mapFormula t (hullSelector r d)).sat (reservoirMembership (m 1)) y ↔
      ∃ S : Set X, y = .inr S ∧ IsSelector m R S := by
  classical
  have core (S : Set X) : (mapFormula t (selBody .hull)).eval (reservoirMembership (m 1))
      (put (put (fun _ => (Sum.inr S : ReservoirDomain X)) 1 (t r)) 2 (t d)) ↔ IsSelector m R S := by
    apply selBody_correct .hull m _ Sum.inl (fun _ _ h => Sum.inl.inj h) R S
    · intro z; cases z <;> simp [readGuard,reservoirMembership]
    · intro a b; rfl
    · intro a; simp [SelectorMode.incidence,put,hR,reservoirMembership]
    · intro a; simp [SelectorMode.incidence,put,reservoirMembership]
  cases y with
  | inl a => simp [hullSelector,memSlot,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put,reservoirMembership]
  | inr S =>
    simp only [hullSelector,memSlot,mapFormula,mapTerm,MLEST.Formula.sat,MLEST.Formula.eval,MLEST.Term.eval,put,Nat.reduceEqDiff, ↓reduceIte, eq_self, ite_true, ite_false,reservoirMembership,not_false_eq_true,true_and]
    constructor
    · rintro ⟨r',hr',d',hd',h⟩
      subst r'; subst d'
      exact ⟨S,rfl,(core S).mp h⟩
    · rintro ⟨S',e,h⟩
      have he := Sum.inr.inj e
      subst S'
      exact ⟨t r,rfl,t d,rfl,(core S).mpr h⟩

theorem ground_selector_closed (S : FiniteStage 1) (R : GroundReservoir S)
    (hH : IsGroundHull S R) : SelectorClosed S.m R.R := by
  classical
  intro s hs
  let Z := ReservoirDomain S.A
  let M := reservoirMembership (S.m 1)
  letI : L.Structure Z := structureOf M
  obtain ⟨H,hlabels,hR⟩ := hH
  let a := Classical.choice S.inhabited
  let d : ↥H := ⟨Sum.inl a,hlabels a⟩
  let r : ↥H := ⟨Sum.inr s,by rw [hR] at hs; exact hs⟩
  letI : Nonempty ↥H := ⟨d⟩
  let q : MLEST.Formula ↥H := hullSelector r d
  let f : L.ElementaryEmbedding ↥H Z := H.subtype
  obtain ⟨v,hv⟩ := full_selector S.m s
  have read (y : Z) : (mapFormula f q).sat (membershipOf Z) y ↔
      ∃ v : Set S.A, y = .inr v ∧ IsSelector S.m s v := by
    rw [membership_structure]
    exact hullSelector_correct S.m f r d s rfl y
  have hex : ∃ y, (mapFormula f q).sat (membershipOf Z) y := ⟨.inr v,(read _).mpr ⟨v,rfl,hv⟩⟩
  obtain ⟨y,hy⟩ := (elem_exists_sat f q).mp hex
  obtain ⟨v',he,hv'⟩ := (read (f y)).mp ((elem_sat f q y).mpr hy)
  refine ⟨v',?_,hv'⟩
  rw [hR]
  change (Sum.inr v' : Z) ∈ H
  rw [← he]
  exact y.property

-- One universal law for every stage and every reservoir code, not just
-- the named arithmetic codes.
def stageSelectorLaw : MLEST.Formula Empty := .all 2
  (.impl (memSlot 1 2 2) (.all 1 (.impl (memSlot 6 2 1)
    (.ex 0 (.conj (memSlot 6 2 0) (selBody .stage))))))

theorem stageSelectorLaw_low : stageSelectorLaw.belowLevel 9 := by
  simp [stageSelectorLaw,selBody,selGraph,selPair,selSingleton,selDoubleton,labelAll,labelEx,
    SelectorMode.guard,SelectorMode.first,SelectorMode.incidence,memSlot,eqSlot,MLEST.Formula.belowLevel]

theorem stageSelectorLaw_eval (M : Membership Y) (w : Nat → Y) :
    (mapFormula Empty.elim stageSelectorLaw).eval M w ↔
    ∀ i, M 1 i i → ∀ r, M 6 i r → ∃ s, M 6 i s ∧
      (mapFormula Empty.elim (selBody .stage : MLEST.Formula Empty)).eval M (put (put (put w 2 i) 1 r) 0 s) := by
  simp [stageSelectorLaw,memSlot,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put]

theorem ground_stageSelector (G : GroundArrayData) : SchemaValid G.auxiliaryMembership stageSelectorLaw := by
  intro t w
  have ht : t = Empty.elim := by funext x; exact x.elim
  rw [ht,stageSelectorLaw_eval]
  intro i hi r hr
  obtain ⟨k,hk⟩ := G.index_view hi
  have hr' : G.auxiliaryMembership 6 (G.indexNode k) r := by simpa only [hk] using hr
  obtain ⟨R,hR,he⟩ := G.codeNode_at_view k r hr'
  obtain ⟨S,hS,hsel⟩ := ground_selector_closed (groundStage G.seed k) (G.R k) (G.hulls k) R hR
  let s := G.codeNode (G.code k S hS)
  refine ⟨s,by simpa only [hk] using G.codeNode_at k S hS,?_⟩
  apply (selBody_correct .stage (groundStage G.seed k).m G.auxiliaryMembership
    (G.atNode k) (G.atNode_injective k) R S Empty.elim _ ?_ ?_ ?_ ?_).mpr hsel
  · intro y; simpa [readGuard,put,hk] using G.atNode_guard k y
  · intro x y; exact G.atNode_mem k x y
  · intro x; simp only [SelectorMode.incidence,put,if_pos rfl,if_neg (by decide : (1:Nat) ≠ 0),he]; exact G.codeNode_test k R hR x
  · intro x; simp [SelectorMode.incidence,put,s,G.codeNode_test]

theorem lower_selector_closed {G : GroundArrayData} (D : CountableStageDiagram G) (r : D.B)
    (hr : D.m 6 (D.c (-1)) r) : ∃ s, D.m 6 (D.c (-1)) s ∧
      IsSelector (D.first (-1)) {x : D.Lower | D.m 8 x.val r} {x : D.Lower | D.m 8 x.val s} := by
  let w : Nat → D.B := fun _ => D.c (-1)
  have h := (D.transfer_schema stageSelectorLaw 9 stageSelectorLaw_low).mp (ground_stageSelector G) Empty.elim w
  obtain ⟨s,hs,hbody⟩ := (stageSelectorLaw_eval D.m w).mp h _ (D.sort (-1)) r hr
  refine ⟨s,hs,?_⟩
  apply (selBody_correct .stage (D.first (-1)) D.m Subtype.val Subtype.val_injective
    _ _ Empty.elim _ ?_ ?_ ?_ ?_).mp hbody
  · intro y; simp only [readGuard,put,if_pos rfl,if_neg (by decide : (2:Nat) ≠ 0),if_neg (by decide : (2:Nat) ≠ 1)]
    exact ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨a,ha⟩ => ha ▸ a.property⟩
  · intro a b; simp [SelectorMode.first,CountableStageDiagram.first]
  · intro a; simp [SelectorMode.incidence,put]
  · intro a; simp [SelectorMode.incidence,put]

theorem frame_choice2 {G : GroundArrayData} (D : CountableStageDiagram G) : ChoiceAt D.frame.membership 2 := by
  intro R
  obtain ⟨s,hs,hsel⟩ := lower_selector_closed D (D.assigned R) (D.assigned_spec R).1
  obtain ⟨v,hv⟩ := D.reservoir_represented s hs
  have he : D.frame.b v = {x : D.Lower | D.m 8 x.val s} := by
    change D.assignedSet v = _
    simp [CountableStageDiagram.assignedSet,hv]
  have bin (g x y : D.Upper) : Bin D.frame.membership 2 g x y ↔ SetBin D.frame.firstB (D.frame.b g) (D.frame.j x) (D.frame.j y) :=
    D.frame.graph2_transport g x y
  change IsSelector D.frame.firstB (D.frame.b R) _ at hsel
  rw [← he] at hsel
  refine ⟨v,?_,?_⟩
  · intro z hz
    obtain ⟨hr,x,y,hp⟩ := hsel.1 (D.frame.j z) ((D.frame.mem2 z v).mp hz)
    obtain ⟨x',rfl⟩ := D.frame.j.surjective x
    obtain ⟨y',rfl⟩ := D.frame.j.surjective y
    exact ⟨(D.frame.mem2 z R).mpr hr,x',y',(D.frame.pair_transport x' y' z).mpr hp⟩
  · rintro x ⟨y,hy⟩
    obtain ⟨z,hz,hu⟩ := hsel.2 (D.frame.j x) ⟨D.frame.j y,(bin R x y).mp hy⟩
    obtain ⟨z',rfl⟩ := D.frame.j.surjective z
    exact ⟨z',(bin v x z').mpr hz,fun y' hy' => D.frame.j.injective (hu _ ((bin v x y').mp hy'))⟩

theorem two_level_exists_with_choice : ∃ (B : Type) (_ : Nonempty B) (_ : Countable B)
    (m : Membership B), TwoLevelTheory m ∧ ChoiceAt m 2 := by
  obtain ⟨G,N,hPA,hs⟩ := exists_ground_arrays_with_firstPA_seed
  have hZ (k : Nat) := ArithmeticReservoir.ground_hull_z2 (groundStage G.seed k)
    (G.R k) (G.hulls k) (stageNumerals G.seed N k) (hs k)
  obtain ⟨E⟩ := G.exists_named_stage_diagram (G.arithmeticNames N hs) (G.arithmeticNames_stage N hs)
  let D := E.diagram
  letI : Nonempty D.Upper := D.nonempty 0
  exact ⟨D.Upper,D.nonempty 0,D.stage_countable 0,D.frame.membership,
    ⟨D.frame_extensional.1,D.frame_atLevel2,D.frame_ind1,D.frame_first_finite_sets,
      D.frame_first_powers,D.frame_fixedComp,D.frame_hasCompositionTable,
      pa_of_laws D.frame_extensional.1 (frame_pa_valid D hPA),E.frame_hasZ2 hZ⟩,frame_choice2 D⟩

/-- Unconditional intended strengthened-model endpoint. This source must
be compiled and audited; it is not a verified theorem yet. -/
theorem unlimited_model_exists : ∃ (B : Type) (_ : Nonempty B) (m : Membership B), UnlimitedTheory m := by
  obtain ⟨B,hB,hC,m,H,HC⟩ := two_level_exists_with_choice
  letI : Nonempty B := hB
  letI : Countable B := hC
  exact unlimited_of_twoLevelChoice H HC

end MLEST.Feferman
