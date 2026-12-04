import MLEST.AuxiliarySeparation
import MLEST.NamedPreservation

/-! Adjacent conditional uniformity, via two universally quantified
first-language reservation laws. The ground matching witnesses are used
only in the unrepresented case. The represented case uses elementary
inclusion and the uniqueness of the old representative. This is source
awaiting elaboration, not verification evidence. -/
noncomputable section
namespace MLEST.Reference
open MLEST.CompositionArithmetic

namespace StageQuery
variable {P X Y : Type}

/-- A first-language query ignores the independent code inputs. -/
theorem eval_first (m : Membership X) (t : P → X) (s : P → Set X)
    (p : MLEST.Formula P) (hp : p.belowLevel 2) (v : Nat → X) :
    eval m t s v p ↔ (mapFormula t p).eval m v := by
  have ht (a : MLEST.Term P) (v : Nat → X) :
      evalTerm t v a = (mapTerm t a).eval v := by cases a <;> rfl
  induction p generalizing v with
  | eq a b => simp only [eval,mapFormula,MLEST.Formula.eval,ht]
  | mem n a b =>
    have hn : n = 1 := by change 1 ≤ n ∧ n < 2 at hp; omega
    subst n
    simp only [eval,ite_true,mapFormula,MLEST.Formula.eval,ht]
  | neg p ih => exact not_congr (ih hp v)
  | conj p q ihp ihq => exact and_congr (ihp hp.1 v) (ihq hp.2 v)
  | disj p q ihp ihq => exact or_congr (ihp hp.1 v) (ihq hp.2 v)
  | impl p q ihp ihq => exact imp_congr (ihp hp.1 v) (ihq hp.2 v)
  | iff p q ihp ihq => exact iff_congr (ihp hp.1 v) (ihq hp.2 v)
  | all i p ih => exact forall_congr' (fun a => ih hp (put v i a))
  | ex i p ih => exact exists_congr (fun a => ih hp (put v i a))

/-- Two independently named stages and a common parameter tuple. -/
abbrev PairParams (P : Type) := Bool ⊕ P

def stageParam (b : Bool) : MLEST.Term (PairParams P) := .par (.inl b)
def objectParam (p : P) : MLEST.Term (PairParams P) := .par (.inr p)
def stageMap (b : Bool) : Params P → PairParams P
  | none => .inl b
  | some (.inl p) | some (.inr p) => .inr p

def atStage (b : Bool) (p : MLEST.Formula P) : MLEST.Formula (PairParams P) :=
  mapFormula (stageMap b) (compile .stage p (fun _ => 0))

theorem atStage_low (b : Bool) (p : MLEST.Formula P) : (atStage b p).belowLevel 104 := by
  apply (map_below _ _ _).mpr
  exact below_mono (by decide : 9 ≤ 104) _ (compile_low .stage p _)

/-- Capture-safe unary satisfaction at the named stage. Both labels and
codes may be valued at the same parameter here because p is first-language. -/
theorem atStage_correct (b : Bool) (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (m : Membership X) (M : Membership Y) (f : X → Y) (hf : Function.Injective f)
    (t : P → X) (ρ : PairParams P → Y) (ht : ∀ a, ρ (.inr a) = f (t a))
    (hg : ∀ y, M 5 (ρ (.inl b)) y ↔ ∃ x, f x = y)
    (hm : ∀ x y, M 7 (f x) (f y) ↔ m 1 x y)
    (w : Nat → Y) (x : X) (hw : w 0 = f x) :
    (mapFormula ρ (atStage b p)).eval M w ↔ (mapFormula t p).sat m x := by
  let s : P → Set X := fun a => {x | M 8 (f x) (ρ (.inr a))}
  unfold atStage
  rw [map_comp]
  exact (unary_correct .stage m M f hf t s (ρ ∘ stageMap b) ht hg hm
    (fun _ _ => Iff.rfl) p (firstFormula_fixed hp) w x hw).trans
      (eval_first m t s p hp (fun _ => x))

def labelGuards (l : List P) : MLEST.Formula (PairParams P) :=
  match l with
  | [] => .eq (stageParam false) (stageParam false)
  | a :: l => .conj (.mem 5 (stageParam false) (objectParam a)) (labelGuards l)

theorem labelGuards_low (l : List P) : (labelGuards l).belowLevel 104 := by
  induction l <;> simp [labelGuards,MLEST.Formula.belowLevel, *]

theorem labelGuards_correct (M : Membership Y) (ρ : PairParams P → Y)
    (w : Nat → Y) (l : List P) :
    (mapFormula ρ (labelGuards l)).eval M w ↔
    ∀ a ∈ l, M 5 (ρ (.inl false)) (ρ (.inr a)) := by
  induction l with
  | nil => simp [labelGuards,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval]
  | cons a l ih =>
    simp only [labelGuards,stageParam,objectParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,ih]
    constructor
    · rintro ⟨ha,hl⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hl b hb
    · intro h
      exact ⟨h _ List.mem_cons_self,fun b hb => h _ (List.mem_cons.mpr (Or.inr hb))⟩

/-- Query truth for a specified auxiliary argument. -/
def Read (M : Membership Y) (ρ : PairParams P → Y) (w : Nat → Y)
    (b : Bool) (p : MLEST.Formula P) (x : Y) : Prop :=
  (mapFormula ρ (atStage b p)).eval M (put w 0 x)

def allAt (b : Bool) (p : MLEST.Formula P) : MLEST.Formula (PairParams P) :=
  .all 0 (.impl (.mem 5 (stageParam b) (.var 0)) (atStage b p))

def allUpLaw (p : MLEST.Formula P) (l : List P) : MLEST.Formula (PairParams P) :=
  .impl (.mem 4 (stageParam false) (stageParam true))
    (.impl (labelGuards l) (.impl (allAt false p) (allAt true p)))

def repAt (p : MLEST.Formula P) (rel q : Nat) : MLEST.Formula (PairParams P) :=
  .all 0 (.impl (.mem 5 (stageParam false) (.var 0))
    (.iff (.mem rel (.var 0) (.var q)) (atStage false p)))

def unrepresented (p : MLEST.Formula P) : MLEST.Formula (PairParams P) :=
  .neg (.ex 2 (.conj (.mem 5 (stageParam false) (.var 2)) (repAt p 7 2)))

/-- Assignment relation on free slots 0 (label) and 1 (code); local tuple
witness slot 8 is scoped only over this atomic subformula. -/
def assignedAt : MLEST.Formula (PairParams P) :=
  .ex 8 (.conj (.mem 10 (.var 8) (.var 8))
    (.conj (.mem 100 (.var 8) (stageParam false))
      (.conj (.mem 101 (.var 8) (stageParam true))
        (.conj (.mem 102 (.var 8) (.var 0)) (.mem 103 (.var 8) (.var 1))))))

def matchingLaw (p : MLEST.Formula P) (l : List P) : MLEST.Formula (PairParams P) :=
  .impl (.mem 4 (stageParam false) (stageParam true))
    (.impl (labelGuards l) (.impl (.mem 5 (stageParam true) (.var 0))
      (.impl assignedAt (.impl (repAt p 8 1)
        (.impl (unrepresented p) (atStage true p))))))

theorem allUpLaw_low (p : MLEST.Formula P) (l : List P) : (allUpLaw p l).belowLevel 104 := by
  simp [allUpLaw,allAt,MLEST.Formula.belowLevel,labelGuards_low,atStage_low]

theorem matchingLaw_low (p : MLEST.Formula P) (l : List P) : (matchingLaw p l).belowLevel 104 := by
  simp [matchingLaw,assignedAt,repAt,unrepresented,MLEST.Formula.belowLevel,
    labelGuards_low,atStage_low]

end StageQuery

namespace GroundArrayData
open StageQuery
variable (G : GroundArrayData) {P : Type}
local notation "r" => G.auxiliaryMembership

/-- Read a lower-stage query and its elementary lift in the same valuation. -/
theorem ground_read_pair (i k : Nat) (hik : i < k) (p : MLEST.Formula P)
    (hp : p.belowLevel 2) (ρ : PairParams P → G.Node)
    (hi : ρ (.inl false) = G.indexNode i) (hk : ρ (.inl true) = G.indexNode k)
    (t : P → (groundStage G.seed i).A) (ht : ∀ a, G.atNode i (t a) = ρ (.inr a)) :
    (∀ w x, Read r ρ w false p (G.atNode i x) ↔
      (mapFormula t p).sat (groundStage G.seed i).m x) ∧
    (∀ w x, Read r ρ w true p (G.atNode k x) ↔
      (mapFormula ((pathBetween G.seed i k hik).copy.f ∘ t) p).sat (groundStage G.seed k).m x) := by
  constructor
  · intro w x
    exact atStage_correct false p hp _ r (G.atNode i) (G.atNode_injective i) t ρ
      (fun a => (ht a).symm) (fun y => by rw [hi]; exact G.atNode_guard i y)
      (G.atNode_mem i) (put w 0 _) x (by simp [put])
  · intro w x
    exact atStage_correct true p hp _ r (G.atNode k) (G.atNode_injective k)
      ((pathBetween G.seed i k hik).copy.f ∘ t) ρ
      (fun a => (ht a).symm.trans (G.atNode_between i k hik (t a)).symm)
      (fun y => by rw [hk]; exact G.atNode_guard k y)
      (G.atNode_mem k) (put w 0 _) x (by simp [put])

/-- Ground law for elementary inclusion, including all literal parameters. -/
theorem ground_allUpLaw (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (l : List P) (hl : ∀ a : P, a ∈ l) : SchemaValid r (allUpLaw p l) := by
  classical
  intro ρ w
  simp only [allUpLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval]
  intro horder hg hall x hx
  obtain ⟨i,k,hi,hk,hik⟩ := G.order_view horder
  have hlabels := (labelGuards_correct r ρ w l).mp hg
  have ht : ∀ a : P, ∃ x, G.atNode i x = ρ (.inr a) := by
    intro a; apply (G.atNode_guard i _).mp
    rw [← hi]; exact hlabels a (hl a)
  choose t ht using ht
  have H := G.ground_read_pair i k hik p hp ρ hi hk t ht
  have hsmall : ∀ a, (mapFormula t p).sat (groundStage G.seed i).m a := by
    intro a
    apply (H.1 w a).mp
    apply hall
    rw [hi]; exact G.atNode_stage i a
  have hbig := (pathBetween G.seed i k hik).copy.all (mapFormula t p)
    ((map_below _ _ _).mpr hp) hsmall
  rw [hk] at hx
  obtain ⟨a,rfl⟩ := G.atNode_view hx
  apply (H.2 w a).mpr
  simpa only [map_comp] using hbig a

/-- Ground matching: the assigned set is an old definable class with no
old representative. The actual reserved matching supplies a witness for
its lifted definition, not merely a witness for a chosen defining formula. -/
theorem ground_matchingLaw (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (l : List P) (hl : ∀ a : P, a ∈ l) : SchemaValid r (matchingLaw p l) := by
  classical
  intro ρ w
  simp only [matchingLaw,MLEST.Formula.eval,mapFormula,mapTerm,MLEST.Term.eval,stageParam]
  intro horder hg ha hassign hrep hnone
  have hass : AuxAssign r (ρ (.inl false)) (ρ (.inl true)) (w 0) (w 1) := by
    simpa [assignedAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,AuxAssign] using hassign
  obtain ⟨i,k,hi,hk,hik⟩ := G.order_view horder
  have hlabels := (labelGuards_correct r ρ w l).mp hg
  have ht : ∀ a : P, ∃ x, G.atNode i x = ρ (.inr a) := by
    intro a; apply (G.atNode_guard i _).mp
    rw [← hi]; exact hlabels a (hl a)
  choose t ht using ht
  have H := G.ground_read_pair i k hik p hp ρ hi hk t ht
  have ha' : r 5 (G.indexNode k) (w 0) := by rw [← hk]; exact ha
  obtain ⟨a,hea⟩ := G.atNode_view ha'
  let j : Fin k := ⟨i,hik⟩
  let s := (G.b k j).b a
  have hs : s ∈ (G.R i).R := by
    rw [← (G.b k j).range_eq]; exact ⟨a,rfl⟩
  have hcode : w 1 = G.codeNode (G.assignedCode k j a) := by
    apply (AuxLaw.assignSingle_correct r).mp G.ground_assign_single
      (G.indexNode i) (G.indexNode k) (G.atNode k a)
    · simpa only [hi,hk,hea] using hass
    · exact (G.assign_nodes _ _ _ _).mpr ⟨hik,a,rfl,rfl⟩
  have hrep' : ∀ x, r 5 (ρ (.inl false)) x → (r 8 x (w 1) ↔ Read r ρ w false p x) := by
    simpa [repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using hrep
  have hnone' : ¬ ∃ q, r 5 (ρ (.inl false)) q ∧
      ∀ x, r 5 (ρ (.inl false)) x → (r 7 x q ↔ Read r ρ (put w 2 q) false p x) := by
    simpa [unrepresented,repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using hnone
  have hdef : ∀ x, (mapFormula t p).sat (groundStage G.seed i).m x ↔ x ∈ s := by
    intro x
    have hh : r 8 (G.atNode i x) (w 1) ↔ Read r ρ w false p (G.atNode i x) := by
      exact hrep' _ (by rw [hi]; exact G.atNode_stage i x)
    rw [hcode] at hh
    exact (H.1 w x).symm.trans (hh.symm.trans (G.codeNode_test i s hs x))
  have hnr : ∀ q, oldMap (groundStage G.seed i).m 2 q ≠ s := by
    intro q heq
    apply hnone'
    refine ⟨G.atNode i q,?_,?_⟩
    · rw [hi]; exact G.atNode_stage i q
    · intro x hx
      have hx' : r 5 (G.indexNode i) x := by simpa [stageParam,mapTerm,MLEST.Term.eval,put,hi] using hx
      obtain ⟨y,rfl⟩ := G.atNode_view hx'
      have hq : (groundStage G.seed i).m 1 y q ↔ y ∈ s := by
        change y ∈ oldMap (groundStage G.seed i).m 2 q ↔ y ∈ s
        rw [heq]
      have hr := (G.atNode_mem i y q).trans (hq.trans ((hdef y).symm.trans (H.1 (put w 2 (G.atNode i q)) y).symm))
      exact hr
  have hp' : (mapFormula t p).belowLevel 2 := (map_below _ _ _).mpr hp
  have hsat := (G.b k j).protected_ok a ⟨mapFormula t p,hp',hdef⟩ hnr
    (mapFormula t p) hp' hdef
  have htruth := (H.2 w a).mpr (by simpa only [map_comp] using hsat)
  simpa only [Read,← hea,show put w 0 (w 0) = w from by funext n; by_cases h : n = 0 <;> simp [put,h]] using htruth

end GroundArrayData

namespace CountableStageDiagram
open StageQuery
variable {G : GroundArrayData} (D : CountableStageDiagram G)

/-- Named common parameters, with literal inclusion into the upper stage. -/
def pairVal {P : Type} (t : P → D.Lower) : PairParams P → D.B
  | .inl false => D.c (-1)
  | .inl true => D.c 0
  | .inr a => (t a).val

theorem frame_read_pair {P : Type} (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (t : P → D.Lower) :
    (∀ w (x : D.Lower), Read D.m (D.pairVal t) w false p x.val ↔ (mapFormula t p).sat (D.first (-1)) x) ∧
    (∀ w (x : D.Upper), Read D.m (D.pairVal t) w true p x.val ↔
      (mapFormula (D.frame.inc ∘ t) p).sat (D.first 0) x) := by
  constructor
  · intro w x
    exact atStage_correct false p hp _ D.m Subtype.val Subtype.val_injective t (D.pairVal t)
      (fun _ => rfl) (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩)
      (fun _ _ => by simp [first]) (put w 0 x.val) x (by simp [put])
  · intro w x
    exact atStage_correct true p hp _ D.m Subtype.val Subtype.val_injective (D.frame.inc ∘ t) (D.pairVal t)
      (fun _ => rfl) (fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩)
      (fun _ _ => by simp [first]) (put w 0 x.val) x (by simp [put])

theorem pairVal_guards {P : Type} (t : P → D.Lower) (l : List P) (w : Nat → D.B) :
    (mapFormula (D.pairVal t) (labelGuards l)).eval D.m w :=
  (labelGuards_correct _ _ _ _).mpr (fun a _ => (t a).property)

/-- Transfer of elementary inclusion for all first-language unary formulas,
not just powerset and universal-set predicates. -/
theorem stage_all_up_finite {P : Type} [Fintype P] (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (t : P → D.Lower) (h : ∀ x, (mapFormula t p).sat (D.first (-1)) x) :
    ∀ x, (mapFormula (D.frame.inc ∘ t) p).sat (D.first 0) x := by
  classical
  let l : List P := Finset.univ.toList
  let w : Nat → D.B := fun _ => D.c 0
  let ρ := D.pairVal t
  have H := (D.transfer_schema (allUpLaw p l) 104 (allUpLaw_low p l)).mp
    (G.ground_allUpLaw p hp l (fun a => by simp [l])) ρ w
  simp only [allUpLaw,allAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval] at H
  have R := D.frame_read_pair p hp t
  intro x
  apply (R.2 w x).mp
  apply H (D.ordered (-1) 0 (by decide)) (D.pairVal_guards t l w)
  · intro y hy
    exact (R.1 w ⟨y,hy⟩).mpr (h ⟨y,hy⟩)
  · exact x.property

theorem stage_all_up (p : MLEST.Formula D.Lower) (hp : p.belowLevel 2)
    (h : ∀ x, p.sat (D.first (-1)) x) :
    ∀ x, (mapFormula D.frame.inc p).sat (D.first 0) x := by
  letI : Nonempty D.Lower := D.nonempty (-1)
  obtain ⟨P,hP,q,t,ht,_⟩ := finite_recode p (firstFormula_fixed hp)
  letI : Fintype P := hP
  have hq : q.belowLevel 2 := (map_below t q 2).mp (by rw [ht]; exact hp)
  have hsmall : ∀ x, (mapFormula t q).sat (D.first (-1)) x := by rw [ht]; exact h
  rw [← ht,map_comp]
  exact D.stage_all_up_finite q hq t hsmall

/-- Transfer of the protected/unrepresented assignment clause. -/
theorem stage_match_finite {P : Type} [Fintype P] (p : MLEST.Formula P) (hp : p.belowLevel 2)
    (t : P → D.Lower) (a : D.Upper)
    (hrep : ∀ x : D.Lower, x ∈ D.frame.b a ↔ (mapFormula t p).sat (D.first (-1)) x)
    (hnone : ¬ ∃ q : D.Lower, ∀ x, D.first (-1) 1 x q ↔ (mapFormula t p).sat (D.first (-1)) x) :
    (mapFormula (D.frame.inc ∘ t) p).sat (D.first 0) a := by
  classical
  let l : List P := Finset.univ.toList
  let w : Nat → D.B := put (fun _ => a.val) 1 (D.assigned a)
  let ρ := D.pairVal t
  have H := (D.transfer_schema (matchingLaw p l) 104 (matchingLaw_low p l)).mp
    (G.ground_matchingLaw p hp l (fun a => by simp [l])) ρ w
  simp only [matchingLaw,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval] at H
  have R := D.frame_read_pair p hp t
  have ha : D.m 5 (ρ (.inl true)) (w 0) := by simpa [ρ,pairVal,w,put] using a.property
  have hass : (mapFormula ρ (assignedAt : MLEST.Formula (PairParams P))).eval D.m w := by
    have hh := (D.assigned_spec a).2.2
    simpa [assignedAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,
      ρ,pairVal,w,put,AuxAssign] using hh
  have hrep' : (mapFormula ρ (repAt p 8 1)).eval D.m w := by
    have h : ∀ x, D.m 5 (ρ (.inl false)) x → (D.m 8 x (w 1) ↔ Read D.m ρ w false p x) := by
      intro x hx
      let y : D.Lower := ⟨x,hx⟩
      have hh := (hrep y).trans (R.1 w y).symm
      change D.m 8 y.val (D.assigned a) ↔ Read D.m ρ w false p y.val at hh
      simpa [w,put,y] using hh
    simpa [repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using h
  have hnone' : (mapFormula ρ (unrepresented p)).eval D.m w := by
    have h : ¬ ∃ q, D.m 5 (ρ (.inl false)) q ∧ ∀ x, D.m 5 (ρ (.inl false)) x →
        (D.m 7 x q ↔ Read D.m ρ (put w 2 q) false p x) := by
      rintro ⟨q,hq,h⟩
      apply hnone
      refine ⟨⟨q,hq⟩,fun x => ?_⟩
      have hh := (h x.val x.property).trans (R.1 (put w 2 q) x)
      simpa [first] using hh
    simpa [unrepresented,repAt,stageParam,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,put,Read] using h
  have ht := H (D.ordered (-1) 0 (by decide)) (D.pairVal_guards t l w) ha hass hrep' hnone'
  apply (R.2 w a).mp
  have hw : put w 0 a.val = w := by funext n; by_cases h : n = 0 <;> simp [w,put,h]
  simpa only [Read,hw] using ht

theorem stage_match (p : MLEST.Formula D.Lower) (hp : p.belowLevel 2) (a : D.Upper)
    (hrep : ∀ x : D.Lower, x ∈ D.frame.b a ↔ p.sat (D.first (-1)) x)
    (hnone : ¬ ∃ q : D.Lower, ∀ x, D.first (-1) 1 x q ↔ p.sat (D.first (-1)) x) :
    (mapFormula D.frame.inc p).sat (D.first 0) a := by
  letI : Nonempty D.Lower := D.nonempty (-1)
  obtain ⟨P,hP,q,t,ht,_⟩ := finite_recode p (firstFormula_fixed hp)
  letI : Fintype P := hP
  have hq : q.belowLevel 2 := (map_below t q 2).mp (by rw [ht]; exact hp)
  rw [← ht,map_comp]
  exact D.stage_match_finite q hq t a (by simpa only [ht] using hrep) (by simpa only [ht] using hnone)

/-- First-language satisfaction transported by the actual shift. -/
theorem first_sat_shift (p : MLEST.Formula D.Upper) (hp : p.belowLevel 2) (x : D.Upper) :
    (mapFormula D.frame.j p).sat D.frame.firstB (D.frame.j x) ↔ p.sat D.frame.firstA x := by
  change (mapFormula D.frame.j p).eval D.frame.firstB (D.frame.j ∘ (fun _ => x)) ↔ p.eval D.frame.firstA (fun _ => x)
  apply map_eval_equiv D.frame.j _ p (fun _ => x) hp
  intro n hn hn' y a
  have he : n = 1 := by omega
  subst n
  exact (D.frame.transport y a).symm

theorem first_auxClass (p : MLEST.Formula D.Upper) (hp : p.belowLevel 2) (y : D.Lower) :
    y ∈ D.frame.auxClass p ↔ (mapFormula D.frame.j p).sat D.frame.firstB y := by
  obtain ⟨x,rfl⟩ := D.frame.j.surjective y
  have h : p.sat D.frame.membership x ↔ p.sat D.frame.firstA x := by
    apply MLEST.Formula.eval_congr _ p _ hp
    intro n hn hn' a b
    have he : n = 1 := by omega
    subst n
    exact D.frame.mem1 a b
  exact (D.frame.auxClass_correct p (firstFormula_fixed hp) x).trans
    (h.trans (D.first_sat_shift p hp x).symm)

/-- Both clauses of the pre-existing ReservationLaws interface follow from
actual first-language stage inclusion and the protected ground matching. -/
theorem frame_reservations : ReservationLaws D.frame := by
  constructor
  · intro p hp hg q hq
    let r := mapFormula D.frame.j p
    have hr : r.belowLevel 2 := (map_below _ _ _).mpr hp
    have hfix : mapFormula D.frame.inc r = p := by
      change mapFormula D.frame.inc (mapFormula D.frame.j p) = p
      rw [map_comp]
      exact map_fixed _ p (MLEST.Formula.good_mono (fun _ h => h.symm) p hg)
    let f : MLEST.Formula D.Lower := .iff (.mem 1 (.var 0) (.par q)) r
    have hf : f.belowLevel 2 := ⟨⟨by decide,by decide⟩,hr⟩
    have hsmall : ∀ x, f.sat (D.first (-1)) x := by
      intro x
      change D.frame.firstB 1 x q ↔ r.sat D.frame.firstB x
      have h : x ∈ ({y | D.frame.firstB 1 y q} : Set D.Lower) ↔ x ∈ D.frame.auxClass p := by rw [hq]
      exact h.trans (D.first_auxClass p hp x)
    have hbig := D.stage_all_up f hf hsmall
    apply D.first_ext (-1)
    intro y
    obtain ⟨x,rfl⟩ := D.frame.j.surjective y
    have hupper := hbig x
    change D.frame.firstA 1 x (D.frame.inc q) ↔ (mapFormula D.frame.inc r).sat D.frame.firstA x at hupper
    rw [hfix] at hupper
    have hsmall' := hsmall (D.frame.j x)
    change D.frame.firstB 1 (D.frame.j x) q ↔ r.sat D.frame.firstB (D.frame.j x) at hsmall'
    exact (D.frame.transport x (D.frame.inc q)).symm.trans
      (hupper.trans ((D.first_sat_shift p hp x).symm.trans hsmall'.symm))
  · intro p hp hg a hb hnone
    let r := mapFormula D.frame.j p
    have hr : r.belowLevel 2 := (map_below _ _ _).mpr hp
    have hfix : mapFormula D.frame.inc r = p := by
      change mapFormula D.frame.inc (mapFormula D.frame.j p) = p
      rw [map_comp]
      exact map_fixed _ p (MLEST.Formula.good_mono (fun _ h => h.symm) p hg)
    have hrep : ∀ x : D.Lower, x ∈ D.frame.b a ↔ r.sat D.frame.firstB x := by
      intro x; rw [hb]; exact D.first_auxClass p hp x
    have hn : ¬ ∃ q : D.Lower, ∀ x, D.frame.firstB 1 x q ↔ r.sat D.frame.firstB x := by
      rintro ⟨q,hq⟩
      apply hnone
      refine ⟨q,?_⟩
      ext x
      exact (hq x).trans (D.first_auxClass p hp x).symm
    have ha := D.stage_match r hr a hrep hn
    rw [hfix] at ha
    rw [hb]
    exact (D.first_auxClass p hp (D.frame.j a)).mpr ((D.first_sat_shift p hp a).mpr ha)

theorem frame_uniformity2 : UniformAt D.frame.membership 2 :=
  D.frame.uniformity_of_reservations D.frame_reservations

theorem frame_atLevel2 : AtLevel D.frame.membership 2 :=
  ⟨D.frame_extensional.2,D.frame_comp2,D.frame_uniformity2,D.frame_uv2,D.frame_up2,D.frame_uc2⟩

end CountableStageDiagram

/-- All six adjacent axioms at level 2, on a single nonempty carrier.
Induction, composition and arithmetic are NOT asserted by this endpoint. -/
theorem exists_countable_frame_all_level2 :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ AtLevel F.membership 2 ∧
        FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧ FixedContainerComp F.membership := by
  obtain ⟨G⟩ := exists_groundArrayData
  obtain ⟨D⟩ := G.exists_countable_stage_diagram
  exact ⟨D.Upper,D.Lower,D.nonempty 0,D.nonempty (-1),D.stage_countable 0,D.stage_countable (-1),
    D.frame,D.frame_extensional.1,D.frame_atLevel2,D.frame_first_finite_sets,D.frame_first_powers,D.frame_fixedComp⟩

end MLEST.Reference
