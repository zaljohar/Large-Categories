import MLEST.UniformTopos.FRankNames
import MLEST.UniformTopos.FRankGround
import MLEST.HUInfinity.ERNamedSyntax

/-! A single first-language history and its transfer on an ordered pair
of marked stages. The input graph is a represented first set. -/
namespace MLEST.UniformTopos.FNumberedHistory

open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type}

/-- A first graph with exact numerical domain and actual successive
first powers, with every value lying strictly below the upper rank. -/
structure HistoryAt (m : Membership A) (number zero base bound graph : A) : Prop where
  paired : ∀ e, m 1 e graph → ∃ i p, Pair1 m i p e
  domain : ∀ i p, FirstGraph2 m graph i p → m 1 i number
  total : ∀ i, m 1 i number → ∃ p, FirstGraph2 m graph i p
  single : ∀ i p q, FirstGraph2 m graph i p → FirstGraph2 m graph i q → p = q
  baseValue : FirstGraph2 m graph zero base
  step : ∀ i j p q, FirstGraph2 m graph i p → FirstGraph2 m graph j q →
    Succ m i j → Rep m 1 q (fun x => Sub m 1 x p)
  ordered : ∀ i j p q, FirstGraph2 m graph i p → FirstGraph2 m graph j q →
    m 1 i j → Sub m 1 p q
  bounded : ∀ i p, FirstGraph2 m graph i p →
    m 1 p bound ∧ Sub m 1 p bound ∧ ¬ m 1 p p

/-- A represented graph gives a sequence of actual standard powers.
The graph is reused by the first-language overspill argument. -/
theorem HistoryAt.indexed {m : Membership A} {number zero base bound g : A}
    (H : HistoryAt m number zero base bound g) (numeral : Nat → A)
    (isZero : Zero m (numeral 0)) (start : numeral 0 = zero)
    (successor : ∀ n, Succ m (numeral n) (numeral (n + 1)))
    (members : ∀ n, m 1 (numeral n) number)
    {i : A} (inNumber : m 1 i number) (natural : NatObj m i)
    (nonstandard : ¬ ∃ n, numeral n = i) :
    ∃ (h : FRankNames.FirstPowerHistory m) (run : FRankNames.FirstIndexedHistory m h)
      (p : A), h.label 0 = base ∧ run.graph = g ∧ run.numeral = numeral ∧
      FirstGraph2 m g i p ∧ m 1 p bound ∧ Sub m 1 p bound ∧ ¬ m 1 p p := by
  classical
  have standard (n : Nat) := H.total _ (members n)
  let label := fun n => Classical.choose (standard n)
  have graphEdge (n : Nat) : FirstGraph2 m g (numeral n) (label n) :=
    Classical.choose_spec (standard n)
  let h : FRankNames.FirstPowerHistory m := ⟨label,fun n =>
    H.step _ _ _ _ (graphEdge n) (graphEdge (n+1)) (successor n)⟩
  let run : FRankNames.FirstIndexedHistory m h :=
    ⟨g,numeral,isZero,successor,⟨i,natural,nonstandard⟩,graphEdge,H.ordered⟩
  obtain ⟨p,hp⟩ := H.total _ inNumber
  exact ⟨h,run,p,H.single _ _ _ (graphEdge 0) (start.symm ▸ H.baseValue),
    rfl,rfl,hp,H.bounded _ _ hp⟩

namespace Syntax

variable {P : Type}

private def edge (g x y : Term P) : Formula P :=
  .ex 9 (.conj (cPair x y (.var 9)) (.mem 1 (.var 9) g))

private def subset (x y : Term P) : Formula P :=
  .all 10 (.impl (.mem 1 (.var 10) x) (.mem 1 (.var 10) y))

/-- Variables 1 through 10 have the graph and row roles. The pair
constructor binds separate slots from 20 through 22. -/
def sentence : Formula (Fin 4) :=
  let g : Term (Fin 4) := .var 1
  let n : Term (Fin 4) := .par 0
  let zero : Term (Fin 4) := .par 1
  let base : Term (Fin 4) := .par 2
  let bound : Term (Fin 4) := .par 3
  let i : Term (Fin 4) := .var 2
  let j : Term (Fin 4) := .var 3
  let p : Term (Fin 4) := .var 4
  let q : Term (Fin 4) := .var 5
  let e : Term (Fin 4) := .var 6
  let x : Term (Fin 4) := .var 7
  .ex 1 <| .conj
    (.all 6 (.impl (.mem 1 e g) (.ex 2 (.ex 4 (cPair i p e))))) <| .conj
    (.all 2 (.all 4 (.impl (edge g i p) (.mem 1 i n)))) <| .conj
    (.all 2 (.impl (.mem 1 i n) (.ex 4 (edge g i p)))) <| .conj
    (.all 2 (.all 4 (.all 5 (.impl (edge g i p) (.impl (edge g i q) (.eq p q)))))) <| .conj
    (edge g zero base) <| .conj
    (.all 2 (.all 3 (.all 4 (.all 5 (.impl (edge g i p) (.impl (edge g j q)
      (.impl (NativeInduction.succQ 2 3)
        (.all 7 (.iff (.mem 1 x q) (subset x p)))))))))) <| .conj
    (.all 2 (.all 3 (.all 4 (.all 5 (.impl (edge g i p) (.impl (edge g j q)
      (.impl (.mem 1 i j) (subset p q)))))))) <|
    (.all 2 (.all 4 (.impl (edge g i p)
      (.conj (.mem 1 p bound) (.conj (subset p bound) (.neg (.mem 1 p p)))))))

theorem sentence_low : sentence.belowLevel 2 := by
  simp [sentence,edge,subset,cPair,cSingle,cDouble,NativeInduction.succQ,
    NativeInduction.memQ,NativeInduction.eqQ,Formula.belowLevel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem sentence_correct (m : Membership A) (t : Fin 4 → A) (v : Nat → A) :
    (mapFormula t sentence).eval m v ↔ ∃ g, HistoryAt m (t 0) (t 1) (t 2) (t 3) g := by
  simp only [sentence,edge,subset,cPair,cSingle,cDouble,NativeInduction.succQ,
    NativeInduction.memQ,NativeInduction.eqQ,mapFormula,mapTerm,Formula.eval,Term.eval,put,
    ite_eq_left,
    Nat.reduceEqDiff]
  constructor
  · rintro ⟨g,paired,domain,total,single,baseValue,step,ordered,bounded⟩
    exact ⟨g,⟨paired,domain,total,single,baseValue,step,ordered,bounded⟩⟩
  · rintro ⟨g,H⟩
    exact ⟨g,H.paired,H.domain,H.total,H.single,H.baseValue,H.step,H.ordered,H.bounded⟩

end Syntax
end MLEST.UniformTopos.FNumberedHistory

#print axioms MLEST.UniformTopos.FNumberedHistory.HistoryAt.indexed
#print axioms MLEST.UniformTopos.FNumberedHistory.Syntax.sentence_correct

namespace MLEST.UniformTopos.FNumberedHistory.Syntax

open MLEST.Reference MLEST.Reference.StageQuery

private def stageParams : PairParams (Fin 4) → Fin 6
  | .inl _ => 1
  | .inr i => ⟨i.val + 2, by omega⟩

/-- Number, zero, base and bound are labels in the later stage. -/
def stageClaim : Formula (PairParams (Fin 4)) :=
  .conj (labelGuards [0,1,2,3]) (allAt false sentence)

theorem stageClaim_low : stageClaim.belowLevel 104 := by
  simp [stageClaim,allAt,Formula.belowLevel,labelGuards_low,atStage_low]

theorem stageClaim_correct {X Y : Type} (m : Membership X) (r : Membership Y)
    (f : X → Y) (hf : Function.Injective f) (ρ : PairParams (Fin 4) → Y)
    (hg : ∀ y, r 5 (ρ (.inl false)) y ↔ ∃ x, f x = y)
    (hm : ∀ x y, r 7 (f x) (f y) ↔ m 1 x y) (w : Nat → Y) :
    (mapFormula ρ stageClaim).eval r w ↔
    ∃ t : Fin 4 → X, (∀ a, ρ (.inr a) = f (t a)) ∧
      ∃ g, HistoryAt m (t 0) (t 1) (t 2) (t 3) g := by
  classical
  change ((mapFormula ρ (labelGuards [0,1,2,3])).eval r w ∧
    ∀ y, r 5 (ρ (.inl false)) y →
      (mapFormula ρ (atStage false sentence)).eval r (put w 0 y)) ↔ _
  rw [labelGuards_correct]
  have read (t : Fin 4 → X) (ht : ∀ a, ρ (.inr a) = f (t a)) (x : X) :=
    (atStage_correct false sentence sentence_low m r f hf t ρ ht hg hm
      (put w 0 (f x)) x (by simp [put])).trans
      (sentence_correct m t (fun _ => x))
  constructor
  · rintro ⟨guard,H⟩
    have existsLabel (a : Fin 4) : ∃ x, ρ (.inr a) = f x := by
      obtain ⟨x,hx⟩ := (hg _).mp (guard a (by fin_cases a <;> decide))
      exact ⟨x,hx.symm⟩
    choose t ht using existsLabel
    exact ⟨t,ht,(read t ht (t 0)).mp (H _ ((hg _).mpr ⟨t 0,rfl⟩))⟩
  · rintro ⟨t,ht,h⟩
    refine ⟨fun a _ => (hg _).mpr ⟨t a,(ht a).symm⟩,?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (hg y).mp hy
    exact (read t ht x).mpr h

/-- Slots 0 and 1 are the earlier and later index. Slots 2 and 3
are the literal arithmetic labels. Slots 4 and 5 are the moving ranks. -/
def mixed : Formula (Fin 6) :=
  .impl (.mem 4 (.par 0) (.par 1)) <|
    .impl (.mem 14 (.par 0) (.par 4)) <|
      .impl (.mem 14 (.par 1) (.par 5)) <|
        mapFormula stageParams stageClaim

def fixedArithmetic : Formula Nat :=
  .conj (.eq (.var 5) (.par 10)) (.eq (.var 7) (.par 11))

def law : Formula Nat :=
  closeAll (.impl fixedArithmetic
    (mapFormula (Empty.elim : Empty → Nat) (abstractFormula Fin.val mixed)))

theorem law_low : law.belowLevel 104 := by
  simp [law,fixedArithmetic,closeAll_low,abstractFormula_low,map_below,mixed,
    stageClaim_low,Formula.belowLevel]

def stageVal {Y : Type} (k n z base bound : Y) : PairParams (Fin 4) → Y
  | .inl _ => k
  | .inr a => (![n,z,base,bound] : Fin 4 → Y) a

theorem mixed_correct {Y : Type} (r : Membership Y) (i k n z base bound : Y) (w : Nat → Y) :
    (mapFormula (![i,k,n,z,base,bound] : Fin 6 → Y) mixed).eval r w ↔
    (r 4 i k → r 14 i base → r 14 k bound →
      (mapFormula (stageVal k n z base bound) stageClaim).eval r w) := by
  unfold mixed
  simp only [mapFormula,mapTerm,Formula.eval,Term.eval,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [map_comp]
  rfl

/-- Close the independent stage and rank variables while keeping names
10 and 11 as literal parameters. -/
theorem law_correct {Y : Type} [Nonempty Y] (r : Membership Y) (names : Nat → Y) (w : Nat → Y) :
    (mapFormula names law).eval r w ↔
      ∀ i k base bound v, r 4 i k → r 14 i base → r 14 k bound →
        (mapFormula (stageVal k (names 10) (names 11) base bound) stageClaim).eval r v := by
  rw [law,closeAll_map,closeAll_eval]
  have transparent (u : Nat → Y) :
      (mapFormula names (.impl fixedArithmetic
        (mapFormula (Empty.elim : Empty → Nat) (abstractFormula Fin.val mixed)))).eval r u ↔
      (u 5 = names 10 ∧ u 7 = names 11 →
        (mapFormula (oddVal Fin.val u) mixed).eval r (evenVal u)) := by
    simp only [mapFormula,Formula.eval,map_comp,fixedArithmetic,mapTerm,Term.eval]
    have he : names ∘ (Empty.elim : Empty → Nat) = (Empty.elim : Empty → Y) := by
      funext a
      exact a.elim
    rw [he]
    exact imp_congr Iff.rfl (abstractFormula_eval r Fin.val mixed u)
  constructor
  · intro H i k base bound v order aMark bMark
    let t : Fin 6 → Y := ![i,k,names 10,names 11,base,bound]
    obtain ⟨u,he,ho⟩ := combineVal_exists (A := Y) Fin.val Fin.val_injective t v
    have hn : u 5 = names 10 := congrFun ho 2
    have hz : u 7 = names 11 := congrFun ho 3
    have h := (transparent u).mp (H u) ⟨hn,hz⟩
    rw [he,ho] at h
    exact (mixed_correct r i k (names 10) (names 11) base bound v).mp h order aMark bMark
  · intro H u
    apply (transparent u).mpr
    rintro ⟨hn,hz⟩
    let t : Fin 6 → Y := ![u 1,u 3,names 10,names 11,u 9,u 11]
    have ho : oddVal Fin.val u = t := by
      funext a
      fin_cases a <;> first | exact hn | exact hz | rfl
    rw [ho]
    exact (mixed_correct r (u 1) (u 3) (names 10) (names 11) (u 9) (u 11)
      (evenVal u)).mpr (H _ _ _ _ _)

end MLEST.UniformTopos.FNumberedHistory.Syntax

namespace MLEST.HUInfinity.ER.CountableDiagram

open MLEST.Reference MLEST.UniformTopos.FNumberedHistory
open MLEST.Reference.StageQuery

set_option maxRecDepth 8192 in
/-- Read the transported numbered history in the actual later first
stage. The graph is an element of that stage and uses its membership. -/
theorem numbered_history_at {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}
    (D : CountableDiagram m names)
    (ground : ∀ a, (mapFormula names Syntax.law).sat m a)
    {i k : Int} (order : i < k) (base : D.B) (bound : D.Stage k)
    (baseMark : D.r 14 (D.c i) base) (boundMark : D.r 14 (D.c k) bound.val) :
    ∃ (n z a g : D.Stage k), n.val = D.named 10 ∧ z.val = D.named 11 ∧ a.val = base ∧
      HistoryAt (D.first k) n z a bound g := by
  let : Nonempty D.B := D.inhabited
  have H := (D.namedTransfer Syntax.law 104 Syntax.law_low).mp ground (D.c k)
  have read := (Syntax.law_correct D.r D.named (fun _ => D.c k)).mp H
    (D.c i) (D.c k) base bound.val (fun _ => D.c k)
    (D.ordered i k order) baseMark boundMark
  obtain ⟨t,ht,g,h⟩ := (Syntax.stageClaim_correct (D.first k) D.r
    (Subtype.val : D.Stage k → D.B) Subtype.val_injective
    (Syntax.stageVal (D.c k) (D.named 10) (D.named 11) base bound.val)
    (fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩)
    (fun _ _ => ⟨fun e => ⟨rfl,e⟩,And.right⟩) (fun _ => D.c k)).mp read
  have eq : t 3 = bound := Subtype.ext (ht 3).symm
  rw [eq] at h
  exact ⟨t 0,t 1,t 2,g,(ht 0).symm,(ht 1).symm,(ht 2).symm,h⟩

end MLEST.HUInfinity.ER.CountableDiagram

#print axioms MLEST.UniformTopos.FNumberedHistory.Syntax.law_correct
#print axioms MLEST.HUInfinity.ER.CountableDiagram.numbered_history_at

namespace MLEST.HUInfinity

open MLEST.Reference MLEST.Reference.StageQuery
open MLEST.UniformTopos.FNumberedHistory

/-- The existing elementary ground stages reflect the existential
history query on all four retained parameters. -/
theorem ClosedStage.first_numbered_history {A : Type} [Nonempty A] {m : Membership A}
    {κ δ : Cardinal.{0}} (S : ClosedStage m κ δ) (t : Fin 4 → S.hull)
    (h : ∃ g, HistoryAt m (t 0).val (t 1).val (t 2).val (t 3).val g) :
    ∃ g, HistoryAt (stageMembership S) (t 0) (t 1) (t 2) (t 3) g := by
  have read := (Syntax.sentence_correct m (Subtype.val ∘ t) (fun _ => (t 0).val)).mpr h
  rw [← map_comp] at read
  have reflect := (S.stage_sat (mapFormula t Syntax.sentence) (t 0)).mp read
  exact (Syntax.sentence_correct (stageMembership S) t (fun _ => t 0)).mp reflect

namespace LargeArrayData

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}

set_option maxRecDepth 8192 in
/-- Establish the single named auxiliary law in the actual marked
ground. The ambient first graph is reflected into each later hull. -/
theorem ground_numbered_history (G : LargeArrayData I m κ δ) (rank power : I → A)
    (n z : A) (names : Nat → G.Node)
    (nameN : names 10 = G.labelNode n) (nameZ : names 11 = G.labelNode z)
    (keepRank : ∀ i, rank i ∈ (G.stage i).hull)
    (keepN : ∀ i, n ∈ (G.stage i).hull) (keepZ : ∀ i, z ∈ (G.stage i).hull)
    (history : ∀ i k, i < k → ∃ g, HistoryAt m n z (rank i) (rank k) g) :
    ∀ a, (mapFormula names Syntax.law).sat (G.withRankMarks rank power) a := by
  intro x
  apply (Syntax.law_correct (G.withRankMarks rank power) names (fun _ => x)).mpr
  rintro _ _ _ _ v order ⟨i,rfl,rfl⟩ ⟨k,rfl,rfl⟩
  have less : i < k := order
  let old : G.Stage k := (G.link i k less).inc ⟨rank i,keepRank i⟩
  let t : Fin 4 → G.Stage k := ![⟨n,keepN k⟩,⟨z,keepZ k⟩,old,⟨rank k,keepRank k⟩]
  have read := (G.stage k).first_numbered_history t (history i k less)
  apply (Syntax.stageClaim_correct (G.first k) (G.withRankMarks rank power)
    (G.atNode k) (G.atNode_injective k)
    (Syntax.stageVal (G.indexNode k) (names 10) (names 11)
      (G.labelNode (rank i)) (G.labelNode (rank k))) ?_ (fun _ _ => Iff.rfl) v).mpr
  · refine ⟨t,?_,read⟩
    intro a
    fin_cases a
    · exact nameN
    · exact nameZ
    · rfl
    · rfl
  · intro y
    constructor
    · intro h
      obtain ⟨a,ha⟩ := G.atNode_view (show G.auxiliaryMembership 5 (G.indexNode k) y from h)
      exact ⟨a,ha.symm⟩
    · rintro ⟨a,rfl⟩
      exact a.property

end LargeArrayData
end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.ClosedStage.first_numbered_history
#print axioms MLEST.HUInfinity.LargeArrayData.ground_numbered_history

namespace MLEST.HUInfinity.ER.CountableDiagram

open MLEST.Reference MLEST.CompositionArithmetic
open MLEST.UniformTopos.FNumberedHistory MLEST.UniformTopos.FRankNames
open MLEST.UniformTopos.FWindow

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- On the same protected window, the intervening rank is the zeroth
stage. The standard powers lie inside the carrier, and a nonstandard
value gives an explicit point outside the partial naming domain. -/
theorem numbered_window_history {A : Type} [Nonempty A] {m : Membership A}
    {names : Nat → A} (D : CountableDiagram m names)
    (L : ReadoutLaws (eraseRankMarks m)) (W : RankWindow (D.evenStages.eraseMarks.frame L))
    (T : TwoLevelTheory (D.evenStages.eraseMarks.frame L).membership)
    (ground : ∀ a, (mapFormula names Syntax.law).sat m a)
    (base : D.B) (baseMark : D.r 14 (D.c (-1)) base)
    (upperMark : D.r 14 (D.c 0) W.upper.val)
    (numeral : Nat → D.evenStages.eraseMarks.Upper)
    (zero : Zero (D.evenStages.eraseMarks.frame L).membership (numeral 0))
    (zeroName : (numeral 0).val = D.named 11)
    (succ : ∀ n, Succ (D.evenStages.eraseMarks.frame L).membership (numeral n) (numeral (n + 1)))
    (numeralMem : ∀ n, D.r 7 (numeral n).val (D.named 10))
    (i : D.evenStages.eraseMarks.Upper) (iMem : D.r 7 i.val (D.named 10))
    (iNat : NatObj (D.evenStages.eraseMarks.frame L).membership i)
    (iNonstandard : ¬ ∃ n, numeral n = i) :
    ∃ (h : FirstPowerHistory (D.evenStages.eraseMarks.frame L).membership)
      (_ : FirstIndexedHistory (D.evenStages.eraseMarks.frame L).membership h),
      (h.label 0).val = base ∧
      (∀ n x, h.stage n x → W.Carrier x) ∧
      ∃ p, W.Carrier p ∧ ¬ StageDomain h.stage p := by
  let F := D.evenStages.eraseMarks.frame L
  obtain ⟨n,z,b,g,hN,hZ,hB,H⟩ := D.numbered_history_at ground
    (show (-1 : Int) < 0 by decide) base W.upper baseMark upperMark
  have zEq : numeral 0 = z := Subtype.ext (zeroName.trans hZ.symm)
  let history : HistoryAt F.membership n z b W.upper g :=
    ⟨H.paired,H.domain,H.total,H.single,H.baseValue,H.step,H.ordered,H.bounded⟩
  have numerals (j : Nat) : F.membership 1 (numeral j) n :=
    ⟨rfl,hN.symm ▸ numeralMem j⟩
  have hnum : F.membership 1 i n := ⟨rfl,hN.symm ▸ iMem⟩
  obtain ⟨h,run,p,h0,ran,rnum,hg,hp,hsub,free⟩ :=
    history.indexed numeral zero zEq succ numerals hnum iNat iNonstandard
  have readEdge : FirstGraph2 F.membership run.graph i p := ran.symm ▸ hg
  have runNonstandard : ¬ ∃ n, run.numeral n = i := rnum.symm ▸ iNonstandard
  have proper := numbered_domain_proper (RankInductionLaws.ofTwoLevel T)
    T.finite1 run iNat runNonstandard readEdge
    (show W.Carrier p from hp) (fun x hx => show W.Carrier x from hsub x hx) free
  exact ⟨h,run,(congrArg Subtype.val h0).trans hB,proper.1,p,proper.2⟩

end MLEST.HUInfinity.ER.CountableDiagram

#print axioms MLEST.HUInfinity.ER.CountableDiagram.numbered_window_history
