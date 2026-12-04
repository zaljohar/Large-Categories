import MLEST.FinalZ2
import MLEST.TwoLevelCompletion
import MLEST.AuxiliaryCompositionTable

/-! Final integration: establish the full two-level target and retain its
low first-order laws, including the SAME arithmetic witness tuple, through
all adjacent enlargements and the final ultraproduct. -/
noncomputable section
namespace MLEST.Reference.FinalExpanded
open MLEST.CompositionArithmetic
open FinalArithmetic
open MixedTableSyntax
variable {A : Type}

-- Flatten the existing mixed-table query onto one carrier.  Both sorts
-- have the entire MLEST carrier; the two variable namespaces remain disjoint.
def flatten : Query → FinalArithmetic.F Empty
  | .eqU x y => .eq (.var (2*x)) (.var (2*y))
  | .eqL x y => .eq (.var (2*x+1)) (.var (2*y+1))
  | .memU x y => .mem 1 (.var (2*x)) (.var (2*y))
  | .memL x y => .mem 1 (.var (2*x+1)) (.var (2*y+1))
  | .test x y => .mem 2 (.var (2*x+1)) (.var (2*y))
  | .conj p q => .conj (flatten p) (flatten q)
  | .impl p q => .impl (flatten p) (flatten q)
  | .iff p q => .iff (flatten p) (flatten q)
  | .disj p q => .disj (flatten p) (flatten q)
  | .allU i p => .all (2*i) (flatten p)
  | .exU i p => .ex (2*i) (flatten p)
  | .allL i p => .all (2*i+1) (flatten p)
  | .exL i p => .ex (2*i+1) (flatten p)

def singleStage (m : Membership A) : StageTableData A A := ⟨m,m,fun a => {x | m 2 x a}⟩

theorem flatten_low (p : Query) : (flatten p).belowLevel 3 := by
  induction p <;> simp [flatten,MLEST.Formula.belowLevel, *]

private theorem even_odd_put (w : Nat → A) (i : Nat) (a : A) :
    evenVal (put w (2*i+1) a) = evenVal w := by
  funext j
  have h : 2*j ≠ 2*i+1 := by omega
  simp [evenVal,put,h]
private theorem odd_odd_put (w : Nat → A) (i : Nat) (a : A) :
    oddVal id (put w (2*i+1) a) = put (oddVal id w) i a := by
  funext j
  by_cases h : j=i
  · subst j; simp [oddVal,put]
  · have h' : 2*j+1 ≠ 2*i+1 := by omega
    simp [oddVal,put,h,h']

theorem flatten_correct (m : Membership A) (p : Query) (w : Nat → A) :
    sat m Empty.elim w (flatten p) ↔ p.eval (singleStage m) (evenVal w) (oddVal id w) := by
  induction p generalizing w with
  | eqU x y | eqL x y | memU x y | memL x y | test x y => rfl
  | conj p q ihp ihq => exact and_congr (ihp w) (ihq w)
  | impl p q ihp ihq => exact imp_congr (ihp w) (ihq w)
  | iff p q ihp ihq => exact iff_congr (ihp w) (ihq w)
  | disj p q ihp ihq => exact or_congr (ihp w) (ihq w)
  | allU i p ih =>
    exact forall_congr' (fun a => by simpa only [evenVal_put,oddVal_put] using ih (put w (2*i) a))
  | exU i p ih =>
    exact exists_congr (fun a => by simpa only [evenVal_put,oddVal_put] using ih (put w (2*i) a))
  | allL i p ih =>
    exact forall_congr' (fun a => by simpa only [even_odd_put,odd_odd_put] using ih (put w (2*i+1) a))
  | exL i p ih =>
    exact exists_congr (fun a => by simpa only [even_odd_put,odd_odd_put] using ih (put w (2*i+1) a))

-- Only the record label is free in tableQuery. Its lower-sort variables
-- are bound. Plug every free slot by z, with all local binders shifted.
def tableLaw : FinalArithmetic.F Empty := .ex 1 (.all 0 (.iff (.mem 2 (.var 0) (.var 1))
  (plug 2 (fun _ => .var 0) (flatten tableQuery))))

theorem tableLaw_low : tableLaw.belowLevel 3 := by
  simp [tableLaw,MLEST.Formula.belowLevel,plug_low,flatten_low]

theorem singleStage_table (m : Membership A) (z : A) :
    z ∈ (singleStage m).mixedTable ↔ ∃ f g h, Triple1 m f g h z ∧ Comp2 m f g h := by
  rfl

theorem tableLaw_correct (m : Membership A) (w : Nat → A) :
    sat m Empty.elim w tableLaw ↔ HasCompositionTable m := by
  change (∃ a, ∀ z, m 2 z a ↔ sat m Empty.elim (put (put w 1 a) 0 z)
    (plug 2 (fun _ => .var 0) (flatten tableQuery))) ↔ _
  apply exists_congr
  intro a
  apply forall_congr'
  intro z
  apply iff_congr Iff.rfl
  rw [plug_correct _ _ _ _ _ (fun _ => Or.inl (by simp [Bounded]))]
  have hv : (fun i : Nat => val (Empty.elim : Empty → A) (put (put w 1 a) 0 z) ((fun _ : Nat => .var 0) i)) = fun _ => z := by
    funext i; simp [val,mapTerm,MLEST.Term.eval,put]
  rw [hv,flatten_correct]
  exact (tableQuery_correct (singleStage m) z z).trans (singleStage_table m z)

-- Fixed-container schema, with all parameters universally abstracted.
def fixedInstance (p : FinalArithmetic.F Nat) : FinalArithmetic.F Nat :=
  .ex 1 (.all 0 (.iff (.mem 2 (.var 0) (.var 1)) (NativeInduction.unaryAt p 0)))

def fixedLaw (p : FinalArithmetic.F Nat) : FinalArithmetic.F Empty := closeAll (abstractFormula id (fixedInstance p))

theorem fixed_below {P : Type} (p : FinalArithmetic.F P) (h : FixedContainerFormula p) : p.belowLevel 3 := by
  induction p with
  | eq a b => trivial
  | mem n a b =>
    rcases h with h|⟨h,_⟩ <;> subst n <;> simp [MLEST.Formula.belowLevel]
  | neg p ih | all _ p ih | ex _ p ih => exact ih h
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact ⟨ihp h.1,ihq h.2⟩

theorem fixedLaw_low (p : FinalArithmetic.F Nat) (h : FixedContainerFormula p) : (fixedLaw p).belowLevel 3 := by
  apply (closeAll_low _ _).mpr
  apply (abstractFormula_low _ _ _).mpr
  simp only [fixedInstance,MLEST.Formula.belowLevel,NativeInduction.unaryAt,NativeInduction.rename_low]
  exact ⟨by decide,fixed_below p h⟩

theorem fixedInstance_correct (m : Membership A) (p : FinalArithmetic.F Nat) (t : Nat → A) (w : Nat → A) :
    sat m t w (fixedInstance p) ↔ ∃ a, Rep m 2 a ((mapFormula t p).sat m) := by
  change (∃ a, ∀ z, m 2 z a ↔ sat m t (put (put w 1 a) 0 z) (NativeInduction.unaryAt p 0)) ↔ _
  apply exists_congr
  intro a
  apply forall_congr'
  intro z
  apply iff_congr Iff.rfl
  simpa [put] using NativeInduction.unaryAt_correct m t p 0 (put (put w 1 a) 0 z)

theorem fixedLaw_correct (m : Membership A) [Nonempty A] (p : FinalArithmetic.F Nat) :
    (∀ x, sat m Empty.elim (fun _ => x) (fixedLaw p)) ↔
      ∀ t : Nat → A, ∃ a, Rep m 2 a ((mapFormula t p).sat m) := by
  change AuxValid m (closeAll (abstractFormula id (fixedInstance p))) ↔ _
  rw [auxValid_closeAll,← schemaValid_abstract _ _ id Function.injective_id]
  constructor
  · intro h t
    exact (fixedInstance_correct m p t (fun _ => Classical.choice inferInstance)).mp (h t _)
  · intro h t w
    exact (fixedInstance_correct m p t w).mpr (h t)

-- The original language with no named arithmetic constants.
def plainLaws : Set (FinalArithmetic.F Empty) :=
  {p | p=firstPowersLaw Empty ∨ p=tableLaw ∨ p∈paLaws ∨
    ∃ q : FinalArithmetic.F Nat, FixedContainerFormula q ∧ p=fixedLaw q}

theorem plainLaws_low {p : FinalArithmetic.F Empty} (hp : p∈plainLaws) : p.belowLevel 3 := by
  rcases hp with rfl|rfl|h|⟨q,h,rfl⟩
  · exact firstPowersLaw_low
  · exact tableLaw_low
  · exact below_mono (by decide : 2≤3) p (paLaws_low h)
  · exact fixedLaw_low q h

theorem plainLaws_valid {m : Membership A} [Nonempty A] (H : TwoLevelTheory m) :
    NamedValid m Empty.elim plainLaws := by
  intro p hp x
  rcases hp with rfl|rfl|h|⟨q,h,rfl⟩
  · exact (firstPowersLaw_correct Empty.elim x).mpr H.powers1
  · exact (tableLaw_correct m _).mpr H.table
  · exact paLaws_valid H.ext1 H.firstPA p h x
  · apply (fixedLaw_correct m q).mpr _ x
    intro t
    exact H.fixedComp _ ((StageQuery.fixed_map t q).mpr h)

theorem plainLaws_decode {m : Membership A} [Nonempty A] (e : Ext m 1)
    (h : NamedValid m Empty.elim plainLaws) :
    FirstPowersets m ∧ HasCompositionTable m ∧ HasFirstPA m ∧ FixedContainerComp m := by
  let x : A := Classical.choice inferInstance
  refine ⟨(firstPowersLaw_correct Empty.elim x).mp (h _ (Or.inl rfl) x),
    (tableLaw_correct m _).mp (h _ (Or.inr (Or.inl rfl)) x),
    pa_of_laws e (fun p hp => h p (Or.inr (Or.inr (Or.inl hp)))),?_⟩
  intro p hp
  obtain ⟨q,t,he,_⟩ := recode p
  have hq : FixedContainerFormula q := (StageQuery.fixed_map t q).mp (by rw [he]; exact hp)
  have H := (fixedLaw_correct m q).mp (h _ (Or.inr (Or.inr (Or.inr ⟨q,hq,rfl⟩)))) t
  rwa [he] at H

-- Combine all laws in ONE language. The plain sentences do not mention
-- the five arithmetic names; the Z2 laws share those names.
def allLaws : Set (FinalArithmetic.F Names) := z2Laws ∪ mapFormula (Empty.elim : Empty → Names) '' plainLaws

theorem allLaws_low : LowLaws allLaws := by
  intro p hp
  rcases hp with hz|⟨q,hq,rfl⟩
  · exact z2Laws_low p hz
  · exact (map_below _ _ _).mpr (plainLaws_low hq)

theorem allLaws_valid {m : Membership A} [Nonempty A] (H : TwoLevelTheory m) :
    ∃ t : Names → A, NamedValid m t allLaws := by
  obtain ⟨C,hC⟩ := H.secondArithmetic
  refine ⟨arithmeticNames C,?_⟩
  intro p hp x
  rcases hp with hz|⟨q,hq,rfl⟩
  · exact z2Laws_valid C hC p hz x
  · rw [map_comp]
    have ht : arithmeticNames C ∘ (Empty.elim : Empty → Names) = (Empty.elim : Empty → A) := by funext i; exact i.elim
    rw [ht]
    exact plainLaws_valid H q hq x

theorem allLaws_decode {m : Membership A} [Nonempty A] (T : Theory m)
    (finite : FirstFiniteSets m) (t : Names → A) (h : NamedValid m t allLaws) : ExpandedTheory m := by
  have hp : NamedValid m Empty.elim plainLaws := by
    intro p hq x
    have H := h (mapFormula (Empty.elim : Empty → Names) p) (Or.inr ⟨p,hq,rfl⟩) x
    rw [map_comp] at H
    have ht : t ∘ (Empty.elim : Empty → Names) = (Empty.elim : Empty → A) := by funext i; exact i.elim
    rwa [ht] at H
  obtain ⟨powers,table,pa,fixed⟩ := plainLaws_decode T.ext1 hp
  exact ⟨T,finite,powers,fixed,table,pa,z2_of_laws (T.levels 2 le_rfl).ext t (fun p hp => h p (Or.inl hp))⟩

/-- The arithmetic seeds, category table and PA are built on the same
shifted frame. This is the complete two-level target, not a conditional
assertion starting from an assumed arithmetic or table model. -/
theorem two_level_exists : ∃ (B : Type) (_ : Nonempty B) (_ : Countable B)
    (m : Membership B), TwoLevelTheory m := by
  obtain ⟨G,N,hPA,hs⟩ := exists_ground_arrays_with_firstPA_seed
  have hZ (k : Nat) := ArithmeticReservoir.ground_hull_z2 (groundStage G.seed k)
    (G.R k) (G.hulls k) (stageNumerals G.seed N k) (hs k)
  obtain ⟨E⟩ := G.exists_named_stage_diagram (G.arithmeticNames N hs) (G.arithmeticNames_stage N hs)
  let D := E.diagram
  letI : Nonempty D.Upper := D.nonempty 0
  exact ⟨D.Upper,D.nonempty 0,D.stage_countable 0,D.frame.membership,
    ⟨D.frame_extensional.1,D.frame_atLevel2,D.frame_ind1,D.frame_first_finite_sets,
      D.frame_first_powers,D.frame_fixedComp,D.frame_hasCompositionTable,
      pa_of_laws D.frame_extensional.1 (frame_pa_valid D hPA),E.frame_hasZ2 hZ⟩⟩

/-- Main final endpoint. No auxiliary frame, arithmetic, category,
forcing, indiscernible or large-cardinal hypotheses in its statement. -/
theorem expanded_model_exists : ExpandedModelExists := by
  obtain ⟨B,hB,hCount,m,H⟩ := two_level_exists
  letI : Nonempty B := hB
  letI : Countable B := hCount
  obtain ⟨t,h⟩ := allLaws_valid H
  obtain ⟨C,hC,m',t',T,finite,hV⟩ := H.complete_named t allLaws_low h
  letI : Nonempty C := hC
  exact ⟨C,hC,m',allLaws_decode T finite t' hV⟩

end MLEST.Reference.FinalExpanded
