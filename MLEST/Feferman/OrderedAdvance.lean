import MLEST.Feferman.OrderedEnlargement

/-! Produce strengthened successor stages, not merely match an assumed
reservoir. The additional order is overwritten at the new grade. -/
noncomputable section
namespace MLEST.Feferman
open MLEST.Reference MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A B P : Type}

def minInstance (n : Nat) (p : Formula P) : Formula P :=
  .impl (.ex 0 (NativeInduction.unaryAt p 0))
    (.ex 0 (.conj (NativeInduction.unaryAt p 0)
      (.all 1 (.impl (NativeInduction.unaryAt p 1) (.neg (.mem n (.var 1) (.var 0)))))))

theorem minInstance_low {n k : Nat} (hn : 1 ≤ n) (hnk : n < k)
    (p : Formula P) (hp : p.belowLevel k) : (minInstance n p).belowLevel k := by
  simp [minInstance,Formula.belowLevel,NativeInduction.unaryAt,NativeInduction.rename_low,hp,hn,hnk]

theorem minInstance_eval (m : Membership A) (n : Nat) (p : Formula P)
    (t : P → A) (w : Nat → A) :
    (mapFormula t (minInstance n p)).eval m w ↔
      ((∃ x, (mapFormula t p).sat m x) → ∃ y, (mapFormula t p).sat m y ∧
        ∀ z, (mapFormula t p).sat m z → ¬ m n z y) := by
  simp only [minInstance,mapFormula,Formula.eval]
  simp [NativeInduction.unaryAt_correct,mapTerm,Term.eval,put]

def separateLaw (n : Nat) : Formula P := .all 0 (.all 1
  (.impl (.neg (.mem n (.var 0) (.var 1)))
    (.impl (.neg (.mem n (.var 1) (.var 0))) (.eq (.var 0) (.var 1)))))

theorem separateLaw_low {n k : Nat} (hn : 1 ≤ n) (hnk : n < k) :
    (separateLaw (P := P) n).belowLevel k := by
  simp [separateLaw,Formula.belowLevel,hn,hnk]

theorem separateLaw_eval (m : Membership A) (n : Nat) (t : P → A) (w : Nat → A) :
    (mapFormula t (separateLaw n)).eval m w ↔ OrderSeparates m n := by
  simp [separateLaw,mapFormula,mapTerm,Formula.eval,Term.eval,put,OrderSeparates]

-- Universal closure of every parameter valuation, then use the actual
-- elementary copy. No transfer of arbitrary subsets is assumed.
theorem copy_schema [Nonempty A] [Nonempty B] {m : Membership A} {m' : Membership B}
    {k : Nat} (C : Copy m m' k) (p : Formula Nat) (hp : p.belowLevel k)
    (H : SchemaValid m p) : SchemaValid m' p := by
  let q := closeAll (abstractFormula id p)
  have hq : q.belowLevel k := (closeAll_low _ _).mpr ((abstractFormula_low _ _ _).mpr hp)
  have hold : AuxValid m q := (auxValid_closeAll m _).mpr
    ((schemaValid_abstract m p id Function.injective_id).mp H)
  have hnew : AuxValid m' q := by
    intro b
    have h := C.all (mapFormula Empty.elim q) ((map_below _ _ _).mpr hq) hold b
    rw [map_comp] at h
    have eq : C.f ∘ (Empty.elim : Empty → A) = (Empty.elim : Empty → B) := by
      funext x; exact x.elim
    rwa [eq] at h
  exact (schemaValid_abstract m' p id Function.injective_id).mpr
    ((auxValid_closeAll m' _).mp hnew)

theorem copy_defMin [Nonempty A] [Nonempty B] {m : Membership A} {m' : Membership B}
    {n : Nat} (hn : 2 ≤ n) (C : Copy m m' (n+1)) (H : DefMin m n) : DefMin m' n := by
  intro R hR hne
  obtain ⟨p,hp,hrep⟩ := hR
  obtain ⟨q,t,he,hl⟩ := recode p
  have hq := (hl (n+1)).mpr hp
  have hvalid : SchemaValid m (minInstance n q) := by
    intro s w
    apply (minInstance_eval m n q s w).mpr
    intro hx
    exact H {a | (mapFormula s q).sat m a}
      ⟨mapFormula s q,(map_below _ _ _).mpr hq,fun _ => Iff.rfl⟩ hx
  have hnew := copy_schema C (minInstance n q) (minInstance_low (by omega) (by omega) q hq) hvalid
  have hh := (minInstance_eval m' n q t (fun _ => Classical.choice inferInstance)).mp
    (hnew t (fun _ => Classical.choice inferInstance))
  rw [he] at hh
  simpa only [hrep] using hh (by simpa only [hrep] using hne)

theorem copy_orderSeparates [Nonempty A] [Nonempty B] {m : Membership A} {m' : Membership B}
    {n : Nat} (hn : 2 ≤ n) (C : Copy m m' (n+1)) (H : OrderSeparates m n) : OrderSeparates m' n := by
  have hvalid : SchemaValid m (separateLaw (P := Nat) n) := fun t w => (separateLaw_eval m n t w).mpr H
  have hnew := copy_schema C _ (separateLaw_low (by omega) (by omega)) hvalid
  exact (separateLaw_eval m' n (fun _ => Classical.choice inferInstance : Nat → B)
    (fun _ => Classical.choice inferInstance)).mp (hnew _ _)

-- In the original countable stage, the auxiliary relation is pulled back
-- from the standard natural order. The minimum assertion is then true
-- for EVERY nonempty subset, hence for each definable subset.
def orderAt (m : Membership A) (n : Nat) (rank : A → Nat) : Membership A :=
  fun i x y => if i=n then rank x < rank y else m i x y

theorem orderAt_other (m : Membership A) {n i : Nat} (rank : A → Nat) (hi : i ≠ n) :
    orderAt m n rank i = m i := by funext x y; simp [orderAt,hi]

theorem orderAt_min (m : Membership A) (n : Nat) (rank : A → Nat) : DefMin (orderAt m n rank) n := by
  classical
  intro R _ hR
  have hex : ∃ k : Nat, ∃ x ∈ R, rank x = k := by
    obtain ⟨x,hx⟩ := hR
    exact ⟨rank x,x,hx,rfl⟩
  obtain ⟨y,hy,hr⟩ := Nat.find_spec hex
  refine ⟨y,hy,?_⟩
  intro z hz hlt
  have hlt' : rank z < rank y := by simpa [orderAt] using hlt
  have hle := Nat.find_min' hex (show ∃ x ∈ R, rank x = rank z from ⟨z,hz,rfl⟩)
  omega

theorem orderAt_separates (m : Membership A) (n : Nat) (rank : A → Nat)
    (hi : Function.Injective rank) : OrderSeparates (orderAt m n rank) n := by
  intro y z h h'
  apply hi
  simp [orderAt] at h h'
  omega

noncomputable def orderStage {d : Nat} (hd : 1 ≤ d) (S : FiniteStage d)
    (rank : S.A → Nat) : FiniteStage d := by
  let m := orderAt S.m (d+1) rank
  have h (i : Nat) (hi : i ≤ d) : m i = S.m i := orderAt_other _ _ (by omega)
  exact { A := S.A, inhabited := S.inhabited, enum := S.enum, m := m
          ext1 := by simpa [Ext,h 1 hd] using S.ext1
          levels := fun n hn hnd => AtLevel.congr hn (fun i _ hi => h i (by omega)) (S.levels n hn hnd)
          finiteSets := fun n hn hnd => by simpa [FiniteRepAt,Rep,h n hnd] using S.finiteSets n hn hnd
          universal := by simpa [h 1 hd] using S.universal
          induction := induction_congr (h 1 hd) S.induction }

/-- The strengthened successor theorem now has no reservoir-existence
hypothesis. It retains the elementary copy for all OLD positive formulas.
The old-stage Choice / FCC preservation and limit assembly are separate. -/
theorem advance_ordered {d : Nat} (hd : 2 ≤ d) (S : FiniteStage d) :
    ∃ T : FiniteStage (d+1), ∃ C : Copy S.m T.m (d+1),
      FixedCompAt T.m (d+1) ∧ ChoiceAt T.m (d+1) := by
  classical
  letI : Nonempty S.A := S.inhabited
  letI : Countable S.A := countable_of_enum S.enum
  obtain ⟨rank,hrank⟩ := Countable.exists_injective_nat S.A
  let S₀ := orderStage (by omega : 1 ≤ d) S rank
  letI : Nonempty S₀.A := S₀.inhabited
  obtain ⟨I,E,he,hfresh⟩ := enlarge_stage_with_extra_symbol d (by omega) S₀
  letI : Nonempty I.previous.A := I.previous.inhabited
  letI : Countable I.previous.A := countable_of_enum I.previous.enum
  have hmin : DefMin I.previous.m (d+1) := copy_defMin (by omega) E (orderAt_min S.m _ rank)
  have hsep : OrderSeparates I.previous.m (d+1) := copy_orderSeparates (by omega) E (orderAt_separates S.m _ rank hrank)
  let D : ReservoirData I.previous.m (d+1) I.small := {
    family := DefFamily I.previous.m (d+2)
    contains := fun _ ⟨p,hp,hh⟩ => ⟨p,below_mono (by omega : d+1 ≤ d+2) p hp,hh⟩
    fresh := hfresh
    enum := definableEnumeration I.previous.m (d+2)
    fixedClosed := defFamily_fixedClosed _ (by omega)
    selectorClosed := defFamily_selectorClosed _ (by omega) hmin hsep }
  obtain ⟨m',hbelow,hnew,hfcc,hrc⟩ := extend_at_level_with_reservoir I.previous.m (d+1)
    (by omega) I.small I.enlargement D
  let H := I.previous
  have h1 := hbelow 1 (by omega)
  let T : FiniteStage (d+1) := {
    A := H.A, inhabited := H.inhabited, enum := H.enum, m := m'
    ext1 := by simpa [Ext,h1] using H.ext1
    levels := fun n hn hnd => by
      by_cases h : n=d+1
      · subst n; exact hnew
      · exact AtLevel.congr hn (fun i _ hi => hbelow i (by omega)) (H.levels n hn (by omega))
    finiteSets := fun n hn hnd => by
      by_cases h : n=d+1
      · subst n; exact finiteRep_of_comp hnew.comp
      · simpa [FiniteRepAt,Rep,hbelow n (by omega)] using H.finiteSets n hn (by omega)
    universal := by simpa [h1] using H.universal
    induction := induction_congr h1 H.induction }
  have hS (p : Formula S.A) (hp : p.belowLevel (d+1)) (x : S.A) :
      p.sat S₀.m x ↔ p.sat S.m x := by
    apply Formula.eval_congr (n := d+1) (hp := hp)
    intro i hi hik a b
    change orderAt S.m (d+1) rank i a b ↔ S.m i a b
    rw [orderAt_other _ _ (by omega)]
  have hT (p : Formula H.A) (hp : p.belowLevel (d+1)) (x : H.A) :
      p.sat m' x ↔ p.sat H.m x := by
    apply Formula.eval_congr (n := d+1) (hp := hp)
    intro i hi hik a b
    rw [hbelow i hik]
  let cp : Copy S.m T.m (d+1) := {
    f := E.f, inj := E.inj
    sat := by
      intro p hp a
      exact (hT _ ((map_below _ _ _).mpr hp) _).trans
        ((E.sat p (below_mono (by omega : d+1 ≤ d+2) p hp) a).trans (hS p hp a))
    all := by
      intro p hp hall b
      exact (hT _ ((map_below _ _ _).mpr hp) _).mpr
        (E.all p (below_mono (by omega : d+1 ≤ d+2) p hp) (fun a => (hS p hp a).mpr (hall a)) b) }
  exact ⟨T,cp,hfcc,hrc⟩

end MLEST.Feferman
