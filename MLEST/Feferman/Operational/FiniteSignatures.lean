import MLEST.Feferman.Operational.SmallLimitInterface

/-! Explicit representation of finite signature data. Finite lists are
metatheoretic inputs, not new object-language types. FirstFiniteSets and
raising supply actual grade-two codes for their graph labels. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

theorem finite_second_rep (U : GraphModel m) (L : List A) :
    ∃ s, Rep m 2 s (fun x => x ∈ L) := by
  obtain ⟨a,ha⟩ := U.finite L
  obtain ⟨s,hs,_⟩ := graph_raise_exists U.core (by decide : 1 ≤ 1) (by decide : 1 < 2) a
  exact ⟨s,fun x => (hs x).trans (ha x)⟩

noncomputable def signaturePair (U : GraphModel m) (a : A × A) : A :=
  pairLabel U.finite a.1 a.2

noncomputable def signatureTriple (U : GraphModel m) (a : A × A × A) : A :=
  pairLabel U.finite a.1 (pairLabel U.finite a.2.1 a.2.2)

theorem signatureTriple_spec (U : GraphModel m) (s I o : A) :
    Triple1 m s I o (signatureTriple U (s,I,o)) :=
  ⟨pairLabel U.finite I o,pairLabel_spec U.finite I o,pairLabel_spec U.finite s _⟩

theorem finite_signature_pair_table (U : GraphModel m) (L : List (A × A)) :
    ∃ sig, ExactBin m 2 sig (fun s J => (s,J) ∈ L) := by
  obtain ⟨sig,H⟩ := finite_second_rep U (L.map (signaturePair U))
  refine ⟨sig,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,he⟩ := List.mem_map.mp ((H z).mp hz)
    rcases a with ⟨s,J⟩
    have h : Pair1 m s J (signaturePair U (s,J)) := pairLabel_spec U.finite s J
    exact ⟨s,J,he ▸ h,ha⟩
  · rintro ⟨s,J,hp,ha⟩
    have h : Pair1 m s J (signaturePair U (s,J)) := pairLabel_spec U.finite s J
    exact (H z).mpr (List.mem_map.mpr ⟨(s,J),ha,pair_code_unique U.core.ext1 h hp⟩)

theorem finite_signature_operation_table (U : GraphModel m) (L : List (A × A × A)) :
    ∃ ops, ExactTer m 2 ops (fun s I o => (s,I,o) ∈ L) := by
  obtain ⟨ops,H⟩ := finite_second_rep U (L.map (signatureTriple U))
  refine ⟨ops,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,he⟩ := List.mem_map.mp ((H z).mp hz)
    rcases a with ⟨s,I,o⟩
    exact ⟨s,I,o,he ▸ signatureTriple_spec U s I o,ha⟩
  · rintro ⟨s,I,o,hp,ha⟩
    exact (H z).mpr (List.mem_map.mpr ⟨(s,I,o),ha,
      rel_triple_unique U.core.ext1 (signatureTriple_spec U s I o) hp⟩)

-- Finite relation/function signatures given by actual coordinate labels
-- are all present at grade two, including empty lists. For any arity,
-- the coordinate set is a finite collection of distinct labels; the
-- input/output disjointness is checked by OutputCoordinates.
theorem finite_mixed_signature (U : GraphModel m) (L : List (A × A)) (O : List (A × A × A))
    (H : ∀ s J J', (s,J) ∈ L → (s,J') ∈ L → J=J')
    (Htyped : ∀ s I o, (s,I,o) ∈ O → ∃ J, (s,J) ∈ L ∧ OutputCoordinates m I J o)
    (Hunique : ∀ s I o I' o', (s,I,o) ∈ O → (s,I',o') ∈ O → I=I' ∧ o=o') :
    ∃ sig ops, ExactBin m 2 sig (fun s J => (s,J) ∈ L) ∧
      ExactTer m 2 ops (fun s I o => (s,I,o) ∈ O) ∧ MixedSignature m sig ops := by
  obtain ⟨sig,S⟩ := finite_signature_pair_table U L
  obtain ⟨ops,T⟩ := finite_signature_operation_table U O
  refine ⟨sig,ops,S,T,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨s,J,hp,_⟩ := (S z).mp hz
    exact ⟨s,J,hp⟩
  · intro s J J' h h'
    exact H s J J' ((bin_read U.finite S s J).mp h) ((bin_read U.finite S s J').mp h')
  · intro z hz
    obtain ⟨s,I,o,hp,ho⟩ := (T z).mp hz
    obtain ⟨J,hJ,C⟩ := Htyped s I o ho
    exact ⟨s,I,o,J,hp,(bin_read U.finite S s J).mpr hJ,C⟩
  · intro s I o I' o' h h'
    exact Hunique s I o I' o' ((ter_read U.finite T s I o).mp h) ((ter_read U.finite T s I' o').mp h')

-- Additional finite formulas are kept in the membership-only language.
-- Conjoin the actual syntax of the mixed-object predicate with the
-- user-specified formula; do not reify its arbitrary semantic predicate.
set_option maxHeartbeats 32000000 in
theorem mixed_models_of_formula (U : GraphModel m) {sig ops : A} (S : MixedSignature m sig ops)
    (p : Formula A) (hp : p.belowLevel 3) :
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => MixedObject m sig ops x ∧ p.sat m x) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f ∧ p.sat m x ∧ p.sat m y) := by
  have H : DefAt m 3 (MixedObject m sig ops) := by fo_def
  obtain ⟨q,hq,he⟩ := H
  let w := Formula.conj q p
  have hw : w.belowLevel 3 := ⟨hq,hp⟩
  have W (x : A) : w.sat m x ↔ MixedObject m sig ops x ∧ p.sat m x :=
    and_congr (he x) Iff.rfl
  obtain ⟨a,d,ha,L,OR,MR⟩ := relational_models_of_formula U sig S.1 w hw
  refine ⟨a,d,ha,L,?_,?_⟩
  · intro x
    refine (OR x).trans ⟨fun h => (W x).mp h.2,?_⟩
    rintro ⟨⟨X,R,hX,HX⟩,hp'⟩
    exact ⟨⟨X,R,hX,HX.1⟩,(W x).mpr ⟨⟨X,R,hX,HX⟩,hp'⟩⟩
  · intro x y f
    refine (MR x y f).trans ?_
    constructor
    · rintro ⟨F,hx,hy⟩
      obtain ⟨X,hpx⟩ := (W x).mp hx
      obtain ⟨Y,hpy⟩ := (W y).mp hy
      exact ⟨(mixed_mor_iff U S).mpr ⟨F,X,Y⟩,hpx,hpy⟩
    · rintro ⟨F,hpx,hpy⟩
      obtain ⟨M,X,Y⟩ := (mixed_mor_iff U S).mp F
      exact ⟨M,(W x).mpr ⟨X,hpx⟩,(W y).mpr ⟨Y,hpy⟩⟩

def HasMixedModels (m : Membership A) : Prop :=
  ∀ sig ops, MixedSignature m sig ops → ∀ p : Formula A, p.belowLevel 3 →
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => MixedObject m sig ops x ∧ p.sat m x) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f ∧ p.sat m x ∧ p.sat m y)

theorem all_grade_mixed_models (U : UnlimitedTheory m) :
    ∀ n : Nat, HasMixedModels (gradeView m n) := by
  intro n sig ops S p hp
  exact mixed_models_of_formula (grade_view_model (of_unlimited U) n) S p hp

end MLEST.Feferman.Operational
