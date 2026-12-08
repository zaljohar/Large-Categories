import MLEST.Feferman.Operational.RelationalStructures

/-! Collect the six exact graph fields for all relational structures of
one fixed represented signature. The lower-grade homomorphism operation
is closed under identity/composition by RelationalStructures. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

-- A signature is functional from its represented symbol collection to
-- coordinate sets. No choice of coordinates is needed in the proof.
def SignatureAtTwo (m : Membership A) (sig : A) : Prop :=
  (∀ z, m 2 z sig → ∃ s I, Pair1 m s I z) ∧
  ∀ s I J, Graph2 m sig s I → Graph2 m sig s J → I=J

set_option maxHeartbeats 32000000 in
theorem relational_fields (U : GraphModel m) (sig : A) :
    ∃ d : CatFields A, Rep m 3 d.objects (RelObject m sig) ∧ Rep m 3 d.arrows (RelArrow m sig) ∧
      ExactBin m 3 d.source (RelSource m sig) ∧ ExactBin m 3 d.target (RelTarget m sig) ∧
      ExactBin m 3 d.ident (RelIdentity m sig) ∧ ExactTer m 3 d.comp (RelComposition m sig) := by
  have ho : ∃ x, Rep m 3 x (RelObject m sig) := by apply graph_comprehend U.core (by decide); fo_def
  have ha : ∃ x, Rep m 3 x (RelArrow m sig) := by apply graph_comprehend U.core (by decide); fo_def
  have hs : ∃ x, ExactBin m 3 x (RelSource m sig) := by apply graph_comprehend U.core (by decide); fo_def
  have ht : ∃ x, ExactBin m 3 x (RelTarget m sig) := by apply graph_comprehend U.core (by decide); fo_def
  have hi : ∃ x, ExactBin m 3 x (RelIdentity m sig) := by apply graph_comprehend U.core (by decide); fo_def
  have hc : ∃ x, ExactTer m 3 x (RelComposition m sig) := by apply graph_comprehend U.core (by decide); fo_def
  obtain ⟨o,O⟩ := ho; obtain ⟨a,A'⟩ := ha
  obtain ⟨s,S⟩ := hs; obtain ⟨t,T⟩ := ht
  obtain ⟨i,I⟩ := hi; obtain ⟨c,C⟩ := hc
  exact ⟨⟨o,a,s,t,i,c⟩,O,A',S,T,I,C⟩

theorem relmor_objects {sig a b f : A} (H : RelMor m sig a b f) :
    RelObject m sig a ∧ RelObject m sig b := by
  obtain ⟨_,_,H⟩ := H
  exact relmap_objects H

theorem relsource_iff {sig a b f : A} (H : RelMor m sig a b f) (x : A) :
    RelSource m sig f x ↔ x=a := by
  constructor
  · rintro ⟨y,K⟩; exact (relmor_endpoints K H).1
  · rintro rfl; exact ⟨b,H⟩

theorem reltarget_iff {sig a b f : A} (H : RelMor m sig a b f) (x : A) :
    RelTarget m sig f x ↔ x=b := by
  constructor
  · rintro ⟨y,K⟩; exact (relmor_endpoints K H).2
  · rintro rfl; exact ⟨a,H⟩

def HasRelationalCategories (m : Membership A) : Prop :=
  ∀ sig : A, SignatureAtTwo m sig → ∃ a d,
    CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
    Rep m 3 d.objects (RelObject m sig) ∧ Rep m 3 d.arrows (RelArrow m sig) ∧
    ExactBin m 3 d.source (RelSource m sig) ∧ ExactBin m 3 d.target (RelTarget m sig) ∧
    ExactBin m 3 d.ident (RelIdentity m sig) ∧ ExactTer m 3 d.comp (RelComposition m sig)

theorem has_relational_categories (U : GraphModel m) : HasRelationalCategories m := by
  intro sig _
  obtain ⟨d,O,A',S,T,I,C⟩ := relational_fields U sig
  have sr (f x : A) : Graph2 (gradeView m 1) d.source f x ↔ RelSource m sig f x := bin_read U.finite S f x
  have tr (f x : A) : Graph2 (gradeView m 1) d.target f x ↔ RelTarget m sig f x := bin_read U.finite T f x
  have ir (x f : A) : Graph2 (gradeView m 1) d.ident x f ↔ RelIdentity m sig x f := bin_read U.finite I x f
  have cr (g f h : A) : Graph3 (gradeView m 1) d.comp g f h ↔ RelComposition m sig g f h := ter_read U.finite C g f h
  have L : CatLaws (gradeView m 1) d := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · constructor
      · intro p hp
        obtain ⟨f,x,hp',y,H⟩ := (S p).mp hp
        exact ⟨f,x,hp',(A' f).mpr ⟨x,y,H⟩,(O x).mpr (relmor_objects H).1⟩
      · intro f hf
        obtain ⟨x,y,H⟩ := (A' f).mp hf
        exact ⟨x,⟨(O x).mpr (relmor_objects H).1,(sr f x).mpr ⟨y,H⟩⟩,
          fun x' hx => (relsource_iff H x').mp ((sr f x').mp hx.2)⟩
    · constructor
      · intro p hp
        obtain ⟨f,y,hp',x,H⟩ := (T p).mp hp
        exact ⟨f,y,hp',(A' f).mpr ⟨x,y,H⟩,(O y).mpr (relmor_objects H).2⟩
      · intro f hf
        obtain ⟨x,y,H⟩ := (A' f).mp hf
        exact ⟨y,⟨(O y).mpr (relmor_objects H).2,(tr f y).mpr ⟨x,H⟩⟩,
          fun y' hy => (reltarget_iff H y').mp ((tr f y').mp hy.2)⟩
    · constructor
      · intro p hp
        obtain ⟨x,f,hp',H⟩ := (I p).mp hp
        have M := rel_identity_mor U H
        exact ⟨x,f,hp',(O x).mpr (relmor_objects M).1,(A' f).mpr ⟨x,x,M⟩⟩
      · intro x hx
        obtain ⟨f,F⟩ := rel_identity_exists U ((O x).mp hx)
        have M := rel_identity_mor U F
        exact ⟨f,⟨(A' f).mpr ⟨x,x,M⟩,(ir x f).mpr F⟩,
          fun g hg => rel_identity_unique U ((ir x g).mp hg.2) F⟩
    · intro p hp
      obtain ⟨g,f,h,hp',H⟩ := (C p).mp hp
      obtain ⟨x,y,z,F,G,W⟩ := relcomp_mors H
      exact ⟨g,f,h,hp',⟨(A' g).mpr ⟨y,z,G⟩,(A' f).mpr ⟨x,y,F⟩,
        y,(tr f y).mpr ⟨x,F⟩,(sr g y).mpr ⟨z,G⟩⟩,(A' h).mpr ⟨x,z,W⟩⟩
    · rintro g f ⟨_,_,y,ht,hs⟩
      obtain ⟨x,F⟩ := (tr f y).mp ht
      obtain ⟨z,G⟩ := (sr g y).mp hs
      obtain ⟨h,H⟩ := relcomp_exists U F G
      obtain ⟨x',y',z',F',G',W⟩ := relcomp_mors H
      exact ⟨h,⟨(A' h).mpr ⟨x',z',W⟩,(cr g f h).mpr H⟩,
        fun k hk => relcomp_unique U ((cr g f k).mp hk.2) H⟩
    · intro g f h x H
      obtain ⟨a,b,c,F,G,W⟩ := relcomp_mors ((cr g f h).mp H)
      exact ⟨(sr h x).trans ((relsource_iff W x).trans ((sr f x).trans (relsource_iff F x)).symm),
        (tr h x).trans ((reltarget_iff W x).trans ((tr g x).trans (reltarget_iff G x)).symm)⟩
    · intro x f H
      have M := rel_identity_mor U ((ir x f).mp H)
      exact ⟨(sr f x).mpr ⟨x,M⟩,(tr f x).mpr ⟨x,M⟩⟩
    · intro f x i H I'
      obtain ⟨a,F⟩ := (tr f x).mp H
      exact (cr i f f).mpr (relcomp_left_unit U F ((ir x i).mp I'))
    · intro f x i H I'
      obtain ⟨b,F⟩ := (sr f x).mp H
      exact (cr f i f).mpr (relcomp_right_unit U F ((ir x i).mp I'))
    · intro k g f u v w z h1 h2 h3 h4
      exact relcomp_assoc U ((cr g f u).mp h1) ((cr k g v).mp h2) ((cr k u w).mp h3) ((cr v f z).mp h4)
  obtain ⟨a,ha⟩ := catRecord_exists (m := gradeView m 1) U.finite d
  exact ⟨a,d,ha,L,O,A',S,T,I,C⟩

theorem all_grade_relational_categories (U : UnlimitedTheory m) :
    ∀ n : Nat, HasRelationalCategories (gradeView m n) :=
  fun n => has_relational_categories (grade_view_model (of_unlimited U) n)

end MLEST.Feferman.Operational
