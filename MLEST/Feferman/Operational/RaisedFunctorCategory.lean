import MLEST.Feferman.Operational.GradeCategory
import MLEST.InternalCylinderTripleFiller

/-! General functor categories at a raised grade. The finite cylinder
geometry and its filler proofs are unchanged. The six fields are obtained
by finite lower-language comprehension instead of a same-grade table. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def BetweenFlat (m : Membership A) (a b f : A) : Prop :=
  ∃ o h, FunRecord m f ⟨a,b,o,h⟩ ∧ FlatFunLaws m ⟨a,b,o,h⟩

theorem between_flat_iff (a b f : A) : BetweenFlat m a b f ↔ Between m a b f := by
  constructor
  · rintro ⟨o,h,hr,hl⟩
    exact ⟨⟨a,b,o,h⟩,hr,(flat_fun_laws_iff _).mp hl,rfl,rfl⟩
  · rintro ⟨⟨a',b',o,h⟩,hr,hl,ha,hb⟩
    change a'=a at ha; change b'=b at hb
    subst a'; subst b'
    exact ⟨o,h,hr,(flat_fun_laws_iff _).mpr hl⟩

def RaisedRestriction (m : Membership A) (a b c face f g : A) : Prop :=
  Between m b c f ∧ Between m a c g ∧ Restrict m face f g

def FlatRaisedRestriction (m : Membership A) (a b c face f g : A) : Prop :=
  BetweenFlat m b c f ∧ BetweenFlat m a c g ∧ FlatComp m face f g

theorem raised_restriction_flat_iff (a b c face f g : A) :
    FlatRaisedRestriction m a b c face f g ↔ RaisedRestriction m a b c face f g := by
  unfold FlatRaisedRestriction RaisedRestriction Restrict
  exact and_congr (between_flat_iff b c f)
    (and_congr (between_flat_iff a c g) (flat_comp_iff face f g))

def FlatTriangle {a : A} (C : CylinderGeometry m a) (b f g h : A) : Prop :=
  ∃ w, BetweenFlat m C.two b w ∧ FlatComp m C.e01 w f ∧
    FlatComp m C.e12 w g ∧ FlatComp m C.e02 w h

theorem flat_triangle_iff {a : A} (C : CylinderGeometry m a) (b f g h : A) :
    FlatTriangle C b f g h ↔ C.Triangle b f g h := by
  unfold FlatTriangle CylinderGeometry.Triangle Restrict
  exact exists_congr fun w => and_congr (between_flat_iff C.two b w)
    (and_congr (flat_comp_iff C.e01 w f)
      (and_congr (flat_comp_iff C.e12 w g) (flat_comp_iff C.e02 w h)))

set_option maxHeartbeats 32000000 in
theorem raised_between_rep (U : GraphModel m) (a b : A) :
    ∃ ob, Rep m 3 ob (Between m a b) := by
  have E : ∃ ob, Rep m 3 ob (BetweenFlat m a b) := by
    apply graph_comprehend U.core (by decide)
    fo_graph
  obtain ⟨ob,E⟩ := E
  exact ⟨ob,fun f => (E f).trans (between_flat_iff a b f)⟩

set_option maxHeartbeats 32000000 in
theorem raised_restriction_rep (U : GraphModel m) (a b c face : A) :
    ∃ e, ExactBin m 3 e (RaisedRestriction m a b c face) := by
  have E : ∃ e, ExactBin m 3 e (FlatRaisedRestriction m a b c face) := by
    apply graph_comprehend U.core (by decide)
    fo_graph
  obtain ⟨e,E⟩ := E
  exact ⟨e,fun p => (E p).trans (exists_congr fun f => exists_congr fun g =>
    and_congr Iff.rfl (raised_restriction_flat_iff a b c face f g))⟩

set_option maxHeartbeats 32000000 in
theorem raised_triangle_rep (U : GraphModel m) {a : A} (C : CylinderGeometry m a) (b : A) :
    ∃ e, ExactTer m 3 e (fun g f h => C.Triangle b f g h) := by
  have E : ∃ e, ExactTer m 3 e (fun g f h => FlatTriangle C b f g h) := by
    apply graph_comprehend U.core (by decide)
    fo_graph
  obtain ⟨e,E⟩ := E
  exact ⟨e,fun p => (E p).trans (exists_congr fun g => exists_congr fun f => exists_congr fun h =>
    and_congr Iff.rfl (flat_triangle_iff C b f g h))⟩

-- The exact restriction graph is a map in the RAISED category, but its
-- values are computed from LOWER-grade functors and their compositions.
theorem raised_restriction_map (U : GraphModel m) {a b c face dom cod e : A}
    (H : Between m a b face) (D : Rep m 3 dom (Between m b c))
    (E : Rep m 3 cod (Between m a c))
    (G : ExactBin m 3 e (RaisedRestriction m a b c face)) :
    MapOn (gradeView m 1) e dom cod := by
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  have read (f g : A) : Graph2 (gradeView m 1) e f g ↔ RaisedRestriction m a b c face f g :=
    bin_read U.finite G f g
  constructor
  · intro p hp
    obtain ⟨f,g,hp',hf,hg,_⟩ := (G p).mp hp
    exact ⟨f,g,hp',(D f).mpr hf,(E g).mpr hg⟩
  · intro f hf
    obtain ⟨g,hg,hu⟩ := restrict_exists_unique U.core.ext1 (U.core.ext 2 le_rfl) sep U.finite H ((D f).mp hf)
    have hgt := restrict_between H ((D f).mp hf) hg
    exact ⟨g,⟨(E g).mpr hgt,(read f g).mpr ⟨(D f).mp hf,hgt,hg⟩⟩,
      fun z hz => hu z ((read f z).mp hz.2).2.2⟩

-- This retains all the exact endpoint/composition specifications in the
-- original cylinder theorem, but the six category fields use membership 3.
def HasRaisedFunctorCategory {a : A} (C : CylinderGeometry m a) (b : A) : Prop :=
  ∃ K d, CatRecord (gradeView m 1) K d ∧ CatLaws (gradeView m 1) d ∧
    Rep m 3 d.objects (Between m a b) ∧ Rep m 3 d.arrows (Between m C.one b) ∧
    (∀ x y, Graph2 (gradeView m 1) d.source x y ↔ Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s0 x y) ∧
    (∀ x y, Graph2 (gradeView m 1) d.target x y ↔ Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s1 x y) ∧
    (∀ x y, Graph2 (gradeView m 1) d.ident x y ↔ Between m a b x ∧ Between m C.one b y ∧ Restrict m C.pr x y) ∧
    (∀ g f h, Graph3 (gradeView m 1) d.comp g f h ↔ C.Triangle b f g h)

set_option maxHeartbeats 32000000 in
theorem raised_functor_category (U : GraphModel m) {a b : A} (C : CylinderGeometry m a)
    (fill : C.Fillers b) : HasRaisedFunctorCategory C b := by
  have ext1 := U.core.ext1
  have ext2 := U.core.ext 2 le_rfl
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  have finite := U.finite
  obtain ⟨ob,hob⟩ := raised_between_rep U a b
  obtain ⟨ar,har⟩ := raised_between_rep U C.one b
  obtain ⟨src,hs⟩ := raised_restriction_rep U a C.one b C.s0
  obtain ⟨tgt,ht⟩ := raised_restriction_rep U a C.one b C.s1
  obtain ⟨idt,hi⟩ := raised_restriction_rep U C.one a b C.pr
  obtain ⟨cmp,hc⟩ := raised_triangle_rep U C b
  have sSpec (x y : A) : Graph2 (gradeView m 1) src x y ↔
      Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s0 x y := bin_read finite hs x y
  have tSpec (x y : A) : Graph2 (gradeView m 1) tgt x y ↔
      Between m C.one b x ∧ Between m a b y ∧ Restrict m C.s1 x y := bin_read finite ht x y
  have iSpec (x y : A) : Graph2 (gradeView m 1) idt x y ↔
      Between m a b x ∧ Between m C.one b y ∧ Restrict m C.pr x y := bin_read finite hi x y
  have cSpec (g f h : A) : Graph3 (gradeView m 1) cmp g f h ↔ C.Triangle b f g h := ter_read finite hc g f h
  let d : CatFields A := ⟨ob,ar,src,tgt,idt,cmp⟩
  have composable (g f : A) : Composable (gradeView m 1) d g f ↔
      Between m C.one b g ∧ Between m C.one b f ∧ C.Compatible f g := by
    constructor
    · rintro ⟨hg,hf,x,hx,hy⟩
      exact ⟨(har g).mp hg,(har f).mp hf,x,((tSpec f x).mp hx).2.2,((sSpec g x).mp hy).2.2⟩
    · rintro ⟨hg,hf,x,hx,hy⟩
      have hxb := restrict_between C.s1Typed hf hx
      exact ⟨(har g).mpr hg,(har f).mpr hf,x,(tSpec f x).mpr ⟨hf,hxb,hx⟩,
        (sSpec g x).mpr ⟨hg,hxb,hy⟩⟩
  have laws : CatLaws (gradeView m 1) d := by
    refine ⟨raised_restriction_map U C.s0Typed har hob hs,
      raised_restriction_map U C.s1Typed har hob ht,
      raised_restriction_map U C.prTyped hob har hi,?_,?_,?_,?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨g,f,h,hp',T⟩ := (hc p).mp hp
      obtain ⟨hf,hg,hh⟩ := C.triangle_typed T
      exact ⟨g,f,h,hp',(composable g f).mpr ⟨hg,hf,C.triangle_compatible ext1 ext2 sep finite T⟩,
        (har h).mpr hh⟩
    · intro g f hg
      obtain ⟨hg,hf,hfg⟩ := (composable g f).mp hg
      obtain ⟨h,hT,huniq⟩ := C.triangle_exists_unique ext1 ext2 sep finite fill hf hg hfg
      refine ⟨h,⟨(har h).mpr (C.triangle_typed hT).2.2,(cSpec g f h).mpr hT⟩,?_⟩
      intro k hk
      exact huniq k ((cSpec g f k).mp hk.2)
    · intro g f h x hc'
      have T := (cSpec g f h).mp hc'
      obtain ⟨hf,hg,hh⟩ := C.triangle_typed T
      have hsrc := C.triangle_source ext1 ext2 sep finite (x := x) T
      have htgt := C.triangle_target ext1 ext2 sep finite (x := x) T
      constructor
      · rw [sSpec h x,sSpec f x]
        exact ⟨fun h' => ⟨hf,h'.2.1,hsrc.mp h'.2.2⟩,fun h' => ⟨hh,h'.2.1,hsrc.mpr h'.2.2⟩⟩
      · rw [tSpec h x,tSpec g x]
        exact ⟨fun h' => ⟨hg,h'.2.1,htgt.mp h'.2.2⟩,fun h' => ⟨hh,h'.2.1,htgt.mpr h'.2.2⟩⟩
    · intro x i hi'
      obtain ⟨hx,h_i,hi'⟩ := (iSpec x i).mp hi'
      obtain ⟨h0,h1⟩ := C.constant_endpoints ext1 ext2 sep finite hx hi'
      exact ⟨(sSpec i x).mpr ⟨h_i,hx,h0⟩,(tSpec i x).mpr ⟨h_i,hx,h1⟩⟩
    · intro f x i hf hi'
      obtain ⟨hf,_,hx⟩ := (tSpec f x).mp hf
      obtain ⟨_,_,hi'⟩ := (iSpec x i).mp hi'
      exact (cSpec i f f).mpr (C.triangle_right_unit ext1 ext2 sep finite hf hx hi')
    · intro f x i hf hi'
      obtain ⟨hf,_,hx⟩ := (sSpec f x).mp hf
      obtain ⟨_,_,hi'⟩ := (iSpec x i).mp hi'
      exact (cSpec f i f).mpr (C.triangle_left_unit ext1 ext2 sep finite hf hx hi')
    · intro k g f u v w z h1 h2 h3 h4
      exact C.triangles_associative ext1 ext2 sep finite fill ((cSpec g f u).mp h1)
        ((cSpec k g v).mp h2) ((cSpec k u w).mp h3) ((cSpec v f z).mp h4)
  obtain ⟨K,hK⟩ := catRecord_exists (m := gradeView m 1) finite d
  exact ⟨K,d,hK,laws,hob,har,sSpec,tSpec,iSpec,cSpec⟩

def HasAllRaisedFunctorCategories (m : Membership A) : Prop :=
  ∀ a b, Category2 m a → Category2 m b →
    ∃ C : CylinderGeometry m a, HasRaisedFunctorCategory C b

theorem all_raised_functor_categories (U : GraphModel m) : HasAllRaisedFunctorCategories m := by
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  intro a b ha hb
  obtain ⟨C,fill⟩ := has_concrete_cylinder_geometry U.core.ext1 (U.core.ext 2 le_rfl) sep U.finite a ha
  exact ⟨C,raised_functor_category U C (fill b hb)⟩

theorem all_grade_functor_categories (U : UnlimitedTheory m) :
    ∀ n : Nat, HasAllRaisedFunctorCategories (gradeView m n) :=
  fun n => all_raised_functor_categories (grade_view_model (of_unlimited U) n)

end MLEST.Feferman.Operational
