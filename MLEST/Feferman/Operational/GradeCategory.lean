import MLEST.Feferman.Operational.AllGrades

/-! A category of all grade-r category codes is collected one grade higher.
The first-order predicates below flatten record quantifiers to carrier
quantifiers, so the actual MLEST comprehension scheme applies. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def CatFlat (m : Membership A) (a : A) : Prop :=
  ∃ ob ar s t e k, CatRecord m a ⟨ob,ar,s,t,e,k⟩ ∧ CatLaws m ⟨ob,ar,s,t,e,k⟩

theorem cat_flat_iff (a : A) : CatFlat m a ↔ Category2 m a := by
  constructor
  · rintro ⟨ob,ar,s,t,e,k,h,l⟩; exact ⟨⟨ob,ar,s,t,e,k⟩,h,l⟩
  · rintro ⟨⟨ob,ar,s,t,e,k⟩,h,l⟩; exact ⟨ob,ar,s,t,e,k,h,l⟩

def FlatMaps (m : Membership A) (d : FunFields A) (c e : CatFields A) : Prop :=
  MapOn m d.objMap c.objects e.objects ∧ MapOn m d.arrMap c.arrows e.arrows ∧
    (∀ f f' x x', Graph2 m d.arrMap f f' → Graph2 m d.objMap x x' →
      Graph2 m c.source f x → Graph2 m e.source f' x') ∧
    (∀ f f' x x', Graph2 m d.arrMap f f' → Graph2 m d.objMap x x' →
      Graph2 m c.target f x → Graph2 m e.target f' x') ∧
    (∀ x x' i i', Graph2 m d.objMap x x' → Graph2 m c.ident x i →
      Graph2 m d.arrMap i i' → Graph2 m e.ident x' i') ∧
    (∀ g f h g' f' h', Graph3 m c.comp g f h → Graph2 m d.arrMap g g' →
      Graph2 m d.arrMap f f' → Graph2 m d.arrMap h h' → Graph3 m e.comp g' f' h')

def FlatFunLaws (m : Membership A) (d : FunFields A) : Prop :=
  ∃ ob ar s t e k ob' ar' s' t' e' k',
    CatRecord m d.dom ⟨ob,ar,s,t,e,k⟩ ∧ CatLaws m ⟨ob,ar,s,t,e,k⟩ ∧
    CatRecord m d.cod ⟨ob',ar',s',t',e',k'⟩ ∧ CatLaws m ⟨ob',ar',s',t',e',k'⟩ ∧
    FlatMaps m d ⟨ob,ar,s,t,e,k⟩ ⟨ob',ar',s',t',e',k'⟩

theorem flat_fun_laws_iff (d : FunFields A) : FlatFunLaws m d ↔ FunLaws m d := by
  constructor
  · rintro ⟨ob,ar,s,t,e,k,ob',ar',s',t',e',k',hc,hl,hd,hdL,rest⟩
    exact ⟨⟨ob,ar,s,t,e,k⟩,⟨ob',ar',s',t',e',k'⟩,hc,hl,hd,hdL,rest⟩
  · rintro ⟨⟨ob,ar,s,t,e,k⟩,⟨ob',ar',s',t',e',k'⟩,hc,hl,hd,hdL,rest⟩
    exact ⟨ob,ar,s,t,e,k,ob',ar',s',t',e',k',hc,hl,hd,hdL,rest⟩

def FunFlat (m : Membership A) (f : A) : Prop :=
  ∃ a b o h, FunRecord m f ⟨a,b,o,h⟩ ∧ FlatFunLaws m ⟨a,b,o,h⟩

theorem fun_flat_iff (f : A) : FunFlat m f ↔ Functor2 m f := by
  constructor
  · rintro ⟨a,b,o,h,hf,hl⟩; exact ⟨⟨a,b,o,h⟩,hf,(flat_fun_laws_iff _).mp hl⟩
  · rintro ⟨⟨a,b,o,h⟩,hf,hl⟩; exact ⟨a,b,o,h,hf,(flat_fun_laws_iff _).mpr hl⟩

def FlatComp (m : Membership A) (f g h : A) : Prop :=
  ∃ a b c o p o' p' o'' p'',
    FunRecord m f ⟨a,b,o,p⟩ ∧ FlatFunLaws m ⟨a,b,o,p⟩ ∧
    FunRecord m g ⟨b,c,o',p'⟩ ∧ FlatFunLaws m ⟨b,c,o',p'⟩ ∧
    FunRecord m h ⟨a,c,o'',p''⟩ ∧ FlatFunLaws m ⟨a,c,o'',p''⟩ ∧
    PointwiseComposite m o o' o'' ∧ PointwiseComposite m p p' p''

theorem flat_comp_iff (f g h : A) : FlatComp m f g h ↔ Comp2 m f g h := by
  constructor
  · rintro ⟨a,b,c,o,p,o',p',o'',p'',hf,hfl,hg,hgl,hh,hhl,ho,hp⟩
    exact ⟨⟨a,b,o,p⟩,⟨b,c,o',p'⟩,⟨a,c,o'',p''⟩,hf,(flat_fun_laws_iff _).mp hfl,
      hg,(flat_fun_laws_iff _).mp hgl,hh,(flat_fun_laws_iff _).mp hhl,rfl,rfl,rfl,ho,hp⟩
  · rintro ⟨⟨a,b,o,p⟩,⟨b',c,o',p'⟩,⟨a',c',o'',p''⟩,hf,hfl,hg,hgl,hh,hhl,hm,hd,hc,ho,hp⟩
    change b=b' at hm; change a'=a at hd; change c'=c at hc
    subst b'; subst a'; subst c'
    exact ⟨a,b,c,o,p,o',p',o'',p'',hf,(flat_fun_laws_iff _).mpr hfl,
      hg,(flat_fun_laws_iff _).mpr hgl,hh,(flat_fun_laws_iff _).mpr hhl,ho,hp⟩

def FlatSource (m : Membership A) (f a : A) : Prop :=
  ∃ b o h, FunRecord m f ⟨a,b,o,h⟩ ∧ FlatFunLaws m ⟨a,b,o,h⟩
def FlatTarget (m : Membership A) (f b : A) : Prop :=
  ∃ a o h, FunRecord m f ⟨a,b,o,h⟩ ∧ FlatFunLaws m ⟨a,b,o,h⟩
def FlatUnit (m : Membership A) (a i : A) : Prop :=
  (∃ o h, FunRecord m i ⟨a,a,o,h⟩ ∧ FlatFunLaws m ⟨a,a,o,h⟩) ∧
    (∀ f h, FlatComp m i f h → h=f) ∧ (∀ f h, FlatComp m f i h → h=f)

theorem flat_unit_iff (a i : A) : FlatUnit m a i ↔ UnitAt m a i := by
  constructor
  · rintro ⟨⟨o,h,hr,hl⟩,h1,h2⟩
    exact ⟨⟨⟨a,a,o,h⟩,hr,(flat_fun_laws_iff _).mp hl,rfl,rfl⟩,
      fun f h hc => h1 f h ((flat_comp_iff _ _ _).mpr hc),fun f h hc => h2 f h ((flat_comp_iff _ _ _).mpr hc)⟩
  · rintro ⟨⟨⟨a',b',o,h⟩,hr,hl,ha,hb⟩,h1,h2⟩
    change a'=a at ha; change b'=a at hb; subst a'; subst b'
    exact ⟨⟨o,h,hr,(flat_fun_laws_iff _).mpr hl⟩,fun f h hc => h1 f h ((flat_comp_iff _ _ _).mp hc),
      fun f h hc => h2 f h ((flat_comp_iff _ _ _).mp hc)⟩

-- All six fields are represented at level three by finite L2 formulas.
-- This is not an assertion of a same-grade global composition table.
set_option maxHeartbeats 32000000 in
 theorem raised_category_fields (U : GraphModel m) :
    ∃ d : CatFields A, Rep m 3 d.objects (Category2 m) ∧ Rep m 3 d.arrows (Functor2 m) ∧
      ExactBin m 3 d.source (FlatSource m) ∧ ExactBin m 3 d.target (FlatTarget m) ∧
      ExactBin m 3 d.ident (UnitAt m) ∧ ExactTer m 3 d.comp (fun g f h => Comp2 m f g h) := by
  have ob : ∃ x, Rep m 3 x (CatFlat m) := by apply graph_comprehend U.core (by decide); fo_graph
  have ar : ∃ x, Rep m 3 x (FunFlat m) := by apply graph_comprehend U.core (by decide); fo_graph
  have src : ∃ x, ExactBin m 3 x (FlatSource m) := by apply graph_comprehend U.core (by decide); fo_graph
  have tgt : ∃ x, ExactBin m 3 x (FlatTarget m) := by apply graph_comprehend U.core (by decide); fo_graph
  have idt : ∃ x, ExactBin m 3 x (FlatUnit m) := by apply graph_comprehend U.core (by decide); fo_graph
  have cmp : ∃ x, ExactTer m 3 x (fun g f h => FlatComp m f g h) := by apply graph_comprehend U.core (by decide); fo_graph
  obtain ⟨ob,ho⟩ := ob; obtain ⟨ar,ha⟩ := ar
  obtain ⟨src,hs⟩ := src; obtain ⟨tgt,ht⟩ := tgt
  obtain ⟨idt,hi⟩ := idt; obtain ⟨cmp,hc⟩ := cmp
  refine ⟨⟨ob,ar,src,tgt,idt,cmp⟩,fun x => (ho x).trans (cat_flat_iff x),
    fun x => (ha x).trans (fun_flat_iff x),hs,ht,?_,?_⟩
  · intro p; exact (hi p).trans (exists_congr fun a => exists_congr fun i => and_congr Iff.rfl (flat_unit_iff a i))
  · intro p; exact (hc p).trans (exists_congr fun g => exists_congr fun f => exists_congr fun h => and_congr Iff.rfl (flat_comp_iff f g h))

-- These two readouts agree with the endpoint fields of any valid record.
theorem source_flat_record {f a : A} {d : FunFields A} (hd : FunRecord m f d) (hl : FunLaws m d) :
    FlatSource m f a ↔ d.dom=a := by
  constructor
  · rintro ⟨b,o,h,hr,_⟩
    exact congrArg FunFields.dom (funRecord_unique hd hr)
  · intro ha; cases d with | mk x b o h =>
      change x=a at ha; subst x; exact ⟨b,o,h,hd,(flat_fun_laws_iff _).mpr hl⟩

theorem target_flat_record {f b : A} {d : FunFields A} (hd : FunRecord m f d) (hl : FunLaws m d) :
    FlatTarget m f b ↔ d.cod=b := by
  constructor
  · rintro ⟨a,o,h,hr,_⟩
    exact congrArg FunFields.cod (funRecord_unique hd hr)
  · intro hb; cases d with | mk a y o h =>
      change y=b at hb; subst y; exact ⟨a,o,h,hd,(flat_fun_laws_iff _).mpr hl⟩

-- A genuine category at level three of all level-two category codes.
-- Applying this theorem in a grade view gives the r+1/r theorem.
theorem raised_category (U : GraphModel m) :
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (Category2 m) ∧ Rep m 3 d.arrows (Functor2 m) := by
  obtain ⟨d,ho,ha,hs,ht,hi,hc⟩ := raised_category_fields U
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  have e1 := U.core.ext1
  have e2 := U.core.ext 2 le_rfl
  have fs := U.finite
  have sread (f a : A) : Graph2 (gradeView m 1) d.source f a ↔ FlatSource m f a := bin_read fs hs f a
  have tread (f a : A) : Graph2 (gradeView m 1) d.target f a ↔ FlatTarget m f a := bin_read fs ht f a
  have iread (a i : A) : Graph2 (gradeView m 1) d.ident a i ↔ UnitAt m a i := bin_read fs hi a i
  have cread (g f h : A) : Graph3 (gradeView m 1) d.comp g f h ↔ Comp2 m f g h := ter_read fs hc g f h
  have ss {f : A} {D : FunFields A} (hr : FunRecord m f D) (hl : FunLaws m D) (a : A) :
      Graph2 (gradeView m 1) d.source f a ↔ D.dom=a := (sread f a).trans (source_flat_record hr hl)
  have tt {f : A} {D : FunFields A} (hr : FunRecord m f D) (hl : FunLaws m D) (a : A) :
      Graph2 (gradeView m 1) d.target f a ↔ D.cod=a := (tread f a).trans (target_flat_record hr hl)
  have smap : MapOn (gradeView m 1) d.source d.arrows d.objects := by
    constructor
    · intro p hp
      obtain ⟨f,a,hp',b,o,h,hr,hl⟩ := (hs p).mp hp
      have L := (flat_fun_laws_iff _).mp hl
      exact ⟨f,a,hp',(ha f).mpr ⟨_,hr,L⟩,(ho a).mpr (functor_domain_category (f := f) L)⟩
    · intro f hf
      obtain ⟨D,hr,hl⟩ := (ha f).mp hf
      exact ⟨D.dom,⟨(ho _).mpr (functor_domain_category (f := f) hl),(ss hr hl _).mpr rfl⟩,
        fun a h => ((ss hr hl a).mp h.2).symm⟩
  have tmap : MapOn (gradeView m 1) d.target d.arrows d.objects := by
    constructor
    · intro p hp
      obtain ⟨f,b,hp',a,o,h,hr,hl⟩ := (ht p).mp hp
      have L := (flat_fun_laws_iff _).mp hl
      exact ⟨f,b,hp',(ha f).mpr ⟨_,hr,L⟩,(ho b).mpr (functor_codomain_category L)⟩
    · intro f hf
      obtain ⟨D,hr,hl⟩ := (ha f).mp hf
      exact ⟨D.cod,⟨(ho _).mpr (functor_codomain_category hl),(tt hr hl _).mpr rfl⟩,
        fun a h => ((tt hr hl a).mp h.2).symm⟩
  have imap : MapOn (gradeView m 1) d.ident d.objects d.arrows := by
    constructor
    · intro p hp
      obtain ⟨a,i,hp',hu⟩ := (hi p).mp hp
      exact ⟨a,i,hp',(ho _).mpr (unit_categories hu).1,(ha _).mpr (unit_categories hu).2⟩
    · intro a hab
      obtain ⟨i,hu,huniq⟩ := unit_exists_unique e1 e2 sep fs ((ho a).mp hab)
      exact ⟨i,⟨(ha i).mpr (unit_categories hu).2,(iread a i).mpr hu⟩,fun j hj => huniq j ((iread a j).mp hj.2)⟩
  have L : CatLaws (gradeView m 1) d := by
    refine ⟨smap,tmap,imap,?_,?_,?_,?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨g,f,h,hp',hco⟩ := (hc p).mp hp
      obtain ⟨D,E,W,hd,hdl,he,hel,hw,hwl,hm,_⟩ := hco
      exact ⟨g,f,h,hp',⟨(ha g).mpr ⟨E,he,hel⟩,(ha f).mpr ⟨D,hd,hdl⟩,
        D.cod,(tt hd hdl _).mpr rfl,(ss he hel _).mpr hm.symm⟩,(ha h).mpr ⟨W,hw,hwl⟩⟩
    · rintro g f ⟨hg,hf,x,hx,hy⟩
      obtain ⟨D,hd,hdl⟩ := (ha f).mp hf
      obtain ⟨E,he,hel⟩ := (ha g).mp hg
      have hm := ((tt hd hdl x).mp hx).trans ((ss he hel x).mp hy).symm
      obtain ⟨h,hco⟩ := composite_functor sep fs hd hdl he hel hm
      have hh : m 3 h d.arrows := by
        obtain ⟨_,_,W,_,_,_,_,hw,hwl,_⟩ := hco
        exact (ha h).mpr ⟨W,hw,hwl⟩
      exact ⟨h,⟨hh,(cread g f h).mpr hco⟩,fun w hw => comp_unique e1 e2 ((cread g f w).mp hw.2) hco⟩
    · intro g f h x hh
      obtain ⟨D,E,W,hd,hdl,he,hel,hw,hwl,_,hdm,hcm,_⟩ := (cread g f h).mp hh
      exact ⟨by rw [ss hw hwl x,ss hd hdl x,hdm],by rw [tt hw hwl x,tt he hel x,hcm]⟩
    · intro a i hu
      obtain ⟨⟨D,hd,hl,hdm,hcm⟩,_,_⟩ := (iread a i).mp hu
      exact ⟨(ss hd hl a).mpr hdm,(tt hd hl a).mpr hcm⟩
    · intro f a i hfa hi'
      obtain ⟨a',o,h,hr,hl⟩ := (tread f a).mp hfa
      obtain ⟨⟨E,he,hel,hed,_⟩,_,hr'⟩ := (iread a i).mp hi'
      obtain ⟨z,hco⟩ := composite_functor sep fs hr ((flat_fun_laws_iff _).mp hl) he hel hed.symm
      have eq := hr' f z hco; subst z
      exact (cread i f f).mpr hco
    · intro f a i hfa hi'
      obtain ⟨b,o,h,hr,hl⟩ := (sread f a).mp hfa
      obtain ⟨⟨E,he,hel,_,hec⟩,hr',_⟩ := (iread a i).mp hi'
      obtain ⟨z,hco⟩ := composite_functor sep fs he hel hr ((flat_fun_laws_iff _).mp hl) hec
      have eq := hr' f z hco; subst z
      exact (cread f i f).mpr hco
    · intro k g f u v w z h1 h2 h3 h4
      exact comp_associative e1 e2 ((cread g f u).mp h1) ((cread k g v).mp h2)
        ((cread k u w).mp h3) ((cread v f z).mp h4)
  obtain ⟨a,hra⟩ := catRecord_exists (m := gradeView m 1) fs d
  exact ⟨a,d,hra,L,ho,ha⟩

theorem all_grade_categories (U : UnlimitedTheory m) (n : Nat) :
    ∃ a d, CatRecord (gradeView (gradeView m n) 1) a d ∧ CatLaws (gradeView (gradeView m n) 1) d ∧
      Rep (gradeView m n) 3 d.objects (Category2 (gradeView m n)) ∧
      Rep (gradeView m n) 3 d.arrows (Functor2 (gradeView m n)) :=
  raised_category (grade_view_model (of_unlimited U) n)

end MLEST.Feferman.Operational
