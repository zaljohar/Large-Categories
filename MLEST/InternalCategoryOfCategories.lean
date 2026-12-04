import MLEST.InternalCategoryLaws
import MLEST.AuxiliaryCompositionTable

/-! Internal (not external Lean) category of all exact category records.
Everything collected by comprehension is a formula with fixed containers.
This checkpoint depends on the still-unverified exact-table construction. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}

/-- Composition relation read from the fixed Γ (in the functor order). -/
def tableRelFormula (Γ : A) (f g h : Term A) : Formula A :=
  .ex 12 (.conj (cTriple f g h (.var 12)) (.mem 2 (.var 12) (.par Γ)))

/-- The unit criterion is entirely in first membership plus fixed tests
against the arrow collection and Γ. Slots 1,2 are object and identity;
slots 7,8 are universally quantified arbitrary functor/result labels. -/
def unitFormula (ar Γ : A) : Formula A :=
  let left : Formula A := .all 7 (.all 8 (.impl
    (tableRelFormula Γ (.var 2) (.var 7) (.var 8)) (.eq (.var 8) (.var 7))))
  let right : Formula A := .all 7 (.all 8 (.impl
    (tableRelFormula Γ (.var 7) (.var 2) (.var 8)) (.eq (.var 8) (.var 7))))
  .ex 1 (.ex 2 (.ex 3 (.ex 4
    (.conj (cPair (.var 1) (.var 2) (.var 0))
      (.conj (.mem 2 (.var 2) (.par ar))
        (.conj (cFunRecord (.var 2) (.var 1) (.var 1) (.var 3) (.var 4))
          (.conj left right)))))))

theorem table_relation (finite : FirstFiniteSets m) {Γ : A} (ht : ExactTable m Γ) (f g h : A) :
    (∃ p, Triple1 m f g h p ∧ m 2 p Γ) ↔ Comp2 m f g h := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨f',g',h',hp',hc⟩ := (ht p).mp hm
    obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hp'
    exact hc
  · intro hc
    obtain ⟨p,hp⟩ := exists_triple finite f g h
    exact ⟨p,hp,(ht p).mpr ⟨f,g,h,hp,hc⟩⟩

private theorem tableRel_left (finite : FirstFiniteSets m) {Γ : A} (ht : ExactTable m Γ)
    (v : Nat → A) :
    (tableRelFormula Γ (.var 2) (.var 7) (.var 8)).eval m v ↔
      Comp2 m (v 2) (v 7) (v 8) := by
  refine Iff.trans ?_ (table_relation finite ht _ _ _)
  simp [tableRelFormula, cTriple, cPair, cSingle, cDouble, Formula.eval, Term.eval,
    put, Triple1, Pair1, Singleton1, Doubleton1, Rep]

private theorem tableRel_right (finite : FirstFiniteSets m) {Γ : A} (ht : ExactTable m Γ)
    (v : Nat → A) :
    (tableRelFormula Γ (.var 7) (.var 2) (.var 8)).eval m v ↔
      Comp2 m (v 7) (v 2) (v 8) := by
  refine Iff.trans ?_ (table_relation finite ht _ _ _)
  simp [tableRelFormula, cTriple, cPair, cSingle, cDouble, Formula.eval, Term.eval,
    put, Triple1, Pair1, Singleton1, Doubleton1, Rep]

set_option maxHeartbeats 8000000 in
theorem unit_rep (sep : FixedContainerComp m) (finite : FirstFiniteSets m)
    {ar Γ : A} (har : Rep m 2 ar (Functor2 m)) (ht : ExactTable m Γ) :
    ∃ idt, Rep m 2 idt (fun p => ∃ a i, Pair1 m a i p ∧ UnitAt m a i) := by
  obtain ⟨idt,hi⟩ := sep (unitFormula ar Γ) (by
    simp [unitFormula,tableRelFormula,cFunRecord,cTriple,cPair,cSingle,cDouble,FixedContainerFormula])
  refine ⟨idt,?_⟩
  intro p
  have hq : (unitFormula ar Γ).sat m p ↔ ∃ a i o r, Pair1 m a i p ∧ m 2 i ar ∧
      FunRecord m i ⟨a,a,o,r⟩ ∧ (∀ f h, Comp2 m i f h → h = f) ∧
      (∀ f h, Comp2 m f i h → h = f) := by
    simp [unitFormula,cFunRecord,cPair,cSingle,cDouble,Formula.sat,
      Formula.eval,Term.eval,put,FunRecord,Pair1,Singleton1,Doubleton1,Rep,
      tableRel_left finite ht, tableRel_right finite ht]
  refine (hi p).trans (hq.trans ?_)
  constructor
  · rintro ⟨a,i,o,r,hp,ha,hr,h1,h2⟩
    obtain ⟨d,hd,hl⟩ := (har i).mp ha
    have eq := funRecord_unique hd hr
    subst d
    exact ⟨a,i,hp,⟨⟨_,hr,hl,rfl,rfl⟩,h1,h2⟩⟩
  · rintro ⟨a,i,hp,⟨⟨d,hd,hl,hs,ht'⟩,h1,h2⟩⟩
    cases d with | mk dom cod obj arr =>
      change dom = a at hs
      change cod = a at ht'
      subst dom; subst cod
      exact ⟨a,i,obj,arr,hp,(har i).mpr ⟨_,hd,hl⟩,hd,h1,h2⟩

theorem unit_graph (finite : FirstFiniteSets m) {idt : A}
    (hi : Rep m 2 idt (fun p => ∃ a i, Pair1 m a i p ∧ UnitAt m a i)) (a i : A) :
    Graph2 m idt a i ↔ UnitAt m a i := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨b,j,hq,hu⟩ := (hi p).mp hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hq
    exact hu
  · intro hu
    obtain ⟨p,hp⟩ := exists_pair finite a i
    exact ⟨p,hp,(hi p).mpr ⟨a,i,hp,hu⟩⟩

theorem unit_categories {a i : A} (hu : UnitAt m a i) : Category2 m a ∧ Functor2 m i := by
  obtain ⟨⟨d,hd,hl,hs,_⟩,_,_⟩ := hu
  exact ⟨hs ▸ functor_domain_category (f := i) hl,⟨d,hd,hl⟩⟩

theorem unit_map (ext1 : Ext m 1) (ext2 : Ext m 2) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) {ob ar idt : A}
    (hob : Rep m 2 ob (Category2 m)) (har : Rep m 2 ar (Functor2 m))
    (hi : Rep m 2 idt (fun p => ∃ a i, Pair1 m a i p ∧ UnitAt m a i)) : MapOn m idt ob ar := by
  constructor
  · intro p hp
    obtain ⟨a,i,hp',hu⟩ := (hi p).mp hp
    exact ⟨a,i,hp',(hob a).mpr (unit_categories hu).1,(har i).mpr (unit_categories hu).2⟩
  · intro a ha
    obtain ⟨i,hu,huniq⟩ := unit_exists_unique ext1 ext2 sep finite ((hob a).mp ha)
    refine ⟨i,⟨(har i).mpr (unit_categories hu).2,(unit_graph finite hi a i).mpr hu⟩,?_⟩
    intro j hj
    exact huniq j ((unit_graph finite hi a j).mp hj.2)

theorem category_comp_graph (finite : FirstFiniteSets m) {cmp : A}
    (hc : Rep m 2 cmp (fun p => ∃ g f h, Triple1 m g f h p ∧ Comp2 m f g h)) (g f h : A) :
    Graph3 m cmp g f h ↔ Comp2 m f g h := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨g',f',h',hq,hcomp⟩ := (hc p).mp hm
    obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hq
    exact hcomp
  · intro hcomp
    obtain ⟨p,hp⟩ := exists_triple finite g f h
    exact ⟨p,hp,(hc p).mpr ⟨g,f,h,hp,hcomp⟩⟩

/-- Each endpoint graph of a functor agrees with its decoded fields. -/
theorem endpoint_of_record {ar f : A} {source : Bool} {d : FunFields A}
    (ha : m 2 f ar) (hd : FunRecord m f d) (a : A) :
    ArrowEndpoint (m := m) source ar f a ↔ Endpoint source d = a := by
  constructor
  · rintro ⟨_,e,he,hs⟩
    have eq := funRecord_unique hd he
    subst e
    exact hs
  · intro hs; exact ⟨ha,d,hd,hs⟩

theorem category_laws (ext1 : Ext m 1) (ext2 : Ext m 2) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) {ob ar src tgt idt cmp : A}
    (hob : Rep m 2 ob (Category2 m)) (har : Rep m 2 ar (Functor2 m))
    (hs : Rep m 2 src (fun p => ∃ f a, Pair1 m f a p ∧ ArrowEndpoint (m := m) true ar f a))
    (ht : Rep m 2 tgt (fun p => ∃ f a, Pair1 m f a p ∧ ArrowEndpoint (m := m) false ar f a))
    (hi : Rep m 2 idt (fun p => ∃ a i, Pair1 m a i p ∧ UnitAt m a i))
    (hc : Rep m 2 cmp (fun p => ∃ g f h, Triple1 m g f h p ∧ Comp2 m f g h)) :
    CatLaws m ⟨ob,ar,src,tgt,idt,cmp⟩ := by
  have sourceSpec {f : A} {d : FunFields A} (hd : FunRecord m f d) (hl : FunLaws m d) (a : A) :
      Graph2 m src f a ↔ d.dom = a :=
    (endpoint_graph finite hs f a).trans (endpoint_of_record ((har f).mpr ⟨d,hd,hl⟩) hd a)
  have targetSpec {f : A} {d : FunFields A} (hd : FunRecord m f d) (hl : FunLaws m d) (a : A) :
      Graph2 m tgt f a ↔ d.cod = a :=
    (endpoint_graph finite ht f a).trans (endpoint_of_record ((har f).mpr ⟨d,hd,hl⟩) hd a)
  have compSpec (g f h : A) : Graph3 m cmp g f h ↔ Comp2 m f g h := category_comp_graph finite hc g f h
  refine ⟨endpoint_map finite har hob hs,endpoint_map finite har hob ht,
    unit_map ext1 ext2 sep finite hob har hi,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨g,f,h,hp',hcomp⟩ := (hc p).mp hp
    obtain ⟨d,e,k,hd,hl,he,hel,hk,hkl,hm,_⟩ := hcomp
    exact ⟨g,f,h,hp',⟨(har g).mpr ⟨e,he,hel⟩,(har f).mpr ⟨d,hd,hl⟩,
      d.cod,(targetSpec hd hl d.cod).mpr rfl,(sourceSpec he hel d.cod).mpr hm.symm⟩,
      (har h).mpr ⟨k,hk,hkl⟩⟩
  · rintro g f ⟨hg,hf,x,hx,hy⟩
    obtain ⟨d,hd,hl⟩ := (har f).mp hf
    obtain ⟨e,he,hel⟩ := (har g).mp hg
    have hm := ((targetSpec hd hl x).mp hx).trans ((sourceSpec he hel x).mp hy).symm
    obtain ⟨h,hcomp⟩ := composite_functor sep finite hd hl he hel hm
    have hh : m 2 h ar := by
      obtain ⟨_,_,k,_,_,_,_,hk,hkl,_⟩ := hcomp
      exact (har h).mpr ⟨k,hk,hkl⟩
    exact ⟨h,⟨hh,(compSpec g f h).mpr hcomp⟩,
      fun w hw => comp_unique ext1 ext2 ((compSpec g f w).mp hw.2) hcomp⟩
  · intro g f h x hh
    obtain ⟨d,e,k,hd,hl,he,hel,hk,hkl,_,hdom,hcod,_⟩ := (compSpec g f h).mp hh
    constructor
    · rw [sourceSpec hk hkl x,sourceSpec hd hl x,hdom]
    · rw [targetSpec hk hkl x,targetSpec he hel x,hcod]
  · intro a i hu
    obtain ⟨⟨d,hd,hl,hdm,hcm⟩,_,_⟩ := (unit_graph finite hi a i).mp hu
    exact ⟨(sourceSpec hd hl a).mpr hdm,(targetSpec hd hl a).mpr hcm⟩
  · intro f a i hfa hi'
    obtain ⟨hf,d,hd,hend⟩ := (endpoint_graph finite ht f a).mp hfa
    obtain ⟨d',hd',hl⟩ := (har f).mp hf
    have eq := funRecord_unique hd hd'; subst d'
    have hu := (unit_graph finite hi a i).mp hi'
    obtain ⟨⟨e,he,hel,hed,_⟩,_,hr⟩ := hu
    obtain ⟨h,hcomp⟩ := composite_functor sep finite hd hl he hel (hend.trans hed.symm)
    have eq := hr f h hcomp; subst h
    exact (compSpec i f f).mpr hcomp
  · intro f a i hfa hi'
    obtain ⟨hf,d,hd,hend⟩ := (endpoint_graph finite hs f a).mp hfa
    obtain ⟨d',hd',hl⟩ := (har f).mp hf
    have eq := funRecord_unique hd hd'; subst d'
    have hu := (unit_graph finite hi a i).mp hi'
    obtain ⟨⟨e,he,hel,_,hec⟩,hr,_⟩ := hu
    obtain ⟨h,hcomp⟩ := composite_functor sep finite he hel hd hl (hec.trans hend.symm)
    have eq := hr f h hcomp; subst h
    exact (compSpec f i f).mpr hcomp
  · intro k g f u v w z h1 h2 h3 h4
    exact comp_associative ext1 ext2 ((compSpec g f u).mp h1) ((compSpec k g v).mp h2)
      ((compSpec k u w).mp h3) ((compSpec v f z).mp h4)

/-- Exact internal Cat₂, including self-objecthood. The arrow and object
collections are EXACTLY all functor and category codes, respectively. -/
def HasInternalCat (m : Membership A) : Prop :=
  ∃ a d, CatRecord m a d ∧ CatLaws m d ∧ Rep m 2 d.objects (Category2 m) ∧
    Rep m 2 d.arrows (Functor2 m) ∧ m 2 a d.objects

theorem internal_cat (ext1 : Ext m 1) (ext2 : Ext m 2) (sep : FixedContainerComp m)
    (finite : FirstFiniteSets m) (table : HasCompositionTable m) : HasInternalCat m := by
  obtain ⟨Γ,hΓ⟩ := table
  obtain ⟨ob,ar,src,tgt,cmp,hob,har,hs,ht,_,_,hc⟩ := category_collections sep finite ⟨Γ,hΓ⟩
  obtain ⟨idt,hi⟩ := unit_rep sep finite har hΓ
  let d : CatFields A := ⟨ob,ar,src,tgt,idt,cmp⟩
  have hl : CatLaws m d := category_laws ext1 ext2 sep finite hob har hs ht hi hc
  obtain ⟨a,ha⟩ := catRecord_exists finite d
  exact ⟨a,d,ha,hl,hob,har,(hob a).mpr ⟨d,ha,hl⟩⟩

end MLEST.CompositionArithmetic.InternalCat

namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

/-- This is a TWO-LEVEL checkpoint, not the final expanded consistency
result. All of the listed properties concern the same frame. -/
theorem exists_countable_frame_with_internal_cat :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
      FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧ FixedContainerComp F.membership ∧
      HasCompositionTable F.membership ∧ HasInternalCat F.membership := by
  obtain ⟨A,B,nA,nB,cA,cB,F,e,l,i,f,p,s,t⟩ := exists_countable_frame_with_composition_table
  exact ⟨A,B,nA,nB,cA,cB,F,e,l,i,f,p,s,t,internal_cat e l.ext s f t⟩

end MLEST.Reference
