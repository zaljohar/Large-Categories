import MLEST.InternalCylinderTripleLaws
import MLEST.InternalFunctorCategory

/-! Discharge the full concrete cylinder geometry, and obtain the internal
functor categories on the same two-level model as the exact composition table.
This is not the final higher-level or arithmetic consistency endpoint. -/
namespace MLEST.CompositionArithmetic.InternalCat
universe u
variable {A : Type u} {m : Membership A}
open CylinderIndex

namespace ConcreteCylinderSystem
variable {a : A} {c : CatFields A} {ext1 : Ext m 1} {sep : FixedContainerComp m}
variable {finite : FirstFiniteSets m} {hc : CatRecord m a c} {hl : CatLaws m c}

/-- The assembled three-simplex restricts to the exact represented two-face
records from which its graph fields were built. -/
theorem TripleCandidate.restrict_face {S : ConcreteCylinderSystem m ext1 sep finite hc hl}
    {b f g k : A} {F : S.TripleFaces b f g k} {t : CatFields A} (W : S.TripleCandidate F t)
    (ht : CatRecord m b t) {w : A}
    (hw : FunRecord m w ⟨S.three.code,b,W.objMap,W.arrMap⟩)
    (hwl : FunLaws m ⟨S.three.code,b,W.objMap,W.arrMap⟩) (p : Fin 3)
    (P : IndexedFunctor (S.two.chart ext1 finite) (S.three.chart ext1 finite) (tripleFace p) (tripleEdge p)) :
    Restrict m P.code w (F.codes p) := by
  obtain ⟨ho,ha⟩ := IndexedFunctor.maps (F.laws p) (F.dom p) (F.cod p) S.two.record ht
  exact ⟨P.fields,⟨S.three.code,b,W.objMap,W.arrMap⟩,F.fields p,
    P.record,P.laws,hw,hwl,F.record p,F.laws p,P.cod,(F.dom p).trans P.dom.symm,F.cod p,
    (S.two.chart ext1 finite).objects.restriction_of_equations (S.three.chart ext1 finite).objects
      P.objects ho (W.objFace p),
    (S.two.chart ext1 finite).arrows.restriction_of_equations (S.three.chart ext1 finite).arrows
      P.arrows ha (W.arrFace p)⟩

set_option maxHeartbeats 16000000 in
theorem triple_filler_exists (ext2 : Ext m 2)
    (S : ConcreteCylinderSystem m ext1 sep finite hc hl) {b f g k : A}
    (hb : Category2 m b) (hf : Between m S.one.code b f) (hg : Between m S.one.code b g)
    (hk : Between m S.one.code b k) (hfg : (S.geometry ext2).Compatible f g)
    (hgk : (S.geometry ext2).Compatible g k) :
    ∃ w t u, Between m S.three.code b w ∧ Restrict m S.face012.code w t ∧
      Restrict m S.face123.code w u ∧ Restrict m S.edge01.code t f ∧
      Restrict m S.edge12.code t g ∧ Restrict m S.edge12.code u k := by
  obtain ⟨F⟩ := S.triple_faces_exists ext2 hb hf hg hk hfg hgk
  obtain ⟨d,hd,hdl⟩ := hb
  obtain ⟨W⟩ := S.triple_candidate_exists F hd
  obtain ⟨w,hw,hwl⟩ := W.functor_record hd hdl
  have h0 : Restrict m S.face012.code w (F.codes 0) :=
    W.restrict_face hd hw hwl 0 S.face012
  have h1 : Restrict m S.face123.code w (F.codes 1) :=
    W.restrict_face hd hw hwl 1 S.face123
  exact ⟨w,F.codes 0,F.codes 1,⟨_,hw,hwl,rfl,rfl⟩,h0,h1,F.first,F.second,F.third⟩

theorem fillers (ext2 : Ext m 2) (S : ConcreteCylinderSystem m ext1 sep finite hc hl)
    (b : A) (hb : Category2 m b) : (S.geometry ext2).Fillers b := by
  constructor
  · intro f g hf hg hfg
    exact S.pair_filler_exists_unique ext2 hb hf hg hfg
  · intro f g k hf hg hk hfg hgk
    exact S.triple_filler_exists ext2 hb hf hg hk hfg hgk

end ConcreteCylinderSystem

/-- No independent cylinder-geometry assumption remains in this statement. -/
theorem has_concrete_cylinder_geometry (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m) : HasCylinderGeometry m := by
  intro a ha
  obtain ⟨c,hc,hl⟩ := ha
  obtain ⟨S⟩ := ConcreteCylinderSystem.exists_system (ext1 := ext1) (sep := sep)
    (finite := finite) (hc := hc) (hl := hl)
  exact ⟨S.geometry ext2,fun b hb => S.fillers ext2 b hb⟩

/-- Arbitrary internal functor categories with exact represented objects,
arrows and vertical composition. No evaluation graph is asserted. -/
def HasAllInternalFunctorCategories (m : Membership A) : Prop :=
  ∀ a b, Category2 m a → Category2 m b → ∃ C : CylinderGeometry m a, C.HasFunctorCategory b

theorem internal_functor_categories_of_table (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m) (table : HasCompositionTable m) :
    HasAllInternalFunctorCategories m :=
  all_internal_functor_categories ext1 ext2 sep finite table
    (has_concrete_cylinder_geometry ext1 ext2 sep finite)

theorem internal_cat_endofunctors_of_table (ext1 : Ext m 1) (ext2 : Ext m 2)
    (sep : FixedContainerComp m) (finite : FirstFiniteSets m) (table : HasCompositionTable m) :
    ∃ (a : A) (d : CatFields A) (C : CylinderGeometry m a), CatRecord m a d ∧ CatLaws m d ∧
      Rep m 2 d.objects (Category2 m) ∧ Rep m 2 d.arrows (Functor2 m) ∧
      m 2 a d.objects ∧ C.HasFunctorCategory a :=
  internal_cat_endofunctor_category ext1 ext2 sep finite table
    (has_concrete_cylinder_geometry ext1 ext2 sep finite)

end MLEST.CompositionArithmetic.InternalCat

namespace MLEST.Reference
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

/-- All the categorical endpoints on the same countable two-level frame.
This does not assert HasFirstPA, HasZ2 or satisfaction of every higher level. -/
theorem exists_countable_frame_with_all_internal_functor_categories :
    ∃ (A B : Type) (_ : Nonempty A) (_ : Nonempty B) (_ : Countable A) (_ : Countable B)
      (F : ShiftFrame A B), Ext F.membership 1 ∧ AtLevel F.membership 2 ∧ IndL1 F.membership ∧
      FirstFiniteSets F.membership ∧ FirstPowersets F.membership ∧ FixedContainerComp F.membership ∧
      HasCompositionTable F.membership ∧ HasInternalCat F.membership ∧
      HasAllInternalFunctorCategories F.membership := by
  obtain ⟨A,B,nA,nB,cA,cB,F,e,l,i,f,p,s,t,cat⟩ := exists_countable_frame_with_internal_cat
  exact ⟨A,B,nA,nB,cA,cB,F,e,l,i,f,p,s,t,cat,internal_functor_categories_of_table e l.ext s f t⟩

end MLEST.Reference
