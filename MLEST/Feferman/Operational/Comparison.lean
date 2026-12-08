import MLEST.Feferman.Operational.KanLaws

/-! Coherent transitions of the actual represented stage functors.
Comparison goes from the higher grade to the lower grade. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A}

theorem ter_transfer {r s : Nat} {g h : A} (E : ∀ z, m r z g ↔ m s z h)
    (a u l : A) : Ter m r g a u l ↔ Ter m s h a u l := by
  unfold Ter
  exact exists_congr (fun z => and_congr Iff.rfl (E z))

theorem cocone_transfer {r s : Nat} {b c g h : A} (E : ∀ z, m r z g ↔ m s z h) :
    CoconeAt m S B C K F r b c g ↔ CoconeAt m S B C K F s b c h := by
  unfold CoconeAt
  simp only [← E, ← ter_transfer E]

theorem raise_cocone (T : GraphCore m) {r s : Nat} (hr : 2 ≤ r) (hrs : r ≤ s)
    {b c g : A} (hg : CoconeAt m S B C K F r b c g) :
    ∃ h, (∀ z, m r z g ↔ m s z h) ∧ CoconeAt m S B C K F s b c h := by
  by_cases eq : r=s
  · subst s
    exact ⟨g,fun _ => Iff.rfl,hg⟩
  · obtain ⟨h,hrep⟩ := ExistsUnique.exists (graph_raise_exists T (by omega : 1 ≤ r) (by omega : r < s) g)
    have E : ∀ z, m r z g ↔ m s z h := fun z => (hrep z).symm
    exact ⟨h,E,(cocone_transfer E).mp hg⟩

def Comparison (m : Membership A) (C : CatFields A) (s r : Nat) (qs qr b v : A) : Prop :=
  ∃ c g d h, Selected m s qs b c g ∧ Selected m r qr b d h ∧ CoconeFactor m C s r c g d h v

theorem comparison_graph (T : GraphCore m) {r s : Nat} (hr : 2 ≤ r) (hrs : r ≤ s)
    (C : CatFields A) (qs qr : A) : ∃ e, ExactBin m (s+2) e (Comparison m C s r qs qr) := by
  apply graph_comprehend T (by omega)
  fo_def

theorem comparison_total (T : GraphCore m) {r s : Nat} (hr : 2 ≤ r) (hrs : r ≤ s)
    {qs qr b : A} (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (hb : Ob m B b) : ∃! v, Comparison m C s r qs qr b v := by
  obtain ⟨c,g,hcg⟩ := Q.2.1 b hb
  obtain ⟨d,h,hdh⟩ := R.2.1 b hb
  have hc := (Q.1 b c g hcg).2
  have hd := (R.1 b d h hdh).2.1
  obtain ⟨h',E,hh'⟩ := raise_cocone T hr hrs hd
  obtain ⟨v,hv,hu⟩ := hc.2 d h' hh'
  have eq (v : A) : CoconeFactor m C s s c g d h' v ↔ CoconeFactor m C s r c g d h v := by
    unfold CoconeFactor
    simp only [← ter_transfer E]
  refine ⟨v,⟨c,g,d,h,hcg,hdh,(eq v).mp hv⟩,?_⟩
  rintro w ⟨c',g',d',h'',hc',hd',hw⟩
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hc' hcg
  obtain ⟨rfl,rfl⟩ := R.2.2 b d' h'' d h hd' hdh
  exact hu w ((eq w).mpr hw)

theorem comparison_components {r s : Nat} {qs qr b c g d h v : A}
    (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (hc : Selected m s qs b c g) (hd : Selected m r qr b d h)
    (hv : Comparison m C s r qs qr b v) : CoconeFactor m C s r c g d h v := by
  obtain ⟨c',g',d',h',hc',hd',hv'⟩ := hv
  obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hc' hc
  obtain ⟨ed,eh⟩ := R.2.2 b d' h' d h hd' hd
  subst d'
  subst h'
  exact hv'

theorem comparison_id (LC : CatLaws m C) {r : Nat} {q b c g i : A}
    (Q : ValidSelection m S B C K F r q) (hc : Selected m r q b c g) (hi : Id m C c i) :
    Comparison m C r r q q b i := by
  have hg := (Q.1 b c g hc).2.1
  refine ⟨c,g,c,g,hc,hc,ident_hom LC hi,?_⟩
  intro a u l l' hl hl'
  have e := leg_unique hg hl hl'
  subst l'
  obtain ⟨fa,_,hf⟩ := (leg_info hg hl).2
  exact co_leftId LC hf hi

theorem comparison_comp (LC : CatLaws m C) {r s t : Nat} {qr qs qt b v w z : A}
    (Q : ValidSelection m S B C K F t qt) (R : ValidSelection m S B C K F s qs)
    (P : ValidSelection m S B C K F r qr)
    (hv : Comparison m C t s qt qs b v) (hw : Comparison m C s r qs qr b w)
    (hz : Co m C w v z) : Comparison m C t r qt qr b z := by
  obtain ⟨c,g,d,h,hc,hd,hv'⟩ := hv
  obtain ⟨d',h',e,k,hd',he,hw'⟩ := hw
  obtain ⟨ed,eh⟩ := R.2.2 b d' h' d h hd' hd
  subst d'
  subst h'
  have hg := (Q.1 b c g hc).2.1
  have hh := (R.1 b d h hd).2.1
  have hzt := co_hom LC hv'.1 hw'.1 hz
  refine ⟨c,g,e,k,hc,he,hzt,?_⟩
  intro a u l l' hl hl'
  obtain ⟨mid,hm,_⟩ := hh.2.2.1 a u (leg_info hg hl).1
  have h₁ := hv'.2 a u l mid hl hm
  have h₂ := hw'.2 a u mid l' hm hl'
  obtain ⟨fa,_,hll⟩ := (leg_info hg hl).2
  obtain ⟨out,ho,_⟩ := co_exists LC hll hzt
  have eq : l'=out := co_assoc LC h₁ hz h₂ ho
  exact eq.symm ▸ ho

-- Natural comparison: both paths have the same output when composed.
theorem comparison_natural (T : GraphCore m) (finite : FirstFiniteSets m)
    (LB : CatLaws m B) (LC : CatLaws m C) {r s : Nat}
    (hr : 2 ≤ r) (hrs : r ≤ s) (sep : FixedCompAt m s)
    {qr qs b b' u a a' v v' x y : A}
    (Q : ValidSelection m S B C K F s qs) (R : ValidSelection m S B C K F r qr)
    (hu : Hom m B b b' u)
    (ha : LanArrow m B C s qs u a) (ha' : LanArrow m B C r qr u a')
    (hv : Comparison m C s r qs qr b v) (hv' : Comparison m C s r qs qr b' v')
    (hx : Co m C v' a x) (hy : Co m C a' v y) : x=y := by
  obtain ⟨c,g,d,h,hcg,hdh,hv⟩ := hv
  obtain ⟨c',g',d',h',hcg',hdh',hv'⟩ := hv'
  have ha := lan_arrow_components LB Q hu hcg hcg' ha
  have ha' := lan_arrow_components LB R hu hdh hdh' ha'
  have hgc := (Q.1 b c g hcg).2
  have hgd := (R.1 b d h hdh).2.1
  have hgc' := (Q.1 b' c' g' hcg').2.1
  have hgd' := (R.1 b' d' h' hdh').2.1
  obtain ⟨raised,E,hh⟩ := raise_cocone T hr hrs hgd'
  obtain ⟨t,ht,htc⟩ := reindex_cocone finite (by omega : 2 ≤ s) sep LB hu hh
  obtain ⟨w,_,hw⟩ := hgc.2 d' t htc
  have read := ter_read finite ht
  have hX : CoconeFactor m C s s c g d' t x := by
    refine ⟨co_hom LC ha.1 hv'.1 hx,?_⟩
    intro obj j l l' hl hl'
    obtain ⟨hi,j',hj',hle⟩ := (read obj j l').mp hl'
    obtain ⟨_,ka,hka,hj⟩ := hi
    have hhom : Hom m B ka b' j' := co_hom LB hj hu hj'
    obtain ⟨mid,hm,_⟩ := hgc'.2.2.1 obj j' ⟨(leg_info hgc.1 hl).1.1,ka,hka,hhom⟩
    have h₁ := ha.2 obj j j' l mid hj' hl hm
    have h₂ := hv'.2 obj j' mid l' hm ((ter_transfer E obj j' l').mpr hle)
    obtain ⟨fa,_,hll⟩ := (leg_info hgc.1 hl).2
    obtain ⟨out,ho,_⟩ := co_exists LC hll (co_hom LC ha.1 hv'.1 hx)
    have eq : l'=out := co_assoc LC h₁ hx h₂ ho
    exact eq.symm ▸ ho
  have hY : CoconeFactor m C s s c g d' t y := by
    refine ⟨co_hom LC hv.1 ha'.1 hy,?_⟩
    intro obj j l l' hl hl'
    obtain ⟨_,j',hj',hle⟩ := (read obj j l').mp hl'
    obtain ⟨mid,hm,_⟩ := hgd.2.2.1 obj j (leg_info hgc.1 hl).1
    have h₁ := hv.2 obj j l mid hl hm
    have h₂ := ha'.2 obj j j' mid l' hj' hm ((ter_transfer E obj j' l').mpr hle)
    obtain ⟨fa,_,hll⟩ := (leg_info hgc.1 hl).2
    obtain ⟨out,ho,_⟩ := co_exists LC hll (co_hom LC hv.1 ha'.1 hy)
    have eq : l'=out := co_assoc LC h₁ hy h₂ ho
    exact eq.symm ▸ ho
  exact (hw x hX).trans (hw y hY).symm

end MLEST.Feferman.Operational
