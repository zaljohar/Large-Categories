import MLEST.Feferman.Operational.CoconeCodes

/-! The reindexing closure and totality of the Kan arrow graph are derived
from actual category laws and the new fixed-container comprehension. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}
variable {S B C : CatFields A} {K F : FunFields A} {r : Nat}

theorem leg_info {b c g a u l : A} (h : CoconeAt m S B C K F r b c g)
    (hl : Ter m r g a u l) : CommaIndex m S B K b a u ∧ LegTyped m C F a c l := by
  obtain ⟨p,hp,hm⟩ := hl
  obtain ⟨a',u',l',hp',hi,ht⟩ := h.2.1 p hm
  obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hp'
  exact ⟨hi,ht⟩

theorem leg_unique {b c g a u l l' : A} (h : CoconeAt m S B C K F r b c g)
    (hl : Ter m r g a u l) (hl' : Ter m r g a u l') : l=l' := by
  obtain ⟨w,_,hu⟩ := h.2.2.1 a u (leg_info h hl).1
  exact (hu l hl).trans (hu l' hl').symm

def ReindexRel (m : Membership A) (S B : CatFields A) (K : FunFields A)
    (r : Nat) (b v g a u l : A) : Prop :=
  CommaIndex m S B K b a u ∧ ∃ u', Co m B v u u' ∧ Ter m r g a u' l

theorem reindex_cocone (finite : FirstFiniteSets m) (hr : 2 ≤ r)
    (sep : FixedCompAt m r) (LB : CatLaws m B)
    {b b' c v g : A} (hv : Hom m B b b' v)
    (hg : CoconeAt m S B C K F r b' c g) :
    ∃ t, ExactTer m r t (ReindexRel m S B K r b v g) ∧ CoconeAt m S B C K F r b c t := by
  have he : ∃ t, ExactTer m r t (ReindexRel m S B K r b v g) := by
    apply fixed_comprehend sep
    fo_fixed
  obtain ⟨t,ht⟩ := he
  have hread := ter_read finite ht
  refine ⟨t,ht,hg.1,?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,u,l,hp,hi,u',hc,hl⟩ := (ht z).mp hz
    exact ⟨a,u,l,hp,hi,(leg_info hg hl).2⟩
  · intro a u hi
    obtain ⟨ha,ka,hka,hu⟩ := hi
    obtain ⟨u',hc,hu'⟩ := co_exists LB hu hv
    obtain ⟨l,hl,_⟩ := hg.2.2.1 a u' ⟨ha,ka,hka,hu'⟩
    refine ⟨l,(hread a u l).mpr ⟨⟨ha,ka,hka,hu⟩,u',hc,hl⟩,?_⟩
    intro l' hl'
    obtain ⟨_,w,hw,hleg⟩ := (hread a u l').mp hl'
    have eq := co_unique LB hw hc
    subst w
    exact leg_unique hg hleg hl
  · intro a a' f kf ff u u' l l' hf hk hf' hc hl hl'
    obtain ⟨_,w,hw,hleg⟩ := (hread a u l).mp hl
    obtain ⟨_,w',hw',hleg'⟩ := (hread a' u' l').mp hl'
    obtain ⟨hu',hkf,x,htarg,hsrc⟩ := (co_exact LB hc).1
    have hsrc' : Graph2 m B.source w' x := (LB.2.2.2.2.2.1 v u' w' x hw').1.mpr hsrc
    have hcomp : Composable m B w' kf := ⟨(co_exact LB hw').2,hkf,x,htarg,hsrc'⟩
    obtain ⟨z,hz,_⟩ := LB.2.2.2.2.1 w' kf hcomp
    have eq : w=z := co_assoc LB hc hw' hw hz.2
    subst z
    exact hg.2.2.2 a a' f kf ff w w' l l' hf hk hf' hz.2 hleg hleg'

-- A selected family is total and functional on object labels.
def ValidSelection (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (r : Nat) (q : A) : Prop :=
  (∀ b c g, Selected m r q b c g → Ob m B b ∧ ColimitAt m S B C K F r b c g) ∧
  (∀ b, Ob m B b → ∃ c g, Selected m r q b c g) ∧
  (∀ b c g d h, Selected m r q b c g → Selected m r q b d h → c=d ∧ g=h)

theorem exists_valid_selection (T : GraphCore m) (finite : FirstFiniteSets m) (hr : 2 ≤ r)
    (choice : ChoiceAt m (r+1))
    (h : ∀ b, Ob m B b → ∃ c g, ColimitAt m S B C K F r b c g) :
    ∃ q, ValidSelection m S B C K F r q :=
  select_colimits T finite hr choice S B C K F h

theorem lan_obj_total {q b : A} (Q : ValidSelection m S B C K F r q) (hb : Ob m B b) :
    ∃! c, LanObj m r q b c := by
  obtain ⟨c,g,h⟩ := Q.2.1 b hb
  exact ⟨c,⟨g,h⟩,fun d hd => by obtain ⟨t,ht⟩ := hd; exact (Q.2.2 b d t c g ht h).1⟩

theorem lan_arrow_total (finite : FirstFiniteSets m) (hr : 2 ≤ r)
    (sep : FixedCompAt m r) (LB : CatLaws m B)
    {q b b' v : A} (Q : ValidSelection m S B C K F r q) (hv : Hom m B b b' v) :
    ∃! w, LanArrow m B C r q v w := by
  obtain ⟨hb,hb'⟩ := hom_objs LB hv
  obtain ⟨c,g,hcg⟩ := Q.2.1 b hb
  obtain ⟨d,h,hdh⟩ := Q.2.1 b' hb'
  have hc := (Q.1 b c g hcg).2
  have hd := (Q.1 b' d h hdh).2
  obtain ⟨t,ht,htc⟩ := reindex_cocone finite hr sep LB hv hd.1
  obtain ⟨w,hw,huniq⟩ := hc.2 d t htc
  have read := ter_read finite ht
  refine ⟨w,⟨b,b',c,g,d,h,hv,hcg,hdh,hw.1,?_⟩,?_⟩
  · intro a u u' l l' hco hl hl'
    exact hw.2 a u l l' hl ((read a u l').mpr ⟨(leg_info hc.1 hl).1,u',hco,hl'⟩)
  · rintro w' ⟨x,y,c',g',d',h',hv',hcg',hdh',hw',hfac⟩
    obtain ⟨hx,hy⟩ := hom_ends LB hv' hv
    subst x
    subst y
    obtain ⟨rfl,rfl⟩ := Q.2.2 b c' g' c g hcg' hcg
    obtain ⟨rfl,rfl⟩ := Q.2.2 b' d' h' d h hdh' hdh
    apply huniq
    refine ⟨hw',?_⟩
    intro a u l l' hl hl'
    obtain ⟨_,u',hco,hleg⟩ := (read a u l').mp hl'
    exact hfac a u u' l l' hco hl hleg

end MLEST.Feferman.Operational
