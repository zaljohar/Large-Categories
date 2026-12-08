import MLEST.Feferman.Operational.GlobalKan

/-! Opposite categories on the actual second-level category records.
Only the composition field is rebuilt; source and target are exchanged.
No external category is substituted for a represented one. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def OppFields (C : CatFields A) (c : A) : CatFields A :=
  ⟨C.objects,C.arrows,C.target,C.source,C.ident,c⟩

def OppGraph (m : Membership A) (C : CatFields A) (c : A) : Prop :=
  ExactTer m 2 c (fun g f h => Co m C f g h)

theorem opposite_graph (U : GraphModel m) (C : CatFields A) : ∃ c, OppGraph m C c := by
  unfold OppGraph
  apply fixed_comprehend (U.fcc 2 le_rfl)
  fo_fixed

theorem opposite_co (finite : FirstFiniteSets m) {C : CatFields A} {c : A}
    (h : OppGraph m C c) (g f k : A) : Co m (OppFields C c) g f k ↔ Co m C f g k :=
  ter_read finite h g f k

theorem opposite_composable {C : CatFields A} {c g f : A} :
    Composable m (OppFields C c) g f ↔ Composable m C f g := by
  unfold Composable OppFields
  constructor
  · rintro ⟨hg,hf,x,ht,hs⟩; exact ⟨hf,hg,x,hs,ht⟩
  · rintro ⟨hf,hg,x,ht,hs⟩; exact ⟨hg,hf,x,hs,ht⟩

theorem opposite_laws (finite : FirstFiniteSets m) {C : CatFields A} (L : CatLaws m C)
    {c : A} (hc : OppGraph m C c) : CatLaws m (OppFields C c) := by
  refine ⟨L.2.1,L.1,L.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨g,f,k,hp',hco⟩ := (hc p).mp hp
    exact ⟨g,f,k,hp',opposite_composable.mpr (co_exact L hco).1,(co_exact L hco).2⟩
  · intro g f hf
    obtain ⟨k,hk,hu⟩ := L.2.2.2.2.1 f g (opposite_composable.mp hf)
    exact ⟨k,⟨hk.1,(opposite_co finite hc g f k).mpr hk.2⟩,
      fun z hz => hu z ⟨hz.1,(opposite_co finite hc g f z).mp hz.2⟩⟩
  · intro g f k x hco
    have hh := L.2.2.2.2.2.1 f g k x ((opposite_co finite hc g f k).mp hco)
    exact ⟨hh.2,hh.1⟩
  · intro x i hi
    have h := L.2.2.2.2.2.2.1 x i hi
    exact ⟨h.2,h.1⟩
  · intro f x i hf hi
    exact (opposite_co finite hc i f f).mpr (L.2.2.2.2.2.2.2.2.1 f x i hf hi)
  · intro f x i hf hi
    exact (opposite_co finite hc f i f).mpr (L.2.2.2.2.2.2.2.1 f x i hf hi)
  · intro k g f u v w z h1 h2 h3 h4
    exact (co_assoc L ((opposite_co finite hc k g v).mp h2)
      ((opposite_co finite hc g f u).mp h1)
      ((opposite_co finite hc v f z).mp h4)
      ((opposite_co finite hc k u w).mp h3)).symm

theorem represented_opposite (U : GraphModel m) {C : CatFields A} (L : CatLaws m C) :
    ∃ c a, OppGraph m C c ∧ CatRecord m a (OppFields C c) ∧ CatLaws m (OppFields C c) := by
  obtain ⟨c,hc⟩ := opposite_graph U C
  obtain ⟨a,ha⟩ := catRecord_exists U.finite (OppFields C c)
  exact ⟨c,a,hc,ha,opposite_laws U.finite L hc⟩

-- Reversal preserves the same object and arrow graphs at any graph grade.
theorem fun_grade_op (finite : FirstFiniteSets m) {B C : CatFields A} {c d : A}
    (hB : OppGraph m B c) (hC : OppGraph m C d) {t : Nat} {o h : A}
    (H : FunGrade m B C t o h) : FunGrade m (OppFields B c) (OppFields C d) t o h := by
  refine ⟨H.objects,H.arrows,H.target,H.source,H.ident,?_⟩
  intro g f k g' f' k' hco hg hf hk
  exact (opposite_co finite hC g' f' k').mpr (H.comp f g k f' g' k'
    ((opposite_co finite hB g f k).mp hco) hf hg hk)

theorem fun_on_op (finite : FirstFiniteSets m) {B C : CatFields A} {c d : A}
    (hB : OppGraph m B c) (hC : OppGraph m C d) {F : FunFields A}
    (H : FunOn m B C F) : FunOn m (OppFields B c) (OppFields C d) F := by
  refine ⟨H.objects,H.arrows,H.target,H.source,H.ident,?_⟩
  intro g f k g' f' k' hco hg hf hk
  exact (opposite_co finite hC g' f' k').mpr (H.comp f g k f' g' k'
    ((opposite_co finite hB g f k).mp hco) hf hg hk)

-- Right Kan extension data are precisely left data on the represented
-- opposites. This definition supplies the explicit code-level translation
-- rather than using an unrepresented Lean opposite category.
def RightColimitAt (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (cs cb cc : A) (r : Nat) (b c g : A) : Prop :=
  ColimitAt m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F r b c g

theorem right_stage_on_opposites (U : GraphModel m) {S B C : CatFields A}
    (LS : CatLaws m S) (LB : CatLaws m B) (LC : CatLaws m C) {K F : FunFields A}
    (HK : FunOn m S B K) (HF : FunOn m S C F) :
    ∃ cs cb cc, OppGraph m S cs ∧ OppGraph m B cb ∧ OppGraph m C cc ∧
      CatLaws m (OppFields S cs) ∧ CatLaws m (OppFields B cb) ∧ CatLaws m (OppFields C cc) ∧
      FunOn m (OppFields S cs) (OppFields B cb) K ∧ FunOn m (OppFields S cs) (OppFields C cc) F ∧
      ∀ r, 2 ≤ r →
        (∀ b, Ob m B b → ∃ c g, RightColimitAt m S B C K F cs cb cc r b c g) →
        ∃ q o f e, ValidSelection m (OppFields S cs) (OppFields B cb) (OppFields C cc) K F r q ∧
          ExactBin m (r+2) o (LanObj m r q) ∧
          ExactBin m (r+2) f (LanArrow m (OppFields B cb) (OppFields C cc) r q) ∧
          ExactBin m (r+2) e (LanUnit m (OppFields B cb) K r q) := by
  obtain ⟨cs,hs⟩ := opposite_graph U S
  obtain ⟨cb,hb⟩ := opposite_graph U B
  obtain ⟨cc,hc⟩ := opposite_graph U C
  have Ls := opposite_laws U.finite LS hs
  have Lb := opposite_laws U.finite LB hb
  have Lc := opposite_laws U.finite LC hc
  have Hk := fun_on_op U.finite hs hb HK
  have Hf := fun_on_op U.finite hs hc HF
  refine ⟨cs,cb,cc,hs,hb,hc,Ls,Lb,Lc,Hk,Hf,?_⟩
  intro r hr hex
  obtain ⟨q,o,f,e,Q,ho,hf,he,_,_,_⟩ := kan_stage_of_unlimited U hr Lb Hk hex
  exact ⟨q,o,f,e,Q,ho,hf,he⟩

end MLEST.Feferman.Operational
