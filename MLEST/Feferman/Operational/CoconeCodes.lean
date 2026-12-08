import MLEST.Feferman.Operational.Core
import MLEST.MRPPT.Presheaves

/-! Concrete membership-language interface for the Kan construction.
Input categories and functors are the actual second-level records. Cocones
are exact ternary graph codes at an arbitrary finite grade r. Selection
uses the new represented Choice scheme, not a Lean function of labels. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}

-- Objects of the comma category (K ↓ b), using original functor fields.
def CommaIndex (m : Membership A) (S B : CatFields A) (K : FunFields A)
    (b a u : A) : Prop :=
  Ob m S a ∧ ∃ ka, Graph2 m K.objMap a ka ∧ Hom m B ka b u

def LegTyped (m : Membership A) (C : CatFields A) (F : FunFields A)
    (a c v : A) : Prop := ∃ fa, Graph2 m F.objMap a fa ∧ Hom m C fa c v

def CoconeAt (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (r : Nat) (b c g : A) : Prop :=
  Ob m C c ∧
  (∀ z, m r z g → ∃ a u v, Triple1 m a u v z ∧ CommaIndex m S B K b a u ∧
      LegTyped m C F a c v) ∧
  (∀ a u, CommaIndex m S B K b a u → ∃! v, Ter m r g a u v) ∧
  (∀ a a' f kf ff u u' v v', Hom m S a a' f →
    Graph2 m K.arrMap f kf → Graph2 m F.arrMap f ff →
    Co m B u' kf u → Ter m r g a u v → Ter m r g a' u' v' →
    Co m C v' ff v)

-- A factor arrow between two presented cocones, allowing different grades.
def CoconeFactor (m : Membership A) (C : CatFields A) (r s : Nat)
    (c g d h v : A) : Prop :=
  Hom m C c d v ∧ ∀ a u l l', Ter m r g a u l → Ter m s h a u l' → Co m C v l l'

def ColimitAt (m : Membership A) (S B C : CatFields A) (K F : FunFields A)
    (r : Nat) (b c g : A) : Prop :=
  CoconeAt m S B C K F r b c g ∧
    ∀ d h, CoconeAt m S B C K F r b d h → ∃! v, CoconeFactor m C r r c g d h v

-- The selected family consists of pair-coded (b, pair(c,g)) labels.
def Selected (m : Membership A) (r : Nat) (q b c g : A) : Prop :=
  ∃ p, Pair1 m c g p ∧ Bin m (r+1) q b p

theorem select_colimits (T : GraphCore m) (finite : FirstFiniteSets m) {r : Nat} (hr : 2 ≤ r)
    (choice : ChoiceAt m (r+1)) (S B C : CatFields A) (K F : FunFields A)
    (existsCol : ∀ b, Ob m B b → ∃ c g, ColimitAt m S B C K F r b c g) :
    ∃ q, (∀ b c g, Selected m r q b c g → Ob m B b ∧ ColimitAt m S B C K F r b c g) ∧
      (∀ b, Ob m B b → ∃ c g, Selected m r q b c g) ∧
      (∀ b c g d h, Selected m r q b c g → Selected m r q b d h → c=d ∧ g=h) := by
  let R : A → A → Prop := fun b p => Ob m B b ∧ ∃ c g, Pair1 m c g p ∧
    ColimitAt m S B C K F r b c g
  have hR : ∃ Rcode, ExactBin m (r+1) Rcode R := by
    apply graph_comprehend T (by omega)
    fo_def
  obtain ⟨Rcode,hRcode⟩ := hR
  obtain ⟨q,hsub,htotal⟩ := choice Rcode
  have hselect : ∀ b p, Bin m (r+1) q b p → R b p := by
    intro b p hb
    obtain ⟨z,hz,hm⟩ := hb
    exact (bin_read finite hRcode b p).mp ⟨z,hz,(hsub z hm).1⟩
  refine ⟨q,?_,?_,?_⟩
  · rintro b c g ⟨p,hp,hq⟩
    obtain ⟨hb,d,h,hd,hl⟩ := hselect b p hq
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hd
    exact ⟨hb,hl⟩
  · intro b hb
    obtain ⟨c,g,hc⟩ := existsCol b hb
    obtain ⟨p,hp⟩ := exists_pair finite c g
    have hDom : ∃ p, Bin m (r+1) Rcode b p :=
      ⟨p,(bin_read finite hRcode b p).mpr ⟨hb,c,g,hp,hc⟩⟩
    obtain ⟨p',hp',_⟩ := htotal b hDom
    obtain ⟨_,d,h,hd,_⟩ := hselect b p' hp'
    exact ⟨d,h,p',hd,hp'⟩
  · rintro b c g d h ⟨p,hp,hq⟩ ⟨p',hp',hq'⟩
    have hDom : ∃ p, Bin m (r+1) Rcode b p :=
      ⟨p,(bin_read finite hRcode b p).mpr (hselect b p hq)⟩
    obtain ⟨t,_,hu⟩ := htotal b hDom
    have eq : p=p' := (hu p hq).trans (hu p' hq').symm
    subst p'
    exact pair_coordinates hp hp'

-- Graph of a selected Kan object's value.
def LanObj (m : Membership A) (r : Nat) (q b c : A) : Prop := ∃ g, Selected m r q b c g

-- Graph of an arrow value; the universal equation is first-order.
def LanArrow (m : Membership A) (B C : CatFields A) (r : Nat) (q v w : A) : Prop :=
  ∃ b b' c g d h, Hom m B b b' v ∧ Selected m r q b c g ∧ Selected m r q b' d h ∧
    Hom m C c d w ∧ ∀ a u u' l l', Co m B v u u' → Ter m r g a u l →
      Ter m r h a u' l' → Co m C w l l'

-- Unit components are the selected legs at the identity of K(a).
def LanUnit (m : Membership A) (B : CatFields A) (K : FunFields A)
    (r : Nat) (q a v : A) : Prop :=
  ∃ b c g i, Graph2 m K.objMap a b ∧ Selected m r q b c g ∧ Id m B b i ∧ Ter m r g a i v

theorem lan_graphs (T : GraphCore m) {r : Nat} (hr : 2 ≤ r)
    (B C : CatFields A) (K : FunFields A) (q : A) :
    (∃ o, ExactBin m (r+2) o (LanObj m r q)) ∧
    (∃ f, ExactBin m (r+2) f (LanArrow m B C r q)) ∧
    (∃ e, ExactBin m (r+2) e (LanUnit m B K r q)) := by
  constructor
  · apply graph_comprehend T (by omega)
    fo_def
  constructor
  · apply graph_comprehend T (by omega)
    fo_def
  · apply graph_comprehend T (by omega)
    fo_def

-- The graph of the pointwise universal mediator, read at any fixed grade t.
def LanMediator (m : Membership A) (B C : CatFields A) (K H : FunFields A)
    (r t : Nat) (q alpha b v : A) : Prop :=
  ∃ c g d, Selected m r q b c g ∧ Graph2 m H.objMap b d ∧ Hom m C c d v ∧
    ∀ a u l ah uh k, Ter m r g a u l → Bin m t alpha a ah →
      Graph2 m H.arrMap u uh → Co m C uh ah k → Co m C v l k

theorem mediator_graph (T : GraphCore m) {r t : Nat} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (B C : CatFields A) (K H : FunFields A) (q alpha : A) :
    ∃ e, ExactBin m (max (r+1) t+1) e (LanMediator m B C K H r t q alpha) := by
  apply graph_comprehend T (by omega)
  fo_def

/- The remaining bridge is a theorem, not a field asserted here: LanUnit is natural and the concrete graphs satisfy the Functor/NatTrans laws. Reindexing and arrow totality are developed in CoconeReindex.lean. -/
end MLEST.Feferman.Operational
