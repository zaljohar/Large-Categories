import MLEST.HUInfinity.Hereditary
import MLEST.Feferman.ExtendedSchemas

/-! Exact graph-coded natural numbers object, together with a finite
level-1/2 formula for its existence. The first-language recursion
premise is transferred from the ambient rank seed, not assumed to follow
from PA alone. -/
namespace MLEST.HUInfinity
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.Reference
variable {A : Type} {m : Membership A}

def RecAt (m : Membership A) (n z s X f x g : A) : Prop :=
  MapOn m g n X ∧ Graph2 m g z x ∧
    ∀ i j u v, Graph2 m s i j → Graph2 m g i u → Graph2 m f u v → Graph2 m g j v

def FirstRecAt (m : Membership A) (n z s X f x g : A) : Prop :=
  FirstMapOn m g n X ∧ FirstGraph2 m g z x ∧
    ∀ i j u v, FirstGraph2 m s i j → FirstGraph2 m g i u →
      FirstGraph2 m f u v → FirstGraph2 m g j v

/-- This property concerns the actual graphs of the full HU subcategory. -/
def NNOAt (m : Membership A) (n z s : A) : Prop :=
  HU m n ∧ m 2 z n ∧ MapOn m s n n ∧
    ∀ X, HU m X → ∀ f, MapOn m f X X → ∀ x, m 2 x X →
      ∃! g, RecAt m n z s X f x g

def HasHUNNO (m : Membership A) : Prop := ∃ n z s, NNOAt m n z s

/-- A true first-language statement in the proposed rank-over-v seed.
Universal objects are excluded from the recursion target: boundedness
of the recursion graph is only claimed for ordinary sets. -/
def FirstNNOAt (m : Membership A) (n z s : A) : Prop :=
  m 1 z n ∧ FirstMapOn m s n n ∧
    ∀ X, (¬ ∀ y, m 1 y X) → ∀ f, FirstMapOn m f X X → ∀ x, m 1 x X →
      ∃! g, FirstRecAt m n z s X f x g

theorem rec_iff_first (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {n z s X f x g : A} (hn : HU m n) (hX : HU m X)
    (hs : MapOn m s n n) (hf : MapOn m f X X) :
    FirstRecAt m n z s X f x g ↔ RecAt m n z s X f x g := by
  have us := hu_map C UC ext hn hn hs
  have uf := hu_map C UC ext hX hX hf
  constructor
  · rintro ⟨G,Z,S⟩
    have ug := hu_first_map C UC ext hn hX G
    refine ⟨(firstMap_iff_map C UC ext hn hX).mp G,(graph_first_iff ug z x).mp Z,?_⟩
    intro i j u v h₁ h₂ h₃
    exact (graph_first_iff ug j v).mp (S i j u v
      ((graph_first_iff us i j).mpr h₁) ((graph_first_iff ug i u).mpr h₂)
      ((graph_first_iff uf u v).mpr h₃))
  · rintro ⟨G,Z,S⟩
    have ug := hu_map C UC ext hn hX G
    refine ⟨(firstMap_iff_map C UC ext hn hX).mpr G,(graph_first_iff ug z x).mpr Z,?_⟩
    intro i j u v h₁ h₂ h₃
    exact (graph_first_iff ug j v).mpr (S i j u v
      ((graph_first_iff us i j).mp h₁) ((graph_first_iff ug i u).mp h₂)
      ((graph_first_iff uf u v).mp h₃))

theorem nno_of_first (C : CompAt m 2) (UC : UCAt m 2) (ext : Ext m 1)
    {n z s : A} (hn : HU m n) (R : FirstNNOAt m n z s) : NNOAt m n z s := by
  have hs := (firstMap_iff_map C UC ext hn hn).mp R.2.1
  refine ⟨hn,(hu_uniform hn z).mp R.1,hs,?_⟩
  intro X hX f hf x hx
  obtain ⟨g,G,uniq⟩ := R.2.2 X (hu_nonuniversal C UC hX) f
    ((firstMap_iff_map C UC ext hX hX).mpr hf) x ((hu_uniform hX x).mpr hx)
  have equiv (g : A) := rec_iff_first (g := g) (z := z) (x := x) C UC ext hn hX hs hf
  exact ⟨g,(equiv g).mp G,fun g' G' => uniq g' ((equiv g').mpr G')⟩

-- Concrete binder allocation: public slots are below 40, excluding
-- 6,10,11,12, used locally by graphSlot/pairSlot. The helpers below
-- allocate 40..54. All public calls in nnoLaw respect these restrictions.
section Syntax
variable {P : Type}
local notation "M" => memSlot
local notation "E" => eqSlot

def uniformQ (a : Nat) : Formula P := .all 53 (.iff (M 1 53 a) (M 2 53 a))
def huQ (a : Nat) : Formula P := .ex 50 (.conj (M 1 a 50)
  (.conj (.all 51 (.all 52 (.impl (M 1 51 52) (.impl (M 1 52 50) (M 1 51 50)))))
    (.all 54 (.impl (M 1 54 50) (uniformQ 54)))))
def mapQ (g d c : Nat) : Formula P := .conj
  (.all 40 (.impl (M 2 40 g) (.ex 41 (.ex 42 (.conj (pairSlot 41 42 40)
    (.conj (M 2 41 d) (M 2 42 c)))))))
  (.all 41 (.impl (M 2 41 d) (.ex 42 (.conj
    (.conj (M 2 42 c) (graphSlot 2 g 41 42))
    (.all 43 (.impl (.conj (M 2 43 c) (graphSlot 2 g 41 43)) (E 43 42)))))))
def recQ (g : Nat) : Formula P := .conj (mapQ g 0 3)
  (.conj (graphSlot 2 g 1 5) (.all 20 (.all 21 (.all 22 (.all 23
    (.impl (graphSlot 2 2 20 21) (.impl (graphSlot 2 g 20 22)
      (.impl (graphSlot 2 4 22 23) (graphSlot 2 g 21 23)))))))))

def nnoLaw : Formula P := .ex 0 (.ex 1 (.ex 2 (.conj (huQ 0)
  (.conj (M 2 1 0) (.conj (mapQ 2 0 0)
    (.all 3 (.impl (huQ 3) (.all 4 (.impl (mapQ 4 3 3)
      (.all 5 (.impl (M 2 5 3) (.ex 7 (.conj (recQ 7)
        (.all 8 (.impl (recQ 8) (E 8 7))))))))))))))))

theorem nnoLaw_low : (nnoLaw (P := P)).belowLevel 3 := by
  simp [nnoLaw,huQ,uniformQ,mapQ,recQ,graphSlot,pairSlot,singletonSlot,doubletonSlot,
    memSlot,eqSlot,Formula.belowLevel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem nnoLaw_correct (m : Membership A) (t : P → A) (w : Nat → A) :
    (mapFormula t nnoLaw).eval m w ↔ HasHUNNO m := by
  simp (maxSteps := 1000000) [nnoLaw,huQ,uniformQ,mapQ,recQ,graphSlot,pairSlot,singletonSlot,doubletonSlot,
    memSlot,eqSlot,mapFormula,mapTerm,Formula.eval,Term.eval,put,
    HasHUNNO,NNOAt,RecAt,HU,Trans,U,MapOn,Graph2,Pair1,Singleton1,Doubleton1,Rep,ExistsUnique]
end Syntax
end MLEST.HUInfinity
