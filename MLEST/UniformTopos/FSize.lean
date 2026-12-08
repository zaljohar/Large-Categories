import MLEST.HUInfinity.ERFinal
import MLEST.UniformTopos.Cantor

/-! The Erdős–Rado auxiliary size mark bounds represented injections into
hereditarily uniform sets. No external cardinal comparison of the final
countable carriers is used. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type}

/-- Pairing in the first membership of the guarded stage. -/
def SizeStagePair (r : Membership A) (i x y p : A) : Prop :=
  ∃ s t, r 5 i s ∧ r 5 i t ∧
    (∀ z, r 5 i z → (r 7 z s ↔ z = x)) ∧
    (∀ z, r 5 i z → (r 7 z t ↔ z = x ∨ z = y)) ∧
    (∀ z, r 5 i z → (r 7 z p ↔ z = s ∨ z = t))

def SizeReservoirEdge (r : Membership A) (i g x y : A) : Prop :=
  ∃ p, r 5 i p ∧ SizeStagePair r i x y p ∧ r 8 p g

/-- Only totality and left cancellation of a relation into the target
are needed for the cardinal bound. -/
def SizeReservoirInj (r : Membership A) (i s t g : A) : Prop :=
  (∀ x, r 8 x s → ∃ y, r 8 y t ∧ SizeReservoirEdge r i g x y) ∧
  (∀ x x' y, r 8 x s → r 8 x' s → r 8 y t →
    SizeReservoirEdge r i g x y → SizeReservoirEdge r i g x' y → x = x')

namespace SizeSyntax
open AuxLaw (atom equal)

private def stageSingle (i x s : Nat) : Formula Empty :=
  .all 10 (.impl (atom 5 i 10) (.iff (atom 7 10 s) (equal 10 x)))

private def stageDouble (i x y s : Nat) : Formula Empty :=
  .all 10 (.impl (atom 5 i 10) (.iff (atom 7 10 s) (.disj (equal 10 x) (equal 10 y))))

private def stagePair (i x y p : Nat) : Formula Empty :=
  .ex 8 (.ex 9 (.conj (atom 5 i 8) (.conj (atom 5 i 9)
    (.conj (stageSingle i x 8) (.conj (stageDouble i x y 9) (stageDouble i 8 9 p))))))

private def edge (i g x y : Nat) : Formula Empty :=
  .ex 7 (.conj (atom 5 i 7) (.conj (stagePair i x y 7) (atom 8 7 g)))

private def total : Formula Empty :=
  .all 4 (.impl (atom 8 4 1) (.ex 5 (.conj (atom 8 5 2) (edge 0 3 4 5))))

private def injective : Formula Empty :=
  .all 4 (.all 5 (.all 6 (.impl (atom 8 4 1) (.impl (atom 8 5 1) (.impl (atom 8 6 2)
    (.impl (edge 0 3 4 6) (.impl (edge 0 3 5 6) (equal 4 5))))))))

/-- The exact auxiliary sentence comparing the size marks for
reservoir subsets linked by an injection. -/
def smallTarget : Formula Empty :=
  .all 0 (.all 1 (.all 2 (.all 3 (.impl (atom 6 0 1) (.impl (atom 6 0 2) (.impl (atom 6 0 3)
    (.impl (atom 9 2 2) (.impl (.conj total injective) (atom 9 1 1)))))))))

theorem smallTarget_low : smallTarget.belowLevel 10 := by
  simp [smallTarget,total,injective,edge,stagePair,stageSingle,stageDouble,atom,equal,
    Formula.belowLevel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem smallTarget_correct [Nonempty A] (r : Membership A) :
    AuxValid r smallTarget ↔
      ∀ i s t g, r 6 i s → r 6 i t → r 6 i g → r 9 t t →
        SizeReservoirInj r i s t g → r 9 s s := by
  constructor
  · intro h
    simpa [smallTarget,total,injective,edge,stagePair,stageSingle,stageDouble,atom,equal,
      SizeReservoirInj,SizeReservoirEdge,SizeStagePair,mapFormula,mapTerm,Formula.sat,
      Formula.eval,Term.eval,put] using h (Classical.choice inferInstance)
  · intro h x
    simpa [smallTarget,total,injective,edge,stagePair,stageSingle,stageDouble,atom,equal,
      SizeReservoirInj,SizeReservoirEdge,SizeStagePair,mapFormula,mapTerm,Formula.sat,
      Formula.eval,Term.eval,put] using h

/-- A named ground label is present at each stage, and its exact first
extension in that stage is marked nonsmall. -/
def namedLarge (n : Nat) : Formula Nat :=
  .all 0 (.impl (.mem 1 (.var 0) (.var 0))
    (.conj (.mem 5 (.var 0) (.par n))
      (.all 1 (.impl (.mem 6 (.var 0) (.var 1))
        (.impl (.all 2 (.iff (.mem 8 (.var 2) (.var 1))
          (.conj (.mem 5 (.var 0) (.var 2)) (.mem 7 (.var 2) (.par n)))))
          (.neg (.mem 9 (.var 1) (.var 1))))))))

theorem namedLarge_low (n : Nat) : (namedLarge n).belowLevel 10 := by
  simp [namedLarge,Formula.belowLevel]

theorem namedLarge_correct [Nonempty A] (r : Membership A) (names : Nat → A) (n : Nat) :
    (∀ x, (mapFormula names (namedLarge n)).sat r x) ↔
      ∀ i, r 1 i i → r 5 i (names n) ∧
        ∀ s, r 6 i s → ExactFirst r i s (names n) → ¬ r 9 s s := by
  constructor
  · intro h
    simpa [namedLarge,ExactFirst,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] using
      h (Classical.choice inferInstance)
  · intro h x
    simpa [namedLarge,ExactFirst,mapFormula,mapTerm,Formula.sat,Formula.eval,Term.eval,put] using h

end SizeSyntax

/-- Cardinal arithmetic proves the auxiliary sentence in the actual
ground array. The input and target codes denote actual subsets. -/
theorem _root_.MLEST.HUInfinity.LargeArrayData.ground_size_smallTarget
    [Nonempty A] {I : Type} [LinearOrder I] {m : Membership A} {κ δ : Cardinal.{0}}
    (G : LargeArrayData I m κ δ) :
    AuxValid G.auxiliaryMembership SizeSyntax.smallTarget := by
  classical
  let r := G.auxiliaryMembership
  apply (SizeSyntax.smallTarget_correct r).mpr
  intro i s t g hs ht _ hsmall H
  obtain ⟨k,s,rfl,rfl,_⟩ := G.reservoir_view hs
  obtain ⟨l,t,_,rfl,_⟩ := G.reservoir_view ht
  have select (x : ↥s.val) :
      ∃ y : ↥t.val, SizeReservoirEdge r (G.indexNode k) g (G.labelNode x.val) (G.labelNode y.val) := by
    obtain ⟨y,hy,hy'⟩ := H.1 (G.labelNode x.val) x.property
    obtain ⟨a,rfl,ha⟩ := G.incident_view hy
    exact ⟨⟨a,ha⟩,hy'⟩
  choose f hf using select
  have inj : Function.Injective f := by
    intro x y h
    have eq := H.2 (G.labelNode x.val) (G.labelNode y.val) (G.labelNode (f x).val)
      x.property y.property (f x).property (hf x) (h ▸ hf y)
    exact Subtype.ext (by simpa [LargeArrayData.labelNode] using eq)
  change Cardinal.mk ↥t.val < δ at hsmall
  change Cardinal.mk ↥s.val < δ
  exact (Cardinal.mk_le_of_injective inj).trans_lt hsmall

/-- Ground stages visibly retain at least the threshold cardinality of
the extension of any selected ground label of that size. -/
theorem _root_.MLEST.HUInfinity.LargeArrayData.ground_named_large
    [Nonempty A] {I : Type} [LinearOrder I] {m : Membership A} {κ δ : Cardinal.{0}}
    (G : LargeArrayData I m κ δ) (names : Nat → G.Node) (n : Nat) {a : A}
    (name : names n = G.labelNode a)
    (inStage : ∀ i, a ∈ (G.stage i).hull) (large : δ ≤ Cardinal.mk {x : A // m 1 x a}) :
    ∀ x, (mapFormula names (SizeSyntax.namedLarge n)).sat G.auxiliaryMembership x := by
  let r := G.auxiliaryMembership
  apply (SizeSyntax.namedLarge_correct r names n).mpr
  intro i hi
  obtain ⟨k,rfl⟩ := G.index_view hi
  rw [name]
  refine ⟨inStage k,?_⟩
  intro s hs exactFirst hsmall
  obtain ⟨l,s,_,rfl,_⟩ := G.reservoir_view hs
  let f : {x : G.Stage k // m 1 x.val a} → ↥s.val := fun x =>
    ⟨x.val.val,(exactFirst (G.labelNode x.val.val)).mpr ⟨x.val.property,x.property⟩⟩
  have inj : Function.Injective f := by
    intro x y h
    have same : x.val.val = y.val.val := congrArg (fun z : ↥s.val => z.val) h
    exact Subtype.ext (Subtype.ext same)
  change Cardinal.mk ↥s.val < δ at hsmall
  exact hsmall.not_ge (((G.stage k).largeMembers a (inStage k) large).trans
    (Cardinal.mk_le_of_injective inj))

namespace CountableDiagram

variable [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names)

omit [Nonempty A] in
private theorem sizeStagePair_iff (i : Int) (x y p : D.Stage i) :
    SizeStagePair D.r (D.c i) x.val y.val p.val ↔ Pair1 (D.first i) x y p := by
  have single (a b : D.Stage i) :
      (∀ z, D.r 5 (D.c i) z → (D.r 7 z b.val ↔ z = a.val)) ↔ Singleton1 (D.first i) a b := by
    constructor
    · intro H z
      exact ⟨fun hz => Subtype.ext ((H z.val z.property).mp hz.2),
        fun hz => ⟨rfl,(H z.val z.property).mpr (congrArg Subtype.val hz)⟩⟩
    · intro H z hz
      exact ⟨fun hm => congrArg Subtype.val ((H ⟨z,hz⟩).mp ⟨rfl,hm⟩),
        fun hm => ((H ⟨z,hz⟩).mpr (Subtype.ext hm)).2⟩
  have double (a b c : D.Stage i) :
      (∀ z, D.r 5 (D.c i) z → (D.r 7 z c.val ↔ z = a.val ∨ z = b.val)) ↔
        Doubleton1 (D.first i) a b c := by
    constructor
    · intro H z
      exact ⟨fun hz => ((H z.val z.property).mp hz.2).imp Subtype.ext Subtype.ext,
        fun hz => ⟨rfl,(H z.val z.property).mpr
          (hz.imp (congrArg Subtype.val) (congrArg Subtype.val))⟩⟩
    · intro H z hz
      exact ⟨fun hm => ((H ⟨z,hz⟩).mp ⟨rfl,hm⟩).imp
          (congrArg Subtype.val) (congrArg Subtype.val),
        fun hm => ((H ⟨z,hz⟩).mpr (hm.imp Subtype.ext Subtype.ext)).2⟩
  constructor
  · rintro ⟨s,t,hs,ht,hx,hy,hp⟩
    exact ⟨⟨s,hs⟩,⟨t,ht⟩,(single x ⟨s,hs⟩).mp hx,(double x y ⟨t,ht⟩).mp hy,
      (double ⟨s,hs⟩ ⟨t,ht⟩ p).mp hp⟩
  · rintro ⟨s,t,hs,ht,hp⟩
    exact ⟨s.val,t.val,s.property,t.property,(single x s).mpr hs,
      (double x y t).mpr ht,(double s t p).mpr hp⟩

variable (Laws : ReadoutLaws m)

private theorem assigned_point (a x : D.Upper) :
    (D.frame Laws).membership 2 x a ↔
      D.r 8 ((D.frame Laws).j x).val (D.assigned Laws a) :=
  (D.frame Laws).mem2 x a

private theorem read_assigned_point (a : D.Upper) {y : D.B}
    (hy : D.r 8 y (D.assigned Laws a)) :
    ∃ x : D.Upper, ((D.frame Laws).j x).val = y ∧ (D.frame Laws).membership 2 x a := by
  let y' : D.Lower := ⟨y,D.code_subset Laws _ _ _ (D.assigned_spec Laws a).1 hy⟩
  obtain ⟨x,hx⟩ := (D.frame Laws).j.surjective y'
  refine ⟨x,congrArg Subtype.val hx,(D.assigned_point Laws a x).mpr ?_⟩
  rw [hx]
  exact hy

private theorem assigned_edge (g x y : D.Upper) :
    SizeReservoirEdge D.r (D.c (-1)) (D.assigned Laws g)
      ((D.frame Laws).j x).val ((D.frame Laws).j y).val ↔
    Graph2 (D.frame Laws).membership g x y := by
  rw [(D.frame Laws).graph2_transport]
  constructor
  · rintro ⟨p,hp,code,hm⟩
    exact ⟨⟨p,hp⟩,(D.sizeStagePair_iff (-1) _ _ ⟨p,hp⟩).mp code,hm⟩
  · rintro ⟨p,code,hm⟩
    exact ⟨p.val,p.property,(D.sizeStagePair_iff (-1) _ _ p).mpr code,hm⟩

/-- A represented injection transfers the target's auxiliary small
mark to the source. This applies to every exact grade-two graph. -/
theorem assigned_small_of_injection (H : AuxValid m SizeSyntax.smallTarget)
    {a b : D.Upper} (inj : UniformTopos.RepresentedInjection (D.frame Laws).membership a b)
    (small : D.r 9 (D.assigned Laws b) (D.assigned Laws b)) :
    D.r 9 (D.assigned Laws a) (D.assigned Laws a) := by
  let : Nonempty D.B := D.inhabited
  obtain ⟨g,G,injective⟩ := inj
  have h := (SizeSyntax.smallTarget_correct D.r).mp
    ((D.transfer _ _ SizeSyntax.smallTarget_low).mp H)
  apply h (D.c (-1)) _ _ (D.assigned Laws g)
    (D.assigned_spec Laws a).1 (D.assigned_spec Laws b).1 (D.assigned_spec Laws g).1 small
  constructor
  · intro u hu
    obtain ⟨x,rfl,hx⟩ := D.read_assigned_point Laws a hu
    obtain ⟨y,⟨hy,hg⟩,_⟩ := G.2 x hx
    exact ⟨((D.frame Laws).j y).val,(D.assigned_point Laws b y).mp hy,
      (D.assigned_edge Laws g x y).mpr hg⟩
  · intro u v w hu hv hw huv hvw
    obtain ⟨x,rfl,_⟩ := D.read_assigned_point Laws a hu
    obtain ⟨y,rfl,_⟩ := D.read_assigned_point Laws a hv
    obtain ⟨z,rfl,_⟩ := D.read_assigned_point Laws b hw
    have same := injective x y z ((D.assigned_edge Laws g x z).mp huv)
      ((D.assigned_edge Laws g y z).mp hvw)
    exact congrArg (fun x => ((D.frame Laws).j x).val) same

/-- Every represented set of adjacent-uniform points has a small
assigned reservoir code, by pointwise fixedness under the shift. -/
theorem assigned_small_of_flat {a : D.Upper} (flat : UniformTopos.Flat (D.frame Laws).membership a) :
    D.r 9 (D.assigned Laws a) (D.assigned Laws a) := by
  refine (D.fixed_code_small Laws.collection _ (D.assigned_spec Laws a).2.1 ?_).2
  intro y hy
  obtain ⟨x,hx,member⟩ := D.read_assigned_point Laws a hy
  have eq := congrArg Subtype.val (((D.frame Laws).uniform_iff_fixed x).mp (flat x member))
  change x.val = D.j x.val at eq
  change D.j x.val = y at hx
  calc
    D.j y = D.j (D.j x.val) := congrArg D.j hx.symm
    _ = D.j x.val := congrArg D.j eq.symm
    _ = y := hx

/-- A nonsmall assigned code witnesses a genuinely non-HU represented
size in the same shifted model. -/
theorem not_hu_small_of_large_assignment (H : AuxValid m SizeSyntax.smallTarget)
    {a : D.Upper} (large : ¬ D.r 9 (D.assigned Laws a) (D.assigned Laws a)) :
    ¬ UniformTopos.HUSmall (D.frame Laws).membership a := by
  rintro ⟨b,g,hb,G,injective,_⟩
  exact large (D.assigned_small_of_injection Laws H ⟨g,G,injective⟩
    (D.assigned_small_of_flat Laws (UniformTopos.flat_of_hu hb)))

/-- The assigned code of an included first-stage label reads exactly its
first extension in the lower stage. -/
private theorem assigned_exactFirst (q : D.Lower) :
    ExactFirst D.r (D.c (-1)) (D.assigned Laws ((D.frame Laws).inc q)) q.val := by
  intro y
  have reserved (x : D.Lower) :
      D.r 8 x.val (D.assigned Laws ((D.frame Laws).inc q)) ↔ D.r 7 x.val q.val := by
    have eq := Set.ext_iff.mp ((D.frame Laws).reserved q) x
    change D.r 8 x.val (D.assigned Laws ((D.frame Laws).inc q)) ↔
      (1 = 1 ∧ D.r 7 x.val q.val) at eq
    exact eq.trans (and_iff_right rfl)
  constructor
  · intro h
    have present := D.code_subset Laws _ _ _
      (D.assigned_spec Laws ((D.frame Laws).inc q)).1 h
    exact ⟨present,(reserved ⟨y,present⟩).mp h⟩
  · rintro ⟨present,h⟩
    exact (reserved ⟨y,present⟩).mpr h

/-- A named large ground label gives an actual nonsmall reserved label
in the shifted upper stage, and that label is not represented-HU-small. -/
theorem named_large_not_hu_small (n : Nat)
    (H : AuxValid m SizeSyntax.smallTarget)
    (large : ∀ x, (mapFormula names (SizeSyntax.namedLarge n)).sat m x) :
    ∃ a : D.Upper, a.val = D.named n ∧
      ¬ D.r 9 (D.assigned Laws a) (D.assigned Laws a) ∧
      ¬ UniformTopos.HUSmall (D.frame Laws).membership a := by
  let : Nonempty D.B := D.inhabited
  have h := (SizeSyntax.namedLarge_correct D.r D.named n).mp
    ((D.namedTransfer _ _ (SizeSyntax.namedLarge_low n)).mp large)
    (D.c (-1)) (D.sort (-1))
  let q : D.Lower := ⟨D.named n,h.1⟩
  let a := (D.frame Laws).inc q
  have hs := h.2 (D.assigned Laws a) (D.assigned_spec Laws a).1
    (D.assigned_exactFirst Laws q)
  exact ⟨a,rfl,hs,D.not_hu_small_of_large_assignment Laws H hs⟩

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.LargeArrayData.ground_size_smallTarget
#print axioms MLEST.HUInfinity.ER.CountableDiagram.not_hu_small_of_large_assignment
#print axioms MLEST.HUInfinity.LargeArrayData.ground_named_large
#print axioms MLEST.HUInfinity.ER.CountableDiagram.named_large_not_hu_small
