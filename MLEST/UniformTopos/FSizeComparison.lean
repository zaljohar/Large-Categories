import MLEST.UniformTopos.FAllSetsSize

/-! The positive direction of the size comparison. Small graph
extensions remain represented in the same ground stage; their exact
existential assertion transfers to the shifted diagram. -/
namespace MLEST.HUInfinity.ER

open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.UniformTopos.FWindow
open AuxLaw (atom equal)

variable {A : Type}

/-- An exact injective graph in a reservoir, including its totality and
single-valuedness at that stage. -/
structure ReservoirInjection (r : Membership A) (i s t g : A) : Prop where
  typed : ∀ p, r 8 p g → ∃ x y, r 8 x s ∧ r 8 y t ∧ SizeStagePair r i x y p
  total : ∀ x, r 8 x s → ∃ y, r 8 y t ∧ SizeReservoirEdge r i g x y
  functional : ∀ x y z, r 8 x s → r 8 y t → r 8 z t →
    SizeReservoirEdge r i g x y → SizeReservoirEdge r i g x z → y = z
  injective : ∀ x y z, r 8 x s → r 8 y s → r 8 z t →
    SizeReservoirEdge r i g x z → SizeReservoirEdge r i g y z → x = y

namespace ComparisonSyntax

private def singleton (i x s : Nat) : Formula Empty :=
  .all 11 (.impl (atom 5 i 11) (.iff (atom 7 11 s) (equal 11 x)))

private def doubleton (i x y s : Nat) : Formula Empty :=
  .all 11 (.impl (atom 5 i 11) (.iff (atom 7 11 s) (.disj (equal 11 x) (equal 11 y))))

private def pair (i x y p : Nat) : Formula Empty :=
  .ex 9 (.ex 10 (.conj (atom 5 i 9) (.conj (atom 5 i 10)
    (.conj (singleton i x 9) (.conj (doubleton i x y 10) (doubleton i 9 10 p))))))

private def edge (i g x y : Nat) : Formula Empty :=
  .ex 8 (.conj (atom 5 i 8) (.conj (pair i x y 8) (atom 8 8 g)))

private def graph : Formula Empty :=
  .conj
    (.all 4 (.impl (atom 8 4 3) (.ex 5 (.ex 6 (.conj (atom 8 5 1)
      (.conj (atom 8 6 2) (pair 0 5 6 4))))))) <| .conj
    (.all 5 (.impl (atom 8 5 1) (.ex 6 (.conj (atom 8 6 2) (edge 0 3 5 6))))) <| .conj
    (.all 5 (.all 6 (.all 7 (.impl (atom 8 5 1) (.impl (atom 8 6 2) (.impl (atom 8 7 2)
      (.impl (edge 0 3 5 6) (.impl (edge 0 3 5 7) (equal 6 7))))))))) <|
    (.all 5 (.all 6 (.all 7 (.impl (atom 8 5 1) (.impl (atom 8 6 1) (.impl (atom 8 7 2)
      (.impl (edge 0 3 5 7) (.impl (edge 0 3 6 7) (equal 5 6)))))))))

def smallIntoLarge : Formula Empty :=
  .all 0 <| .all 1 <| .all 2 <| .impl (atom 6 0 1) <| .impl (atom 6 0 2) <|
    .impl (atom 9 1 1) <| .impl (.neg (atom 9 2 2)) <| .ex 3 (.conj (atom 6 0 3) graph)

theorem smallIntoLarge_low : smallIntoLarge.belowLevel 10 := by
  simp [smallIntoLarge,graph,edge,pair,singleton,doubleton,atom,equal,Formula.belowLevel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem smallIntoLarge_correct [Nonempty A] (r : Membership A) :
    AuxValid r smallIntoLarge ↔
      ∀ i s t, r 6 i s → r 6 i t → r 9 s s → ¬ r 9 t t →
        ∃ g, r 6 i g ∧ ReservoirInjection r i s t g := by
  have read (a : A) : (mapFormula (Empty.elim : Empty → A) smallIntoLarge).sat r a ↔
      ∀ i s t, r 6 i s → r 6 i t → r 9 s s → ¬ r 9 t t →
        ∃ g, r 6 i g ∧ ReservoirInjection r i s t g := by
    simp only [smallIntoLarge,graph,edge,pair,singleton,doubleton,atom,equal,mapFormula,
      mapTerm,Formula.sat,Formula.eval,Term.eval,put,ite_eq_left,Nat.reduceEqDiff]
    constructor
    · intro h i s t hs ht small large
      obtain ⟨g,hg,typed,total,funct,inj⟩ := h i s t hs ht small large
      exact ⟨g,hg,⟨typed,total,funct,inj⟩⟩
    · intro h i s t hs ht small large
      obtain ⟨g,hg,gr⟩ := h i s t hs ht small large
      exact ⟨g,hg,gr.typed,gr.total,gr.functional,gr.injective⟩
  exact ⟨fun H => (read (Classical.choice inferInstance)).mp (H _),
    fun H a => (read a).mpr H⟩

end ComparisonSyntax

/-- Pair witnesses are compared in the actual embedded stage. -/
private theorem stagePair_read {X : Type} (m : Membership X) (r : Membership A)
    (i : A) (f : X → A) (inj : Function.Injective f)
    (atStage : ∀ a, r 5 i a ↔ ∃ x, f x = a)
    (mem : ∀ a b, r 7 (f a) (f b) ↔ m 1 a b) (x y p : X) :
    SizeStagePair r i (f x) (f y) (f p) ↔ Pair1 m x y p := by
  have single (x s : X) :
      (∀ z, r 5 i z → (r 7 z (f s) ↔ z = f x)) ↔ Singleton1 m x s := by
    constructor
    · intro h z
      exact (mem z s).symm.trans ((h (f z) ((atStage _).mpr ⟨z,rfl⟩)).trans inj.eq_iff)
    · intro h z hz
      obtain ⟨a,rfl⟩ := (atStage z).mp hz
      exact (mem a s).trans ((h a).trans inj.eq_iff.symm)
  have double (x y s : X) :
      (∀ z, r 5 i z → (r 7 z (f s) ↔ z = f x ∨ z = f y)) ↔ Doubleton1 m x y s := by
    constructor
    · intro h z
      exact (mem z s).symm.trans ((h (f z) ((atStage _).mpr ⟨z,rfl⟩)).trans
        (or_congr inj.eq_iff inj.eq_iff))
    · intro h z hz
      obtain ⟨a,rfl⟩ := (atStage z).mp hz
      exact (mem a s).trans ((h a).trans (or_congr inj.eq_iff.symm inj.eq_iff.symm))
  constructor
  · rintro ⟨s,t,hs,ht,hx,hy,hp⟩
    obtain ⟨s,rfl⟩ := (atStage _).mp hs
    obtain ⟨t,rfl⟩ := (atStage _).mp ht
    exact ⟨s,t,(single x s).mp hx,(double x y t).mp hy,(double s t p).mp hp⟩
  · rintro ⟨s,t,hs,ht,hp⟩
    exact ⟨f s,f t,(atStage _).mpr ⟨s,rfl⟩,(atStage _).mpr ⟨t,rfl⟩,
      (single x s).mpr hs,(double x y t).mpr ht,(double s t p).mpr hp⟩

end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.ComparisonSyntax.smallIntoLarge_correct

namespace MLEST.HUInfinity.LargeArrayData

open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.HUInfinity.ER Cardinal

variable {A I : Type} [Nonempty A] [LinearOrder I]
variable {m : Membership A} {κ δ : Cardinal.{0}}

set_option maxHeartbeats 5000000 in
/-- An external injection supplies a graph of size below the original
threshold. The existing small-representative law puts its exact
extension into the very same ground reservoir. -/
theorem ground_small_into_large (G : LargeArrayData I m κ δ) (hδ : aleph0 ≤ δ) :
    AuxValid G.auxiliaryMembership ComparisonSyntax.smallIntoLarge := by
  classical
  let r := G.auxiliaryMembership
  apply (ComparisonSyntax.smallIntoLarge_correct r).mpr
  intro i s t hs ht small large
  obtain ⟨k,s,rfl,rfl,hs⟩ := G.reservoir_view hs
  obtain ⟨l,t,hkl,rfl,ht⟩ := G.reservoir_view ht
  have kl := G.indexNode_inj hkl
  subst l
  have smallSize : #s.val < δ := small
  have largeSize : δ ≤ #t.val := le_of_not_gt large
  let emb : ↥s.val ↪ ↥t.val := Classical.choice
    ((Cardinal.le_def _ _).mp (smallSize.le.trans largeSize))
  let a (x : ↥s.val) : G.Stage k := ⟨x.val,G.code_subset_stage k s hs x.property⟩
  let b (x : ↥s.val) : G.Stage k := ⟨(emb x).val,G.code_subset_stage k t ht (emb x).property⟩
  have pairExists (x : ↥s.val) : ∃ p, Pair1 (G.first k) (a x) (b x) p :=
    exists_pair (G.stage_finite_sets hδ k) (a x) (b x)
  choose p hp using pairExists
  let R : Set A := Set.range fun x => (p x).val
  have rSub : R ⊆ (G.stage k).hull := by
    rintro _ ⟨x,rfl⟩
    exact (p x).property
  have rSmall : #R < δ := Cardinal.mk_range_le.trans_lt smallSize
  obtain ⟨v,hv,vRead⟩ := (G.stage k).smallRep R rSub rSmall
  let V : G.Stage k := ⟨v,hv⟩
  let g := G.codeNode (G.firstExtension k V)
  have gAt : r 6 (G.indexNode k) g :=
    ⟨oldMap (G.first k) 2 V,(G.reservoir k).allDef (old_def _ _ le_rfl V),rfl⟩
  have graph (q : G.Stage k) : r 8 (G.atNode k q) g ↔ ∃ x, p x = q := by
    refine (G.firstExtension_incidence k V (G.atNode k q)).trans ?_
    change (q.val ∈ (G.stage k).hull ∧ m 1 q.val v) ↔ _
    exact ⟨fun h => let ⟨x,hx⟩ := (vRead q.val).mp h.2; ⟨x,Subtype.ext hx⟩,
      fun ⟨x,hx⟩ => ⟨q.property,(vRead q.val).mpr ⟨x,congrArg Subtype.val hx⟩⟩⟩
  have pairRead (x y q : G.Stage k) :=
    stagePair_read (G.first k) r (G.indexNode k) (G.atNode k) (G.atNode_injective k)
      (G.atNode_guard k) (G.atNode_mem k) x y q
  have edge (x y : G.Stage k) :
      SizeReservoirEdge r (G.indexNode k) g (G.atNode k x) (G.atNode k y) ↔
        ∃ w, x = a w ∧ y = b w := by
    constructor
    · rintro ⟨q,hq,code,mem⟩
      obtain ⟨q,rfl⟩ := (G.atNode_guard k q).mp hq
      obtain ⟨w,rfl⟩ := (graph q).mp mem
      obtain ⟨hx,hy⟩ := pair_coordinates ((pairRead x y (p w)).mp code) (hp w)
      exact ⟨w,hx,hy⟩
    · rintro ⟨w,rfl,rfl⟩
      exact ⟨G.atNode k (p w),(p w).property,(pairRead (a w) (b w) (p w)).mpr (hp w),
        (graph (p w)).mpr ⟨w,rfl⟩⟩
  have covered (s : G.Code) (hs : G.hasCodeAt k s) (x : G.Node) (hx : r 8 x (G.codeNode s)) :
      ∃ x' : G.Stage k, G.atNode k x' = x := by
    obtain ⟨x,rfl,hx⟩ := G.incident_view hx
    exact ⟨⟨x,G.code_subset_stage k s hs hx⟩,rfl⟩
  refine ⟨g,gAt,⟨?_,?_,?_,?_⟩⟩
  · intro q hq
    obtain ⟨q,rfl⟩ := covered _ gAt q hq
    obtain ⟨x,rfl⟩ := (graph q).mp hq
    exact ⟨G.atNode k (a x),G.atNode k (b x),x.property,(emb x).property,
      (pairRead _ _ _).mpr (hp x)⟩
  · intro x hx
    obtain ⟨x,rfl,hx⟩ := G.incident_view hx
    let u : ↥s.val := ⟨x,hx⟩
    exact ⟨G.atNode k (b u),(emb u).property,(edge (a u) (b u)).mpr ⟨u,rfl,rfl⟩⟩
  · intro x y z hx hy hz e₁ e₂
    obtain ⟨x,rfl⟩ := covered _ hs x hx
    obtain ⟨y,rfl⟩ := covered _ ht y hy
    obtain ⟨z,rfl⟩ := covered _ ht z hz
    obtain ⟨u,rfl,rfl⟩ := (edge x y).mp e₁
    obtain ⟨w,eq,rfl⟩ := (edge (a u) z).mp e₂
    have e : u = w := Subtype.ext (congrArg (fun q : G.Stage k => q.val) eq)
    exact congrArg (G.atNode k ∘ b) e
  · intro x y z hx hy hz e₁ e₂
    obtain ⟨x,rfl⟩ := covered _ hs x hx
    obtain ⟨y,rfl⟩ := covered _ hs y hy
    obtain ⟨z,rfl⟩ := covered _ ht z hz
    obtain ⟨u,rfl,rfl⟩ := (edge x z).mp e₁
    obtain ⟨w,rfl,eq⟩ := (edge y (b u)).mp e₂
    have e : u = w := emb.injective (Subtype.ext (congrArg (fun q : G.Stage k => q.val) eq))
    exact congrArg (G.atNode k ∘ a) e

end MLEST.HUInfinity.LargeArrayData

#print axioms MLEST.HUInfinity.LargeArrayData.ground_small_into_large

namespace MLEST.HUInfinity.ER.CountableDiagram

open MLEST.Reference MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.UniformTopos.FWindow

variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}
variable (D : CountableDiagram m names) (L : ReadoutLaws m)

private theorem read_size_point (a : D.Upper) {y : D.B}
    (hy : D.r 8 y (D.assigned L a)) :
    ∃ x : D.Upper, ((D.frame L).j x).val = y ∧ (D.frame L).membership 2 x a := by
  let y' : D.Lower := ⟨y,D.code_subset L _ _ _ (D.assigned_spec L a).1 hy⟩
  obtain ⟨x,hx⟩ := (D.frame L).j.surjective y'
  refine ⟨x,congrArg Subtype.val hx,((D.frame L).mem2 x a).mpr ?_⟩
  rw [hx]
  exact hy

/-- Transfer an actual exact graph through the same reservoir assignment
used for all other grade-two sets. -/
theorem assigned_injection_of_small_large
    (H : AuxValid m ComparisonSyntax.smallIntoLarge) {a b : D.Upper}
    (small : D.r 9 (D.assigned L a) (D.assigned L a))
    (large : ¬ D.r 9 (D.assigned L b) (D.assigned L b)) :
    UniformTopos.RepresentedInjection (D.frame L).membership a b := by
  let : Nonempty D.B := D.inhabited
  let F := D.frame L
  let h := (ComparisonSyntax.smallIntoLarge_correct D.r).mp
    ((D.transfer _ _ ComparisonSyntax.smallIntoLarge_low).mp H)
  obtain ⟨g,hg,G⟩ := h (D.c (-1)) (D.assigned L a) (D.assigned L b)
    (D.assigned_spec L a).1 (D.assigned_spec L b).1 small large
  obtain ⟨g',rfl⟩ := D.reservoir_represented L g hg
  have pair (x y p : D.Lower) :=
    stagePair_read (D.first (-1)) D.r (D.c (-1))
      (Subtype.val : D.Lower → D.B) Subtype.val_injective
      (fun z => ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩,by rintro ⟨z,rfl⟩; exact z.property⟩)
      (fun _ _ => ⟨fun e => ⟨rfl,e⟩,And.right⟩) x y p
  have edge (x y : D.Upper) :
      SizeReservoirEdge D.r (D.c (-1)) (D.assigned L g') (F.j x).val (F.j y).val ↔
        Graph2 F.membership g' x y := by
    rw [F.graph2_transport]
    constructor
    · rintro ⟨p,hp,code,hm⟩
      exact ⟨⟨p,hp⟩,(pair (F.j x) (F.j y) ⟨p,hp⟩).mp code,hm⟩
    · rintro ⟨p,code,hm⟩
      exact ⟨p.val,p.property,(pair (F.j x) (F.j y) p).mpr code,hm⟩
  have typed (p : D.Upper) (hp : F.membership 2 p g') :
      ∃ x y, Pair1 F.membership x y p ∧ F.membership 2 x a ∧ F.membership 2 y b := by
    obtain ⟨u,v,hu,hv,code⟩ := G.typed (F.j p).val ((F.mem2 p g').mp hp)
    obtain ⟨x,rfl,hx⟩ := D.read_size_point L a hu
    obtain ⟨y,rfl,hy⟩ := D.read_size_point L b hv
    exact ⟨x,y,(F.pair_transport x y p).mpr ((pair (F.j x) (F.j y) (F.j p)).mp code),hx,hy⟩
  have on : MapOn F.membership g' a b := by
    refine ⟨typed,?_⟩
    intro x hx
    obtain ⟨v,hv,raw⟩ := G.total (F.j x).val ((F.mem2 x a).mp hx)
    obtain ⟨y,rfl,hy⟩ := D.read_size_point L b hv
    refine ⟨y,⟨hy,(edge x y).mp raw⟩,?_⟩
    rintro z ⟨hz,hg⟩
    apply F.j.injective
    apply Subtype.ext
    exact G.functional _ _ _ ((F.mem2 x a).mp hx) ((F.mem2 z b).mp hz)
      ((F.mem2 y b).mp hy) ((edge x z).mpr hg) raw
  refine ⟨g',on,?_⟩
  intro x y z hx hy
  apply F.j.injective
  apply Subtype.ext
  exact G.injective _ _ _ ((F.mem2 x a).mp (graph_endpoints on hx).1)
    ((F.mem2 y a).mp (graph_endpoints on hy).1) ((F.mem2 z b).mp (graph_endpoints on hx).2)
    ((edge x z).mpr hx) ((edge y z).mpr hy)

private theorem assigned_read_first (q : D.Lower) :
    ExactFirst D.r (D.c (-1)) (D.assigned L ((D.frame L).inc q)) q.val := by
  intro y
  have read (x : D.Lower) :
      D.r 8 x.val (D.assigned L ((D.frame L).inc q)) ↔ D.r 7 x.val q.val := by
    have eq := Set.ext_iff.mp ((D.frame L).reserved q) x
    change D.r 8 x.val (D.assigned L ((D.frame L).inc q)) ↔
      (1 = 1 ∧ D.r 7 x.val q.val) at eq
    exact eq.trans (and_iff_right rfl)
  constructor
  · intro h
    have hy := D.code_subset L _ _ _
      (D.assigned_spec L ((D.frame L).inc q)).1 h
    exact ⟨hy,(read ⟨y,hy⟩).mp h⟩
  · rintro ⟨hy,h⟩
    exact (read ⟨y,hy⟩).mpr h

/-- Every HU set injects, by a represented same-grade graph, into the
exact all-interpreted-sets label of the protected window. -/
theorem hu_injects_into_all_sets
    (L0 : ReadoutLaws (eraseRankMarks m))
    (W : RankWindow (D.eraseMarks.frame L0))
    (tag : D.r 15 (D.c (-1)) W.lowerPower.val)
    (large : AuxValid m markedPowerLargeLaw)
    (injections : AuxValid (eraseRankMarks m) ComparisonSyntax.smallIntoLarge)
    {a : D.eraseMarks.Upper} (ha : HU (D.eraseMarks.frame L0).membership a) :
    UniformTopos.RepresentedInjection (D.eraseMarks.frame L0).membership a W.allSets := by
  let : Nonempty D.B := D.inhabited
  let D0 := D.eraseMarks
  let q := (D0.frame L0).j ((D0.frame L0).inc W.lowerPower)
  have shifted := (D.preserves 15 (D.c (-1)) W.lowerPower.val (by decide)).mp tag
  rw [D.shift (-1)] at shifted
  have mark : D.r 15 (D.c (-2)) q.val := shifted
  have read := (markedPowerLargeLaw_correct D.r).mp
    ((D.transfer _ _ markedPowerLargeLaw_low).mp large)
  have nonsmall := read (D.c (-2)) (D.c (-1)) q.val (D0.assigned L0 W.allSets)
    mark q.property (D0.assigned_spec L0 W.allSets).1 (D0.assigned_read_first L0 q)
  exact D0.assigned_injection_of_small_large L0 injections
    (D0.assigned_small_of_flat L0 (UniformTopos.flat_of_hu ha)) nonsmall

end MLEST.HUInfinity.ER.CountableDiagram

#print axioms MLEST.HUInfinity.ER.CountableDiagram.assigned_injection_of_small_large
#print axioms MLEST.HUInfinity.ER.CountableDiagram.hu_injects_into_all_sets
