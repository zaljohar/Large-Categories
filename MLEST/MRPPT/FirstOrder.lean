import MLEST.InternalFunctorAlgebra
import MLEST.InternalPairLabels
import Mathlib.Tactic.Tauto
import Lean

/-! MRPPT extension. This file does not alter the frozen language or axioms.
`DefAt m k P` means that P has a genuine finite formula strictly below k.
The metaprogram below only constructs a formula; its output is checked against
Formula.eval and the level bound by Lean. No reflection axiom is used. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A}

def DefAt (m : Membership A) (k : Nat) (P : A → Prop) : Prop :=
  ∃ p : Formula A, p.belowLevel k ∧ ∀ x, p.sat m x ↔ P x

theorem comprehend (T : Theory m) {k : Nat} (hk : 2 ≤ k) {P : A → Prop}
    (h : DefAt m k P) : ∃ a, Rep m k a P := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨a,ha⟩ := (T.levels k hk).comp p hp
  exact ⟨a, fun x => (ha x).trans (he x)⟩

theorem comprehend_unique (T : Theory m) {k : Nat} (hk : 2 ≤ k) {P : A → Prop}
    (h : DefAt m k P) : ∃! a, Rep m k a P := by
  obtain ⟨a,ha⟩ := comprehend T hk h
  exact ⟨a,ha,fun b hb => (T.levels k hk).ext b a (fun x => (hb x).trans (ha x).symm)⟩

theorem defAt_of_rep {i k : Nat} (hi : 1 ≤ i) (hik : i < k)
    {a : A} {P : A → Prop} (h : Rep m i a P) : DefAt m k P :=
  ⟨.mem i (.var 0) (.par a), ⟨hi, hik⟩, h⟩

theorem raise_exists (T : Theory m) {i j : Nat} (hi : 1 ≤ i) (hij : i < j) (a : A) :
    ∃! b, Rep m j b (fun x => m i x a) := by
  apply comprehend_unique T (by omega)
  exact ⟨.mem i (.var 0) (.par a), ⟨hi,hij⟩, fun _ => Iff.rfl⟩

noncomputable def raise (T : Theory m) {i j : Nat} (hi : 1 ≤ i) (hij : i < j) (a : A) : A :=
  Classical.choose (ExistsUnique.exists (raise_exists T hi hij a))

theorem raise_spec (T : Theory m) {i j : Nat} (hi : 1 ≤ i) (hij : i < j) (a : A) :
    Rep m j (raise T hi hij a) (fun x => m i x a) :=
  Classical.choose_spec (ExistsUnique.exists (raise_exists T hi hij a))

theorem raise_coherence (T : Theory m) {i j k : Nat} (hi : 1 ≤ i)
    (hij : i < j) (hjk : j < k) (a : A) :
    raise T (by omega : 1 ≤ j) hjk (raise T hi hij a) = raise T hi (by omega : i < k) a := by
  apply (T.levels k (by omega)).ext
  intro x
  exact ((raise_spec T (by omega : 1 ≤ j) hjk _ x).trans (raise_spec T hi hij a x)).trans
    (raise_spec T hi (by omega : i < k) a x).symm

/-! A deliberately small reifier for the exact first-order fragment. It fails
rather than treating a predicate with a bound-variable dependency as a literal.
Parameters may be arbitrary labels, but relations must reduce to membership,
equality, logical connectives and quantification over the common carrier. -/
open Lean Meta Elab Tactic in
private def mkFOTerm (A : Expr) (env : List (Expr × Nat)) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match env.find? (fun p => p.1 == e) with
  | some (_,i) => mkAppOptM ``MLEST.Term.var #[some A, some (mkNatLit i)]
  | none =>
    for (v,_) in env do
      if (e.find? (fun w => w == v)).isSome then
        throwError "non-first-order label term: {e}"
    mkAppOptM ``MLEST.Term.par #[some A, some e]

open Lean Meta Elab Tactic in
private partial def mkFO (A m : Expr) (env : List (Expr × Nat)) (next : Nat)
    (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := e.headBeta
  let f := e.getAppFn
  let xs := e.getAppArgs
  if f == m && xs.size == 3 then
    return ← mkAppM ``MLEST.Formula.mem #[xs[0]!, ← mkFOTerm A env xs[1]!, ← mkFOTerm A env xs[2]!]
  if e.isAppOfArity ``Eq 3 then
    unless ← isDefEq xs[0]! A do throwError "equality outside carrier: {e}"
    return ← mkAppM ``MLEST.Formula.eq #[← mkFOTerm A env xs[1]!, ← mkFOTerm A env xs[2]!]
  if e.isAppOfArity ``Not 1 then
    return ← mkAppM ``MLEST.Formula.neg #[← mkFO A m env next xs[0]!]
  for (c,d) in [( ``And, ``MLEST.Formula.conj), (``Or, ``MLEST.Formula.disj),
      (``Iff, ``MLEST.Formula.iff)] do
    if e.isAppOfArity c 2 then
      return ← mkAppM d #[← mkFO A m env next xs[0]!, ← mkFO A m env next xs[1]!]
  if e.isAppOfArity ``Exists 2 then
    unless ← isDefEq xs[0]! A do throwError "existential outside carrier: {e}"
    return ← withLocalDeclD `w A fun w => do
      let p ← mkFO A m ((w,next)::env) (next+1) (mkApp xs[1]! w).headBeta
      mkAppM ``MLEST.Formula.ex #[mkNatLit next,p]
  if let .forallE nm ty body _ := e then
    if ← isDefEq ty A then
      return ← withLocalDeclD nm A fun w => do
        let p ← mkFO A m ((w,next)::env) (next+1) (body.instantiate1 w)
        mkAppM ``MLEST.Formula.all #[mkNatLit next,p]
    if ← isProp ty then
      unless !body.hasLooseBVars do throwError "proof-dependent formula: {e}"
      return ← mkAppM ``MLEST.Formula.impl #[← mkFO A m env next ty,
        ← mkFO A m env next (body.instantiate1 (mkConst ``True.intro))]
    throwError "universal outside carrier: {e}"
  if e.isConstOf ``True || e.isConstOf ``False then
    let z ← mkAppOptM ``MLEST.Term.var #[some A,some (mkNatLit 0)]
    let p ← mkAppM ``MLEST.Formula.eq #[z,z]
    if e.isConstOf ``True then return p
    else return ← mkAppM ``MLEST.Formula.neg #[p]
  let e' ← withTransparency .all (whnf e)
  if e' == e then throwError "not a first-order predicate: {e}"
  mkFO A m env next e'

-- The result of the tactic is an ordinary checked DefAt proof.
open Lean Meta Elab Tactic in
elab "fo_def" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``DefAt 4 do throwError "fo_def expects a DefAt goal"
  let args := ty.getAppArgs
  let A := args[0]!
  let m := args[1]!
  let P := args[3]!
  let p ← withLocalDeclD `z A fun z => mkFO A m [(z,0)] 1 (mkApp P z).headBeta
  let exTy ← whnf ty
  let body := exTy.getAppArgs[1]!
  let sub ← mkFreshExprSyntheticOpaqueMVar ((mkApp body p).headBeta)
  g.assign (← mkAppOptM ``Exists.intro #[some (← inferType p), some body, some p, some sub])
  replaceMainGoal [sub.mvarId!]
  evalTactic (← `(tacticSeq|
    constructor
    · simp only [Formula.belowLevel, and_true, true_and]
      all_goals (repeat' apply And.intro)
      all_goals omega
    · intro z
      first | rfl | (simp [Formula.sat, Formula.eval, Term.eval, put] <;> first | rfl | tauto | simp_all)))

/-! Exact finite tuples. All members of every relation code are tuple labels;
no additional elements are allowed. -/
def Quad1 (m : Membership A) (a b c d p : A) : Prop :=
  ∃ q, Triple1 m b c d q ∧ Pair1 m a q p

def Bin (m : Membership A) (k : Nat) (g x y : A) : Prop :=
  ∃ p, Pair1 m x y p ∧ m k p g

def Ter (m : Membership A) (k : Nat) (g x y z : A) : Prop :=
  ∃ p, Triple1 m x y z p ∧ m k p g

def Quad (m : Membership A) (k : Nat) (g a b c d : A) : Prop :=
  ∃ p, Quad1 m a b c d p ∧ m k p g

def ExactBin (m : Membership A) (k : Nat) (g : A) (R : A → A → Prop) : Prop :=
  Rep m k g (fun p => ∃ x y, Pair1 m x y p ∧ R x y)
def ExactTer (m : Membership A) (k : Nat) (g : A) (R : A → A → A → Prop) : Prop :=
  Rep m k g (fun p => ∃ x y z, Triple1 m x y z p ∧ R x y z)
def ExactQuad (m : Membership A) (k : Nat) (g : A) (R : A → A → A → A → Prop) : Prop :=
  Rep m k g (fun p => ∃ a b c d, Quad1 m a b c d p ∧ R a b c d)

theorem exists_quad (finite : FirstFiniteSets m) (a b c d : A) : ∃ p, Quad1 m a b c d p := by
  obtain ⟨q,hq⟩ := exists_triple finite b c d
  obtain ⟨p,hp⟩ := exists_pair finite a q
  exact ⟨p,q,hq,hp⟩

theorem quad_coords {p a b c d a' b' c' d' : A}
    (h : Quad1 m a b c d p) (h' : Quad1 m a' b' c' d' p) :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  obtain ⟨q,hq,hp⟩ := h
  obtain ⟨q',hq',hp'⟩ := h'
  obtain ⟨rfl,rfl⟩ := pair_coordinates hp hp'
  exact ⟨rfl,triple_coordinates hq hq'⟩

theorem bin_read (finite : FirstFiniteSets m) {k : Nat} {g : A} {R : A → A → Prop}
    (h : ExactBin m k g R) (x y : A) : Bin m k g x y ↔ R x y := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨a,b,hq,hr⟩ := (h p).mp hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp hq
    exact hr
  · intro hr
    obtain ⟨p,hp⟩ := exists_pair finite x y
    exact ⟨p,hp,(h p).mpr ⟨x,y,hp,hr⟩⟩

theorem ter_read (finite : FirstFiniteSets m) {k : Nat} {g : A} {R : A → A → A → Prop}
    (h : ExactTer m k g R) (x y z : A) : Ter m k g x y z ↔ R x y z := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨a,b,c,hq,hr⟩ := (h p).mp hm
    obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp hq
    exact hr
  · intro hr
    obtain ⟨p,hp⟩ := exists_triple finite x y z
    exact ⟨p,hp,(h p).mpr ⟨x,y,z,hp,hr⟩⟩

theorem quad_read (finite : FirstFiniteSets m) {k : Nat} {g : A} {R : A → A → A → A → Prop}
    (h : ExactQuad m k g R) (a b c d : A) : Quad m k g a b c d ↔ R a b c d := by
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨w,x,y,z,hq,hr⟩ := (h p).mp hm
    obtain ⟨rfl,rfl,rfl,rfl⟩ := quad_coords hp hq
    exact hr
  · intro hr
    obtain ⟨p,hp⟩ := exists_quad finite a b c d
    exact ⟨p,hp,(h p).mpr ⟨a,b,c,d,hp,hr⟩⟩

theorem quad_unique (T : Theory m) {k : Nat} (hk : 2 ≤ k) {g h : A}
    {R : A → A → A → A → Prop} (hg : ExactQuad m k g R) (hh : ExactQuad m k h R) : g=h :=
  (T.levels k hk).ext g h (fun p => (hg p).trans (hh p).symm)

end MLEST.MRPPT
