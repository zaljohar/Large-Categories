import MLEST.MRPPT.FirstOrder

/-! New axiom schemes in the ORIGINAL membership-only syntax. No fresh
object-language primitive, arbitrary predicate comprehension, or grade zero.
The original frozen MLEST endpoints are not modified. -/
namespace MLEST.Feferman
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT
variable {A : Type} {m : Membership A}

def Literal : Term A → Prop
  | .par _ => True
  | .var _ => False

def FixedAt (r : Nat) : Formula A → Prop
  | .eq _ _ => True
  | .mem i _ t => 1 ≤ i ∧ (i < r ∨ (i = r ∧ Literal t))
  | .neg p => FixedAt r p
  | .conj p q | .disj p q | .impl p q | .iff p q => FixedAt r p ∧ FixedAt r q
  | .all _ p | .ex _ p => FixedAt r p

def FixedCompAt (m : Membership A) (r : Nat) : Prop :=
  ∀ p : Formula A, FixedAt r p → ∃ a, Rep m r a (p.sat m)

def FCC (m : Membership A) : Prop := ∀ r, 2 ≤ r → FixedCompAt m r

-- All members of the selector must be pair codes belonging to R;
-- its domain must equal the domain of R, and it must be single-valued.
def ChoiceAt (m : Membership A) (r : Nat) : Prop :=
  ∀ R : A, ∃ s : A,
    (∀ z, m r z s → m r z R ∧ ∃ x y, Pair1 m x y z) ∧
    ∀ x, (∃ y, Bin m r R x y) → ∃! y, Bin m r s x y

def RC (m : Membership A) : Prop := ∀ r, 2 ≤ r → ChoiceAt m r

def UnlimitedTheory (m : Membership A) : Prop := ExpandedTheory m ∧ FCC m ∧ RC m

def FixedDefAt (m : Membership A) (r : Nat) (P : A → Prop) : Prop :=
  ∃ p : Formula A, FixedAt r p ∧ ∀ x, p.sat m x ↔ P x

theorem fixedAt_of_below {r : Nat} (p : Formula A) (hp : p.belowLevel r) : FixedAt r p := by
  induction p with
  | eq a b => trivial
  | mem i a b => exact ⟨hp.1,Or.inl hp.2⟩
  | neg p ih | all i p ih | ex i p ih => exact ih hp
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact ⟨ihp hp.1,ihq hp.2⟩

theorem fixedAt_two (p : Formula A) : FixedAt 2 p ↔ FixedContainerFormula p := by
  induction p with
  | eq a b => rfl
  | mem i a b =>
    cases b <;> simp [FixedAt, FixedContainerFormula, Literal] <;> omega
  | neg p ih | all i p ih | ex i p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
    exact and_congr ihp ihq

theorem fixed_two (H : ExpandedTheory m) : FixedCompAt m 2 := by
  intro p hp
  exact H.2.2.2.1 p ((fixedAt_two p).mp hp)

theorem fixed_comprehend {r : Nat} (H : FixedCompAt m r) {P : A → Prop}
    (h : FixedDefAt m r P) : ∃ a, Rep m r a P := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨a,ha⟩ := H p hp
  exact ⟨a,fun x => (ha x).trans (he x)⟩

theorem fixed_comprehend_unique (T : Theory m) {r : Nat} (hr : 2 ≤ r)
    (H : FixedCompAt m r) {P : A → Prop} (h : FixedDefAt m r P) : ∃! a, Rep m r a P := by
  obtain ⟨a,ha⟩ := fixed_comprehend H h
  exact ⟨a,ha,fun b hb => (T.levels r hr).ext b a (fun x => (hb x).trans (ha x).symm)⟩

open Lean Meta Elab Tactic in
private def mkFOTerm (A : Expr) (env : List (Expr × Nat)) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e ← if env.any (fun (v, _) => (e.find? (· == v)).isSome) then
    withTransparency .all (whnf e)
  else pure e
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
elab "fo_fixed" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``FixedDefAt 4 do throwError "fo_fixed expects a FixedDefAt goal"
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
    · simp [FixedAt, Literal] <;> omega
    · intro z
      first | rfl | (simp [Formula.sat, Formula.eval, Term.eval, put] <;> first | rfl | tauto | simp_all)))


open Lean Meta Elab Tactic in
elab "fo_graph" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``DefAt 4 do throwError "fo_graph expects a DefAt goal"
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


end MLEST.Feferman
