import MLEST.MRPPT.MixedStageRepresentation
import MLEST.MRPPT.ExactCompletion
import MLEST.AuxiliaryInduction

/-! Definability at a fixed finite language, distinct from representation
at a fixed membership level. Splicing is a syntax transformation checked
by the existing unary renaming lemma; it never assumes comprehension for
arbitrary Lean predicates. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Reference.NativeInduction
variable {A : Type} {m : Membership A}

def Splice (m : Membership A) (p : Formula A) (x : A) : Prop := p.sat m x

theorem splice_low (p : Formula A) (i k : Nat) :
    (unaryAt p i).belowLevel k ↔ p.belowLevel k := rename_low _ _ _

theorem splice_eval (m : Membership A) (p : Formula A) (i : Nat) (v : Nat → A) :
    (unaryAt p i).eval m v ↔ p.sat m (v (i % 32)) := by
  simpa using unaryAt_correct m (id : A → A) p i v

open Lean Meta Elab Tactic in
private def mkSpliceTerm (A : Expr) (env : List (Expr × Nat)) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match env.find? (fun p => p.1 == e) with
  | some (_,i) => mkAppOptM ``MLEST.Term.var #[some A, some (mkNatLit i)]
  | none =>
    for (v,_) in env do
      if (e.find? (fun w => w == v)).isSome then
        throwError "non-first-order label term: {e}"
    mkAppOptM ``MLEST.Term.par #[some A, some e]

open Lean Meta Elab Tactic in
private partial def mkSpliceFO (A m : Expr) (env : List (Expr × Nat)) (next : Nat)
    (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := e.headBeta
  let f := e.getAppFn
  let xs := e.getAppArgs
  -- A splice is an arbitrary frozen unary formula, not a semantic predicate.
  if f.isConstOf ``MLEST.MRPPT.Splice && xs.size == 4 then
    unless ← isDefEq xs[1]! m do throwError "wrong membership in formula splice"
    let some (_,i) := env.find? (fun p => p.1 == xs[3]!) |
      throwError "splice argument must be a carrier variable"
    unless i < 32 do throwError "formula splice exhausted reserved variable slots"
    return ← mkAppM ``MLEST.Reference.NativeInduction.unaryAt #[xs[2]!, mkNatLit i]
  if f.isConstOf ``MLEST.Formula.sat && xs.size == 4 then
    unless ← isDefEq xs[1]! m do throwError "wrong membership in unary formula"
    let some (_,i) := env.find? (fun p => p.1 == xs[3]!) |
      throwError "unary formula argument must be a variable"
    unless i < 32 do throwError "formula splice exhausted reserved slots"
    return ← mkAppM ``MLEST.Reference.NativeInduction.unaryAt #[xs[2]!, mkNatLit i]
  if f.isConstOf ``MLEST.Formula.eval && xs.size == 4 then
    unless ← isDefEq xs[1]! m do throwError "wrong membership in formula evaluation"
    let some (_,i) := env.find? (fun p => (match xs[2]! with | .lam _ _ body _ => body == p.1 | _ => false)) |
      throwError "only constant assignments are allowed in formula splices"
    unless i < 32 do throwError "formula splice exhausted reserved slots"
    return ← mkAppM ``MLEST.Reference.NativeInduction.unaryAt #[xs[3]!, mkNatLit i]
  if f == m && xs.size == 3 then
    return ← mkAppM ``MLEST.Formula.mem #[xs[0]!, ← mkSpliceTerm A env xs[1]!, ← mkSpliceTerm A env xs[2]!]
  if e.isAppOfArity ``Eq 3 then
    unless ← isDefEq xs[0]! A do throwError "equality outside carrier: {e}"
    return ← mkAppM ``MLEST.Formula.eq #[← mkSpliceTerm A env xs[1]!, ← mkSpliceTerm A env xs[2]!]
  if e.isAppOfArity ``Not 1 then
    return ← mkAppM ``MLEST.Formula.neg #[← mkSpliceFO A m env next xs[0]!]
  for (c,d) in [( ``And, ``MLEST.Formula.conj), (``Or, ``MLEST.Formula.disj),
      (``Iff, ``MLEST.Formula.iff)] do
    if e.isAppOfArity c 2 then
      return ← mkAppM d #[← mkSpliceFO A m env next xs[0]!, ← mkSpliceFO A m env next xs[1]!]
  if e.isAppOfArity ``Exists 2 then
    unless ← isDefEq xs[0]! A do throwError "existential outside carrier: {e}"
    return ← withLocalDeclD `w A fun w => do
      let p ← mkSpliceFO A m ((w,next)::env) (next+1) (mkApp xs[1]! w).headBeta
      mkAppM ``MLEST.Formula.ex #[mkNatLit next,p]
  if let .forallE nm ty body _ := e then
    if ← isDefEq ty A then
      return ← withLocalDeclD nm A fun w => do
        let p ← mkSpliceFO A m ((w,next)::env) (next+1) (body.instantiate1 w)
        mkAppM ``MLEST.Formula.all #[mkNatLit next,p]
    if ← isProp ty then
      unless !body.hasLooseBVars do throwError "proof-dependent formula: {e}"
      return ← mkAppM ``MLEST.Formula.impl #[← mkSpliceFO A m env next ty,
        ← mkSpliceFO A m env next (body.instantiate1 (mkConst ``True.intro))]
    throwError "universal outside carrier: {e}"
  if e.isConstOf ``True || e.isConstOf ``False then
    let z ← mkAppOptM ``MLEST.Term.var #[some A,some (mkNatLit 0)]
    let p ← mkAppM ``MLEST.Formula.eq #[z,z]
    if e.isConstOf ``True then return p
    else return ← mkAppM ``MLEST.Formula.neg #[p]
  let e' ← withTransparency .all (whnf e)
  if e' == e then throwError "not a first-order predicate: {e}"
  mkSpliceFO A m env next e'

-- The result of the tactic is an ordinary checked DefAt proof.
open Lean Meta Elab Tactic in
elab "fo_splice" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``DefAt 4 do throwError "fo_def expects a DefAt goal"
  let args := ty.getAppArgs
  let A := args[0]!
  let m := args[1]!
  let P := args[3]!
  let p ← withLocalDeclD `z A fun z => mkSpliceFO A m [(z,0)] 1 (mkApp P z).headBeta
  let exTy ← whnf ty
  let body := exTy.getAppArgs[1]!
  let sub ← mkFreshExprSyntheticOpaqueMVar ((mkApp body p).headBeta)
  g.assign (← mkAppOptM ``Exists.intro #[some (← inferType p), some body, some p, some sub])
  replaceMainGoal [sub.mvarId!]
  evalTactic (← `(tacticSeq|
    constructor
    · simp only [splice_low, Formula.belowLevel, and_true, true_and]
      all_goals (repeat' apply And.intro)
      all_goals (first | assumption | omega)
    · intro z
      simp only [splice_eval, Splice, Formula.sat, Formula.eval, Term.eval, put,
        Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, eq_self, ite_true, ite_false,
        true_iff, not_true_eq_false] <;> rfl))

-- Formula readouts of exact tuple predicates. Unlike PRep k these only
-- assert definability in the language strictly below k.
def BinD (m : Membership A) (p : Formula A) (x y : A) : Prop :=
  ∃ z, Pair1 m x y z ∧ Splice m p z

def TerD (m : Membership A) (p : Formula A) (x y z : A) : Prop :=
  ∃ w, Triple1 m x y z w ∧ Splice m p w

def readPD (m : Membership A) (p q : Formula A) : PData A := ⟨BinD m p, TerD m q⟩

def PDef (m : Membership A) (k : Nat) (F : PData A) : Prop :=
  ∃ p q : Formula A, p.belowLevel k ∧ q.belowLevel k ∧ F = readPD m p q

def NDef (m : Membership A) (k : Nat) (t : NRel A) : Prop :=
  ∃ p : Formula A, p.belowLevel k ∧ t = TerD m p

def PredDef (m : Membership A) (k : Nat) (U : Pred A) : Prop :=
  ∃ p : Formula A, p.belowLevel k ∧ U = BinD m p

-- Readout of a definable tuple predicate uses its exact coding lemma.
theorem binD_read (finite : FirstFiniteSets m) {p : Formula A} {R : Pred A}
    (h : ∀ z, p.sat m z ↔ ∃ c x, Pair1 m c x z ∧ R c x) : BinD m p = R := by
  funext c x
  apply propext
  constructor
  · rintro ⟨z, hp, hz⟩
    obtain ⟨c',x',hp',hr⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp' hp
    exact hr
  · intro hr
    obtain ⟨z,hp⟩ := exists_pair finite c x
    exact ⟨z,hp,(h z).mpr ⟨c,x,hp,hr⟩⟩

theorem terD_read (finite : FirstFiniteSets m) {p : Formula A} {R : NRel A}
    (h : ∀ w, p.sat m w ↔ ∃ c x y, Triple1 m c x y w ∧ R c x y) : TerD m p = R := by
  funext c x y
  apply propext
  constructor
  · rintro ⟨w,hp,hw⟩
    obtain ⟨c',x',y',hp',hr⟩ := (h w).mp hw
    obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hp' hp
    exact hr
  · intro hr
    obtain ⟨w,hp⟩ := exists_triple finite c x y
    exact ⟨w,hp,(h w).mpr ⟨c,x,y,hp,hr⟩⟩

theorem pdef_intro (finite : FirstFiniteSets m) {k : Nat} {F : PData A}
    (hf : DefAt m k (fun z => ∃ c x, Pair1 m c x z ∧ F.fib c x))
    (ha : DefAt m k (fun z => ∃ u x y, Triple1 m u x y z ∧ F.act u x y)) : PDef m k F := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := ha
  refine ⟨p,q,hp,hq,?_⟩
  cases F with
  | mk fib act =>
    exact congrArg₂ PData.mk (binD_read finite he).symm (terD_read finite he').symm

theorem ndef_intro (finite : FirstFiniteSets m) {k : Nat} {R : NRel A}
    (h : DefAt m k (fun z => ∃ c x y, Triple1 m c x y z ∧ R c x y)) : NDef m k R := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,(terD_read finite he).symm⟩

theorem preddef_intro (finite : FirstFiniteSets m) {k : Nat} {R : Pred A}
    (h : DefAt m k (fun z => ∃ c x, Pair1 m c x z ∧ R c x)) : PredDef m k R := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,(binD_read finite he).symm⟩

-- Closure at exactly the same language level, not k+1.
theorem pdef_prod (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    {F G : PData A} (hf : PDef m k F) (hg : PDef m k G) : PDef m k (ProdP m F G) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  obtain ⟨r,s,hr,hs,rfl⟩ := hg
  apply pdef_intro finite <;> fo_splice

theorem pdef_sum (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    (a b : A) {F G : PData A} (hf : PDef m k F) (hg : PDef m k G) : PDef m k (SumP m a b F G) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  obtain ⟨r,s,hr,hs,rfl⟩ := hg
  apply pdef_intro finite <;> fo_splice

theorem pdef_sub (finite : FirstFiniteSets m) {C : CatFields A} {k : Nat} (hk : 3 ≤ k)
    {F : PData A} {U : Pred A} (hf : PDef m k F) (hu : PredDef m k U) : PDef m k (SubP m C F U) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  obtain ⟨r,hr,rfl⟩ := hu
  apply pdef_intro finite <;> fo_splice

theorem ndef_id (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    {F : PData A} (hf : PDef m k F) : NDef m k (IdN F) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  apply ndef_intro finite
  fo_splice

theorem ndef_comp (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    {s t : NRel A} (hs : NDef m k s) (ht : NDef m k t) : NDef m k (CompN s t) := by
  obtain ⟨p,hp,rfl⟩ := hs
  obtain ⟨q,hq,rfl⟩ := ht
  apply ndef_intro finite
  fo_splice

theorem preddef_logic (finite : FirstFiniteSets m) {C : CatFields A} {k : Nat} (hk : 3 ≤ k)
    {F : PData A} {U W : Pred A} {t : NRel A}
    (hf : PDef m k F) (hu : PredDef m k U) (hw : PredDef m k W) (ht : NDef m k t) :
    PredDef m k (fun c x => U c x ∧ W c x) ∧
    PredDef m k (fun c x => U c x ∨ W c x) ∧
    PredDef m k (ImpPred m C F U W) ∧
    PredDef m k (PullPred t U) ∧ PredDef m k (ExistsPred t U) ∧
    PredDef m k (ForallPred m C F t U) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hf
  obtain ⟨r,hr,rfl⟩ := hu
  obtain ⟨s,hs,rfl⟩ := hw
  obtain ⟨v,hv,rfl⟩ := ht
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply preddef_intro finite <;> fo_splice

theorem pdef_rep (T : Theory m) (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    {F : PData A} (h : PDef m k F) : PRep m k F := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  have h₁ : DefAt m k (fun z => ∃ c x, Pair1 m c x z ∧ (readPD m p q).fib c x) := by fo_splice
  have h₂ : DefAt m k (fun z => ∃ u x y, Triple1 m u x y z ∧ (readPD m p q).act u x y) := by fo_splice
  obtain ⟨a,ha⟩ := comprehend T (by omega) h₁
  obtain ⟨b,hb⟩ := comprehend T (by omega) h₂
  exact ⟨a,b,ha,hb⟩

theorem ndef_rep (T : Theory m) (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    {t : NRel A} (h : NDef m k t) : NRep m k t := by
  obtain ⟨p,hp,rfl⟩ := h
  apply comprehend T (by omega)
  change DefAt m k (fun z => ∃ c x y, Triple1 m c x y z ∧ TerD m p c x y)
  fo_splice

theorem preddef_rep (T : Theory m) (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k)
    {U : Pred A} (h : PredDef m k U) : PredRep m k U := by
  obtain ⟨p,hp,rfl⟩ := h
  apply comprehend T (by omega)
  change DefAt m k (fun z => ∃ c x, Pair1 m c x z ∧ BinD m p c x)
  fo_splice

theorem pdef_of_rep (finite : FirstFiniteSets m) {k : Nat} (hk : 2 ≤ k)
    {F : PData A} (h : PRep m k F) : PDef m (k+1) F := by
  obtain ⟨p,q,rfl⟩ := pread finite h
  exact ⟨.mem k (.var 0) (.par p),.mem k (.var 0) (.par q),⟨by omega,by omega⟩,
    ⟨by omega,by omega⟩,rfl⟩

theorem ndef_of_rep (finite : FirstFiniteSets m) {k : Nat} (hk : 2 ≤ k)
    {t : NRel A} (h : NRep m k t) : NDef m (k+1) t := by
  obtain ⟨p,rfl⟩ := nread finite h
  exact ⟨.mem k (.var 0) (.par p),⟨by omega,by omega⟩,rfl⟩

theorem below_mono {k l : Nat} (h : k ≤ l) (p : Formula A) :
    p.belowLevel k → p.belowLevel l := by
  induction p with
  | eq a b => simp [Formula.belowLevel]
  | mem i a b => exact fun hp => ⟨hp.1, Nat.lt_of_lt_of_le hp.2 h⟩
  | neg p ih => exact ih
  | conj p q ihp ihq => exact fun hp => ⟨ihp hp.1,ihq hp.2⟩
  | disj p q ihp ihq => exact fun hp => ⟨ihp hp.1,ihq hp.2⟩
  | impl p q ihp ihq => exact fun hp => ⟨ihp hp.1,ihq hp.2⟩
  | iff p q ihp ihq => exact fun hp => ⟨ihp hp.1,ihq hp.2⟩
  | all i p ih => exact ih
  | ex i p ih => exact ih

theorem pdef_mono {k l : Nat} (h : k ≤ l) {F : PData A} : PDef m k F → PDef m l F := by
  rintro ⟨p,q,hp,hq,e⟩
  exact ⟨p,q,below_mono h p hp,below_mono h q hq,e⟩

theorem ndef_mono {k l : Nat} (h : k ≤ l) {t : NRel A} : NDef m k t → NDef m l t := by
  rintro ⟨p,hp,e⟩
  exact ⟨p,below_mono h p hp,e⟩

theorem finite_presheaf_iff_def (T : Theory m) (finite : FirstFiniteSets m) (F : PData A) :
    FinPRep m F ↔ ∃ k, 3 ≤ k ∧ PDef m k F := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨k+1,by omega,pdef_of_rep finite hk h⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k,by omega,pdef_rep T finite hk h⟩

theorem finite_map_iff_def (T : Theory m) (finite : FirstFiniteSets m) (t : NRel A) :
    FinNRep m t ↔ ∃ k, 3 ≤ k ∧ NDef m k t := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨k+1,by omega,ndef_of_rep finite hk h⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k,by omega,ndef_rep T finite hk h⟩

-- Explicit operations preserve the finite language, including witnesses of
-- universal properties (not just object constructions).
theorem pdef_zero (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
     : PDef m k (ZeroP (A := A)) := by
  apply pdef_intro finite <;> fo_splice

theorem pdef_one (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) {C : CatFields A} (e : A)
     : PDef m k (OneP m C e) := by
  apply pdef_intro finite <;> fo_splice

theorem ndef_fst (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {F : PData A} (hF : PDef m k F) {G : PData A} (hG : PDef m k G) : NDef m k (FstN m F G) := by
  obtain ⟨p0,q0,hp0,hq0,rfl⟩ := hF
  obtain ⟨p1,q1,hp1,hq1,rfl⟩ := hG
  apply ndef_intro finite <;> fo_splice

theorem ndef_snd (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {F : PData A} (hF : PDef m k F) {G : PData A} (hG : PDef m k G) : NDef m k (SndN m F G) := by
  obtain ⟨p0,q0,hp0,hq0,rfl⟩ := hF
  obtain ⟨p1,q1,hp1,hq1,rfl⟩ := hG
  apply ndef_intro finite <;> fo_splice

theorem ndef_pair (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {f : NRel A} (hf : NDef m k f) {g : NRel A} (hg : NDef m k g) : NDef m k (PairN m f g) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  obtain ⟨p1,hp1,rfl⟩ := hg
  apply ndef_intro finite <;> fo_splice

theorem ndef_to_one (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) (e : A)
    {F : PData A} (hF : PDef m k F) : NDef m k (ToOne F e) := by
  obtain ⟨p0,q0,hp0,hq0,rfl⟩ := hF
  apply ndef_intro finite <;> fo_splice

theorem ndef_tag (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) (e : A)
    {F : PData A} (hF : PDef m k F) : NDef m k (TagN m e F) := by
  obtain ⟨p0,q0,hp0,hq0,rfl⟩ := hF
  apply ndef_intro finite <;> fo_splice

theorem ndef_sum_map (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) (a b : A)
    {f : NRel A} (hf : NDef m k f) {g : NRel A} (hg : NDef m k g) : NDef m k (SumMap m a b f g) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  obtain ⟨p1,hp1,rfl⟩ := hg
  apply ndef_intro finite <;> fo_splice

theorem ndef_reverse (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {f : NRel A} (hf : NDef m k f) : NDef m k (ReverseN f) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  apply ndef_intro finite <;> fo_splice

theorem ndef_descend (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {f : NRel A} (hf : NDef m k f) {g : NRel A} (hg : NDef m k g) : NDef m k (DescendN f g) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  obtain ⟨p1,hp1,rfl⟩ := hg
  apply ndef_intro finite <;> fo_splice

theorem ndef_lift (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {f : NRel A} (hf : NDef m k f) {g : NRel A} (hg : NDef m k g) : NDef m k (LiftAlong f g) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  obtain ⟨p1,hp1,rfl⟩ := hg
  apply ndef_intro finite <;> fo_splice

theorem preddef_agree (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {f : NRel A} (hf : NDef m k f) {g : NRel A} (hg : NDef m k g) : PredDef m k (AgreeAt f g) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  obtain ⟨p1,hp1,rfl⟩ := hg
  apply preddef_intro finite <;> fo_splice

theorem preddef_image (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {f : NRel A} (hf : NDef m k f) : PredDef m k (ImagePred f) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  apply preddef_intro finite <;> fo_splice

theorem preddef_full (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {F : PData A} (hF : PDef m k F) : PredDef m k F.fib := by
  obtain ⟨p0,q0,hp0,hq0,rfl⟩ := hF
  apply preddef_intro finite <;> fo_splice

theorem preddef_empty (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
     : PredDef m k (fun _ _ => False) := by
  apply preddef_intro finite <;> fo_splice

theorem ndef_tensor (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
    {f : NRel A} (hf : NDef m k f) {g : NRel A} (hg : NDef m k g) : NDef m k (TensorN m f g) := by
  obtain ⟨p0,hp0,rfl⟩ := hf
  obtain ⟨p1,hp1,rfl⟩ := hg
  apply ndef_intro finite <;> fo_splice

theorem ndef_empty (finite : FirstFiniteSets m) {k : Nat} (hk : 3 ≤ k) 
     : NDef m k (fun _ _ _ => False) := by
  apply ndef_intro finite <;> fo_splice

theorem preddef_mono {k l : Nat} (h : k ≤ l) {U : Pred A} : PredDef m k U → PredDef m l U := by
  rintro ⟨p,hp,e⟩
  exact ⟨p,below_mono h p hp,e⟩

theorem preddef_of_rep (finite : FirstFiniteSets m) {k : Nat} (hk : 2 ≤ k)
    {U : Pred A} (h : PredRep m k U) : PredDef m (k+1) U := by
  obtain ⟨p,rfl⟩ := pred_read finite h
  exact ⟨.mem k (.var 0) (.par p),⟨by omega,by omega⟩,rfl⟩

theorem finite_pred_iff_def (T : Theory m) (finite : FirstFiniteSets m) (U : Pred A) :
    FinPredRep m U ↔ ∃ k, 3 ≤ k ∧ PredDef m k U := by
  constructor
  · rintro ⟨k,hk,hU⟩
    exact ⟨k+1,by omega,preddef_of_rep finite hk hU⟩
  · rintro ⟨k,hk,hU⟩
    exact ⟨k,by omega,preddef_rep T finite hk hU⟩

-- A genuine fixed-language category, with relational equality of maps.
structure LanguagePresheaf (S : Frame A) (k : Nat) where
  data : PData A
  laws : PshLaw S.mem S.site data
  definable : PDef S.mem k data

def LanguageHom {S : Frame A} {k : Nat} (X Y : LanguagePresheaf S k) :=
  {t : NRel A // NatLaw S.mem S.site X.data Y.data t ∧ NDef S.mem k t}

noncomputable def languageCategory (S : Frame A) {k : Nat} (hk : 3 ≤ k) :
    CategoryTheory.Category (LanguagePresheaf S k) where
  Hom := LanguageHom
  id X := ⟨IdN X.data,idN_law S.laws X.laws,ndef_id S.finite hk X.definable⟩
  comp {X Y Z} s t := ⟨CompN s.val t.val,compN_law S.laws X.laws Y.laws Z.laws s.property.1 t.property.1,
    ndef_comp S.finite hk s.property.2 t.property.2⟩
  id_comp := by
    intro X Y t; apply Subtype.ext; exact idN_comp t.property.1
  comp_id := by
    intro X Y t; apply Subtype.ext; exact comp_idN t.property.1
  assoc := by
    intro X Y Z W s t r; apply Subtype.ext; exact compN_assoc s.val t.val r.val

def languageRaise {S : Frame A} {k l : Nat} (h : k ≤ l) (X : LanguagePresheaf S k) : LanguagePresheaf S l :=
  ⟨X.data,X.laws,pdef_mono h X.definable⟩

def languageRaiseMap {S : Frame A} {k l : Nat} (h : k ≤ l) {X Y : LanguagePresheaf S k}
    (t : LanguageHom X Y) : LanguageHom (languageRaise h X) (languageRaise h Y) :=
  ⟨t.val,t.property.1,ndef_mono h t.property.2⟩

theorem languageRaise_faithful {S : Frame A} {k l : Nat} (h : k ≤ l) {X Y : LanguagePresheaf S k}
    (s t : LanguageHom X Y) (he : languageRaiseMap h s = languageRaiseMap h t) : s=t :=
  Subtype.ext (congrArg (fun u : LanguageHom (languageRaise h X) (languageRaise h Y) => u.val) he)

def forgetLanguage {S : Frame A} {k : Nat} (hk : 3 ≤ k) (X : LanguagePresheaf S k) : Presheaf S :=
  ⟨X.data,X.laws,⟨k,by omega,pdef_rep S.theory S.finite hk X.definable⟩⟩

def forgetLanguageMap {S : Frame A} {k : Nat} (hk : 3 ≤ k) {X Y : LanguagePresheaf S k}
    (t : LanguageHom X Y) : PHom (forgetLanguage hk X) (forgetLanguage hk Y) :=
  ⟨t.val,t.property.1,⟨k,by omega,ndef_rep S.theory S.finite hk t.property.2⟩⟩

end MLEST.MRPPT
