import MLEST.AuxiliaryFiniteSets

/-! Universal transfer with literal parameters. The two namespaces of
variables and parameters are embedded disjointly into the ordinary named
variables of the parameter-free auxiliary language. Lexical binding only
changes even variables. This is a proof draft, not a new axiom. -/
noncomputable section
namespace MLEST.Reference

variable {A P : Type}

def abstractTerm (tag : P → Nat) : MLEST.Term P → MLEST.Term Empty
  | .var i => .var (2*i)
  | .par p => .var (2*tag p+1)

def abstractFormula (tag : P → Nat) : MLEST.Formula P → MLEST.Formula Empty
  | .eq a b => .eq (abstractTerm tag a) (abstractTerm tag b)
  | .mem n a b => .mem n (abstractTerm tag a) (abstractTerm tag b)
  | .neg p => .neg (abstractFormula tag p)
  | .conj p q => .conj (abstractFormula tag p) (abstractFormula tag q)
  | .disj p q => .disj (abstractFormula tag p) (abstractFormula tag q)
  | .impl p q => .impl (abstractFormula tag p) (abstractFormula tag q)
  | .iff p q => .iff (abstractFormula tag p) (abstractFormula tag q)
  | .all i p => .all (2*i) (abstractFormula tag p)
  | .ex i p => .ex (2*i) (abstractFormula tag p)

theorem abstractFormula_low (tag : P → Nat) (p : MLEST.Formula P) (n : Nat) :
    (abstractFormula tag p).belowLevel n ↔ p.belowLevel n := by
  induction p <;> simp [abstractFormula,MLEST.Formula.belowLevel, *]

def evenVal (w : Nat → A) : Nat → A := fun i => w (2*i)
def oddVal (tag : P → Nat) (w : Nat → A) : P → A := fun p => w (2*tag p+1)

theorem evenVal_put (w : Nat → A) (i : Nat) (a : A) :
    evenVal (put w (2*i) a) = put (evenVal w) i a := by
  funext k
  by_cases h : k = i
  · subst k; simp [evenVal,put]
  · have h' : 2*k ≠ 2*i := by omega
    simp [evenVal,put,h,h']

theorem oddVal_put (tag : P → Nat) (w : Nat → A) (i : Nat) (a : A) :
    oddVal tag (put w (2*i) a) = oddVal tag w := by
  funext p
  have h : 2*tag p+1 ≠ 2*i := by omega
  simp [oddVal,put,h]

theorem abstractTerm_eval (tag : P → Nat) (t : MLEST.Term P) (w : Nat → A) :
    (mapTerm (Empty.elim : Empty → A) (abstractTerm tag t)).eval w =
      (mapTerm (oddVal tag w) t).eval (evenVal w) := by
  cases t <;> rfl

theorem abstractFormula_eval (m : Membership A) (tag : P → Nat)
    (p : MLEST.Formula P) (w : Nat → A) :
    (mapFormula (Empty.elim : Empty → A) (abstractFormula tag p)).eval m w ↔
      (mapFormula (oddVal tag w) p).eval m (evenVal w) := by
  induction p generalizing w with
  | eq a b => simp only [abstractFormula,mapFormula,MLEST.Formula.eval,abstractTerm_eval]
  | mem n a b => simp only [abstractFormula,mapFormula,MLEST.Formula.eval,abstractTerm_eval]
  | neg p ih => exact not_congr (ih w)
  | conj p q ihp ihq => exact and_congr (ihp w) (ihq w)
  | disj p q ihp ihq => exact or_congr (ihp w) (ihq w)
  | impl p q ihp ihq => exact imp_congr (ihp w) (ihq w)
  | iff p q ihp ihq => exact iff_congr (ihp w) (ihq w)
  | all i p ih =>
    simp only [abstractFormula,mapFormula,MLEST.Formula.eval]
    apply forall_congr'
    intro a
    simpa only [evenVal_put,oddVal_put] using ih (put w (2*i) a)
  | ex i p ih =>
    simp only [abstractFormula,mapFormula,MLEST.Formula.eval]
    apply exists_congr
    intro a
    simpa only [evenVal_put,oddVal_put] using ih (put w (2*i) a)

/-- All literal parameters and all free object variables may be valued
independently. Unused odd slots receive an arbitrary object. -/
theorem combineVal_exists [Nonempty A] (tag : P → Nat) (hi : Function.Injective tag)
    (t : P → A) (v : Nat → A) :
    ∃ w : Nat → A, evenVal w = v ∧ oddVal tag w = t := by
  classical
  let w : Nat → A := fun k => if h : ∃ i : Nat, k = 2*i then
    v (Classical.choose h) else if h' : ∃ p : P, k = 2*tag p+1 then
      t (Classical.choose h') else Classical.choice inferInstance
  refine ⟨w,?_,?_⟩
  · funext i
    have h : ∃ j : Nat, 2*i = 2*j := ⟨i,rfl⟩
    have hh := Classical.choose_spec h
    have he : Classical.choose h = i := by omega
    simp only [evenVal,w,dif_pos h,he]
  · funext p
    have h : ¬ ∃ i : Nat, 2*tag p+1 = 2*i := by rintro ⟨i,hi'⟩; omega
    have h' : ∃ q : P, 2*tag p+1 = 2*tag q+1 := ⟨p,rfl⟩
    have hh := Classical.choose_spec h'
    have he : Classical.choose h' = p := hi (by omega)
    simp only [oddVal,w,dif_neg h,dif_pos h',he]

def SchemaValid (m : Membership A) (p : MLEST.Formula P) : Prop :=
  ∀ (t : P → A) (w : Nat → A), (mapFormula t p).eval m w

theorem schemaValid_abstract [Nonempty A] (m : Membership A) (p : MLEST.Formula P)
    (tag : P → Nat) (hi : Function.Injective tag) :
    SchemaValid m p ↔ OpenValid m (abstractFormula tag p) := by
  constructor
  · intro h w
    exact (abstractFormula_eval m tag p w).mpr (h _ _)
  · intro h t v
    obtain ⟨w,he,ho⟩ := combineVal_exists tag hi t v
    simpa only [he,ho] using (abstractFormula_eval m tag p w).mp (h w)

/-- Full universal schema transfer, rather than a parameter-free special
case. This uses the existing elementary transfer and the two disjoint
variable namespaces; it does not assert preservation of arbitrary external
predicates. -/
theorem CountableStageDiagram.transfer_schema {G : GroundArrayData} (D : CountableStageDiagram G)
    [Countable P] (p : MLEST.Formula P) (n : Nat) (hp : p.belowLevel n) :
    SchemaValid G.auxiliaryMembership p ↔ SchemaValid D.m p := by
  letI : Nonempty G.Node := ⟨G.indexNode 0⟩
  letI : Nonempty D.B := D.inhabited
  obtain ⟨tag,hi⟩ := Countable.exists_injective_nat P
  exact (schemaValid_abstract _ p tag hi).trans
    ((D.transfer_open (abstractFormula tag p) n ((abstractFormula_low tag p n).mpr hp)).trans
      (schemaValid_abstract _ p tag hi).symm)

end MLEST.Reference
