import MLEST.Feferman.Operational.OrdinaryAlgebraicSyntax

/-! Well-formed ordinary terms have unique values on a mixed structure.
Finite argument lists are represented using the already checked finite
signature table construction, not a new axiom of tuple existence. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
namespace AlgebraicTranslation
variable {A : Type} {m : Membership A} {sig ops X R s J q : A}

def AlgArgs.coords : AlgArgs A → List A
  | .nil => []
  | .cons c _ ts => c :: ts.coords

mutual
  def TermWellFormed (m : Membership A) (sig ops : A) : AlgTerm A → Prop
    | .var _ => True
    | .app s I J o ts => Ter m 2 ops s I o ∧ Graph2 m sig s J ∧
        ts.coords.Nodup ∧ (∀ c, c ∈ ts.coords ↔ m 2 c I) ∧ ArgsWellFormed m sig ops ts
  def ArgsWellFormed (m : Membership A) (sig ops : A) : AlgArgs A → Prop
    | .nil => True
    | .cons _ t ts => TermWellFormed m sig ops t ∧ ArgsWellFormed m sig ops ts
end

def FormulaWellFormed (m : Membership A) (sig ops : A) : AlgFormula A → Prop
  | .eq t u => TermWellFormed m sig ops t ∧ TermWellFormed m sig ops u
  | .rel s J ts => Graph2 m sig s J ∧ (¬ ∃ I o, Ter m 2 ops s I o) ∧
      ts.coords.Nodup ∧ (∀ c, c ∈ ts.coords ↔ m 2 c J) ∧ ArgsWellFormed m sig ops ts
  | .neg p => FormulaWellFormed m sig ops p
  | .conj p q | .disj p q => FormulaWellFormed m sig ops p ∧ FormulaWellFormed m sig ops q
  | .all _ p | .ex _ p => FormulaWellFormed m sig ops p

theorem finite_tuple_functional (L : List (A × A)) (N : (L.map Prod.fst).Nodup)
    {i x y : A} (hx : (i,x) ∈ L) (hy : (i,y) ∈ L) : x=y := by
  induction L with
  | nil => simp at hx
  | cons p L ih =>
    rcases p with ⟨a,b⟩
    have H : a ∉ L.map Prod.fst ∧ (L.map Prod.fst).Nodup := by simpa using N
    rcases List.mem_cons.mp hx with h | h
    · cases h
      rcases List.mem_cons.mp hy with h' | h'
      · exact (Prod.mk.inj h').2.symm
      · exact False.elim (H.1 (List.mem_map.mpr ⟨(i,y),h',rfl⟩))
    · rcases List.mem_cons.mp hy with h' | h'
      · cases h'
        exact False.elim (H.1 (List.mem_map.mpr ⟨(i,x),h,rfl⟩))
      · exact ih H.2 h h'

theorem finite_tuple_graph (U : GraphModel m) {I X : A} (L : List (A × A))
    (N : (L.map Prod.fst).Nodup) (D : ∀ c, c ∈ L.map Prod.fst ↔ m 2 c I)
    (V : ∀ i x, (i,x) ∈ L → m 2 x X) :
    ∃ p, MapOn m p I X ∧ (∀ i x, Graph2 m p i x ↔ (i,x) ∈ L) := by
  obtain ⟨p,E⟩ := finite_signature_pair_table U L
  have R := bin_read U.finite E
  refine ⟨p,⟨?_,?_⟩,R⟩
  · intro z hz
    obtain ⟨i,x,hp,h⟩ := (E z).mp hz
    exact ⟨i,x,hp,(D i).mp (List.mem_map.mpr ⟨(i,x),h,rfl⟩),V i x h⟩
  · intro i hi
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ((D i).mpr hi)
    rcases p with ⟨j,x⟩
    change j=i at he
    subst j
    exact ⟨x,⟨V i x hp,(R i x).mpr hp⟩,
      fun y hy => finite_tuple_functional L N ((R i y).mp hy.2) hp⟩

theorem table_tuple_typed (V : RelValid m sig X R) (S : SignatureAtTwo m sig)
    (H : Graph2 m sig s J) (Q : Graph2 m R s q) : MapOn m q J X := by
  obtain ⟨z,hz,hm⟩ := Q
  obtain ⟨s',q',I,hp,hi,hq⟩ := V z hm
  obtain ⟨es,eq⟩ := pair_coordinates hz hp
  subst s'; subst q'
  have e := S.2 s I J hi H
  subst I
  exact hq

mutual
  theorem term_total_unique (U : GraphModel m) (S : MixedSignature m sig ops)
      (V : MixedValid m sig ops X R) (e : Nat → A) (E : ∀ i, m 2 (e i) X)
      (t : AlgTerm A) (W : TermWellFormed m sig ops t) :
      ∃ y, m 2 y X ∧ termValue m R e t y ∧ (∀ z, termValue m R e t z → z=y) := by
    cases t with
    | var i => exact ⟨e i,E i,rfl,fun z h => h.symm⟩
    | app s I J o ts =>
      obtain ⟨hs,hJ,N,D,WT⟩ := W
      obtain ⟨L,LC,LV,LR⟩ := args_values_list U S V e E ts WT
      obtain ⟨p,P,PR⟩ := finite_tuple_graph U L (LC.symm ▸ N) (fun i => LC.symm ▸ D i) LV
      obtain ⟨y,hy,hu⟩ := V.2 s I J o hs hJ p P
      obtain ⟨hyX,q,Q,hq,ho,hres⟩ := hy
      refine ⟨y,hyX,⟨q,hq,(LR q).mpr (fun i x hx => hres i x ((PR i x).mpr hx)),ho⟩,?_⟩
      rintro z ⟨q',hq',ha,ho'⟩
      have Q' := table_tuple_typed V.1 S.1 hJ hq'
      exact hu z ⟨(graph_endpoints Q' ho').2,q',Q',hq',ho',
        fun i x hx => (LR q').mp ha i x ((PR i x).mp hx)⟩
  theorem args_values_list (U : GraphModel m) (S : MixedSignature m sig ops)
      (V : MixedValid m sig ops X R) (e : Nat → A) (E : ∀ i, m 2 (e i) X)
      (ts : AlgArgs A) (W : ArgsWellFormed m sig ops ts) :
      ∃ L : List (A × A), L.map Prod.fst = ts.coords ∧
        (∀ i x, (i,x) ∈ L → m 2 x X) ∧
        (∀ q, argsValue m R e ts q ↔ ∀ i x, (i,x) ∈ L → Graph2 m q i x) := by
    cases ts with
    | nil => exact ⟨[],rfl,by simp,by simp [argsValue]⟩
    | cons c t ts =>
      obtain ⟨y,hy,ht,hu⟩ := term_total_unique U S V e E t W.1
      obtain ⟨L,LC,LV,LR⟩ := args_values_list U S V e E ts W.2
      refine ⟨(c,y)::L,by simp [AlgArgs.coords,LC],?_,?_⟩
      · intro i x h
        rcases List.mem_cons.mp h with h | h
        · cases h; exact hy
        · exact LV i x h
      · intro q
        constructor
        · rintro ⟨⟨z,hz,hq⟩,hr⟩ i x h
          have eq := hu z hz
          subst z
          rcases List.mem_cons.mp h with h | h
          · cases h; exact hq
          · exact (LR q).mp hr i x h
        · intro h
          exact ⟨⟨y,ht,h c y (List.mem_cons.mpr (Or.inl rfl))⟩,
            (LR q).mpr (fun i x hx => h i x (List.mem_cons.mpr (Or.inr hx)))⟩
end

end AlgebraicTranslation
end MLEST.Feferman.Operational
