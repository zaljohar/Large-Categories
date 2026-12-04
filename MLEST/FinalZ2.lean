import MLEST.FinalArithmetic

/-! Native reification of the designated arithmetic domain. The five names
are interpreted by ONE tuple in every stage and in the final ultraproduct. -/
noncomputable section
namespace MLEST.Reference.FinalArithmetic
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.ArithmeticRelational
open MLEST.CompositionArithmetic.InternalCat
open ArithmeticGraphLaws
open ArithmeticReservoir (compQ compQ_correct)
variable {A : Type}

abbrev Names := Fin 5

def secondSig : Signature Names :=
  ⟨.mem 2 (.var 0) (.par 0),
    .all 3 (.impl (.mem 2 (.var 3) (.var 0)) (.mem 2 (.var 3) (.par 0))),
    .eq (.par 1) (.var 0),
    .ex 4 (.conj (cPair (.var 0) (.var 1) (.var 4)) (.mem 2 (.var 4) (.par 2))),
    .ex 4 (.conj (cTriple (.var 0) (.var 1) (.var 2) (.var 4)) (.mem 2 (.var 4) (.par 3))),
    .ex 4 (.conj (cTriple (.var 0) (.var 1) (.var 2) (.var 4)) (.mem 2 (.var 4) (.par 4))),
    .mem 2 (.var 0) (.var 1)⟩

theorem secondSig_low : secondSig.low 3 := by
  simp [Signature.low,secondSig,cTriple,cPair,cSingle,cDouble,MLEST.Formula.belowLevel]

def arithmeticNames {m : Membership A} (C : InternalArithmetic m) : Names → A :=
  ![C.numbers,C.zero.val,C.succCode,C.addCode,C.mulCode]

def secondReading {m : Membership A} (C : InternalArithmetic m) :
    Reading m (arithmeticNames C) secondSig C.asModel where
  num := Subtype.val
  sets := Subtype.val
  num_inj := Subtype.val_injective
  number x := by
    change m 2 x C.numbers ↔ ∃ a : NumSort m C.numbers, a.val=x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩
  subset x := by
    change (∀ y, m 2 y x → m 2 y C.numbers) ↔ ∃ a : SetSort m C.numbers, a.val=x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩
  zero a := by
    change C.zero.val=a.val ↔ C.zero=a
    exact Subtype.ext_iff.symm
  succ a b := by
    have h : sat m (arithmeticNames C) (tripleVal a.val b.val b.val) secondSig.succ ↔
        Graph2 m C.succCode a.val b.val := by
      simp [sat,secondSig,arithmeticNames,tripleVal,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,
        put,cPair,cSingle,cDouble,Graph2,Pair1,Singleton1,Doubleton1,Rep]
    rw [h,C.succExact]
    constructor
    · rintro ⟨x,hx,hy⟩; have he : x=a := Subtype.ext hx; subst x; exact Subtype.ext hy
    · intro h; exact ⟨a,rfl,congrArg Subtype.val h⟩
  add a b c := by
    have h : sat m (arithmeticNames C) (tripleVal a.val b.val c.val) secondSig.add ↔
        Graph3 m C.addCode a.val b.val c.val := by
      simp [sat,secondSig,arithmeticNames,tripleVal,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,
        put,cTriple,cPair,cSingle,cDouble,Graph3,Triple1,Pair1,Singleton1,Doubleton1,Rep]
    rw [h,C.addExact]
    constructor
    · rintro ⟨x,y,hx,hy,hz⟩
      have he : x=a := Subtype.ext hx; have hf : y=b := Subtype.ext hy
      subst x; subst y; exact Subtype.ext hz
    · intro h; exact ⟨a,b,rfl,rfl,congrArg Subtype.val h⟩
  mul a b c := by
    have h : sat m (arithmeticNames C) (tripleVal a.val b.val c.val) secondSig.mul ↔
        Graph3 m C.mulCode a.val b.val c.val := by
      simp [sat,secondSig,arithmeticNames,tripleVal,mapFormula,mapTerm,MLEST.Formula.eval,MLEST.Term.eval,
        put,cTriple,cPair,cSingle,cDouble,Graph3,Triple1,Pair1,Singleton1,Doubleton1,Rep]
    rw [h,C.mulExact]
    constructor
    · rintro ⟨x,y,hx,hy,hz⟩
      have he : x=a := Subtype.ext hx; have hf : y=b := Subtype.ext hy
      subst x; subst y; exact Subtype.ext hz
    · intro h; exact ⟨a,b,rfl,rfl,congrArg Subtype.val h⟩
  mem a b := by rfl

-- Reuse the exact graph-law formula already used for the lower-stage
-- extraction, now interpreting the unary seed tests by second membership.
def nativeSlot (k : Nat) : Names := if k=2 then 0 else if k=3 then 2 else if k=4 then 3 else 4

def nativeTerm : MLEST.Term Unit → T Names
  | .var i => .var i
  | .par _ => .par 1

def nativeGraph : MLEST.Formula Unit → F Names
  | .eq a b => .eq (nativeTerm a) (nativeTerm b)
  | .mem k a b => if k=1 then .mem 1 (nativeTerm a) (nativeTerm b) else .mem 2 (nativeTerm a) (.par (nativeSlot k))
  | .neg p => .neg (nativeGraph p)
  | .conj p q => .conj (nativeGraph p) (nativeGraph q)
  | .disj p q => .disj (nativeGraph p) (nativeGraph q)
  | .impl p q => .impl (nativeGraph p) (nativeGraph q)
  | .iff p q => .iff (nativeGraph p) (nativeGraph q)
  | .all i p => .all i (nativeGraph p)
  | .ex i p => .ex i (nativeGraph p)

def nativeSeeds (m : Membership A) (t : Names → A) : Seeds A :=
  ⟨{x | m 2 x (t 0)},t 1,{x | m 2 x (t 2)}, {x | m 2 x (t 3)}, {x | m 2 x (t 4)}⟩

theorem nativeGraph_low (p : MLEST.Formula Unit) : (nativeGraph p).belowLevel 3 := by
  induction p <;> simp [nativeGraph,MLEST.Formula.belowLevel, *]
  all_goals split <;> simp [MLEST.Formula.belowLevel]

theorem nativeGraph_correct (m : Membership A) (t : Names → A) (v : Nat → A)
    (p : MLEST.Formula Unit) : sat m t v (nativeGraph p) ↔
    (mapFormula (fun _ : Unit => t 1) p).eval (rawMembership m (nativeSeeds m t)) v := by
  have ht (a : MLEST.Term Unit) (w : Nat → A) : val t w (nativeTerm a) =
      (mapTerm (fun _ : Unit => t 1) a).eval w := by cases a <;> rfl
  induction p generalizing v with
  | eq a b => simp only [sat,nativeGraph,mapFormula,MLEST.Formula.eval,ht]
  | mem k a b =>
    by_cases h : k=1
    · simp [sat,nativeGraph,h,rawMembership,mapFormula,MLEST.Formula.eval,ht]
    · simp only [sat,nativeGraph,if_neg h,mapFormula,MLEST.Formula.eval,rawMembership,ht]
      by_cases h2 : k=2 <;> by_cases h3 : k=3 <;> by_cases h4 : k=4 <;>
        simp [nativeSlot,seedSet,nativeSeeds,h2,h3,h4,mapTerm,MLEST.Term.eval]
  | neg p ih => exact not_congr (ih v)
  | conj p q ihp ihq => exact and_congr (ihp v) (ihq v)
  | disj p q ihp ihq => exact or_congr (ihp v) (ihq v)
  | impl p q ihp ihq => exact imp_congr (ihp v) (ihq v)
  | iff p q ihp ihq => exact iff_congr (ihp v) (ihq v)
  | all i p ih => exact forall_congr' (fun x => ih (put v i x))
  | ex i p ih => exact exists_congr (fun x => ih (put v i x))

theorem nativeGraphLaw_correct (m : Membership A) (t : Names → A) (v : Nat → A) :
    sat m t v (nativeGraph law) ↔ Laws m (nativeSeeds m t) :=
  (nativeGraph_correct m t v law).trans (law_correct m (nativeSeeds m t) v)

theorem nativeLaws_of_record {m : Membership A} (C : InternalArithmetic m) :
    Laws m (nativeSeeds m (arithmeticNames C)) := by
  change Laws m ⟨{x | m 2 x C.numbers},C.zero.val,{x | m 2 x C.succCode},
    {x | m 2 x C.addCode},{x | m 2 x C.mulCode}⟩
  refine ⟨C.naturalLabels,C.zero.property,C.zeroFirst,?_,?_,?_,?_⟩
  · constructor
    · intro a
      refine ⟨C.succ a,(C.succExact _ _).mpr ⟨a,rfl,rfl⟩,?_⟩
      intro b hb
      obtain ⟨x,hx,hy⟩ := (C.succExact _ _).mp hb
      have he : x=a := Subtype.ext hx; subst x
      exact Subtype.ext hy.symm
    · intro p hp
      obtain ⟨x,y,hp'⟩ := C.succNoJunk p hp
      obtain ⟨a,ha,hb⟩ := (C.succExact x y).mp ⟨p,hp',hp⟩
      exact ⟨a,C.succ a,by simpa only [ha,hb] using hp'⟩
  · intro a b hb
    obtain ⟨x,hx,hy⟩ := (C.succExact _ _).mp hb
    have he : x=a := Subtype.ext hx; subst x
    simpa only [hy] using C.succFirst a
  · constructor
    · intro a b
      refine ⟨C.add a b,(C.addExact _ _ _).mpr ⟨a,b,rfl,rfl,rfl⟩,?_⟩
      intro c hc
      obtain ⟨x,y,hx,hy,hz⟩ := (C.addExact _ _ _).mp hc
      have he : x=a := Subtype.ext hx; have hf : y=b := Subtype.ext hy
      subst x; subst y; exact Subtype.ext hz.symm
    · intro p hp
      obtain ⟨x,y,z,hp'⟩ := C.addNoJunk p hp
      obtain ⟨a,b,ha,hb,hc⟩ := (C.addExact x y z).mp ⟨p,hp',hp⟩
      exact ⟨a,b,C.add a b,by simpa only [ha,hb,hc] using hp'⟩
  · constructor
    · intro a b
      refine ⟨C.mul a b,(C.mulExact _ _ _).mpr ⟨a,b,rfl,rfl,rfl⟩,?_⟩
      intro c hc
      obtain ⟨x,y,hx,hy,hz⟩ := (C.mulExact _ _ _).mp hc
      have he : x=a := Subtype.ext hx; have hf : y=b := Subtype.ext hy
      subst x; subst y; exact Subtype.ext hz.symm
    · intro p hp
      obtain ⟨x,y,z,hp'⟩ := C.mulNoJunk p hp
      obtain ⟨a,b,ha,hb,hc⟩ := (C.mulExact x y z).mp ⟨p,hp',hp⟩
      exact ⟨a,b,C.mul a b,by simpa only [ha,hb,hc] using hp'⟩

-- The operation functions are chosen from the transferred exact graphs,
-- not postulated as extra functions on the final domain.
def nativeRecord {m : Membership A} {t : Names → A} (h : Laws m (nativeSeeds m t)) :
    InternalArithmetic m where
  numbers := t 0
  zero := ⟨t 1,h.2.1⟩
  succ := h.2.2.2.1.op
  add := h.2.2.2.2.2.1.op
  mul := h.2.2.2.2.2.2.op
  succCode := t 2
  addCode := t 3
  mulCode := t 4
  naturalLabels := h.1
  zeroFirst := h.2.2.1
  succFirst x := h.2.2.2.2.1 x _ (h.2.2.2.1.op_spec x)
  succNoJunk p hp := by
    obtain ⟨a,b,hp'⟩ := h.2.2.2.1.2 p hp
    exact ⟨a.val,b.val,hp'⟩
  addNoJunk p hp := by
    obtain ⟨a,b,c,hp'⟩ := h.2.2.2.2.2.1.2 p hp
    exact ⟨a.val,b.val,c.val,hp'⟩
  mulNoJunk p hp := by
    obtain ⟨a,b,c,hp'⟩ := h.2.2.2.2.2.2.2 p hp
    exact ⟨a.val,b.val,c.val,hp'⟩
  succExact x y := by
    let H := h.2.2.2.1
    constructor
    · rintro ⟨p,hp,hg⟩
      obtain ⟨a,b,hr⟩ := H.2 p hg
      obtain ⟨hx,hy⟩ := pair_coordinates hp hr
      have hb := H.op_eq a b ⟨p,hr,hg⟩
      exact ⟨a,hx.symm,by rw [← hb,hy]⟩
    · rintro ⟨a,rfl,rfl⟩; exact H.op_spec a
  addExact x y z := by
    let H := h.2.2.2.2.2.1
    constructor
    · rintro ⟨p,hp,hg⟩
      obtain ⟨a,b,c,hr⟩ := H.2 p hg
      obtain ⟨hx,hy,hz⟩ := triple_coordinates hp hr
      have hc := H.op_eq a b c ⟨p,hr,hg⟩
      exact ⟨a,b,hx.symm,hy.symm,by rw [← hc,hz]⟩
    · rintro ⟨a,b,rfl,rfl,rfl⟩; exact H.op_spec a b
  mulExact x y z := by
    let H := h.2.2.2.2.2.2
    constructor
    · rintro ⟨p,hp,hg⟩
      obtain ⟨a,b,c,hr⟩ := H.2 p hg
      obtain ⟨hx,hy,hz⟩ := triple_coordinates hp hr
      have hc := H.op_eq a b c ⟨p,hr,hg⟩
      exact ⟨a,b,hx.symm,hy.symm,by rw [← hc,hz]⟩
    · rintro ⟨a,b,rfl,rfl,rfl⟩; exact H.op_spec a b

theorem nativeRecord_names {m : Membership A} {t : Names → A}
    (h : Laws m (nativeSeeds m t)) : arithmeticNames (nativeRecord h) = t := by
  funext i; fin_cases i <;> rfl

def z2Laws : Set (F Names) := {p | p=nativeGraph law ∨
    p=sentence secondSig StageArithmetic.baseQ ∨
    (∃ q : ArithFormula, p=sentence secondSig (compQ q)) ∨
    (∃ q : ArithFormula, p=sentence secondSig (indQ q))}

theorem z2Laws_low : LowLaws z2Laws := by
  intro p hp
  rcases hp with rfl|rfl|⟨q,rfl⟩|⟨q,rfl⟩
  · exact nativeGraph_low _
  all_goals exact sentence_low secondSig secondSig_low _

theorem z2Laws_valid {m : Membership A} (C : InternalArithmetic m) (h : Z2 C.asModel) :
    NamedValid m (arithmeticNames C) z2Laws := by
  let R := secondReading C
  let top : SetSort m C.numbers := ⟨C.numbers,fun _ h => h⟩
  intro p hp x
  rcases hp with rfl|rfl|⟨q,rfl⟩|⟨q,rfl⟩
  · exact (nativeGraphLaw_correct _ _ _).mpr (nativeLaws_of_record C)
  · exact (R.sentence_correct top _ _).mpr (fun v u => (StageArithmetic.baseQ_correct _ v u).mpr h.2.1)
  · exact (R.sentence_correct top _ _).mpr (fun v u => (compQ_correct _ q v u).mpr (h.2.2.2.1 q v u))
  · exact (R.sentence_correct top _ _).mpr (fun v u => (indQ_correct _ q v u).mpr (h.2.2.2.2 q v u))

theorem z2_of_laws {m : Membership A} [Nonempty A] (ext : Ext m 2) (t : Names → A)
    (h : NamedValid m t z2Laws) : HasZ2 m := by
  let x : A := Classical.choice inferInstance
  have H := (nativeGraphLaw_correct m t (fun _ => x)).mp (h _ (Or.inl rfl) x)
  let C := nativeRecord H
  let R := secondReading C
  let top : SetSort m C.numbers := ⟨C.numbers,fun _ h => h⟩
  have hv : NamedValid m (arithmeticNames C) z2Laws := by
    rw [show arithmeticNames C=t from nativeRecord_names H]; exact h
  refine ⟨C,⟨top⟩,?_,?_,?_,?_⟩
  · have hb := (R.sentence_correct top _ _).mp (hv _ (Or.inr (Or.inl rfl)) x)
    exact (StageArithmetic.baseQ_correct _ _ _).mp (hb (fun _ => C.zero) (fun _ => top))
  · intro s u he
    apply Subtype.ext
    apply ext
    intro n
    constructor
    · intro hn
      exact (he ⟨n,s.property n hn⟩).mp hn
    · intro hn
      exact (he ⟨n,u.property n hn⟩).mpr hn
  · intro q v u
    have hc := (R.sentence_correct top _ _).mp (hv _ (Or.inr (Or.inr (Or.inl ⟨q,rfl⟩))) x)
    exact (compQ_correct _ q v u).mp (hc v u)
  · intro q v u
    have hi := (R.sentence_correct top _ _).mp (hv _ (Or.inr (Or.inr (Or.inr ⟨q,rfl⟩))) x)
    exact (indQ_correct _ q v u).mp (hi v u)
end MLEST.Reference.FinalArithmetic
