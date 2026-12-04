import MLEST.MixedTableSyntax

/-! Explicit finite query for the frozen `StageTableData.mixedTable`.
Upper variables encode records, lower variables encode object/arrow labels.
Local binders occupy disjoint ranges at each call depth. -/
namespace MLEST.Reference.MixedTableSyntax
open MLEST.CompositionArithmetic

def singleU (x s : Nat) : Query :=
  (.allU 102 (.iff (.memU 102 s) (.eqU 102 x)))

def doubleU (x y s : Nat) : Query :=
  (.allU 102 (.iff (.memU 102 s) (.disj (.eqU 102 x) (.eqU 102 y))))

def pairU (x y p : Nat) : Query :=
  (.exU 100 (.exU 101 (.conj (singleU x 100) (.conj (doubleU x y 101) (doubleU 100 101 p)))))

def tripleU (x y z p : Nat) : Query :=
  (.exU 90 (.conj (pairU y z 90) (pairU x 90 p)))

def singleL (x s : Nat) : Query :=
  (.allL 102 (.iff (.memL 102 s) (.eqL 102 x)))

def doubleL (x y s : Nat) : Query :=
  (.allL 102 (.iff (.memL 102 s) (.disj (.eqL 102 x) (.eqL 102 y))))

def pairL (x y p : Nat) : Query :=
  (.exL 100 (.exL 101 (.conj (singleL x 100) (.conj (doubleL x y 101) (doubleL 100 101 p)))))

def tripleL (x y z p : Nat) : Query :=
  (.exL 90 (.conj (pairL y z 90) (pairL x 90 p)))

def graphQ (g x y : Nat) : Query :=
  (.exL 80 (.conj (pairL x y 80) (.test 80 g)))

def graph3Q (g x y z : Nat) : Query :=
  (.exL 80 (.conj (tripleL x y z 80) (.test 80 g)))

def mapQ (g d c : Nat) : Query :=
  (.conj (.allL 60 (.impl (.test 60 g) (.exL 61 (.exL 62 (.conj (pairL 61 62 60) (.conj (.test 61 d) (.test 62
    c))))))) (.allL 61 (.impl (.test 61 d) (.exL 62 (.conj (.conj (.test 62 c) (graphQ g 61 62)) (.allL 63
    (.impl (.conj (.test 63 c) (graphQ g 61 63)) (.eqL 63 62))))))))

def composableQ (ar src tgt g f : Nat) : Query :=
  (.conj (.test g ar) (.conj (.test f ar) (.exL 50 (.conj (graphQ tgt f 50) (graphQ src g 50)))))

def catRecordQ (a ob ar src tgt idt cmp : Nat) : Query :=
  (.exU 70 (.exU 71 (.exU 72 (.exU 73 (.conj (pairU idt cmp 73) (.conj (pairU tgt 73 72) (.conj (pairU src 72 71) (.conj (pairU ar 71 70) (pairU ob 70 a)))))))))

def catLawsQ (ob ar src tgt idt cmp : Nat) : Query :=
  (.conj (mapQ src ar ob) (.conj (mapQ tgt ar ob) (.conj (mapQ idt ob ar) (.conj (.allL 30 (.impl (.test 30
    cmp) (.exL 31 (.exL 32 (.exL 33 (.conj (tripleL 31 32 33 30) (.conj (composableQ ar src tgt 31 32) (.test
    33 ar)))))))) (.conj (.allL 31 (.allL 32 (.impl (composableQ ar src tgt 31 32) (.exL 33 (.conj (.conj
    (.test 33 ar) (graph3Q cmp 31 32 33)) (.allL 34 (.impl (.conj (.test 34 ar) (graph3Q cmp 31 32 34)) (.eqL
    34 33)))))))) (.conj (.allL 31 (.allL 32 (.allL 33 (.allL 34 (.impl (graph3Q cmp 31 32 33) (.conj (.iff
    (graphQ src 33 34) (graphQ src 32 34)) (.iff (graphQ tgt 33 34) (graphQ tgt 31 34)))))))) (.conj (.allL 31
    (.allL 32 (.impl (graphQ idt 31 32) (.conj (graphQ src 32 31) (graphQ tgt 32 31))))) (.conj (.allL 31
    (.allL 32 (.allL 33 (.impl (graphQ tgt 31 32) (.impl (graphQ idt 32 33) (graph3Q cmp 33 31 31)))))) (.conj
    (.allL 31 (.allL 32 (.allL 33 (.impl (graphQ src 31 32) (.impl (graphQ idt 32 33) (graph3Q cmp 31 33
    31)))))) (.allL 30 (.allL 31 (.allL 32 (.allL 33 (.allL 34 (.allL 35 (.allL 36 (.impl (graph3Q cmp 31 32
    33) (.impl (graph3Q cmp 30 31 34) (.impl (graph3Q cmp 30 33 35) (.impl (graph3Q cmp 34 32 36) (.eqL 35
    36)))))))))))))))))))))

def funRecordQ (f dom cod obj arr : Nat) : Query :=
  (.exU 70 (.exU 71 (.conj (pairU obj arr 71) (.conj (pairU cod 71 70) (pairU dom 70 f)))))

def funLawsQ (dom cod obj arr : Nat) : Query :=
  (.exU 20 (.exU 21 (.exU 22 (.exU 23 (.exU 24 (.exU 25 (.exU 26 (.exU 27 (.exU 28 (.exU 29 (.exU 30 (.exU 31
    (.conj (catRecordQ dom 20 21 22 23 24 25) (.conj (catLawsQ 20 21 22 23 24 25) (.conj (catRecordQ cod 26 27
    28 29 30 31) (.conj (catLawsQ 26 27 28 29 30 31) (.conj (mapQ obj 20 26) (.conj (mapQ arr 21 27) (.conj
    (.allL 20 (.allL 21 (.allL 22 (.allL 23 (.impl (graphQ arr 20 21) (.impl (graphQ obj 22 23) (.impl (graphQ
    22 20 22) (graphQ 28 21 23)))))))) (.conj (.allL 20 (.allL 21 (.allL 22 (.allL 23 (.impl (graphQ arr 20
    21) (.impl (graphQ obj 22 23) (.impl (graphQ 23 20 22) (graphQ 29 21 23)))))))) (.conj (.allL 20 (.allL 21
    (.allL 22 (.allL 23 (.impl (graphQ obj 20 21) (.impl (graphQ 24 20 22) (.impl (graphQ arr 22 23) (graphQ
    30 21 23)))))))) (.allL 20 (.allL 21 (.allL 22 (.allL 23 (.allL 24 (.allL 25 (.impl (graph3Q 25 20 21 22)
    (.impl (graphQ arr 20 23) (.impl (graphQ arr 21 24) (.impl (graphQ arr 22 25) (graph3Q 31 23 24
    25))))))))))))))))))))))))))))))))

def pointQ (f g h : Nat) : Query :=
  (.allL 40 (.allL 41 (.iff (graphQ h 40 41) (.exL 42 (.conj (graphQ f 40 42) (graphQ g 42 41))))))

def compQ (f g h : Nat) : Query :=
  (.exU 4 (.exU 5 (.exU 6 (.exU 7 (.exU 8 (.exU 9 (.exU 10 (.exU 11 (.exU 12 (.exU 13 (.exU 14 (.exU 15 (.conj
    (funRecordQ f 4 5 6 7) (.conj (funLawsQ 4 5 6 7) (.conj (funRecordQ g 8 9 10 11) (.conj (funLawsQ 8 9 10
    11) (.conj (funRecordQ h 12 13 14 15) (.conj (funLawsQ 12 13 14 15) (.conj (.eqU 5 8) (.conj (.eqU 12 4)
    (.conj (.eqU 13 9) (.conj (pointQ 6 10 14) (pointQ 7 11 15)))))))))))))))))))))))

def tableQuery : Query :=
  (.exU 1 (.exU 2 (.exU 3 (.conj (tripleU 1 2 3 0) (compQ 1 2 3)))))

private theorem exists_catFields {A : Type} (P : CatFields A → Prop) :
    (∃ d, P d) ↔ ∃ a b c d e f, P ⟨a,b,c,d,e,f⟩ := by
  constructor
  · rintro ⟨⟨a,b,c,d,e,f⟩,h⟩; exact ⟨a,b,c,d,e,f,h⟩
  · rintro ⟨a,b,c,d,e,f,h⟩; exact ⟨⟨a,b,c,d,e,f⟩,h⟩

private theorem exists_funFields {A : Type} (P : FunFields A → Prop) :
    (∃ d, P d) ↔ ∃ a b c d, P ⟨a,b,c,d⟩ := by
  constructor
  · rintro ⟨⟨a,b,c,d⟩,h⟩; exact ⟨a,b,c,d,h⟩
  · rintro ⟨a,b,c,d,h⟩; exact ⟨⟨a,b,c,d⟩,h⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 4096 in
/-- Semantic agreement with the previously defined mixed composition table.
No interpretation of the category or functor predicates has been weakened. -/
theorem tableQuery_correct {A B : Type} (F : StageTableData A B) (z : A) (b : B) :
    tableQuery.eval F (fun _ => z) (fun _ => b) ↔ z ∈ F.mixedTable := by
  simp (config := { maxSteps := 2000000 }) only [tableQuery,compQ,pointQ,funLawsQ,funRecordQ,catLawsQ,catRecordQ,composableQ,
    mapQ,graphQ,graph3Q,tripleU,tripleL,pairU,pairL,singleU,singleL,doubleU,doubleL,
    Query.eval,put,StageTableData.mixedTable,StageTableData.mixedComp,
    StageTableData.mixedPointwiseComposite,StageTableData.mixedFunLaws,
    StageTableData.mixedCatLaws,StageTableData.mixedComposable,StageTableData.mixedMapOn,
    StageTableData.mixedGraph2,StageTableData.mixedGraph3,CatRecord,FunRecord,
    Triple1,Pair1,Singleton1,Doubleton1,Rep,ExistsUnique,exists_catFields,exists_funFields, Set.mem_setOf_eq, ite_true, ite_false, Nat.reduceEqDiff, eq_self, Bool.false_eq_true]

end MLEST.Reference.MixedTableSyntax
