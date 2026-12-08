import MLEST.Feferman.Operational.StructureCheckpoint

/-! Mixed relation/function signatures. A represented table `ops` specifies
(input coordinate set, output coordinate) for each operation symbol; the
signature table gives its full coordinate set. All tuples and maps are
exact membership-two graph codes. Constants are empty-input operations.
No external tuple oracle or assumption of definable choice is used. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

-- Restriction remains at the same grade: only named containers occur.
theorem tuple_restrict (U : GraphModel m) {q I J X : A}
    (Q : MapOn m q J X) (sub : ∀ i, m 2 i I → m 2 i J) :
    ∃ p, MapOn m p I X ∧ ∀ i x, Graph2 m p i x ↔ m 2 i I ∧ Graph2 m q i x := by
  have H : ∃ p, ExactBin m 2 p (fun i x => m 2 i I ∧ Graph2 m q i x) := by
    apply fixed_comprehend (U.fcc 2 le_rfl)
    fo_fixed
  obtain ⟨p,H⟩ := H
  have E : ∀ i x, Graph2 m p i x ↔ m 2 i I ∧ Graph2 m q i x := bin_read U.finite H
  refine ⟨p,⟨?_,?_⟩,E⟩
  · intro z hz
    obtain ⟨i,x,hp,hi,hq⟩ := (H z).mp hz
    exact ⟨i,x,hp,hi,(graph_endpoints Q hq).2⟩
  · intro i hi
    obtain ⟨x,hx,hu⟩ := Q.2 i (sub i hi)
    exact ⟨x,⟨hx.1,(E i x).mpr ⟨hi,hx.2⟩⟩,
      fun y hy => hu y ⟨hy.1,((E i y).mp hy.2).2⟩⟩

-- Graph inclusion between total maps on the same domain is equality.
theorem total_graph_inclusion (U : GraphModel m) {p q I X : A}
    (P : MapOn m p I X) (Q : MapOn m q I X)
    (H : ∀ i x, Graph2 m p i x → Graph2 m q i x) : p=q := by
  apply graph_ext U.core.ext1 (U.core.ext 2 le_rfl) P Q
  intro i x
  refine ⟨H i x,?_⟩
  intro hx
  obtain ⟨y,hy,_⟩ := P.2 i (graph_endpoints Q hx).1
  have eq : y=x := graph_functional Q (H i y hy.2) hx
  exact eq ▸ hy.2

-- Two full tuples agreeing with one input tuple and the output value
-- coincide. This proves that the relationalization has no extra choices.
theorem tuple_from_input_output_unique (U : GraphModel m) {I J o X p q q' y : A}
    (C : OutputCoordinates m I J o) (P : MapOn m p I X)
    (Q : MapOn m q J X) (Q' : MapOn m q' J X)
    (h : Graph2 m q o y) (h' : Graph2 m q' o y)
    (E : ∀ i x, Graph2 m p i x → Graph2 m q i x)
    (E' : ∀ i x, Graph2 m p i x → Graph2 m q' i x) : q=q' := by
  apply total_graph_inclusion U Q Q'
  intro i x hx
  rcases (C.2 i).mp (graph_endpoints Q hx).1 with hi | hi
  · obtain ⟨z,hz,_⟩ := P.2 i hi
    have eq : z=x := graph_functional Q (E i z hz.2) hx
    exact eq ▸ E' i z hz.2
  · subst i
    have eq : y=x := graph_functional Q h hx
    exact eq ▸ h'

-- The operation-value preservation condition is independent of relation
-- preservation: it compares the actual outputs of the transported inputs.
def PreservesValue (m : Membership A) (X R Y T f s I J o : A) : Prop :=
  ∀ p p' y y', MapOn m p I X → MapOn m p' I Y →
    PointwiseComposite m p f p' → OutputAt m X R s I J o p y →
    Graph2 m f y y' → OutputAt m Y T s I J o p' y'

theorem value_preserves_tuple (U : GraphModel m) {X R Y T f s I J o q q' : A}
    (C : OutputCoordinates m I J o) (F : MapOn m f X Y)
    (V : PreservesValue m X R Y T f s I J o)
    (Q : MapOn m q J X) (Q' : MapOn m q' J Y)
    (h : Graph2 m R s q) (E : PointwiseComposite m q f q') : Graph2 m T s q' := by
  obtain ⟨p,P,Pr⟩ := tuple_restrict U Q (fun i hi => (C.2 i).mpr (Or.inl hi))
  have sep : FixedContainerComp m := fun p hp => U.fcc 2 le_rfl p ((fixedAt_two p).mpr hp)
  let p' := composite sep U.finite (a := ⟨I⟩) (b := ⟨X⟩) (c := ⟨Y⟩) ⟨p,P⟩ ⟨f,F⟩
  have Ep : PointwiseComposite m p f p'.val := composite_graph sep U.finite ⟨p,P⟩ ⟨f,F⟩
  have ho : m 2 o J := (C.2 o).mpr (Or.inr rfl)
  obtain ⟨y,hy,_⟩ := Q.2 o ho
  obtain ⟨y',hy',_⟩ := F.2 y hy.1
  have O : OutputAt m X R s I J o p y :=
    ⟨hy.1,q,Q,h,hy.2,fun i x hx => ((Pr i x).mp hx).2⟩
  obtain ⟨_,w,W,hw,hwo,hwres⟩ := V p p'.val y y' P p'.property Ep O hy'.2
  have hqo : Graph2 m q' o y' := (E o y').mpr ⟨y,hy.2,hy'.2⟩
  have hqres : ∀ i x, Graph2 m p'.val i x → Graph2 m q' i x := by
    intro i x hx
    obtain ⟨z,hz,hf⟩ := (Ep i x).mp hx
    exact (E i x).mpr ⟨z,((Pr i z).mp hz).2,hf⟩
  have eq := tuple_from_input_output_unique U C p'.property W Q' hwo hqo hwres hqres
  exact eq ▸ hw

-- A mixed signature is a relational signature plus an exact partial
-- operation metadata table. Every tagged symbol has a unique input set
-- and output coordinate, and the full coordinate set is in `sig`.
def MixedSignature (m : Membership A) (sig ops : A) : Prop :=
  SignatureAtTwo m sig ∧
  (∀ z, m 2 z ops → ∃ s I o J, Triple1 m s I o z ∧ Graph2 m sig s J ∧ OutputCoordinates m I J o) ∧
  (∀ s I o I' o', Ter m 2 ops s I o → Ter m 2 ops s I' o' → I=I' ∧ o=o')

def MixedValid (m : Membership A) (sig ops X R : A) : Prop :=
  RelValid m sig X R ∧
  ∀ s I J o, Ter m 2 ops s I o → Graph2 m sig s J → FunctionalSymbol m X R s I J o

def MixedObject (m : Membership A) (sig ops a : A) : Prop :=
  ∃ X R, Pair1 m X R a ∧ MixedValid m sig ops X R

-- Ordinary relations are preserved as relations. Tagged operation symbols
-- are instead tested by the ordinary operation-value equation.
def MixedPreserves (m : Membership A) (sig ops X R Y T f : A) : Prop :=
  (∀ s J p q, Graph2 m sig s J → (¬ ∃ I o, Ter m 2 ops s I o) →
    MapOn m p J X → MapOn m q J Y → Graph2 m R s p →
    PointwiseComposite m p f q → Graph2 m T s q) ∧
  (∀ s I J o, Ter m 2 ops s I o → Graph2 m sig s J → PreservesValue m X R Y T f s I J o)

theorem mixed_preservation_iff (U : GraphModel m) {sig ops X R Y T f : A}
    (S : MixedSignature m sig ops) (F : MapOn m f X Y)
    (Yvalid : MixedValid m sig ops Y T) :
    RelPreserves m sig X R Y T f ↔ MixedPreserves m sig ops X R Y T f := by
  constructor
  · intro H
    refine ⟨fun s J p q hs _ hp hq hr C => H s J p q hs hp hq hr C,?_⟩
    intro s I J o hop hs p p' y y' hp hp' E O hy
    exact (functional_symbol_hom U F H hs hp hp' E (Yvalid.2 s I J o hop hs) O hy).1
  · intro H s J p q hs hp hq hr E
    classical
    by_cases h : ∃ I o, Ter m 2 ops s I o
    · obtain ⟨I,o,z,hz,hm⟩ := h
      obtain ⟨s',I',o',J',hz',hs',C⟩ := S.2.1 z hm
      obtain ⟨rfl,rfl,rfl⟩ := triple_coordinates hz hz'
      have eq := S.1.2 s J J' hs hs'
      subst J'
      exact value_preserves_tuple U C F (H.2 s I J o ⟨z,hz,hm⟩ hs) hp hq hr E
    · exact H.1 s J p q hs h hp hq hr E

def MixedMap (m : Membership A) (sig ops a b f : A) : Prop :=
  ∃ X R Y T, Pair1 m X R a ∧ Pair1 m Y T b ∧
    MixedValid m sig ops X R ∧ MixedValid m sig ops Y T ∧
    MapOn m f X Y ∧ MixedPreserves m sig ops X R Y T f

def MixedMor (m : Membership A) (sig ops a b h : A) : Prop :=
  ∃ f, Triple1 m a b f h ∧ MixedMap m sig ops a b f

theorem mixed_mor_iff (U : GraphModel m) {sig ops a b h : A}
    (S : MixedSignature m sig ops) : MixedMor m sig ops a b h ↔
      RelMor m sig a b h ∧ MixedObject m sig ops a ∧ MixedObject m sig ops b := by
  constructor
  · rintro ⟨f,hf,X,R,Y,T,ha,hb,HX,HY,F,P⟩
    exact ⟨⟨f,hf,X,R,Y,T,ha,hb,HX.1,HY.1,F,(mixed_preservation_iff U S F HY).mpr P⟩,
      ⟨X,R,ha,HX⟩,⟨Y,T,hb,HY⟩⟩
  · rintro ⟨⟨f,hf,X,R,Y,T,ha,hb,_,_,F,P⟩,⟨X',R',ha',HX⟩,⟨Y',T',hb',HY⟩⟩
    obtain ⟨rfl,rfl⟩ := pair_coordinates ha ha'
    obtain ⟨rfl,rfl⟩ := pair_coordinates hb hb'
    exact ⟨f,hf,X,R,Y,T,ha,hb,HX,HY,F,(mixed_preservation_iff U S F HY).mp P⟩

-- One single formula filters all operation symbols simultaneously.
-- No induction on the number of symbols is needed: the metadata is a
-- represented parameter, and symbol quantification is in the lower language.
set_option maxHeartbeats 32000000 in
theorem mixed_category (U : GraphModel m) {sig ops : A} (S : MixedSignature m sig ops) :
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (MixedObject m sig ops) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f) := by
  have hP : DefAt m 3 (MixedObject m sig ops) := by fo_def
  obtain ⟨p,hp,he⟩ := hP
  obtain ⟨a,d,ha,L,O,M⟩ := relational_models_of_formula U sig S.1 p hp
  refine ⟨a,d,ha,L,?_,?_⟩
  · intro x
    exact (O x).trans ⟨fun h => (he x).mp h.2,fun h => by
      obtain ⟨X,R,hX,hR⟩ := h
      exact ⟨⟨X,R,hX,hR.1⟩,(he x).mpr ⟨X,R,hX,hR⟩⟩⟩
  · intro x y f
    exact (M x y f).trans ((and_congr Iff.rfl (and_congr (he x) (he y))).trans
      (mixed_mor_iff U S).symm)

def HasMixedCategories (m : Membership A) : Prop :=
  ∀ sig ops, MixedSignature m sig ops →
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (MixedObject m sig ops) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔ MixedMor m sig ops x y f)

theorem all_grade_mixed_categories (U : UnlimitedTheory m) :
    ∀ n : Nat, HasMixedCategories (gradeView m n) := by
  intro n sig ops S
  exact mixed_category (grade_view_model (of_unlimited U) n) S

end MLEST.Feferman.Operational
