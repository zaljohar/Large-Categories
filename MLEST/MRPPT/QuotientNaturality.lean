import MLEST.MRPPT.StageUniversal

/-! Naturality on the actual filtered hom-set quotients. A quotient map is
constructed from the represented reindexing theorem, not postulated or
obtained from an unrelated external hom-set. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

section Readout
variable {I J K R T U : Type} {s : Setoid I} {t : Setoid J} {w : Setoid K}

def readout (s : Setoid I) (r : I → R)
    (hr : ∀ i j, s.r i j ↔ r i = r j) : Quotient s → R :=
  Quotient.lift r (fun i j h => (hr i j).mp h)

theorem readout_injective (r : I → R) (hr : ∀ i j, s.r i j ↔ r i = r j) :
    Function.Injective (readout s r hr) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro i j h
  exact Quotient.sound ((hr i j).mpr h)

/-- A semantic operation descends to common-stage equivalence classes if
its result is represented at some finite stage for each input. -/
theorem readout_map_exists_unique (r : I → R) (v : J → T)
    (hr : ∀ i j, s.r i j ↔ r i = r j) (hv : ∀ i j, t.r i j ↔ v i = v j)
    (f : R → T) (h : ∀ i, ∃ j, v j = f (r i)) :
    ∃! M : Quotient s → Quotient t,
      ∀ x, readout t v hv (M x) = f (readout s r hr x) := by
  classical
  let pick : I → J := fun i => Classical.choose (h i)
  have hp (i : I) : v (pick i) = f (r i) := Classical.choose_spec (h i)
  let M : Quotient s → Quotient t := Quotient.lift (fun i => Quotient.mk t (pick i)) (by
    intro i j hij
    apply Quotient.sound
    apply (hv _ _).mpr
    exact (hp i).trans ((congrArg f ((hr i j).mp hij)).trans (hp j).symm))
  refine ⟨M, ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro i
    exact hp i
  · intro N hN
    funext x
    apply readout_injective v hv
    rw [hN]
    refine Quotient.inductionOn x ?_
    intro i
    exact (hp i).symm

/-- Coherence is a consequence of injectivity of the *same* stage readout.
This works also when the semantic equation holds only on valid readouts. -/
theorem readout_map_identity (r : I → R) (hr : ∀ i j, s.r i j ↔ r i = r j)
    (M : Quotient s → Quotient s)
    (h : ∀ x, readout s r hr (M x) = readout s r hr x) : M = id := by
  funext x
  exact readout_injective r hr (h x)

theorem readout_map_composition (r : I → R) (v : J → T) (z : K → U)
    (hr : ∀ i j, s.r i j ↔ r i = r j) (hv : ∀ i j, t.r i j ↔ v i = v j)
    (hz : ∀ i j, w.r i j ↔ z i = z j)
    (f : R → T) (g : T → U) (b : R → U)
    (M : Quotient s → Quotient t) (N : Quotient t → Quotient w) (P : Quotient s → Quotient w)
    (hM : ∀ x, readout t v hv (M x) = f (readout s r hr x))
    (hN : ∀ y, readout w z hz (N y) = g (readout t v hv y))
    (hP : ∀ x, readout w z hz (P x) = b (readout s r hr x))
    (h : ∀ x, g (f (readout s r hr x)) = b (readout s r hr x)) : N ∘ M = P := by
  funext x
  apply readout_injective z hz
  change readout w z hz (N (M x)) = readout w z hz (P x)
  rw [hN, hM, hP, h]
end Readout

variable {A : Type} {S : Frame A}

abbrev ExpClasses (S : Frame A) (X F G : Presheaf S) :=
  Quotient (expStageSetoid S.theory S.finite S.laws X.laws (F := F.data) (G := G.data))

def expRead (S : Frame A) (X F G : Presheaf S) : ExpClasses S X F G → R4 A :=
  readout _ (fun q => Evaluate S.mem S.site q.k q.map)
    (fun q r => expStageEq_iff S.theory S.finite S.laws X.laws q r)

theorem expRead_injective (S : Frame A) (X F G : Presheaf S) :
    Function.Injective (expRead S X F G) := readout_injective _ _

theorem exp_read_hom (S : Frame A) (X F G : Presheaf S) (x : ExpClasses S X F G) :
    FamilyOf S.mem ((gradedExpEquiv S X F G) x).val = expRead S X F G x := by
  refine Quotient.inductionOn x ?_
  intro q
  exact family_map S.finite _

theorem exp_quotient_natural (S : Frame A) {X X' F F' G G' : Presheaf S}
    (p : PHom X' X) (s : PHom F' F) (t : PHom G G') :
    ∃! M : ExpClasses S X F G → ExpClasses S X' F' G',
      ∀ x, expRead S X' F' G' (M x) = ReindexFamily p.val s.val t.val (expRead S X F G x) := by
  unfold expRead
  apply readout_map_exists_unique
  intro q
  obtain ⟨r,hr,_⟩ := exponential_reindex S.theory S.finite S.laws X.laws X'.laws F.laws G.laws
    X'.finiteRep F'.finiteRep G'.finiteRep p.property.1 s.property.1 t.property.1
    p.property.2 s.property.2 t.property.2 q
  exact ⟨r,hr⟩

-- The commuting square is expressed on the exact graphs of the Hom maps.
-- Equality of these readouts is equivalent to equality of product maps.
theorem exp_quotient_hom_square (S : Frame A) {X X' F F' G G' : Presheaf S}
    (p : PHom X' X) (s : PHom F' F) (t : PHom G G')
    (M : ExpClasses S X F G → ExpClasses S X' F' G')
    (hM : ∀ x, expRead S X' F' G' (M x) = ReindexFamily p.val s.val t.val (expRead S X F G x))
    (x : ExpClasses S X F G) :
    FamilyOf S.mem ((gradedExpEquiv S X' F' G') (M x)).val =
      ReindexFamily p.val s.val t.val (FamilyOf S.mem ((gradedExpEquiv S X F G) x).val) := by
  rw [exp_read_hom, exp_read_hom, hM]

abbrev PowerClasses (S : Frame A) (X F : Presheaf S) (e : A) :=
  Quotient (stageSetoid S.theory S.finite S.laws X.laws (F := F.data) (G := OneP S.mem S.site e))

theorem power_read_iff (S : Frame A) (X F : Presheaf S) (e : A)
    (q r : StageMap S.mem S.site X.data F.data (OneP S.mem S.site e)) :
    StageEq q r ↔ ReadPred S.mem S.site q.k q.map e = ReadPred S.mem S.site r.k r.map e := by
  constructor
  · intro h
    exact congrArg (fun R : R4 A => fun c x a => R c x a e)
      ((stageEq_iff S.theory S.finite S.laws X.laws q r).mp h)
  · intro h
    apply (stageEq_iff S.theory S.finite S.laws X.laws q r).mpr
    exact singleton_evaluation_determined (evaluate_law S.theory S.finite S.laws X.laws q.lower q.laws)
      (evaluate_law S.theory S.finite S.laws X.laws r.lower r.laws) h

def powerRead (S : Frame A) (X F : Presheaf S) (e : A) : PowerClasses S X F e → NRel A :=
  readout _ (fun q => ReadPred S.mem S.site q.k q.map e) (power_read_iff S X F e)

theorem powerRead_injective (S : Frame A) (X F : Presheaf S) (e : A) :
    Function.Injective (powerRead S X F e) := readout_injective _ _

theorem power_read_subobject (S : Frame A) (X F : Presheaf S) (e : A) (x : PowerClasses S X F e) :
    AcrossProduct S.mem ((subobjectPredicateEquiv (prodPresheaf S X F))
      ((gradedPowerSubobjectEquiv S X F e) x)).val = powerRead S X F e x := by
  let E := subobjectPredicateEquiv (prodPresheaf S X F)
  let P : PredicateOn S.mem S.site (prodPresheaf S X F).data :=
    gradedPowerPredicateEquiv S X F e x
  change AcrossProduct S.mem (E (E.symm P)).val = _
  rw [E.apply_symm_apply]
  change AcrossProduct S.mem ((gradedPowerPredicateEquiv S X F e) x).val = _
  refine Quotient.inductionOn x ?_
  intro q
  exact across_product_pred S.finite _

theorem power_quotient_natural (S : Frame A) {X X' F F' : Presheaf S} (e : A)
    (p : PHom X' X) (s : PHom F' F) :
    ∃! M : PowerClasses S X F e → PowerClasses S X' F' e,
      ∀ x, powerRead S X' F' e (M x) = ReindexPred p.val s.val (powerRead S X F e x) := by
  unfold powerRead
  apply readout_map_exists_unique
  intro q
  obtain ⟨r,hr,_⟩ := power_reindex S.theory S.finite S.laws X.laws X'.laws F.laws
    X'.finiteRep F'.finiteRep p.property.1 s.property.1 p.property.2 s.property.2 e q
  exact ⟨r,hr⟩

theorem power_quotient_subobject_square (S : Frame A) {X X' F F' : Presheaf S} (e : A)
    (p : PHom X' X) (s : PHom F' F) (M : PowerClasses S X F e → PowerClasses S X' F' e)
    (hM : ∀ x, powerRead S X' F' e (M x) = ReindexPred p.val s.val (powerRead S X F e x))
    (x : PowerClasses S X F e) :
    AcrossProduct S.mem ((subobjectPredicateEquiv (prodPresheaf S X' F'))
      ((gradedPowerSubobjectEquiv S X' F' e) (M x))).val =
    ReindexPred p.val s.val (AcrossProduct S.mem ((subobjectPredicateEquiv (prodPresheaf S X F))
      ((gradedPowerSubobjectEquiv S X F e) x)).val) := by
  rw [power_read_subobject, power_read_subobject, hM]

abbrev DepClasses {X B F D : Presheaf S} (q : PHom X B) (f : PHom F B) (g : PHom D F) :=
  Quotient (depStageSetoid S.theory S.finite S.laws X.laws B.laws
    (F := F.data) (D := D.data) (q := q.val) (f := f.val) (g := g.val))

def depRead {X B F D : Presheaf S} (q : PHom X B) (f : PHom F B) (g : PHom D F) :
    DepClasses q f g → R4 A :=
  readout _ (fun r => DepEval S.mem S.site r.k r.map)
    (fun r t => depStageEq_iff S.theory S.finite S.laws X.laws B.laws r t)

theorem depRead_injective {X B F D : Presheaf S} (q : PHom X B) (f : PHom F B) (g : PHom D F) :
    Function.Injective (depRead q f g) := readout_injective _ _

theorem dep_read_slice {X B F D : Presheaf S} (q : PHom X B) (f : PHom F B) (g : PHom D F)
    (x : DepClasses q f g) :
    FamilyOf S.mem ((gradedDepSliceEquiv q f g) x).val.val = depRead q f g x := by
  refine Quotient.inductionOn x ?_
  intro r
  exact family_map S.finite _

theorem dep_quotient_natural {X X' B F D D' : Presheaf S}
    (q : PHom X B) (q' : PHom X' B) (f : PHom F B) (g : PHom D F) (g' : PHom D' F)
    (p : PHom X' X) (t : PHom D D') (hp : CompN p.val q.val = q'.val)
    (ht : CompN t.val g'.val = g.val) :
    ∃! M : DepClasses q f g → DepClasses q' f g',
      ∀ x, depRead q' f g' (M x) = ReindexDep p.val t.val (depRead q f g x) := by
  unfold depRead
  apply readout_map_exists_unique
  intro r
  obtain ⟨u,hu,_⟩ := dependent_reindex S.theory S.finite S.laws X.laws X'.laws B.laws D.laws
    X'.finiteRep F.finiteRep D'.finiteRep p.property.1 t.property.1 q'.property.1 f.property.1
    p.property.2 t.property.2 q'.property.2 hp ht r
  exact ⟨u,hu⟩

theorem dep_quotient_slice_square {X X' B F D D' : Presheaf S}
    (q : PHom X B) (q' : PHom X' B) (f : PHom F B) (g : PHom D F) (g' : PHom D' F)
    (p : PHom X' X) (t : PHom D D') (M : DepClasses q f g → DepClasses q' f g')
    (hM : ∀ x, depRead q' f g' (M x) = ReindexDep p.val t.val (depRead q f g x))
    (x : DepClasses q f g) :
    FamilyOf S.mem ((gradedDepSliceEquiv q' f g') (M x)).val.val =
      ReindexDep p.val t.val (FamilyOf S.mem ((gradedDepSliceEquiv q f g) x).val.val) := by
  rw [dep_read_slice, dep_read_slice, hM]


-- Coherence of the induced maps is a literal equality on the common-stage
-- quotients, not just a statement about the existence of reindexing records.
theorem exp_quotient_identity (S : Frame A) (X F G : Presheaf S)
    (M : ExpClasses S X F G → ExpClasses S X F G)
    (hM : ∀ x, expRead S X F G (M x) = ReindexFamily (IdN X.data) (IdN F.data) (IdN G.data) (expRead S X F G x)) : M = id := by
  funext x
  apply expRead_injective S X F G
  change expRead S X F G (M x) = expRead S X F G x
  rw [hM]
  apply reindex_family_id (m := S.mem) (C := S.site)
  rw [← exp_read_hom S X F G x]
  exact (family_of_law S.theory S.finite S.laws ((gradedExpEquiv S X F G) x).property.1).1

theorem exp_quotient_composition (S : Frame A) (X F G X' F' G' X'' F'' G'' : Presheaf S)
    (p p' s s' t t' : NRel A)
    (M : ExpClasses S X F G → ExpClasses S X' F' G')
    (N : ExpClasses S X' F' G' → ExpClasses S X'' F'' G'')
    (P : ExpClasses S X F G → ExpClasses S X'' F'' G'')
    (hM : ∀ x, expRead S X' F' G' (M x) = ReindexFamily p s t (expRead S X F G x))
    (hN : ∀ x, expRead S X'' F'' G'' (N x) = ReindexFamily p' s' t' (expRead S X' F' G' x))
    (hP : ∀ x, expRead S X'' F'' G'' (P x) = ReindexFamily (CompN p' p) (CompN s' s) (CompN t t') (expRead S X F G x)) : N ∘ M = P := by
  funext x
  apply expRead_injective S X'' F'' G''
  change expRead S X'' F'' G'' (N (M x)) = expRead S X'' F'' G'' (P x)
  rw [hN,hM,hP,reindex_family_comp]

theorem power_read_law (S : Frame A) (X F : Presheaf S) (e : A) (x : PowerClasses S X F e) :
    PredFamily S.mem S.site X.data F.data (powerRead S X F e x) := by
  refine Quotient.inductionOn x ?_
  intro q
  exact readSingleton_law (evaluate_law S.theory S.finite S.laws X.laws q.lower q.laws)

theorem power_quotient_identity (S : Frame A) (X F : Presheaf S) (e : A)
    (M : PowerClasses S X F e → PowerClasses S X F e)
    (hM : ∀ x, powerRead S X F e (M x) = ReindexPred (IdN X.data) (IdN F.data) (powerRead S X F e x)) : M = id := by
  funext x
  apply powerRead_injective S X F e
  change powerRead S X F e (M x) = powerRead S X F e x
  rw [hM]
  exact reindex_pred_id (power_read_law S X F e x)

theorem power_quotient_composition (S : Frame A) (X F X' F' X'' F'' : Presheaf S) (e : A)
    (p p' s s' : NRel A)
    (M : PowerClasses S X F e → PowerClasses S X' F' e)
    (N : PowerClasses S X' F' e → PowerClasses S X'' F'' e)
    (P : PowerClasses S X F e → PowerClasses S X'' F'' e)
    (hM : ∀ x, powerRead S X' F' e (M x) = ReindexPred p s (powerRead S X F e x))
    (hN : ∀ x, powerRead S X'' F'' e (N x) = ReindexPred p' s' (powerRead S X' F' e x))
    (hP : ∀ x, powerRead S X'' F'' e (P x) = ReindexPred (CompN p' p) (CompN s' s) (powerRead S X F e x)) : N ∘ M = P := by
  funext x
  apply powerRead_injective S X'' F'' e
  change powerRead S X'' F'' e (N (M x)) = powerRead S X'' F'' e (P x)
  rw [hN,hM,hP,reindex_pred_comp]

theorem dep_read_law {X B F D : Presheaf S} (q : PHom X B) (f : PHom F B) (g : PHom D F)
    (x : DepClasses q f g) : FamilyLaw S.mem S.site X.data F.data D.data (depRead q f g x) := by
  refine Quotient.inductionOn x ?_
  intro r
  exact dep_evaluate_law S.theory S.finite S.laws X.laws B.laws r.lower r.law

theorem dep_quotient_identity {X B F D : Presheaf S} (q : PHom X B) (f : PHom F B) (g : PHom D F)
    (M : DepClasses q f g → DepClasses q f g)
    (hM : ∀ x, depRead q f g (M x) = ReindexDep (IdN X.data) (IdN D.data) (depRead q f g x)) : M = id := by
  funext x
  apply depRead_injective q f g
  change depRead q f g (M x) = depRead q f g x
  rw [hM]
  exact reindex_dep_id (dep_read_law q f g x)

theorem dep_quotient_composition {X X' X'' B F D D' D'' : Presheaf S}
    (q : PHom X B) (q' : PHom X' B) (q'' : PHom X'' B) (f : PHom F B)
    (g : PHom D F) (g' : PHom D' F) (g'' : PHom D'' F) (p p' t t' : NRel A)
    (M : DepClasses q f g → DepClasses q' f g')
    (N : DepClasses q' f g' → DepClasses q'' f g'')
    (P : DepClasses q f g → DepClasses q'' f g'')
    (hM : ∀ x, depRead q' f g' (M x) = ReindexDep p t (depRead q f g x))
    (hN : ∀ x, depRead q'' f g'' (N x) = ReindexDep p' t' (depRead q' f g' x))
    (hP : ∀ x, depRead q'' f g'' (P x) = ReindexDep (CompN p' p) (CompN t t') (depRead q f g x)) : N ∘ M = P := by
  funext x
  apply depRead_injective q'' f g''
  change depRead q'' f g'' (N (M x)) = depRead q'' f g'' (P x)
  rw [hN,hM,hP,reindex_dep_comp]

-- Truth is the terminal-presheaf specialization of the power correspondence.
theorem truth_read_subobject (S : Frame A) (X : Presheaf S) (e : A)
    (x : PowerClasses S X (onePresheaf S e) e) :
    ((subobjectPredicateEquiv X) ((gradedTruthSubobjectEquiv S X e) x)).val =
      fun c a => powerRead S X (onePresheaf S e) e x c a e := by
  change ((subobjectPredicateEquiv X) ((subobjectPredicateEquiv X).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  refine Quotient.inductionOn x ?_
  intro q
  rfl

theorem truth_quotient_natural (S : Frame A) {X X' : Presheaf S} (e : A) (p : PHom X' X) :
    ∃! M : PowerClasses S X (onePresheaf S e) e → PowerClasses S X' (onePresheaf S e) e,
      ∀ x, powerRead S X' (onePresheaf S e) e (M x) =
        ReindexPred p.val (IdN (onePresheaf S e).data) (powerRead S X (onePresheaf S e) e x) := by
  let U := onePresheaf S e
  let i : PHom U U := ⟨IdN U.data,idN_law S.laws U.laws,idN_rep S.theory S.finite U.finiteRep⟩
  exact power_quotient_natural S e p i

end MLEST.MRPPT
