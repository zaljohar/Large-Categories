import MLEST.MRPPT.CofinalStages

/-! Naturality on representatives of the actual common-stage quotients.
The formulas below are the actions on decoded functions and predicates;
existence of a represented classifying map and equality at a common stage
are both proved, rather than assuming arbitrary same-level closure. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

theorem precompose_family_law {X X' F G : PData A} (HX : PshLaw m C X)
    {p : NRel A} {R : R4 A} (hp : NatLaw m C X' X p) (hR : FamilyLaw m C X F G R) :
    FamilyLaw m C X' F G (PrecomposeFamily p R) := by
  constructor
  · rintro c x a b ⟨y,hy,hr⟩
    exact ⟨(hp.typed c x y hy).1,(hR.typed c y a b hr).2⟩
  · rintro c d u x a b x' a' b' hu ⟨y,hy,hr⟩ hx ha hb
    obtain ⟨y',hy',_⟩ := HX.total c d u y hu (hp.typed d x y hy).2
    exact ⟨y',hp.natural c d u x x' y y' hu hx hy hy',
      hR.stable c d u y a b y' a' b' hu hr hy' ha hb⟩

theorem precompose_family_total {X X' F : PData A} {p : NRel A} {R : R4 A}
    (hp : NatLaw m C X' X p) (hR : TotalFamily X F R) :
    TotalFamily X' F (PrecomposeFamily p R) := by
  intro c x a hx ha
  obtain ⟨y,hy,hyu⟩ := hp.total c x hx
  obtain ⟨b,hb,hbu⟩ := hR c y a (hp.typed c x y hy).2 ha
  refine ⟨b,⟨y,hy,hb⟩,?_⟩
  rintro b' ⟨y',hy',hb'⟩
  have he := hyu y' hy'
  subst y'
  exact hbu b' hb'

theorem precompose_family_rep (T : Theory m) (finite : FirstFiniteSets m)
    {p : NRel A} {R : R4 A} (hp : FinNRep m p) (hR : FinRRep m R) :
    FinRRep m (PrecomposeFamily p R) := by
  obtain ⟨i,hi,hp⟩ := hp
  obtain ⟨j,hj,r,hr⟩ := hR
  obtain ⟨a,rfl⟩ := nread finite hp
  rw [← quad_read_eq finite hr]
  have h : DefAt m (max i j+1) (fun z => ∃ c x a' b, Quad1 m c x a' b z ∧
    PrecomposeFamily (Ter m i a) (Quad m j r) c x a' b) := by fo_def
  exact ⟨_,by omega,comprehend T (by omega) h⟩

def ReindexFamily (p s t : NRel A) (R : R4 A) : R4 A :=
  PrecomposeFamily p (TransferFamily s t R)

-- The action of pre/postcomposition on exponential stages is natural in
-- all three variables. This gives an actual map of the filtered hom sets.
theorem exponential_reindex (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X X' F F' G G' : PData A} (HX : PshLaw m C X) (HX' : PshLaw m C X')
    (HF : PshLaw m C F) (HG : PshLaw m C G)
    (hX' : FinPRep m X') (hF' : FinPRep m F') (hG' : FinPRep m G')
    {p s t : NRel A} (hp : NatLaw m C X' X p) (hs : NatLaw m C F' F s)
    (ht : NatLaw m C G G' t) (hpRep : FinNRep m p) (hsRep : FinNRep m s) (htRep : FinNRep m t)
    (q : ExpStageMap m C X F G) :
    ∃ r : ExpStageMap m C X' F' G',
      Evaluate m C r.k r.map = ReindexFamily p s t (Evaluate m C q.k q.map) ∧
      ∀ r' : ExpStageMap m C X' F' G',
        Evaluate m C r'.k r'.map = ReindexFamily p s t (Evaluate m C q.k q.map) → ExpStageEq r r' := by
  have hq := forget_nat_target L HX (stage_law T finite L F G q.lower)
    (exp_stable L finite q.k) q.laws
  have he := evaluate_law T finite L HX q.lower hq
  have htotal := exp_evaluate_total L HX q.laws
  have hR := precompose_family_law HX hp (transfer_family_law HF HG hs ht he)
  have hTot := precompose_family_total hp (transfer_family_total hs ht he htotal)
  have hRep := precompose_family_rep T finite hpRep
    (transfer_family_rep T finite hsRep htRep (evaluate_rep (C := C) T finite q.lower q.finiteRep))
  obtain ⟨k,hk,r,hr,hrep,er,_⟩ := graded_exponential T finite L HX' hX' hF' hG'
    (map_of_law T L hR hTot) (map_of_rep T finite hRep)
  have e : Evaluate m C k r = ReindexFamily p s t (Evaluate m C q.k q.map) :=
    er.trans (family_map finite _)
  refine ⟨⟨k,hk,r,hr,hrep⟩,e,?_⟩
  intro r' er'
  exact (expStageEq_iff T finite L HX' _ r').mpr (e.trans er'.symm)

-- Predicate families contravary in both X and F.
def ReindexPred (p s R : NRel A) : NRel A :=
  fun c x a => ∃ y b, p c x y ∧ s c a b ∧ R c y b

theorem reindex_pred_law {X X' F F' : PData A} (HX : PshLaw m C X) (HF : PshLaw m C F)
    {p s R : NRel A} (hp : NatLaw m C X' X p) (hs : NatLaw m C F' F s)
    (hR : PredFamily m C X F R) : PredFamily m C X' F' (ReindexPred p s R) := by
  constructor
  · rintro c x a ⟨y,b,hy,hb,_⟩
    exact ⟨(hp.typed c x y hy).1,(hs.typed c a b hb).1⟩
  · rintro c d u x a x' a' hu ⟨y,b,hy,hb,hr⟩ hx ha
    obtain ⟨y',hy',_⟩ := HX.total c d u y hu (hp.typed d x y hy).2
    obtain ⟨b',hb',_⟩ := HF.total c d u b hu (hs.typed d a b hb).2
    exact ⟨y',b',hp.natural c d u x x' y y' hu hx hy hy',
      hs.natural c d u a a' b b' hu ha hb hb',hR.2 c d u y b y' b' hu hr hy' hb'⟩

theorem reindex_pred_rep (T : Theory m) (finite : FirstFiniteSets m)
    {p s R : NRel A} (hp : FinNRep m p) (hs : FinNRep m s) (hR : FinNRep m R) :
    FinNRep m (ReindexPred p s R) := by
  obtain ⟨i,hi,hp⟩ := hp
  obtain ⟨j,hj,hs⟩ := hs
  obtain ⟨k,hk,hR⟩ := hR
  obtain ⟨p,rfl⟩ := nread finite hp
  obtain ⟨s,rfl⟩ := nread finite hs
  obtain ⟨r,rfl⟩ := nread finite hR
  have h : DefAt m (max (max i j) k+1) (fun z => ∃ c x a, Triple1 m c x a z ∧
    ReindexPred (Ter m i p) (Ter m j s) (Ter m k r) c x a) := by fo_def
  exact ⟨_,by omega,comprehend T (by omega) h⟩

theorem singleton_evaluation_determined {X F : PData A} {e : A} {k l : Nat} {q r : NRel A}
    (h : FamilyLaw m C X F (OneP m C e) (Evaluate m C k q))
    (h' : FamilyLaw m C X F (OneP m C e) (Evaluate m C l r))
    (he : ReadPred m C k q e = ReadPred m C l r e) :
    Evaluate m C k q = Evaluate m C l r := by
  funext c x a b
  apply propext
  constructor
  · intro hb
    have eb : b = e := (h.typed c x a b hb).2.2.2
    subst b
    change ReadPred m C l r e c x a
    rw [← he]
    exact hb
  · intro hb
    have eb : b = e := (h'.typed c x a b hb).2.2.2
    subst b
    change ReadPred m C k q e c x a
    rw [he]
    exact hb

theorem power_reindex (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X X' F F' : PData A} (HX : PshLaw m C X) (HX' : PshLaw m C X') (HF : PshLaw m C F)
    (hX' : FinPRep m X') (hF' : FinPRep m F') {p s : NRel A}
    (hp : NatLaw m C X' X p) (hs : NatLaw m C F' F s)
    (hpRep : FinNRep m p) (hsRep : FinNRep m s) (e : A)
    (q : StageMap m C X F (OneP m C e)) :
    ∃ r : StageMap m C X' F' (OneP m C e),
      ReadPred m C r.k r.map e = ReindexPred p s (ReadPred m C q.k q.map e) ∧
      ∀ r' : StageMap m C X' F' (OneP m C e),
        ReadPred m C r'.k r'.map e = ReindexPred p s (ReadPred m C q.k q.map e) → StageEq r r' := by
  have hR := readSingleton_law (evaluate_law T finite L HX q.lower q.laws)
  have hrep := readSingleton_rep T finite (evaluate_rep (C := C) T finite q.lower q.finiteRep) e
  obtain ⟨k,hk,r,hr,hrr,he,_⟩ := graded_power T finite L HX' hX' hF'
    (reindex_pred_law HX HF hp hs hR) (reindex_pred_rep T finite hpRep hsRep hrep) e
  refine ⟨⟨k,hk,r,hr,hrr⟩,he,?_⟩
  intro r' hr'
  apply (stageEq_iff T finite L HX' _ r').mpr
  exact singleton_evaluation_determined (evaluate_law T finite L HX' hk hr)
    (evaluate_law T finite L HX' r'.lower r'.laws) (he.trans hr'.symm)

-- For dependent products f is fixed. The parameters are arrows in the
-- ordinary slice categories over B and over F.
def ReindexDep (p t : NRel A) (R : R4 A) : R4 A :=
  fun c x a y => ∃ z b, p c x z ∧ R c z a b ∧ t c b y

theorem reindex_dep_law {X X' F D D' : PData A} (HX : PshLaw m C X) (HD : PshLaw m C D)
    {p t : NRel A} {R : R4 A} (hp : NatLaw m C X' X p) (ht : NatLaw m C D D' t)
    (hR : FamilyLaw m C X F D R) : FamilyLaw m C X' F D' (ReindexDep p t R) := by
  constructor
  · rintro c x a y ⟨z,b,hz,hr,hb⟩
    exact ⟨(hp.typed c x z hz).1,(hR.typed c z a b hr).2.1,(ht.typed c b y hb).2⟩
  · rintro c d u x a y x' a' y' hu ⟨z,b,hz,hr,hb⟩ hx ha hy
    obtain ⟨z',hz',_⟩ := HX.total c d u z hu (hp.typed d x z hz).2
    obtain ⟨b',hb',_⟩ := HD.total c d u b hu (ht.typed d b y hb).1
    exact ⟨z',b',hp.natural c d u x x' z z' hu hx hz hz',
      hR.stable c d u z a b z' a' b' hu hr hz' ha hb',
      ht.natural c d u b b' y y' hu hb' hb hy⟩

theorem reindex_dep_guard {X X' F D D' : PData A} {p t q q' f g g' : NRel A}
    {R : R4 A} (hp : NatLaw m C X' X p) (ht : NatLaw m C D D' t)
    (hR : FamilyLaw m C X F D R) (hguard : DepFamily q f g R)
    (hpbase : CompN p q = q') (htbase : CompN t g' = g) :
    DepFamily q' f g' (ReindexDep p t R) := by
  constructor
  · rintro c x a y ⟨z,b,hz,hr,hb⟩
    obtain ⟨⟨base,hq,hf⟩,hg⟩ := hguard.1 c z a b hr
    have h : CompN t g' c b a := htbase.symm ▸ hg
    obtain ⟨y',hy',hg'⟩ := h
    exact ⟨⟨base,hpbase ▸ ⟨z,hz,hq⟩,hf⟩,nat_unique ht hy' hb ▸ hg'⟩
  · intro c x a base hq' hf
    have h : CompN p q c x base := hpbase.symm ▸ hq'
    obtain ⟨z,hz,hq⟩ := h
    obtain ⟨b,hb,hbu⟩ := hguard.2 c z a base hq hf
    obtain ⟨y,hy,_⟩ := ht.total c b (hR.typed c z a b hb).2.2
    refine ⟨y,⟨z,b,hz,hb,hy⟩,?_⟩
    rintro y' ⟨z',b',hz',hb',hy'⟩
    have ez := nat_unique hp hz' hz
    subst z'
    have eb := hbu b' hb'
    subst b'
    exact nat_unique ht hy' hy

theorem reindex_dep_rep (T : Theory m) (finite : FirstFiniteSets m)
    {p t : NRel A} {R : R4 A} (hp : FinNRep m p) (ht : FinNRep m t) (hR : FinRRep m R) :
    FinRRep m (ReindexDep p t R) := by
  obtain ⟨i,hi,hp⟩ := hp
  obtain ⟨j,hj,ht⟩ := ht
  obtain ⟨k,hk,r,hr⟩ := hR
  obtain ⟨p,rfl⟩ := nread finite hp
  obtain ⟨t,rfl⟩ := nread finite ht
  rw [← quad_read_eq finite hr]
  have h : DefAt m (max (max i j) k+1) (fun z => ∃ c x a b, Quad1 m c x a b z ∧
    ReindexDep (Ter m i p) (Ter m j t) (Quad m k r) c x a b) := by fo_def
  exact ⟨_,by omega,comprehend T (by omega) h⟩

theorem dependent_reindex (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X X' B F D D' : PData A} (HX : PshLaw m C X) (HX' : PshLaw m C X')
    (HB : PshLaw m C B) (HD : PshLaw m C D)
    (hX' : FinPRep m X') (hF : FinPRep m F) (hD' : FinPRep m D')
    {p t q q' f g g' : NRel A} (hp : NatLaw m C X' X p) (ht : NatLaw m C D D' t)
    (hq' : NatLaw m C X' B q') (hf : NatLaw m C F B f)
    (hpRep : FinNRep m p) (htRep : FinNRep m t) (hqRep : FinNRep m q')
    (hpbase : CompN p q = q') (htbase : CompN t g' = g)
    (s : DepStageMap m C X B F D f g q) :
    ∃ r : DepStageMap m C X' B F D' f g' q',
      DepEval m C r.k r.map = ReindexDep p t (DepEval m C s.k s.map) ∧
      ∀ r' : DepStageMap m C X' B F D' f g' q',
        DepEval m C r'.k r'.map = ReindexDep p t (DepEval m C s.k s.map) → DepStageEq r r' := by
  have hR := dep_evaluate_law T finite L HX HB s.lower s.law
  have hguard := dep_evaluate_guard L HB hf s.law s.base
  obtain ⟨k,hk,r,hr,hrep,hbase,he⟩ := graded_dependent T finite L HX' HB hX' hF hD'
    hq' hqRep (reindex_dep_law HX HD hp ht hR) (reindex_dep_guard hp ht hR hguard hpbase htbase)
    (reindex_dep_rep T finite hpRep htRep (dep_evaluate_rep (C := C) T finite s.lower s.rep))
  refine ⟨⟨k,hk,r,hr,hrep,hbase⟩,he,?_⟩
  intro r' hr'
  exact (depStageEq_iff T finite L HX' HB _ r').mpr (he.trans hr'.symm)

-- These equations are literal relational composition; in particular no
-- appeal to choice of representatives is required for functoriality.
theorem reindex_family_comp (p p' s s' t t' : NRel A) (R : R4 A) :
    ReindexFamily p' s' t' (ReindexFamily p s t R) =
    ReindexFamily (CompN p' p) (CompN s' s) (CompN t t') R := by
  funext c x a b
  apply propext
  simp only [ReindexFamily, PrecomposeFamily, TransferFamily, CompN]
  constructor
  · rintro ⟨x',hx',a',b',ha',⟨y,hy,z,w,hz,hr,hw⟩,hb'⟩
    exact ⟨y,⟨x',hx',hy⟩,z,w,⟨a',ha',hz⟩,hr,b',hw,hb'⟩
  · rintro ⟨y,⟨x',hx',hy⟩,z,w,⟨a',ha',hz⟩,hr,b',hw,hb'⟩
    exact ⟨x',hx',a',b',ha',⟨y,hy,z,w,hz,hr,hw⟩,hb'⟩

theorem reindex_pred_comp (p p' s s' R : NRel A) :
    ReindexPred p' s' (ReindexPred p s R) = ReindexPred (CompN p' p) (CompN s' s) R := by
  funext c x a
  apply propext
  simp only [ReindexPred,CompN]
  constructor
  · rintro ⟨y,b,hy,hb,z,d,hz,hd,hr⟩
    exact ⟨z,d,⟨y,hy,hz⟩,⟨b,hb,hd⟩,hr⟩
  · rintro ⟨z,d,⟨y,hy,hz⟩,⟨b,hb,hd⟩,hr⟩
    exact ⟨y,b,hy,hb,z,d,hz,hd,hr⟩

theorem reindex_dep_comp (p p' t t' : NRel A) (R : R4 A) :
    ReindexDep p' t' (ReindexDep p t R) = ReindexDep (CompN p' p) (CompN t t') R := by
  funext c x a b
  apply propext
  simp only [ReindexDep,CompN]
  constructor
  · rintro ⟨y,w,hy,⟨z,v,hz,hr,hv⟩,hw⟩
    exact ⟨z,v,⟨y,hy,hz⟩,hr,w,hv,hw⟩
  · rintro ⟨z,v,⟨y,hy,hz⟩,hr,w,hv,hw⟩
    exact ⟨y,w,hy,⟨z,v,hz,hr,hv⟩,hw⟩

theorem reindex_family_id {X F G : PData A} {R : R4 A} (hR : FamilyLaw m C X F G R) :
    ReindexFamily (IdN X) (IdN F) (IdN G) R = R := by
  funext c x a b
  apply propext
  constructor
  · rintro ⟨y,⟨_,rfl⟩,z,w,⟨_,rfl⟩,hr,_,rfl⟩
    exact hr
  · intro hr
    obtain ⟨hx,ha,hb⟩ := hR.typed c x a b hr
    exact ⟨x,⟨hx,rfl⟩,a,b,⟨ha,rfl⟩,hr,hb,rfl⟩

theorem reindex_pred_id {X F : PData A} {R : NRel A} (hR : PredFamily m C X F R) :
    ReindexPred (IdN X) (IdN F) R = R := by
  funext c x a
  apply propext
  constructor
  · rintro ⟨y,b,⟨_,rfl⟩,⟨_,rfl⟩,hr⟩
    exact hr
  · intro hr
    exact ⟨x,a,⟨(hR.1 c x a hr).1,rfl⟩,⟨(hR.1 c x a hr).2,rfl⟩,hr⟩

theorem reindex_dep_id {X F D : PData A} {R : R4 A} (hR : FamilyLaw m C X F D R) :
    ReindexDep (IdN X) (IdN D) R = R := by
  funext c x a b
  apply propext
  constructor
  · rintro ⟨z,y,⟨_,rfl⟩,hr,_,rfl⟩
    exact hr
  · intro hr
    exact ⟨x,b,⟨(hR.typed c x a b hr).1,rfl⟩,hr,(hR.typed c x a b hr).2.2,rfl⟩

end MLEST.MRPPT
