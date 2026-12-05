import MLEST.MRPPT.GradedSections

namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

/-- Reification of the entire varying assignment, rather than comprehension
of an arbitrary externally given family of sections. -/
theorem classify_rep (T : Theory m) (finite : FirstFiniteSets m)
    {X F G : PData A} {R : R4 A} {k : Nat} (hk : 2 ≤ k)
    (hx : PRep m k X) (hf : PRep m k F) (hg : PRep m k G)
    (hr : ∃ r, ExactQuad m k r R) :
    NRep m (k+3) (Classify m C X F G R (k+1)) := by
  obtain ⟨a,b,rfl⟩ := pread finite hx
  obtain ⟨cc,dd,rfl⟩ := pread finite hf
  obtain ⟨e,f,rfl⟩ := pread finite hg
  obtain ⟨r,hr⟩ := hr
  rw [← quad_read_eq finite hr]
  exact comprehend T (by omega) (by
    change DefAt m (k+3) (fun p => ∃ c x s, Triple1 m c x s p ∧
      Classify m C (readP m k a b) (readP m k cc dd) (readP m k e f) (Quad m k r) (k+1) c x s)
    fo_def)

/-- Finite representation of a relation on a threefold fiber product. -/
def FinRRep (m : Membership A) (R : R4 A) : Prop :=
  ∃ k, 2 ≤ k ∧ ∃ r, ExactQuad m k r R

theorem r_raise (T : Theory m) {i j : Nat} (hi : 2 ≤ i) (hij : i ≤ j)
    {R : R4 A} (h : ∃ p, ExactQuad m i p R) : ∃ p, ExactQuad m j p R := by
  rcases eq_or_lt_of_le hij with rfl|hlt
  · exact h
  · obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq,_⟩ := raise_exists T (by omega : 1 ≤ i) hlt p
    exact ⟨q,fun x => (hq x).trans (hp x)⟩

theorem evaluate_rep (T : Theory m) (finite : FirstFiniteSets m) {k : Nat} (hk : 2 ≤ k)
    {q : NRel A} (hq : FinNRep m q) : FinRRep m (Evaluate m C k q) := by
  obtain ⟨l,hl,hq⟩ := hq
  obtain ⟨r,rfl⟩ := nread finite hq
  refine ⟨max (k+1) l + 1,by omega,?_⟩
  exact comprehend T (by omega) (by
    change DefAt m (max (k+1) l + 1) (fun p => ∃ c x a b, Quad1 m c x a b p ∧ Evaluate m C k (Ter m l r) c x a b)
    fo_def)

theorem evaluate_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) {k : Nat} (hk : 2 ≤ k)
    {q : NRel A} (hq : NatLaw m C X (Stage m C F G k) q) :
    FamilyLaw m C X F G (Evaluate m C k q) := by
  constructor
  · rintro c x a b ⟨s,i,hq',hi,hr⟩
    have hf := (hq.typed c x s hq').2
    exact ⟨(hq.typed c x s hq').1,(stage_section L finite hf).typed c i a b hr |>.2⟩
  · rintro c d u x a b x' a' b' hu ⟨s,i,hq',hi,hr⟩ hxx' haa' hbb'
    have hf := (hq.typed d x s hq').2
    obtain ⟨t,ht,_⟩ := (stage_law T finite L F G hk).total c d u s hu hf
    have hq'' := hq.natural c d u x x' s t hu hxx' hq' ht
    obtain ⟨j,hj,hj'⟩ := ident_exists L (hom_objs L hu).1
    have hs := (stage_section L finite hf).stable d c i u u a b a' b' hu (co_leftId L hu hi) hr haa' hbb'
    obtain ⟨c',d',hu',_,_,he⟩ := ht
    obtain ⟨ec,ed⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    exact ⟨t,j,hq'',hj,(quad_read finite he c j a' b').mpr ⟨hj',u,co_rightId L hu hj,hs⟩⟩

/-- Transition equality is equality of decoded actions, not of arbitrary
objects at different levels. It expands to a first-order pointwise iff. -/
theorem transition_rep (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hf : PRep m k F) (hg : PRep m k G) :
    NRep m (l+2) (Transition m C F G k l) := by
  obtain ⟨a,b,rfl⟩ := pread finite hf
  obtain ⟨c,d,rfl⟩ := pread finite hg
  let F := readP m k a b
  let G := readP m k c d
  let R : NRel A := fun c s t => StageFib m C F G k c s ∧ StageFib m C F G l c t ∧
    ∀ z v x y, Quad m (k+1) s z v x y ↔ Quad m (l+1) t z v x y
  have he : Transition m C F G k l=R := by
    funext c s t; apply propext
    unfold Transition R
    constructor
    · rintro ⟨hs,ht,eq⟩; exact ⟨hs,ht,fun z v x y => by rw [eq]⟩
    · rintro ⟨hs,ht,eq⟩
      exact ⟨hs,ht,by funext z v x y; exact propext (eq z v x y)⟩
  change NRep m (l+2) (Transition m C F G k l)
  rw [he]
  exact comprehend T (by omega) (by
    change DefAt m (l+2) (fun p => ∃ c s t, Triple1 m c s t p ∧ R c s t)
    fo_def)

theorem transition_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {F G : PData A} {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) :
    NatLaw m C (Stage m C F G k) (Stage m C F G l) (Transition m C F G k l) := by
  constructor
  · rintro c s t ⟨hs,ht,_⟩; exact ⟨hs,ht⟩
  · intro c s hs; exact stage_raise T finite hk hkl hs
  · rintro c d u s s' t t' hu ⟨a,b,hu',_,hs',he⟩ ⟨hs,ht,eq⟩ ⟨a',b',hu'',_,ht',he'⟩
    obtain ⟨rfl,rfl⟩ := hom_ends L hu' hu
    obtain ⟨rfl,rfl⟩ := hom_ends L hu'' hu
    refine ⟨hs',ht',?_⟩
    rw [quad_read_eq finite he,quad_read_eq finite he',eq]

theorem transition_id (T : Theory m) {F G : PData A} {k : Nat} (hk : 2 ≤ k) :
    Transition m C F G k k=IdN (Stage m C F G k) := by
  funext c s t; apply propext
  constructor
  · rintro ⟨hs,ht,he⟩
    have hs' := stage_exact hs
    rw [he] at hs'
    exact ⟨hs,(quad_unique T (by omega) hs' (stage_exact ht)).symm⟩
  · rintro ⟨hs,rfl⟩; exact ⟨hs,hs,rfl⟩

theorem transition_comp (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k l p : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hlp : l ≤ p) :
    CompN (Transition m C F G k l) (Transition m C F G l p)=Transition m C F G k p := by
  funext c s r; apply propext
  constructor
  · rintro ⟨t,⟨hs,ht,eq⟩,⟨_,hr,eq'⟩⟩; exact ⟨hs,hr,eq.trans eq'⟩
  · rintro ⟨hs,hr,eq⟩
    obtain ⟨t,ht,_⟩ := stage_raise T finite hk hkl hs
    exact ⟨t,ht,⟨ht.2.1,hr,ht.2.2.symm.trans eq⟩⟩

theorem transition_mono (T : Theory m) {F G : PData A} {k l : Nat} (hk : 2 ≤ k)
    {c s t r : A} (h : Transition m C F G k l c s r) (h' : Transition m C F G k l c t r) : s=t := by
  have he := h.2.2.trans h'.2.2.symm
  have hs := stage_exact h.1
  rw [he] at hs
  exact quad_unique T (by omega) hs (stage_exact h'.1)

theorem evaluate_transition (T : Theory m) (finite : FirstFiniteSets m)
    {X F G : PData A} {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l)
    {q : NRel A} (hq : NatLaw m C X (Stage m C F G k) q) :
    Evaluate m C l (CompN q (Transition m C F G k l))=Evaluate m C k q := by
  funext c x a b; apply propext
  constructor
  · rintro ⟨t,i,⟨s,hqs,_,_,he⟩,hi,h⟩
    exact ⟨s,i,hqs,hi,by rw [he]; exact h⟩
  · rintro ⟨s,i,hqs,hi,h⟩
    obtain ⟨t,ht,_⟩ := stage_raise T finite hk hkl (hq.typed c x s hqs).2
    exact ⟨t,i,⟨s,hqs,ht⟩,hi,by rw [← ht.2.2]; exact h⟩

/-- The common-stage criterion for the directed colimit. -/
theorem common_stage_iff (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X) {k l : Nat} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {q r : NRel A} (hq : NatLaw m C X (Stage m C F G k) q)
    (hr : NatLaw m C X (Stage m C F G l) r) :
    Evaluate m C k q=Evaluate m C l r ↔
    ∃ p, k≤p ∧ l≤p ∧ CompN q (Transition m C F G k p)=CompN r (Transition m C F G l p) := by
  constructor
  · intro he
    let p := max k l
    have hkp : k≤p := le_max_left _ _
    have hlp : l≤p := le_max_right _ _
    have hp : 2≤p := le_trans hk hkp
    refine ⟨p,hkp,hlp,?_⟩
    apply evaluation_determines T finite L HX hp
    · exact compN_law L HX (stage_law T finite L F G hk) (stage_law T finite L F G hp) hq
        (transition_law T finite L hk hkp)
    · exact compN_law L HX (stage_law T finite L F G hl) (stage_law T finite L F G hp) hr
        (transition_law T finite L hl hlp)
    · rw [evaluate_transition T finite hk hkp hq,evaluate_transition T finite hl hlp hr,he]
  · rintro ⟨p,hkp,hlp,he⟩
    rw [← evaluate_transition T finite hk hkp hq,he,evaluate_transition T finite hl hlp hr]

/-- Surjectivity of the graded correspondence, with finite representation
of the classifier and uniqueness even among external transformations at
the chosen stage. No extra slice-admissibility assumption is made. -/
theorem graded_classification (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F G : PData A} (HX : PshLaw m C X)
    (hX : FinPRep m X) (hF : FinPRep m F) (hG : FinPRep m G)
    {R : R4 A} (HR : FamilyLaw m C X F G R) (hR : FinRRep m R) :
    ∃ k, 2≤k ∧ ∃ q, NatLaw m C X (Stage m C F G k) q ∧ FinNRep m q ∧
      Evaluate m C k q=R ∧ ∀ r, NatLaw m C X (Stage m C F G k) r → Evaluate m C k r=R → r=q := by
  obtain ⟨i,hi,hx⟩ := hX
  obtain ⟨j,hj,hf⟩ := hF
  obtain ⟨l,hl,hg⟩ := hG
  obtain ⟨r,hr,hR'⟩ := hR
  let n := max (max i j) (max l r)
  have hin : i≤n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hjn : j≤n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hln : l≤n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrn : r≤n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn : 2≤n := le_trans hi hin
  have hx' := p_raise T hi hin hx
  have hf' := p_raise T hj hjn hf
  have hg' := p_raise T hl hln hg
  have hR'' := r_raise T hr hrn hR'
  let q := Classify m C X F G R (n+1)
  have hq : NatLaw m C X (Stage m C F G (n+1)) q := classify_law T finite L HX HR hn hx' hR''
  have he := evaluate_classify finite L HX HR hq
  refine ⟨n+1,by omega,q,hq,⟨n+3,by omega,classify_rep T finite hn hx' hf' hg' hR''⟩,he,?_⟩
  intro r hrr her
  exact evaluation_determines T finite L HX (by omega) hrr hq (her.trans he.symm)

end MLEST.MRPPT
