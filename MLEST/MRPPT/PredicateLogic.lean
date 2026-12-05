import MLEST.MRPPT.Applications

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

structure PredLaw (m : Membership A) (C : CatFields A) (F : PData A)
    (S : Pred A) : Prop where
  typed : ∀ c x, S c x → F.fib c x
  stable : StablePred m C F S

def PredLe (S T : Pred A) : Prop := ∀ c x, S c x → T c x

def PullPred (t : NRel A) (S : Pred A) : Pred A :=
  fun c x => ∃ y, t c x y ∧ S c y

def ExistsPred (t : NRel A) (S : Pred A) : Pred A :=
  fun c y => ∃ x, t c x y ∧ S c x

def ForallPred (m : Membership A) (C : CatFields A) (G : PData A)
    (t : NRel A) (S : Pred A) : Pred A :=
  fun c y => G.fib c y ∧ ∀ d u z x, Hom m C d c u →
    G.act u y z → t d x z → S d x

def ImpPred (m : Membership A) (C : CatFields A) (F : PData A)
    (S T : Pred A) : Pred A :=
  fun c x => F.fib c x ∧ ∀ d u y, Hom m C d c u →
    F.act u x y → S d y → T d y

theorem pullPred_law (L : CatLaws m C) {F G : PData A} (HG : PshLaw m C G)
    {t : NRel A} (ht : NatLaw m C F G t) {S : Pred A} (hS : PredLaw m C G S) :
    PredLaw m C F (PullPred t S) := by
  constructor
  · rintro c x ⟨y, htxy, _⟩
    exact (ht.typed c x y htxy).1
  · rintro c d u x x' hu hx ⟨y, htxy, hy⟩
    obtain ⟨y', hy', _⟩ := HG.total c d u y hu (ht.typed d x y htxy).2
    exact ⟨y', ht.natural c d u x x' y y' hu hx htxy hy', hS.stable c d u y y' hu hy' hy⟩

theorem existsPred_law {F G : PData A} (HF : PshLaw m C F)
    {t : NRel A} (ht : NatLaw m C F G t) {S : Pred A} (hS : PredLaw m C F S) :
    PredLaw m C G (ExistsPred t S) := by
  constructor
  · rintro c y ⟨x, htxy, _⟩
    exact (ht.typed c x y htxy).2
  · rintro c d u y y' hu hy ⟨x, htxy, hx⟩
    obtain ⟨x', hx', _⟩ := HF.total c d u x hu (ht.typed d x y htxy).1
    exact ⟨x', ht.natural c d u x x' y y' hu hx' htxy hy, hS.stable c d u x x' hu hx' hx⟩

theorem forallPred_law (L : CatLaws m C) {G : PData A} (HG : PshLaw m C G)
    (t : NRel A) (S : Pred A) : PredLaw m C G (ForallPred m C G t S) := by
  constructor
  · intro c y h
    exact h.1
  · rintro c d u y y' hu hy ⟨_, hall⟩
    refine ⟨(act_output L HG hu hy).2, ?_⟩
    intro z v r x hv hr ht
    obtain ⟨w, hw, hHom⟩ := co_exists L hv hu
    exact hall z w r x hHom (HG.comp u v w y y' r hw hy hr) ht

theorem impPred_law (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F)
    (S T : Pred A) : PredLaw m C F (ImpPred m C F S T) := by
  constructor
  · intro c x h
    exact h.1
  · rintro c d u x x' hu hx ⟨_, himp⟩
    refine ⟨(act_output L HF hu hx).2, ?_⟩
    intro z v y hv hy hS
    obtain ⟨w, hw, hHom⟩ := co_exists L hv hu
    exact himp z w y hHom (HF.comp u v w x x' y hw hx hy) hS

theorem existsPred_adjunction {F G : PData A} {t : NRel A}
    (ht : NatLaw m C F G t) {S T : Pred A} (hS : PredLaw m C F S) :
    PredLe (ExistsPred t S) T ↔ PredLe S (PullPred t T) := by
  constructor
  · intro h c x hx
    obtain ⟨y, hy, _⟩ := ht.total c x (hS.typed c x hx)
    exact ⟨y, hy, h c y ⟨x, hy, hx⟩⟩
  · rintro h c y ⟨x, htxy, hx⟩
    obtain ⟨z, htxz, hz⟩ := h c x hx
    exact (nat_unique ht htxz htxy) ▸ hz

theorem forallPred_adjunction (L : CatLaws m C) {F G : PData A} (HG : PshLaw m C G)
    {t : NRel A} (ht : NatLaw m C F G t) {S T : Pred A} (hT : PredLaw m C G T) :
    PredLe (PullPred t T) S ↔ PredLe T (ForallPred m C G t S) := by
  constructor
  · intro h c y hy
    exact ⟨hT.typed c y hy, fun d u z x hu hz hx =>
      h d x ⟨z, hx, hT.stable d c u y z hu hz hy⟩⟩
  · rintro h c x ⟨y, hxy, hy⟩
    obtain ⟨i, hi, hi'⟩ := ident_exists L (HG.typedFib c y (ht.typed c x y hxy).2)
    exact (h c y hy).2 c i y x hi' (HG.ident c i y hi (ht.typed c x y hxy).2) hxy

theorem impPred_adjunction (L : CatLaws m C) {F : PData A} (HF : PshLaw m C F)
    {R S T : Pred A} (hR : PredLaw m C F R) :
    PredLe (fun c x => R c x ∧ S c x) T ↔ PredLe R (ImpPred m C F S T) := by
  constructor
  · intro h c x hx
    exact ⟨hR.typed c x hx, fun d u y hu hy hS =>
      h d y ⟨hR.stable d c u x y hu hy hx, hS⟩⟩
  · rintro h c x ⟨hx, hS⟩
    obtain ⟨i, hi, hi'⟩ := ident_exists L (HF.typedFib c x (hR.typed c x hx))
    exact (h c x hx).2 c i x hi' (HF.ident c i x hi (hR.typed c x hx)) hS

theorem existsPred_frobenius {F G : PData A} {t : NRel A}
    (ht : NatLaw m C F G t) (S T : Pred A) :
    ExistsPred t (fun c x => S c x ∧ PullPred t T c x) =
      fun c y => ExistsPred t S c y ∧ T c y := by
  funext c y
  apply propext
  constructor
  · rintro ⟨x, htxy, hx, z, htxz, hz⟩
    exact ⟨⟨x, htxy, hx⟩, (nat_unique ht htxz htxy) ▸ hz⟩
  · rintro ⟨⟨x, htxy, hx⟩, hy⟩
    exact ⟨x, htxy, hx, y, htxy, hy⟩

def PredRep (m : Membership A) (k : Nat) (S : Pred A) : Prop :=
  ∃ p, ExactBin m k p S

def FinPredRep (m : Membership A) (S : Pred A) : Prop :=
  ∃ k, 2 ≤ k ∧ PredRep m k S

theorem pred_read (finite : FirstFiniteSets m) {k : Nat} {S : Pred A}
    (h : PredRep m k S) : ∃ p, S = Bin m k p := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  funext c x
  exact propext (bin_read finite hp c x).symm

theorem predicate_image_preimage_rep (T : Theory m) (finite : FirstFiniteSets m)
    {t : NRel A} {S : Pred A} {i j : Nat} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (ht : NRep m i t) (hS : PredRep m j S) :
    PredRep m (max i j + 1) (PullPred t S) ∧
    PredRep m (max i j + 1) (ExistsPred t S) := by
  obtain ⟨p, rfl⟩ := nread finite ht
  obtain ⟨q, rfl⟩ := pred_read finite hS
  constructor
  · apply comprehend T (by omega)
    change DefAt m (max i j + 1) (fun z => ∃ c x,
      Pair1 m c x z ∧ PullPred (Ter m i p) (Bin m j q) c x)
    fo_def
  · apply comprehend T (by omega)
    change DefAt m (max i j + 1) (fun z => ∃ c x,
      Pair1 m c x z ∧ ExistsPred (Ter m i p) (Bin m j q) c x)
    fo_def

theorem forallPred_rep (T : Theory m) (finite : FirstFiniteSets m)
    {G : PData A} {t : NRel A} {S : Pred A} {k : Nat} (hk : 2 ≤ k)
    (hG : PRep m k G) (ht : NRep m k t) (hS : PredRep m k S) :
    PredRep m (k + 1) (ForallPred m C G t S) := by
  obtain ⟨p, q, rfl⟩ := pread finite hG
  obtain ⟨r, rfl⟩ := nread finite ht
  obtain ⟨s, rfl⟩ := pred_read finite hS
  apply comprehend T (by omega)
  change DefAt m (k + 1) (fun z => ∃ c x, Pair1 m c x z ∧
    ForallPred m C (readP m k p q) (Ter m k r) (Bin m k s) c x)
  fo_def

theorem impPred_rep (T : Theory m) (finite : FirstFiniteSets m)
    {F : PData A} {S U : Pred A} {k : Nat} (hk : 2 ≤ k)
    (hF : PRep m k F) (hS : PredRep m k S) (hU : PredRep m k U) :
    PredRep m (k + 1) (ImpPred m C F S U) := by
  obtain ⟨p, q, rfl⟩ := pread finite hF
  obtain ⟨r, rfl⟩ := pred_read finite hS
  obtain ⟨s, rfl⟩ := pred_read finite hU
  apply comprehend T (by omega)
  change DefAt m (k + 1) (fun z => ∃ c x, Pair1 m c x z ∧
    ImpPred m C (readP m k p q) (Bin m k r) (Bin m k s) c x)
  fo_def

theorem subP_rep (T : Theory m) (finite : FirstFiniteSets m)
    {F : PData A} {S : Pred A} {i j : Nat} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hF : PRep m i F) (hS : PredRep m j S) :
    PRep m (max i j + 1) (SubP m C F S) := by
  obtain ⟨p, q, rfl⟩ := pread finite hF
  obtain ⟨r, rfl⟩ := pred_read finite hS
  let P := SubP m C (readP m i p q) (Bin m j r)
  have hf : DefAt m (max i j + 1) (fun z => ∃ c x, Pair1 m c x z ∧ P.fib c x) := by fo_def
  have ha : DefAt m (max i j + 1) (fun z => ∃ u x y, Triple1 m u x y z ∧ P.act u x y) := by fo_def
  obtain ⟨a, ha'⟩ := comprehend T (by omega) hf
  obtain ⟨b, hb'⟩ := comprehend T (by omega) ha
  exact ⟨a, b, ha', hb'⟩

end MLEST.MRPPT
