import MLEST.MRPPT.ExponentialColimit
import MLEST.MRPPT.Subobjects
import MLEST.MRPPT.SliceFamilies

namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

def PrecomposeFamily (p : NRel A) (R : R4 A) : R4 A :=
  fun c x a b => ∃ y, p c x y ∧ R c y a b

theorem evaluate_precomposition (k : Nat) (p q : NRel A) :
    Evaluate m C k (CompN p q) = PrecomposeFamily p (Evaluate m C k q) := by
  funext c x a b
  apply propext
  exact ⟨fun ⟨s, i, ⟨y, hp, hq⟩, hi, hR⟩ => ⟨y, hp, s, i, hq, hi, hR⟩,
    fun ⟨y, hp, s, i, hq, hi, hR⟩ => ⟨s, i, ⟨y, hp, hq⟩, hi, hR⟩⟩

theorem eval_substitution (k : Nat) (p q : NRel A) (e : A) :
    ReadPred m C k (CompN p q) e = fun c x a => ∃ y, p c x y ∧ ReadPred m C k q e c y a := by
  funext c x a
  change Evaluate m C k (CompN p q) c x a e = _
  rw [evaluate_precomposition]
  rfl

theorem dep_eval_substitution (k : Nat) (p q : NRel A) :
    DepEval m C k (CompN p q) = PrecomposeFamily p (DepEval m C k q) := by
  have he : SecondN m (CompN p q) = CompN p (SecondN m q) := by
    funext c x s
    apply propext
    exact ⟨fun ⟨a, b, ⟨y, hp, hq⟩, hpair⟩ => ⟨y, hp, a, b, hq, hpair⟩,
      fun ⟨y, hp, a, b, hq, hpair⟩ => ⟨a, b, ⟨y, hp, hq⟩, hpair⟩⟩
  change Evaluate m C k (SecondN m (CompN p q)) =
    PrecomposeFamily p (Evaluate m C k (SecondN m q))
  rw [he, evaluate_precomposition]

theorem dep_base_substitution (p q : NRel A) :
    DepBase m (CompN p q) = CompN p (DepBase m q) := by
  funext c x b
  apply propext
  exact ⟨fun ⟨a, s, ⟨y, hp, hq⟩, hpair⟩ => ⟨y, hp, a, s, hq, hpair⟩,
    fun ⟨y, hp, a, s, hq, hpair⟩ => ⟨a, s, ⟨y, hp, hq⟩, hpair⟩⟩

def TransferFamily (s t : NRel A) (R : R4 A) : R4 A :=
  fun c x a' b' => ∃ a b, s c a' a ∧ R c x a b ∧ t c b b'

theorem transfer_family_law {X F F' G G' : PData A}
    (HF : PshLaw m C F) (HG : PshLaw m C G)
    {s t : NRel A} {R : R4 A}
    (hs : NatLaw m C F' F s) (ht : NatLaw m C G G' t)
    (hR : FamilyLaw m C X F G R) :
    FamilyLaw m C X F' G' (TransferFamily s t R) := by
  constructor
  · rintro c x a' b' ⟨a, b, ha, hr, hb⟩
    exact ⟨(hR.typed c x a b hr).1, (hs.typed c a' a ha).1, (ht.typed c b b' hb).2⟩
  · rintro c d u x a' b' x' a'' b'' hu ⟨a, b, hsa, hr, htb⟩ hx ha hb
    obtain ⟨a₀, ha₀, _⟩ := HF.total c d u a hu (hs.typed d a' a hsa).2
    obtain ⟨b₀, hb₀, _⟩ := HG.total c d u b hu (ht.typed d b b' htb).1
    exact ⟨a₀, b₀, hs.natural c d u a' a'' a a₀ hu ha hsa ha₀,
      hR.stable c d u x a b x' a₀ b₀ hu hr hx ha₀ hb₀,
      ht.natural c d u b b₀ b' b'' hu hb₀ htb hb⟩

theorem transfer_family_total {X F F' G G' : PData A} {s t : NRel A} {R : R4 A}
    (hs : NatLaw m C F' F s) (ht : NatLaw m C G G' t)
    (hR : FamilyLaw m C X F G R) (hTotal : TotalFamily X F R) :
    TotalFamily X F' (TransferFamily s t R) := by
  intro c x a' hx ha'
  obtain ⟨a, ha, _⟩ := hs.total c a' ha'
  obtain ⟨b, hb, hbu⟩ := hTotal c x a hx (hs.typed c a' a ha).2
  obtain ⟨b', hb', _⟩ := ht.total c b (hR.typed c x a b hb).2.2
  refine ⟨b', ⟨a, b, ha, hb, hb'⟩, ?_⟩
  rintro b'' ⟨a₀, b₀, ha₀, hb₀, hb₀'⟩
  have ea := nat_unique hs ha₀ ha
  subst a₀
  have eb := hbu b₀ hb₀
  subst b₀
  exact nat_unique ht hb₀' hb'

theorem transfer_family_rep (T : Theory m) (finite : FirstFiniteSets m)
    {s t : NRel A} {R : R4 A} (hs : FinNRep m s) (ht : FinNRep m t) (hR : FinRRep m R) :
    FinRRep m (TransferFamily s t R) := by
  obtain ⟨i, hi, hs⟩ := hs
  obtain ⟨j, hj, ht⟩ := ht
  obtain ⟨k, hk, r, hr⟩ := hR
  obtain ⟨p, rfl⟩ := nread finite hs
  obtain ⟨q, rfl⟩ := nread finite ht
  rw [← quad_read_eq finite hr]
  have h : DefAt m (max (max i j) k + 1) (fun z => ∃ c x a b, Quad1 m c x a b z ∧
    TransferFamily (Ter m i p) (Ter m j q) (Quad m k r) c x a b) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

theorem exp_transfer (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {X F F' G G' : PData A} (HX : PshLaw m C X) (HF : PshLaw m C F) (HG : PshLaw m C G)
    (hX : FinPRep m X) (hF' : FinPRep m F') (hG' : FinPRep m G')
    {s t q : NRel A} (hs : NatLaw m C F' F s) (ht : NatLaw m C G G' t)
    (hsRep : FinNRep m s) (htRep : FinNRep m t)
    {k : Nat} (hk : 2 ≤ k) (hq : NatLaw m C X (ExpP m C F G k) q) (hqRep : FinNRep m q) :
    ∃ l, 2 ≤ l ∧ ∃ r, NatLaw m C X (ExpP m C F' G' l) r ∧ FinNRep m r ∧
      Evaluate m C l r = TransferFamily s t (Evaluate m C k q) := by
  have hq' := forget_nat_target L HX (stage_law T finite L F G hk) (exp_stable L finite k) hq
  have he := evaluate_law T finite L HX hk hq'
  have hr := transfer_family_law HF HG hs ht he
  have hTotal := transfer_family_total hs ht he (exp_evaluate_total L HX hq)
  have hRep := transfer_family_rep T finite hsRep htRep (evaluate_rep (C := C) T finite hk hqRep)
  obtain ⟨l, hl, r, hr', hrRep, e, _⟩ := graded_exponential T finite L HX hX hF' hG'
    (map_of_law T L hr hTotal) (map_of_rep T finite hRep)
  exact ⟨l, hl, r, hr', hrRep, e.trans (family_map finite _)⟩

end MLEST.MRPPT
