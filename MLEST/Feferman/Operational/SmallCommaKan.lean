import MLEST.Feferman.Operational.CommaSmallness

/-! A precise size-based sufficient condition for the graded Kan
existence hypothesis. This interface quantifies over represented comma
diagrams using the existing CoconeAt/ColimitAt predicates, with explicit
smallness of both the object and arrow labels. It is not yet the general
arbitrary-index-category cocompleteness interface. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

-- A common grade bound can be used even when the individual witnesses
-- have different grades below that bound. Raise extensions, not labels.
theorem raise_index_injection (U : GraphModel m) {i t k n : Nat}
    (hk : 2 ≤ k) (hkn : k ≤ n) {I R f : A}
    (F : IndexInjection m i I t R k f) : ∃ g, IndexInjection m i I t R n g := by
  by_cases h : k=n
  · subst n; exact ⟨f,F⟩
  have hlt : k < n := by omega
  obtain ⟨g,G,_⟩ := graph_raise_exists U.core (by omega : 1 ≤ k) hlt f
  have E (x y : A) : Bin m n g x y ↔ Bin m k f x y := by
    constructor
    · rintro ⟨z,hz,hm⟩; exact ⟨z,hz,(G z).mp hm⟩
    · rintro ⟨z,hz,hm⟩; exact ⟨z,hz,(G z).mpr hm⟩
  refine ⟨g,?_,?_,?_⟩
  · intro z hz
    exact F.1 z ((G z).mp hz)
  · intro x hx
    obtain ⟨y,hy,hu⟩ := F.2.1 x hx
    exact ⟨y,(E x y).mpr hy,fun y' hy' => hu y' ((E x y').mp hy')⟩
  · intro x x' y h1 h2
    exact F.2.2 x x' y ((E x y).mp h1) ((E x' y).mp h2)

-- This bounded-witness variant of local smallness has a first-order
-- formulation for each fixed bound, using the existing grade-3 hom code.
def BoundedLocalSmall (m : Membership A) (B : CatFields A) (n t : Nat) (R : A) : Prop :=
  ∀ a b, Ob m B a → Ob m B b → ∃ s k f, HomCollection m B a b s ∧
    2 ≤ k ∧ k ≤ n ∧ IndexInjection m 3 s t R k f

theorem uniform_hom_small_of_bounded (U : GraphModel m) {B : CatFields A} {n t : Nat} {R : A}
    (H : BoundedLocalSmall m B n t R) : UniformHomSmall m B n t R := by
  intro a b ha hb
  obtain ⟨s,k,f,S,hk,hkn,F⟩ := H a b ha hb
  obtain ⟨g,G⟩ := raise_index_injection U hk hkn F
  refine ⟨g,?_,?_,G.2.2⟩
  · intro z hz
    obtain ⟨u,v,hp,hu,hv⟩ := G.1 z hz
    exact ⟨u,v,hp,(S u).mp hu,hv⟩
  · intro u hu
    exact G.2.1 u ((S u).mpr hu)

-- A property of the target, for all represented comma diagrams of
-- small size. Unlike an unconditional ColimitAt hypothesis it is
-- restricted by explicit represented injections of both index sets.
def SmallCommaCocomplete (m : Membership A) (C : CatFields A) (t : Nat) (R : A)
    (base : Nat) : Prop :=
  ∀ (D B : CatFields A) (K F : FunFields A),
    CatLaws m D → CatLaws m B → FunOn m D B K → FunOn m D C F →
    ∀ b, Ob m B b → ∀ O M : A,
      ExactBin m 3 O (CommaIndex m D B K b) →
      ExactBin m 3 M (CommaArrowIndex m D B K b) →
      IndexSmall m 3 O t R → IndexSmall m 3 M t R →
      ∀ r, base ≤ r → ∃ c g, ColimitAt m D B C K F r b c g

-- A common grade for fiber injections is *not* a common grade for
-- unrestricted colimits. Only the former is required to establish
-- size, and the colimits are universal relative to each grade r.
theorem small_comma_colimit_tail (U : GraphModel m) {D B C : CatFields A} {K F : FunFields A}
    (LD : CatLaws m D) (LB : CatLaws m B) (HK : FunOn m D B K) (HF : FunOn m D C F)
    {k t p base : Nat} (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 2 ≤ p)
    {R P : A} (DO : IndexSmall m 2 D.objects t R) (DA : IndexSmall m 2 D.arrows t R)
    (BS : UniformHomSmall m B k t R) (Sq : ReservoirSquare m t R p P)
    (CC : SmallCommaCocomplete m C t R base) :
    ∀ r, base ≤ r → ∀ b, Ob m B b → ∃ c g, ColimitAt m D B C K F r b c g := by
  intro r hr b hb
  obtain ⟨O,OR,OS⟩ := small_comma_objects U HK hk ht hp hb DO BS Sq
  obtain ⟨M,MR,MS⟩ := small_comma_arrows U LD HK hk ht hp hb DA BS Sq
  exact CC D B K F LD LB HK HF b hb O M OR MR OS MS r hr

-- Actual selected stages, comparison arrows, and the complete quotient
-- universal property follow from the explicit directed-Kan endpoint.
-- Keep the endpoint statement separate from the strengthened existence
-- theorem to make the target-cocompleteness hypothesis visible.
def HasSizeBasedLeftKan (m : Membership A) : Prop :=
  ∀ (D B C : CatFields A) (K F : FunFields A),
    CatLaws m D → CatLaws m B → CatLaws m C → FunOn m D B K → FunOn m D C F →
    ∀ k t p base, 2 ≤ k → 2 ≤ t → 2 ≤ p → 2 ≤ base → ∀ R P : A,
      IndexSmall m 2 D.objects t R → IndexSmall m 2 D.arrows t R →
      UniformHomSmall m B k t R → ReservoirSquare m t R p P →
      SmallCommaCocomplete m C t R base →
      ∃ q : Nat → A,
        (∀ r, base ≤ r → ValidSelection m D B C K F r (q r)) ∧
        (∀ r, base ≤ r → ∃ o f e,
          ExactBin m (r+2) o (LanObj m r (q r)) ∧
          ExactBin m (r+2) f (LanArrow m B C r (q r)) ∧
          ExactBin m (r+2) e (LanUnit m B K r (q r)) ∧
          FunGrade m B C (r+2) o f ∧ AlongNat m D B C K F (r+2) o f e) ∧
        (∀ r s, base ≤ r → r ≤ s → ∀ o f,
          ExactBin m (r+2) o (LanObj m r (q r)) →
          ExactBin m (r+2) f (LanArrow m B C r (q r)) →
          ∃ beta, ExactBin m (s+2) beta (Comparison m C s r (q s) (q r)) ∧
            StageNat m B C s (r+2) (s+2) (q s) o f beta) ∧
        ∀ j o h, 2 ≤ j → FunGrade m B C j o h →
          ∃ E : MLESTFeferman.GradedSystem
              (fun i => StageValue m B C (base+i) j (q (base+i)) o h)
              {X : BinaryRel A // RepresentedAlong m D B C K F j o h X},
            (∀ i l hil x, (E.raise i l hil x).1 =
              RaiseRel m C (base+l) (base+i) (q (base+l)) (q (base+i)) x.1) ∧
            (∀ i x, (E.read i x).1 = ReadRel m B C K (base+i) (q (base+i)) x.1) ∧
            Function.Bijective E.desc

theorem has_size_based_left_kan [Nonempty A] (U : GraphModel m) : HasSizeBasedLeftKan m := by
  intro D B C K F LD LB LC HK HF k t p base hk ht hp hb R P DO DA BS Sq CC
  exact has_tail_directed_kan U D B C K F LB LC HK HF base hb
    (small_comma_colimit_tail U LD LB HK HF hk ht hp DO DA BS Sq CC)

-- The same size convention is invariant under reversal of arrows.
theorem opposite_uniform_hom_small {B : CatFields A} {c : A} {k t : Nat} {R : A}
    (BS : UniformHomSmall m B k t R) : UniformHomSmall m (OppFields B c) k t R := by
  intro a b ha hb
  obtain ⟨f,F⟩ := BS b a hb ha
  refine ⟨f,?_,?_,F.2.2⟩
  · intro z hz
    obtain ⟨u,v,hp,hu,hv⟩ := F.1 z hz
    exact ⟨u,v,hp,opposite_hom_iff.mpr hu,hv⟩
  · intro u hu
    exact F.2.1 u (opposite_hom_iff.mp hu)

-- Dual pointwise existence under the same smallness assumptions. The
-- hypothesis concerns small comma colimits in the represented opposite
-- of C (i.e. grade-relative limits in C), not arbitrary ungraded limits.
theorem small_comma_right_colimit_tail (U : GraphModel m) {D B C : CatFields A} {K F : FunFields A}
    {cs cb cc : A} (hs : OppGraph m D cs) (hb' : OppGraph m B cb) (hc : OppGraph m C cc)
    (LD : CatLaws m D) (LB : CatLaws m B) (HK : FunOn m D B K) (HF : FunOn m D C F)
    {k t p base : Nat} (hk : 2 ≤ k) (ht : 2 ≤ t) (hp : 2 ≤ p)
    {R P : A} (DO : IndexSmall m 2 D.objects t R) (DA : IndexSmall m 2 D.arrows t R)
    (BS : UniformHomSmall m B k t R) (Sq : ReservoirSquare m t R p P)
    (CC : SmallCommaCocomplete m (OppFields C cc) t R base) :
    ∀ r, base ≤ r → ∀ b, Ob m B b → ∃ c g, RightColimitAt m D B C K F cs cb cc r b c g := by
  exact small_comma_colimit_tail U (opposite_laws U.finite LD hs) (opposite_laws U.finite LB hb')
    (fun_on_op U.finite hs hb' HK) (fun_on_op U.finite hs hc HF) hk ht hp DO DA
    (opposite_uniform_hom_small BS) Sq CC

structure FefermanSizedCandidate (m : Membership A) : Prop where
  previous : FefermanCandidate m
  smallCommaLeftKan : ∀ n : Nat, HasSizeBasedLeftKan (gradeView m n)

-- Additive endpoint: retains every previous field. No new theory axiom
-- or common uniformity assumption is used to construct this model.
theorem feferman_sized_candidate_model_exists :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanSizedCandidate m := by
  obtain ⟨B,hB,m,H⟩ := feferman_candidate_model_exists
  letI : Nonempty B := hB
  exact ⟨B,hB,m,H,fun n => has_size_based_left_kan (grade_view_model (of_unlimited H.unlimited) n)⟩

end MLEST.Feferman.Operational
