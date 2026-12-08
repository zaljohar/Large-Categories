import MLEST.Feferman.Operational.FiniteSignatures
import MLEST.Feferman.Operations

/-! Collect the central R3 operations, including a represented quotient
mediator with a genuinely cross-grade universal property. The indexed
product remains grade-relative: its mediating input is a flat family of
sections represented at the indicated grade. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A}

def EquivalenceAt (m : Membership A) (r : Nat) (D R : A) : Prop :=
  (∀ x, m r x D → Bin m r R x x) ∧
  (∀ x y, Bin m r R x y → Bin m r R y x) ∧
  (∀ x y z, Bin m r R x y → Bin m r R y z → Bin m r R x z)

def QuotientRel (m : Membership A) (r k : Nat) (D R f c y : A) : Prop :=
  ∃ x, m r x D ∧ ClassAt m r D R x c ∧ Bin m k f x y

-- A functional graph from D, possibly at a later grade, is constant on
-- equivalence classes precisely when the following compatibility holds.
def QuotientCompatible (m : Membership A) (r k : Nat) (D R f : A) : Prop :=
  (∀ x, m r x D → ∃! y, Bin m k f x y) ∧
  (∀ x x' y y', m r x D → m r x' D → Bin m r R x x' →
    Bin m k f x y → Bin m k f x' y' → y=y')

set_option maxHeartbeats 32000000 in
theorem canonical_quotient_factor (U : UnlimitedTheory m) {r k : Nat} (hr : 2 ≤ r) (hk : 2 ≤ k)
    {D R f Q : A} (E : EquivalenceAt m r D R) (F : QuotientCompatible m r k D R f)
    (Qrep : Rep m (r+1) Q (fun c => ∃ x, m r x D ∧ ClassAt m r D R x c)) :
    ∃ h, ExactBin m (max r k+1) h (QuotientRel m r k D R f) ∧
      (∀ c, m (r+1) c Q → ∃! y, Bin m (max r k+1) h c y) ∧
      (∀ x c y, m r x D → ClassAt m r D R x c →
        (Bin m (max r k+1) h c y ↔ Bin m k f x y)) ∧
      (∀ j g, (∀ x c y, m r x D → ClassAt m r D R x c →
          (Bin m j g c y ↔ Bin m k f x y)) →
        ∀ c y, m (r+1) c Q → (Bin m j g c y ↔ Bin m (max r k+1) h c y)) := by
  have T := U.1.1
  have fin := U.1.2.1
  have H : ∃ h, ExactBin m (max r k+1) h (QuotientRel m r k D R f) := by
    apply comprehend T (by omega)
    fo_def
  obtain ⟨h,H⟩ := H
  have read := bin_read fin H
  have factor : ∀ x c y, m r x D → ClassAt m r D R x c →
      (Bin m (max r k+1) h c y ↔ Bin m k f x y) := by
    intro x c y hx hc
    constructor
    · intro hy
      obtain ⟨x',hx',hc',hy'⟩ := (read c y).mp hy
      have rel := (quotient_kernel hx hx' E.1 E.2.1 E.2.2 T hr hc hc').mp rfl
      obtain ⟨z,hz,_⟩ := F.1 x hx
      have eq := F.2 x x' z y hx hx' rel hz hy'
      exact eq ▸ hz
    · intro hy
      exact (read c y).mpr ⟨x,hx,hc,hy⟩
  refine ⟨h,H,?_,factor,?_⟩
  · intro c hc
    obtain ⟨x,hx,Hc⟩ := (Qrep c).mp hc
    obtain ⟨y,hy,hu⟩ := F.1 x hx
    exact ⟨y,(factor x c y hx Hc).mpr hy,
      fun y' hy' => hu y' ((factor x c y' hx Hc).mp hy')⟩
  · intro j g G' c y hc
    obtain ⟨x,hx,Hc⟩ := (Qrep c).mp hc
    exact (G' x c y hx Hc).trans (factor x c y hx Hc).symm

-- Represented Choice selects an actual grade-r section of a flat family.
-- First restrict the allowed-pair graph to the stated index collection.
theorem indexed_nonempty_section (U : UnlimitedTheory m) {r : Nat} (hr : 2 ≤ r)
    (I R : A) (total : ∀ i, m r i I → ∃ y, Bin m r R i y) :
    ∃ g, SectionAt m r I R g := by
  have fin := U.1.2.1
  have H : ∃ t, ExactBin m r t (fun i y => m r i I ∧ Bin m r R i y) := by
    apply fixed_comprehend (U.2.1 r hr)
    fo_fixed
  obtain ⟨t,H⟩ := H
  obtain ⟨g,sub,sel⟩ := U.2.2 r hr t
  refine ⟨g,?_,?_⟩
  · intro z hz
    obtain ⟨i,y,hp,hi,hy⟩ := (H z).mp (sub z hz).1
    exact ⟨i,y,hp,hi,hy⟩
  · intro i hi
    obtain ⟨y,hy⟩ := total i hi
    exact sel i ⟨y,(bin_read fin H i y).mpr ⟨hi,hy⟩⟩

-- R3's two critical operations. Quantification is over actual codes at
-- an arbitrary fixed grade, not the external collection of all grades.
def HasRaisedSetOperations (m : Membership A) : Prop :=
  (∀ r, 2 ≤ r → ∀ D R : A, EquivalenceAt m r D R →
    ∃ Q q, Rep m (r+1) Q (fun c => ∃ x, m r x D ∧ ClassAt m r D R x c) ∧
      ExactBin m (r+1) q (fun x c => m r x D ∧ ClassAt m r D R x c) ∧
      (∀ x, m r x D → ∃! c, Bin m (r+1) q x c) ∧
      (∀ x y c d, m r x D → m r y D → Bin m (r+1) q x c → Bin m (r+1) q y d →
        (c=d ↔ Bin m r R x y)) ∧
      (∀ k f, 2 ≤ k → QuotientCompatible m r k D R f →
        ∃ h, ExactBin m (max r k+1) h (QuotientRel m r k D R f) ∧
          (∀ c, m (r+1) c Q → ∃! y, Bin m (max r k+1) h c y) ∧
          (∀ x c y, m r x D → ClassAt m r D R x c →
            (Bin m (max r k+1) h c y ↔ Bin m k f x y)) ∧
          (∀ j g, (∀ x c y, m r x D → ClassAt m r D R x c →
            (Bin m j g c y ↔ Bin m k f x y)) → ∀ c y, m (r+1) c Q →
            (Bin m j g c y ↔ Bin m (max r k+1) h c y)))) ∧
  (∀ r, 2 ≤ r → ∀ I R : A, ∃ P e, Rep m (r+1) P (SectionAt m r I R) ∧
    ExactTer m (r+2) e (fun g i y => m (r+1) g P ∧ Bin m r g i y) ∧
    ((∀ i, m r i I → ∃ y, Bin m r R i y) → ∃ g, m (r+1) g P) ∧
    ∀ X H, (∀ x g, m r x X → SliceAt m r H x g → SectionAt m r I R g) →
      ∃ q, ExactBin m (r+1) q (fun x g => m r x X ∧ SliceAt m r H x g) ∧
        ∀ x, m r x X → ∃! g, (m r x X ∧ SliceAt m r H x g) ∧ m (r+1) g P)

theorem has_raised_set_operations (U : UnlimitedTheory m) : HasRaisedSetOperations m := by
  have T := U.1.1
  have fin := U.1.2.1
  constructor
  · intro r hr D R E
    obtain ⟨Q,HQ⟩ := quotient_codes T hr D R
    obtain ⟨q,Hq⟩ := quotient_projection T hr D R
    refine ⟨Q,q,HQ,Hq,?_,?_,?_⟩
    · intro x hx
      obtain ⟨c,hc,hu⟩ := quotient_total T hr (U.2.1 r hr) D R x hx
      exact ⟨c,(bin_read fin Hq x c).mpr ⟨hx,hc⟩,
        fun c' hc' => hu c' ((bin_read fin Hq x c').mp hc').2⟩
    · intro x y c d hx hy hc hd
      exact quotient_kernel hx hy E.1 E.2.1 E.2.2 T hr
        ((bin_read fin Hq x c).mp hc).2 ((bin_read fin Hq y d).mp hd).2
    · intro k f hk F
      exact canonical_quotient_factor U hr hk E F HQ
  · intro r hr I R
    obtain ⟨P,HP⟩ := indexed_product T hr I R
    obtain ⟨e,HE⟩ := indexed_eval T hr P
    refine ⟨P,e,HP,HE,?_,?_⟩
    · intro total
      obtain ⟨g,hg⟩ := indexed_nonempty_section U hr I R total
      exact ⟨g,(HP g).mpr hg⟩
    · intro X H good
      obtain ⟨q,Hq,Uq⟩ := product_mediator T hr (U.2.1 r hr) I R X H good
      refine ⟨q,Hq,?_⟩
      intro x hx
      obtain ⟨g,hg,hu⟩ := Uq x hx
      exact ⟨g,⟨hg.1,(HP g).mpr hg.2⟩,
        fun g' hg' => hu g' ⟨hg'.1,(HP g').mp hg'.2⟩⟩

end MLEST.Feferman.Operational
