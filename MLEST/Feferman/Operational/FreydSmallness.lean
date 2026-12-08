import MLEST.Feferman.Operational.FreydAdjoint

/-! Smallness is relative to a represented reservoir, with an injection
whose graph has a finite grade. There is no complete-uniformity or
same-grade bound on the witnesses. Restriction of a represented injection
is proved using the actual comprehension scheme. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D B : CatFields A} {G : FunFields A}

def IndexInjection (m : Membership A) (r : Nat) (s : A) (t : Nat) (S : A)
    (k : Nat) (f : A) : Prop :=
  (∀ z, m k z f → ∃ x y, Pair1 m x y z ∧ m r x s ∧ m t y S) ∧
  (∀ x, m r x s → ∃! y, Bin m k f x y) ∧
  (∀ x x' y, Bin m k f x y → Bin m k f x' y → x=x')

def IndexSmall (m : Membership A) (r : Nat) (s : A) (t : Nat) (S : A) : Prop :=
  ∃ k f, 2 ≤ k ∧ IndexInjection m r s t S k f

theorem small_restrict (U : GraphModel m) {r r' t : Nat} (hr : 2 ≤ r')
    {s s' S : A} (H : IndexSmall m r s t S) (sub : ∀ x, m r' x s' → m r x s) :
    IndexSmall m r' s' t S := by
  obtain ⟨k,f,hk,F⟩ := H
  have H : ∃ g, ExactBin m (max k r'+1) g (fun x y => m r' x s' ∧ Bin m k f x y) := by
    apply graph_comprehend U.core (by omega)
    fo_def
  obtain ⟨g,hg⟩ := H
  refine ⟨max k r'+1,g,by omega,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,hp,hx,hf⟩ := (hg z).mp hz
    obtain ⟨p,hp',hm⟩ := hf
    obtain ⟨a,b,hp'',_,hy⟩ := F.1 p hm
    obtain ⟨rfl,rfl⟩ := pair_coordinates hp' hp''
    exact ⟨x,y,hp,hx,hy⟩
  · intro x hx
    obtain ⟨y,hy,hu⟩ := F.2.1 x (sub x hx)
    exact ⟨y,(bin_read U.finite hg x y).mpr ⟨hx,hy⟩,
      fun y' hy' => hu y' ((bin_read U.finite hg x y').mp hy').2⟩
  · intro x x' y h h'
    exact F.2.2 x x' y ((bin_read U.finite hg x y).mp h).2 ((bin_read U.finite hg x' y).mp h').2

def HomCollection (m : Membership A) (D : CatFields A) (a c s : A) : Prop :=
  Rep m 3 s (Hom m D a c)

theorem hom_collection (U : GraphModel m) (a c : A) : ∃ s, HomCollection m D a c s := by
  unfold HomCollection
  apply graph_comprehend U.core (by decide)
  fo_def

def LocallyIndexSmall (m : Membership A) (D : CatFields A) (t : Nat) (S : A) : Prop :=
  ∀ a c, Ob m D a → Ob m D c → ∃ s, HomCollection m D a c s ∧ IndexSmall m 3 s t S

theorem endomorphism_index_small (U : GraphModel m) {t : Nat} {S b p v s : A}
    (L : LocallyIndexSmall m D t S) (W : UnderWeakInitial m D B G b p v)
    (E : EndomorphismFamily m D B G p v 3 s) : IndexSmall m 3 s t S := by
  obtain ⟨h,H,HS⟩ := L p p W.1.1 W.1.1
  exact small_restrict U (by decide) HS (fun x hx => (H x).mpr ((E x).mp hx).1)

-- These conditions are the precise parts of small-diagram completeness
-- and preservation needed for the represented Freyd argument. They do
-- not assert the existence of arbitrary all-grade diagram collections.
def SmallFreydHypotheses (m : Membership A) (D B : CatFields A) (G : FunFields A)
    (t : Nat) (S : A) : Prop :=
  LocallyIndexSmall m D t S ∧
  (∀ b, Ob m B b → ∃ r s, 2 ≤ r ∧ SolutionAt m D B G r b s ∧ IndexSmall m r s t S) ∧
  (∀ b r s, 2 ≤ r → SolutionAt m D B G r b s → IndexSmall m r s t S →
    ∃ k p l, 2 ≤ k ∧ ProductOf m D r k s p l ∧ PreservesProductOf m B G r k s p l) ∧
  (∀ b p v s, UnderWeakInitial m D B G b p v → EndomorphismFamily m D B G p v 3 s →
    IndexSmall m 3 s t S → ∃ z e, JointEqualizer m D 3 s p z e ∧ ImageJointEqualizer m B G 3 s p z e) ∧
  PreservedParallelEqualizers m D B G

theorem freyd_limits_of_small (U : GraphModel m) {t : Nat} {S : A}
    (H : SmallFreydHypotheses m D B G t S) : FreydLimits m D B G := by
  refine ⟨?_,?_,H.2.2.2.2⟩
  · intro b hb
    obtain ⟨r,s,hr,hs,hsmall⟩ := H.2.1 b hb
    exact ⟨r,s,hr,hs,H.2.2.1 b r s hr hs hsmall⟩
  · intro b p v s W E
    exact H.2.2.2.1 b p v s W E (endomorphism_index_small U H.1 W E)

end MLEST.Feferman.Operational
