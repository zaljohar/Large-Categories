import MLEST.UniformTopos.Operations

/-! Represented smallness is invariant under re-coding, unlike HU membership. -/
namespace MLEST.UniformTopos
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.Feferman.Operational MLEST.MRPPT
open MLEST.HUInfinity (HU RelCode rel_read map_of_rel)
variable {A : Type} {m : Membership A}

def InjectiveGraph (m : Membership A) (g : A) : Prop :=
  ∀ x y z, Graph2 m g x z → Graph2 m g y z → x = y

def SurjectiveGraph (m : Membership A) (g b : A) : Prop :=
  ∀ z, m 2 z b → ∃ x, Graph2 m g x z

def HUSmall (m : Membership A) (a : A) : Prop :=
  ∃ b g, HU m b ∧ MapOn m g a b ∧ InjectiveGraph m g ∧ SurjectiveGraph m g b

def HasGenuineLargeObject (m : Membership A) : Prop :=
  ∃ a, Flat m a ∧ ¬ HUSmall m a

theorem small_of_injection (T : UnlimitedTheory m) {a b g : A}
    (hb : HU m b) (G : MapOn m g a b) (inj : InjectiveGraph m g) : HUSmall m a := by
  obtain ⟨c,C⟩ := fixed_comprehend (T.2.1 2 le_rfl)
    (P := fun z => ∃ x, Graph2 m g x z) (by fo_fixed)
  have hc : HU m c := HUInfinity.hu_subset (T.1.1.levels 2 le_rfl).comp
    (T.1.1.levels 2 le_rfl).uc hb fun z hz => by
      obtain ⟨x,h⟩ := (C z).mp hz
      exact (graph_endpoints G h).2
  refine ⟨c,g,hc,⟨?_,?_⟩,inj,fun z hz => (C z).mp hz⟩
  · intro p hp
    obtain ⟨x,y,hp',hx,_⟩ := G.1 p hp
    exact ⟨x,y,hp',hx,(C y).mpr ⟨x,p,hp',hp⟩⟩
  · intro x hx
    obtain ⟨y,hy,H⟩ := G.2 x hx
    refine ⟨y,⟨(C y).mpr ⟨x,hy.2⟩,hy.2⟩,?_⟩
    intro z hz
    exact H z ⟨(graph_endpoints G hz.2).2,hz.2⟩

theorem small_iff_injects_into_hu (T : UnlimitedTheory m) (a : A) :
    HUSmall m a ↔ ∃ b g, HU m b ∧ MapOn m g a b ∧ InjectiveGraph m g := by
  constructor
  · rintro ⟨b,g,hb,G,inj,_⟩
    exact ⟨b,g,hb,G,inj⟩
  · rintro ⟨b,g,hb,G,inj⟩
    exact small_of_injection T hb G inj

theorem singleton_small (T : UnlimitedTheory m) {a v : A}
    (A' : Rep m 2 a (fun x => x = v)) : HUSmall m a := by
  obtain ⟨o,b,_,_,hb,_,_,_,B,_⟩ := HUInfinity.hu_points T
  obtain ⟨g,G⟩ := fixed_comprehend (T.2.1 2 le_rfl)
    (P := fun p => ∃ x y, Pair1 m x y p ∧ x = v ∧ y = o) (by fo_fixed)
  have exactGraph : RelCode m g (fun x y => x = v ∧ y = o) := G
  have read := rel_read T.1.2.1 exactGraph
  refine ⟨b,g,hb,map_of_rel T.1.2.1 exactGraph ?_ ?_,?_,?_⟩
  · intro x y h
    exact ⟨(A' x).mpr h.1,(B y).mpr h.2⟩
  · intro x hx
    exact ⟨o,⟨(A' x).mp hx,rfl⟩,fun y hy => hy.2⟩
  · intro x y z hx hy
    exact ((read x z).mp hx).1.trans ((read y z).mp hy).1.symm
  · intro z hz
    exact ⟨v,(read v z).mpr ⟨rfl,(B z).mp hz⟩⟩

theorem strictly_more_labels_but_small (T : UnlimitedTheory m) :
    ∃ a, Flat m a ∧ ¬ HU m a ∧ HUSmall m a := by
  obtain ⟨_,a,_,ha,F,H⟩ := non_hereditary_singleton T
  exact ⟨a,F,H,singleton_small T ha⟩

end MLEST.UniformTopos
