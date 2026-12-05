import MLEST.MRPPT.MixedStageRepresentation

namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

-- A finite list of represented inputs has one common bound.
theorem common_input_level (T : Theory m) (N : Nat) (ps : List (PData A)) (ns : List (NRel A))
    (hp : ∀ F ∈ ps, FinPRep m F) (hn : ∀ t ∈ ns, FinNRep m t) :
    ∃ k, 2 ≤ k ∧ N ≤ k ∧ (∀ F ∈ ps, PRep m k F) ∧ (∀ t ∈ ns, NRep m k t) := by
  induction ps generalizing N with
  | nil =>
    induction ns generalizing N with
    | nil => exact ⟨max 2 N,by omega,by omega,by simp,by simp⟩
    | cons t ts ih =>
      obtain ⟨i,hi,ht⟩ := hn t (by simp)
      obtain ⟨k,hk,hN,hps,hns⟩ := ih (fun t ht => hn t (List.mem_cons_of_mem _ ht)) (max N i)
      refine ⟨k,hk,by omega,hps,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact n_raise T hi (by omega) ht
      · exact hns r hr
  | cons F Fs ih =>
    obtain ⟨i,hi,hF⟩ := hp F (by simp)
    obtain ⟨k,hk,hN,hps,hns⟩ := ih (max N i) (fun F hF => hp F (by simp [hF]))
    refine ⟨k,hk,by omega,?_,hns⟩
    intro G hG
    rcases List.mem_cons.mp hG with rfl | hG
    · exact p_raise T hi (by omega) hF
    · exact hps G hG

theorem common_two (T : Theory m) {F G : PData A} (hf : FinPRep m F) (hg : FinPRep m G) :
    ∃ j, 2 ≤ j ∧ PRep m j F ∧ PRep m j G := by
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨j,hj,hg⟩ := hg
  exact ⟨max i j,by omega,p_raise T hi (by omega) hf,p_raise T hj (by omega) hg⟩

def relationStage (S : Frame A) (F G : Presheaf S) (k : Nat) (hk : 2 ≤ k) : Presheaf S :=
  ⟨Stage S.mem S.site F.data G.data k,stage_law S.theory S.finite S.laws _ _ hk,by
    obtain ⟨j,hj,hF,hG⟩ := common_two S.theory F.finiteRep G.finiteRep
    exact ⟨_,by omega,stage_rep_mixed S.theory S.finite hk hj hF hG⟩⟩

def exponentialStage (S : Frame A) (F G : Presheaf S) (k : Nat) (hk : 2 ≤ k) : Presheaf S :=
  ⟨ExpP S.mem S.site F.data G.data k,exp_law S.theory S.finite S.laws _ _ hk,by
    obtain ⟨j,hj,hF,hG⟩ := common_two S.theory F.finiteRep G.finiteRep
    exact ⟨_,by omega,exp_rep_mixed S.theory S.finite hk hj hF hG⟩⟩

def dependentStage (S : Frame A) {B F D : Presheaf S} (f : PHom F B) (g : PHom D F)
    (k : Nat) (hk : 2 ≤ k) : Presheaf S :=
  ⟨DepP S.mem S.site B.data F.data D.data f.val g.val k,
    dep_law S.theory S.finite S.laws B.laws f.val g.val hk,by
    obtain ⟨j,hj,_,hp,hn⟩ := common_input_level S.theory 2 [B.data,F.data,D.data] [f.val,g.val]
      (by intro x hx; simp at hx; rcases hx with h|h|h <;> rw [h] <;> (first | exact B.finiteRep | exact F.finiteRep | exact D.finiteRep))
      (by intro x hx; simp at hx; rcases hx with h|h <;> rw [h] <;> (first | exact f.property.2 | exact g.property.2))
    exact ⟨_,by omega,dep_rep_mixed S.theory S.finite hk hj (hp _ (by simp)) (hp _ (by simp))
      (hp _ (by simp)) (hn _ (by simp)) (hn _ (by simp))⟩⟩

def relationTransition (S : Frame A) (F G : Presheaf S) {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) :
    PHom (relationStage S F G k hk) (relationStage S F G l (hk.trans hkl)) :=
  ⟨Transition S.mem S.site F.data G.data k l,transition_law S.theory S.finite S.laws hk hkl,by
    obtain ⟨j,hj,hF,hG⟩ := common_two S.theory F.finiteRep G.finiteRep
    exact ⟨_,by omega,transition_rep_mixed S.theory S.finite hk hkl hj hF hG⟩⟩

def exponentialTransition (S : Frame A) (F G : Presheaf S) {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) :
    PHom (exponentialStage S F G k hk) (exponentialStage S F G l (hk.trans hkl)) :=
  ⟨ExpTransition S.mem S.site F.data G.data k l,exp_transition_law S.theory S.finite S.laws hk hkl,by
    obtain ⟨j,hj,hF,hG⟩ := common_two S.theory F.finiteRep G.finiteRep
    exact ⟨_,by omega,exp_transition_rep_mixed S.theory S.finite hk hkl hj hF hG⟩⟩

def dependentTransition (S : Frame A) {B F D : Presheaf S} (f : PHom F B) (g : PHom D F)
    {k l : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) :
    PHom (dependentStage S f g k hk) (dependentStage S f g l (hk.trans hkl)) :=
  ⟨DepTransition S.mem S.site B.data F.data D.data f.val g.val k l,
    dep_transition_law S.theory S.finite S.laws B.laws hk hkl,by
    obtain ⟨j,hj,_,hp,hn⟩ := common_input_level S.theory 2 [B.data,F.data,D.data] [f.val,g.val]
      (by intro x hx; simp at hx; rcases hx with h|h|h <;> rw [h] <;> (first | exact B.finiteRep | exact F.finiteRep | exact D.finiteRep))
      (by intro x hx; simp at hx; rcases hx with h|h <;> rw [h] <;> (first | exact f.property.2 | exact g.property.2))
    exact ⟨_,by omega,dep_transition_rep_mixed S.theory S.finite hk hkl hj
      (hp _ (by simp)) (hp _ (by simp)) (hp _ (by simp)) (hn _ (by simp)) (hn _ (by simp))⟩⟩

-- These are genuine cofinal representatives, with represented transition
-- graphs even if the original stage was below the representation bound.
theorem relation_cofinal (S : Frame A) (X F G : Presheaf S)
    (q : StageMap S.mem S.site X.data F.data G.data) (N : Nat) :
    ∃ r : StageMap S.mem S.site X.data F.data G.data,
      N ≤ r.k ∧ PRep S.mem r.k F.data ∧ PRep S.mem r.k G.data ∧ StageEq q r := by
  obtain ⟨j,hj,hF,hG⟩ := common_two S.theory F.finiteRep G.finiteRep
  let l := max (max N j) q.k
  have hjl : j ≤ l := le_trans (Nat.le_max_right N j) (Nat.le_max_left _ _)
  have hkl : q.k ≤ l := by dsimp [l] <;> omega
  have hl : 2 ≤ l := q.lower.trans hkl
  let t := relationTransition S F G q.lower hkl
  let r : StageMap S.mem S.site X.data F.data G.data := ⟨l,hl,CompN q.map t.val,
    compN_law S.laws X.laws (relationStage S F G q.k q.lower).laws
      (relationStage S F G l hl).laws q.laws t.property.1,
    compN_rep S.theory S.finite q.finiteRep t.property.2⟩
  refine ⟨r,by dsimp [r,l]; omega,p_raise S.theory hj hjl hF,
    p_raise S.theory hj hjl hG,?_⟩
  apply (stageEq_iff S.theory S.finite S.laws X.laws q r).mpr
  exact (evaluate_transition S.theory S.finite q.lower hkl q.laws).symm

theorem exponential_cofinal (S : Frame A) (X F G : Presheaf S)
    (q : ExpStageMap S.mem S.site X.data F.data G.data) (N : Nat) :
    ∃ r : ExpStageMap S.mem S.site X.data F.data G.data,
      N ≤ r.k ∧ PRep S.mem r.k F.data ∧ PRep S.mem r.k G.data ∧ ExpStageEq q r := by
  obtain ⟨j,hj,hF,hG⟩ := common_two S.theory F.finiteRep G.finiteRep
  let l := max (max N j) q.k
  have hjl : j ≤ l := le_trans (Nat.le_max_right N j) (Nat.le_max_left _ _)
  have hkl : q.k ≤ l := by dsimp [l] <;> omega
  have hl : 2 ≤ l := q.lower.trans hkl
  let t := exponentialTransition S F G q.lower hkl
  let r : ExpStageMap S.mem S.site X.data F.data G.data := ⟨l,hl,CompN q.map t.val,
    compN_law S.laws X.laws (exponentialStage S F G q.k q.lower).laws
      (exponentialStage S F G l hl).laws q.laws t.property.1,
    compN_rep S.theory S.finite q.finiteRep t.property.2⟩
  refine ⟨r,by dsimp [r,l]; omega,p_raise S.theory hj hjl hF,
    p_raise S.theory hj hjl hG,?_⟩
  refine ⟨l,hkl,le_rfl,?_⟩
  change r.map = CompN r.map (ExpTransition S.mem S.site F.data G.data l l)
  rw [exp_transition_id S.theory hl]
  exact (comp_idN r.laws).symm

theorem dependent_cofinal (S : Frame A) {X B F D : Presheaf S} (q : PHom X B)
    (f : PHom F B) (g : PHom D F)
    (s : DepStageMap S.mem S.site X.data B.data F.data D.data f.val g.val q.val) (N : Nat) :
    ∃ r : DepStageMap S.mem S.site X.data B.data F.data D.data f.val g.val q.val,
      N ≤ r.k ∧ PRep S.mem r.k B.data ∧ PRep S.mem r.k F.data ∧ PRep S.mem r.k D.data ∧
      NRep S.mem r.k f.val ∧ NRep S.mem r.k g.val ∧ DepStageEq s r := by
  obtain ⟨l,hl,hN,hp,hn⟩ := common_input_level S.theory (max N s.k) [B.data,F.data,D.data] [f.val,g.val]
    (by intro x hx; simp at hx; rcases hx with h|h|h <;> rw [h] <;> (first | exact B.finiteRep | exact F.finiteRep | exact D.finiteRep))
    (by intro x hx; simp at hx; rcases hx with h|h <;> rw [h] <;> (first | exact f.property.2 | exact g.property.2))
  have hkl : s.k ≤ l := by omega
  let t := dependentTransition S f g s.lower hkl
  let r : DepStageMap S.mem S.site X.data B.data F.data D.data f.val g.val q.val :=
    ⟨l,hl,CompN s.map t.val,compN_law S.laws X.laws (dependentStage S f g s.k s.lower).laws
      (dependentStage S f g l hl).laws s.law t.property.1,
      compN_rep S.theory S.finite s.rep t.property.2,
      (dep_transition_base S.theory S.finite S.laws B.laws s.lower hkl s.law).trans s.base⟩
  refine ⟨r,by dsimp [r]; omega,hp _ (by simp),hp _ (by simp),hp _ (by simp),hn _ (by simp),hn _ (by simp),?_⟩
  refine ⟨l,hkl,le_rfl,?_⟩
  change r.map = CompN r.map (DepTransition S.mem S.site B.data F.data D.data f.val g.val l l)
  rw [dep_transition_id S.theory hl]
  exact (comp_idN r.law).symm

end MLEST.MRPPT
