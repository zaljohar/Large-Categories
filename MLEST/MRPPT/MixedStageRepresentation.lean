import MLEST.MRPPT.ParameterNaturality

/-! Every stage and transition admits a finite representation even when the
inputs are read at a higher level than the stage index. Cofinal indices have
the sharper bounds already proved in the checkpoint. -/
namespace MLEST.MRPPT
open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {C : CatFields A}

theorem stage_rep_mixed (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k j : Nat} (hk : 2 ≤ k) (hj : 2 ≤ j) (hf : PRep m j F) (hg : PRep m j G) :
    PRep m (max j (k+1)+1) (Stage m C F G k) := by
  obtain ⟨p,q,rfl⟩ := pread finite hf
  obtain ⟨r,s,rfl⟩ := pread finite hg
  let H := Stage m C (readP m j p q) (readP m j r s) k
  have hf' : DefAt m (max j (k+1)+1) (fun z => ∃ c x, Pair1 m c x z ∧ H.fib c x) := by fo_def
  have ha' : DefAt m (max j (k+1)+1) (fun z => ∃ u x y, Triple1 m u x y z ∧ H.act u x y) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) hf'
  obtain ⟨b,hb⟩ := comprehend T (by omega) ha'
  exact ⟨a,b,ha,hb⟩

theorem exp_rep_mixed (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k j : Nat} (hk : 2 ≤ k) (hj : 2 ≤ j) (hf : PRep m j F) (hg : PRep m j G) :
    PRep m (max j (k+1)+1) (ExpP m C F G k) := by
  obtain ⟨p,q,rfl⟩ := pread finite hf
  obtain ⟨r,s,rfl⟩ := pread finite hg
  let H := ExpP m C (readP m j p q) (readP m j r s) k
  have h1 : DefAt m (max j (k+1)+1) (fun z => ∃ c x, Pair1 m c x z ∧ H.fib c x) := by fo_def
  have h2 : DefAt m (max j (k+1)+1) (fun z => ∃ u x y, Triple1 m u x y z ∧ H.act u x y) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) h1
  obtain ⟨b,hb⟩ := comprehend T (by omega) h2
  exact ⟨a,b,ha,hb⟩

theorem dep_rep_mixed (T : Theory m) (finite : FirstFiniteSets m) {B F D : PData A} {f g : NRel A}
    {k j : Nat} (hk : 2≤k) (hj : 2≤j) (hB : PRep m j B) (hF : PRep m j F) (hD : PRep m j D)
    (hf : NRep m j f) (hg : NRep m j g) : PRep m (max j (k+1)+1) (DepP m C B F D f g k) := by
  obtain ⟨bp,bq,rfl⟩ := pread finite hB
  obtain ⟨fp,fq,rfl⟩ := pread finite hF
  obtain ⟨dp,dq,rfl⟩ := pread finite hD
  obtain ⟨fr,rfl⟩ := nread finite hf
  obtain ⟨gr,rfl⟩ := nread finite hg
  let H := DepP m C (readP m j bp bq) (readP m j fp fq) (readP m j dp dq) (Ter m j fr) (Ter m j gr) k
  have h1 : DefAt m (max j (k+1)+1) (fun z => ∃ c x, Pair1 m c x z ∧ H.fib c x) := by fo_def
  have h2 : DefAt m (max j (k+1)+1) (fun z => ∃ u x y, Triple1 m u x y z ∧ H.act u x y) := by fo_def
  obtain ⟨a,ha⟩ := comprehend T (by omega) h1
  obtain ⟨b,hb⟩ := comprehend T (by omega) h2
  exact ⟨a,b,ha,hb⟩

theorem transition_rep_mixed (T : Theory m) (finite : FirstFiniteSets m) {F G : PData A}
    {k l j : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hj : 2 ≤ j) (hf : PRep m j F) (hg : PRep m j G) :
    NRep m (max j (l+1)+1) (Transition m C F G k l) := by
  obtain ⟨a,b,rfl⟩ := pread finite hf
  obtain ⟨c,d,rfl⟩ := pread finite hg
  let F := readP m j a b
  let G := readP m j c d
  let R : NRel A := fun c s t => StageFib m C F G k c s ∧ StageFib m C F G l c t ∧
    ∀ z v x y, Quad m (k+1) s z v x y ↔ Quad m (l+1) t z v x y
  have he : Transition m C F G k l=R := by
    funext c s t; apply propext
    unfold Transition R
    constructor
    · rintro ⟨hs,ht,eq⟩; exact ⟨hs,ht,fun z v x y => by rw [eq]⟩
    · rintro ⟨hs,ht,eq⟩
      exact ⟨hs,ht,by funext z v x y; exact propext (eq z v x y)⟩
  change NRep m (max j (l+1)+1) (Transition m C F G k l)
  rw [he]
  exact comprehend T (by omega) (by
    change DefAt m (max j (l+1)+1) (fun p => ∃ c s t, Triple1 m c s t p ∧ R c s t)
    fo_def)

theorem exp_transition_rep_mixed (T : Theory m) (finite : FirstFiniteSets m)
    {F G : PData A} {k l j : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hj : 2 ≤ j)
    (hF : PRep m j F) (hG : PRep m j G) :
    NRep m (max j (l+1)+1) (ExpTransition m C F G k l) := by
  obtain ⟨p, q, rfl⟩ := pread finite hF
  let F := readP m j p q
  obtain ⟨a, b, rfl⟩ := pread finite hG
  let G := readP m j a b
  let R : NRel A := fun c s t => ExpGood m C F k c s ∧
    StageFib m C F G k c s ∧ StageFib m C F G l c t ∧
    ∀ z v x y, Quad m (k + 1) s z v x y ↔ Quad m (l + 1) t z v x y
  have hR : ExpTransition m C F G k l = R := by
    funext c s t
    apply propext
    constructor
    · rintro ⟨hg, hs, ht, he⟩
      exact ⟨hg, hs, ht, fun z v x y => by rw [he]⟩
    · rintro ⟨hg, hs, ht, he⟩
      exact ⟨hg, hs, ht, funext fun z => funext fun v => funext fun x =>
        funext fun y => propext (he z v x y)⟩
  rw [hR]
  apply comprehend T (by omega)
  change DefAt m (max j (l+1)+1) (fun p => ∃ c s t, Triple1 m c s t p ∧ R c s t)
  fo_def

theorem dep_transition_rep_mixed (T : Theory m) (finite : FirstFiniteSets m)
    {B F D : PData A} {f g : NRel A} {k l j : Nat} (hk : 2 ≤ k) (hkl : k ≤ l) (hj : 2 ≤ j)
    (hB : PRep m j B) (hF : PRep m j F) (hD : PRep m j D)
    (hf : NRep m j f) (hg : NRep m j g) :
    NRep m (max j (l+1)+1) (DepTransition m C B F D f g k l) := by
  obtain ⟨bp, bq, rfl⟩ := pread finite hB
  obtain ⟨fp, fq, rfl⟩ := pread finite hF
  obtain ⟨dp, dq, rfl⟩ := pread finite hD
  obtain ⟨a, rfl⟩ := nread finite hf
  obtain ⟨b, rfl⟩ := nread finite hg
  let B := readP m j bp bq
  let F := readP m j fp fq
  let D := readP m j dp dq
  let f := Ter m j a
  let g := Ter m j b
  let R : NRel A := fun c p q => (DepP m C B F D f g k).fib c p ∧ ∃ v s t,
    Pair1 m v s p ∧ Pair1 m v t q ∧ StageFib m C F D k c s ∧ StageFib m C F D l c t ∧
    ∀ z u x y, Quad m (k + 1) s z u x y ↔ Quad m (l + 1) t z u x y
  have hR : DepTransition m C B F D f g k l = R := by
    funext c p q
    apply propext
    constructor
    · rintro ⟨hp, v, s, t, hps, hqt, hs, ht, he⟩
      exact ⟨hp, v, s, t, hps, hqt, hs, ht, fun z u x y => by rw [he]⟩
    · rintro ⟨hp, v, s, t, hps, hqt, hs, ht, he⟩
      exact ⟨hp, v, s, t, hps, hqt, hs, ht, funext fun z => funext fun u => funext fun x =>
        funext fun y => propext (he z u x y)⟩
  rw [hR]
  apply comprehend T (by omega)
  change DefAt m (max j (l+1)+1) (fun p => ∃ c s t, Triple1 m c s t p ∧ R c s t)
  fo_def

end MLEST.MRPPT
