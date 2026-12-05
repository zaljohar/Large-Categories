import MLEST.MRPPT.Images

namespace MLEST.MRPPT

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat

variable {A : Type} {m : Membership A} {C : CatFields A}

def ZeroP : PData A := ⟨fun _ _ => False, fun _ _ _ => False⟩

theorem zero_law : PshLaw m C (ZeroP (A := A)) := by
  constructor <;> intros <;> contradiction

theorem zero_rep (T : Theory m) : PRep m 2 (ZeroP (A := A)) := by
  have h : DefAt m 2 (fun _ => False) := by fo_def
  obtain ⟨p, hp⟩ := comprehend T (by decide) h
  refine ⟨p, p, ?_, ?_⟩
  · intro z
    exact (hp z).trans ⟨False.elim, fun ⟨_, _, _, h⟩ => h⟩
  · intro z
    exact (hp z).trans ⟨False.elim, fun ⟨_, _, _, _, h⟩ => h⟩

def zeroPresheaf (S : Frame A) : Presheaf S :=
  ⟨ZeroP, zero_law, ⟨2, by decide, zero_rep S.theory⟩⟩

theorem zero_initial (S : Frame A) (X : Presheaf S) :
    ∃! f : PHom (zeroPresheaf S) X, True := by
  let f : PHom (zeroPresheaf S) X :=
    ⟨fun _ _ _ => False, ⟨by intros; contradiction, by intros; contradiction, by intros; contradiction⟩,
      ⟨2, by decide, by
        have h : DefAt S.mem 2 (fun _ => False) :=
          ⟨.neg (.eq (.var 0) (.var 0)), trivial, fun _ => ⟨fun h => h rfl, False.elim⟩⟩
        obtain ⟨p, hp⟩ := comprehend S.theory (by decide) h
        exact ⟨p, fun z => (hp z).trans ⟨False.elim, fun ⟨_, _, _, _, h⟩ => h⟩⟩⟩⟩
  refine ⟨f, trivial, fun g _ => Subtype.ext ?_⟩
  funext c x y
  exact propext ⟨fun h => (g.property.1.typed c x y h).1, False.elim⟩

theorem exists_distinct_tags (finite : FirstFiniteSets m) : ∃ a b : A, a ≠ b := by
  obtain ⟨a, ha⟩ := finite []
  obtain ⟨b, hb⟩ := finite [a]
  refine ⟨a, b, ?_⟩
  intro h
  subst b
  simpa using (ha a).mp ((hb a).mpr (by simp))

def TagFib (m : Membership A) (e : A) (F : PData A) (c p : A) : Prop :=
  ∃ x, Pair1 m e x p ∧ F.fib c x

def TagAct (m : Membership A) (e : A) (F : PData A) (u p q : A) : Prop :=
  ∃ x y, Pair1 m e x p ∧ Pair1 m e y q ∧ F.act u x y

def SumP (m : Membership A) (a b : A) (F G : PData A) : PData A :=
  ⟨fun c p => TagFib m a F c p ∨ TagFib m b G c p,
    fun u p q => TagAct m a F u p q ∨ TagAct m b G u p q⟩

theorem tag_act_typed {F : PData A} (HF : PshLaw m C F) {e u p q : A}
    (h : TagAct m e F u p q) : ∃ c d,
      Hom m C c d u ∧ TagFib m e F d p ∧ TagFib m e F c q := by
  obtain ⟨x, y, hp, hq, hxy⟩ := h
  obtain ⟨c, d, hu, hx, hy⟩ := HF.typedAct u x y hxy
  exact ⟨c, d, hu, ⟨x, hp, hx⟩, y, hq, hy⟩

theorem tag_act_total (T : Theory m) (finite : FirstFiniteSets m) {F : PData A}
    (HF : PshLaw m C F) {e c d u p : A} (hu : Hom m C c d u) (hp : TagFib m e F d p) :
    ∃! q, TagAct m e F u p q := by
  obtain ⟨x, hpx, hx⟩ := hp
  obtain ⟨y, hy, hyu⟩ := HF.total c d u x hu hx
  obtain ⟨q, hq⟩ := exists_pair finite e y
  refine ⟨q, ⟨x, y, hpx, hq, hy⟩, ?_⟩
  rintro q' ⟨x', y', hp', hq', hxy⟩
  have ex := (pair_coordinates hp' hpx).2
  subst x'
  have ey := hyu y' hxy
  subst y'
  exact pair_code_unique T.ext1 hq' hq

theorem tag_act_ident {F : PData A} (HF : PshLaw m C F) {e c i p : A}
    (hi : Id m C c i) (hp : TagFib m e F c p) : TagAct m e F i p p := by
  obtain ⟨x, hpx, hx⟩ := hp
  exact ⟨x, x, hpx, hpx, HF.ident c i x hi hx⟩

theorem tag_act_comp {F : PData A} (HF : PshLaw m C F) {e g f h p q r : A}
    (hc : Co m C g f h) (hg : TagAct m e F g p q) (hf : TagAct m e F f q r) :
    TagAct m e F h p r := by
  obtain ⟨x, y, hp, hq, hxy⟩ := hg
  obtain ⟨y', z, hq', hr, hyz⟩ := hf
  have ey := (pair_coordinates hq' hq).2
  subst y'
  exact ⟨x, z, hp, hr, HF.comp g f h x y z hc hxy hyz⟩

theorem sum_law (T : Theory m) (finite : FirstFiniteSets m) {a b : A} (hab : a ≠ b)
    {F G : PData A} (HF : PshLaw m C F) (HG : PshLaw m C G) : PshLaw m C (SumP m a b F G) := by
  constructor
  · rintro c p (⟨x, _, hx⟩ | ⟨y, _, hy⟩)
    · exact HF.typedFib c x hx
    · exact HG.typedFib c y hy
  · rintro u p q (h | h)
    · obtain ⟨c, d, hu, hp, hq⟩ := tag_act_typed HF h
      exact ⟨c, d, hu, Or.inl hp, Or.inl hq⟩
    · obtain ⟨c, d, hu, hp, hq⟩ := tag_act_typed HG h
      exact ⟨c, d, hu, Or.inr hp, Or.inr hq⟩
  · rintro c d u p hu (hp | hp)
    · obtain ⟨q, hq, hqu⟩ := tag_act_total T finite HF hu hp
      refine ⟨q, Or.inl hq, ?_⟩
      rintro q' (h | ⟨_, _, hpb, _, _⟩)
      · exact hqu q' h
      · obtain ⟨_, hpa, _⟩ := hp
        exact (hab (pair_coordinates hpa hpb).1).elim
    · obtain ⟨q, hq, hqu⟩ := tag_act_total T finite HG hu hp
      refine ⟨q, Or.inr hq, ?_⟩
      rintro q' (⟨_, _, hpa, _, _⟩ | h)
      · obtain ⟨_, hpb, _⟩ := hp
        exact (hab (pair_coordinates hpa hpb).1).elim
      · exact hqu q' h
  · rintro c i p hi (hp | hp)
    · exact Or.inl (tag_act_ident HF hi hp)
    · exact Or.inr (tag_act_ident HG hi hp)
  · rintro g f h p q r hc (hg | hg) (hf | hf)
    · exact Or.inl (tag_act_comp HF hc hg hf)
    · obtain ⟨_, _, _, hqa, _⟩ := hg
      obtain ⟨_, _, hqb, _, _⟩ := hf
      exact (hab (pair_coordinates hqa hqb).1).elim
    · obtain ⟨_, _, _, hqb, _⟩ := hg
      obtain ⟨_, _, hqa, _, _⟩ := hf
      exact (hab (pair_coordinates hqa hqb).1).elim
    · exact Or.inr (tag_act_comp HG hc hg hf)

theorem sum_rep (T : Theory m) (finite : FirstFiniteSets m) (a b : A)
    {F G : PData A} {i j : Nat} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hF : PRep m i F) (hG : PRep m j G) : PRep m (max i j + 1) (SumP m a b F G) := by
  obtain ⟨p, q, rfl⟩ := pread finite hF
  obtain ⟨r, s, rfl⟩ := pread finite hG
  let H := SumP m a b (readP m i p q) (readP m j r s)
  have hd : DefAt m (max i j + 1) (fun z => ∃ c p', Pair1 m c p' z ∧ H.fib c p') := by fo_def
  have ha : DefAt m (max i j + 1) (fun z => ∃ u p' q', Triple1 m u p' q' z ∧ H.act u p' q') := by fo_def
  obtain ⟨p', hp'⟩ := comprehend T (by omega) hd
  obtain ⟨q', hq'⟩ := comprehend T (by omega) ha
  exact ⟨p', q', hp', hq'⟩

def TagN (m : Membership A) (a : A) (F : PData A) : NRel A :=
  fun c x p => Pair1 m a x p ∧ F.fib c x

def SumMap (m : Membership A) (a b : A) (f g : NRel A) : NRel A :=
  fun c p z => (∃ x, Pair1 m a x p ∧ f c x z) ∨ (∃ y, Pair1 m b y p ∧ g c y z)

theorem tagN_law (T : Theory m) (finite : FirstFiniteSets m) (L : CatLaws m C)
    {a b : A} {F G : PData A} (HF : PshLaw m C F)
    (hab : a ≠ b) : NatLaw m C F (SumP m a b F G) (TagN m a F) := by
  constructor
  · rintro c x p ⟨hp, hx⟩
    exact ⟨hx, Or.inl ⟨x, hp, hx⟩⟩
  · intro c x hx
    obtain ⟨p, hp⟩ := exists_pair finite a x
    exact ⟨p, ⟨hp, hx⟩, fun _ h => pair_code_unique T.ext1 h.1 hp⟩
  · rintro c d u x x' p p' hu hx ⟨hp, _⟩ (⟨y, y', hpy, hp', hy⟩ | ⟨y, y', hpy, _, _⟩)
    · have ex := (pair_coordinates hpy hp).2
      subst y
      have ex' := act_unique HF hy hx
      subst y'
      exact ⟨hp', (act_output L HF hu hx).2⟩
    · exact (hab (pair_coordinates hp hpy).1).elim

theorem sum_map_law {F G H : PData A} {a b : A} (hab : a ≠ b) {f g : NRel A}
    (hf : NatLaw m C F H f) (hg : NatLaw m C G H g) :
    NatLaw m C (SumP m a b F G) H (SumMap m a b f g) := by
  constructor
  · rintro c p z (⟨x, hp, hx⟩ | ⟨y, hp, hy⟩)
    · exact ⟨Or.inl ⟨x, hp, (hf.typed c x z hx).1⟩, (hf.typed c x z hx).2⟩
    · exact ⟨Or.inr ⟨y, hp, (hg.typed c y z hy).1⟩, (hg.typed c y z hy).2⟩
  · rintro c p (⟨x, hp, hx⟩ | ⟨y, hp, hy⟩)
    · obtain ⟨z, hz, hzu⟩ := hf.total c x hx
      refine ⟨z, Or.inl ⟨x, hp, hz⟩, ?_⟩
      rintro z' (⟨x', hp', hz'⟩ | ⟨_, hp', _⟩)
      · have ex := (pair_coordinates hp' hp).2
        subst x'
        exact hzu z' hz'
      · exact (hab (pair_coordinates hp hp').1).elim
    · obtain ⟨z, hz, hzu⟩ := hg.total c y hy
      refine ⟨z, Or.inr ⟨y, hp, hz⟩, ?_⟩
      rintro z' (⟨_, hp', _⟩ | ⟨y', hp', hz'⟩)
      · exact (hab (pair_coordinates hp' hp).1).elim
      · have ey := (pair_coordinates hp' hp).2
        subst y'
        exact hzu z' hz'
  · rintro c d u p p' z z' hu (⟨x, x', hp, hp', hx⟩ | ⟨y, y', hp, hp', hy⟩)
      (⟨w, hw, h⟩ | ⟨w, hw, h⟩) hz
    · have ex := (pair_coordinates hw hp).2
      subst w
      exact Or.inl ⟨x', hp', hf.natural c d u x x' z z' hu hx h hz⟩
    · exact (hab (pair_coordinates hp hw).1).elim
    · exact (hab (pair_coordinates hw hp).1).elim
    · have ey := (pair_coordinates hw hp).2
      subst w
      exact Or.inr ⟨y', hp', hg.natural c d u y y' z z' hu hy h hz⟩

theorem sum_map_rep (T : Theory m) (finite : FirstFiniteSets m) (a b : A)
    {f g : NRel A} (hf : FinNRep m f) (hg : FinNRep m g) : FinNRep m (SumMap m a b f g) := by
  obtain ⟨i, hi, hf⟩ := hf
  obtain ⟨j, hj, hg⟩ := hg
  obtain ⟨p, rfl⟩ := nread finite hf
  obtain ⟨q, rfl⟩ := nread finite hg
  have h : DefAt m (max i j + 1) (fun z => ∃ c p' q', Triple1 m c p' q' z ∧
      SumMap m a b (Ter m i p) (Ter m j q) c p' q') := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

theorem sum_commute (m : Membership A) (a b : A) (F G : PData A) :
    SumP m a b F G = SumP m b a G F := by
  have hf : (fun c p => TagFib m a F c p ∨ TagFib m b G c p) =
      (fun c p => TagFib m b G c p ∨ TagFib m a F c p) := by
    funext c p
    exact propext or_comm
  have ha : (fun u p q => TagAct m a F u p q ∨ TagAct m b G u p q) =
      (fun u p q => TagAct m b G u p q ∨ TagAct m a F u p q) := by
    funext u p q
    exact propext or_comm
  exact congrArg₂ PData.mk hf ha

theorem tagN_rep (T : Theory m) (finite : FirstFiniteSets m) {F : PData A}
    (hF : FinPRep m F) (a : A) : FinNRep m (TagN m a F) := by
  obtain ⟨k, hk, hF⟩ := hF
  obtain ⟨p, q, rfl⟩ := pread finite hF
  have h : DefAt m (k + 1) (fun z => ∃ c x y, Triple1 m c x y z ∧
      TagN m a (readP m k p q) c x y) := by fo_def
  exact ⟨_, by omega, comprehend T (by omega) h⟩

def sumPresheaf (S : Frame A) {a b : A} (hab : a ≠ b) (F G : Presheaf S) : Presheaf S :=
  ⟨SumP S.mem a b F.data G.data, sum_law S.theory S.finite hab F.laws G.laws, by
    obtain ⟨i, hi, hF⟩ := F.finiteRep
    obtain ⟨j, hj, hG⟩ := G.finiteRep
    exact ⟨_, by omega, sum_rep S.theory S.finite a b hi hj hF hG⟩⟩

def sumInl (S : Frame A) {a b : A} (hab : a ≠ b) (F G : Presheaf S) :
    PHom F (sumPresheaf S hab F G) :=
  ⟨TagN S.mem a F.data, tagN_law S.theory S.finite S.laws F.laws hab,
    tagN_rep S.theory S.finite F.finiteRep a⟩

def sumInr (S : Frame A) {a b : A} (hab : a ≠ b) (F G : Presheaf S) :
    PHom G (sumPresheaf S hab F G) :=
  ⟨TagN S.mem b G.data, by
    change NatLaw S.mem S.site G.data (SumP S.mem a b F.data G.data) (TagN S.mem b G.data)
    rw [sum_commute]
    exact tagN_law S.theory S.finite S.laws G.laws hab.symm,
    tagN_rep S.theory S.finite G.finiteRep b⟩

theorem coproduct_universal (S : Frame A) {a b : A} (hab : a ≠ b) {F G H : Presheaf S}
    (f : PHom F H) (g : PHom G H) :
    ∃! t : PHom (sumPresheaf S hab F G) H,
      CompN (sumInl S hab F G).val t.val = f.val ∧
        CompN (sumInr S hab F G).val t.val = g.val := by
  let t : PHom (sumPresheaf S hab F G) H :=
    ⟨SumMap S.mem a b f.val g.val, sum_map_law hab f.property.1 g.property.1,
      sum_map_rep S.theory S.finite a b f.property.2 g.property.2⟩
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · funext c x z
    apply propext
    constructor
    · rintro ⟨p, ⟨hp, _⟩, ⟨x', hp', hx⟩ | ⟨y, hp', hy⟩⟩
      · exact (pair_coordinates hp' hp).2 ▸ hx
      · exact (hab (pair_coordinates hp hp').1).elim
    · intro h
      obtain ⟨p, hp⟩ := exists_pair S.finite a x
      exact ⟨p, ⟨hp, (f.property.1.typed c x z h).1⟩, Or.inl ⟨x, hp, h⟩⟩
  · funext c y z
    apply propext
    constructor
    · rintro ⟨p, ⟨hp, _⟩, ⟨x, hp', hx⟩ | ⟨y', hp', hy⟩⟩
      · exact (hab (pair_coordinates hp' hp).1).elim
      · exact (pair_coordinates hp' hp).2 ▸ hy
    · intro h
      obtain ⟨p, hp⟩ := exists_pair S.finite b y
      exact ⟨p, ⟨hp, (g.property.1.typed c y z h).1⟩, Or.inr ⟨y, hp, h⟩⟩
  · rintro u ⟨hu₁, hu₂⟩
    apply Subtype.ext
    funext c p z
    apply propext
    have forward (z : A) : u.val c p z → t.val c p z := by
      intro h
      rcases (u.property.1.typed c p z h).1 with ⟨x, hp, hx⟩ | ⟨y, hp, hy⟩
      · exact Or.inl ⟨x, hp, hu₁ ▸ ⟨p, ⟨hp, hx⟩, h⟩⟩
      · exact Or.inr ⟨y, hp, hu₂ ▸ ⟨p, ⟨hp, hy⟩, h⟩⟩
    refine ⟨forward z, fun h => ?_⟩
    obtain ⟨w, hw, _⟩ := u.property.1.total c p (t.property.1.typed c p z h).1
    exact nat_unique t.property.1 (forward w hw) h ▸ hw

theorem coproduct_disjoint (S : Frame A) {a b : A} (hab : a ≠ b) (F G : Presheaf S)
    {c x y p : A} (hx : (sumInl S hab F G).val c x p)
    (hy : (sumInr S hab F G).val c y p) : False :=
  hab (pair_coordinates hx.1 hy.1).1

end MLEST.MRPPT
