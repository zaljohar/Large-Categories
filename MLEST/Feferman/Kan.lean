import MLEST.Feferman.GradedLimit

/- Categorical algebra over decoded categories. This is deliberately a
   separate semantic layer. Representability in the original membership
   language must be bridged to this layer by separate theorems. -/
namespace MLESTFeferman
noncomputable section
universe u

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

structure Functor (A B : Cat.{u}) where
  obj : A.Obj → B.Obj
  map : ∀ {a b}, A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ a, map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c} (f : A.Hom a b) (g : A.Hom b c),
    map (A.comp f g) = B.comp (map f) (map g)

namespace Functor
variable {A B C : Cat.{u}}

def comp (K : Functor A B) (L : Functor B C) : Functor A C where
  obj a := L.obj (K.obj a)
  map f := L.map (K.map f)
  map_id a := by erw [K.map_id, L.map_id]
  map_comp f g := by erw [K.map_comp, L.map_comp]
end Functor


structure NatTrans {A B : Cat.{u}} (F G : Functor A B) where
  app : (a : A.Obj) → B.Hom (F.obj a) (G.obj a)
  natural : ∀ {a b} (f : A.Hom a b),
    B.comp (F.map f) (app b) = B.comp (app a) (G.map f)

namespace NatTrans
variable {A B C : Cat.{u}} {F G H I : Functor A B}

theorem ext (a b : NatTrans F G) (h : ∀ x, a.app x = b.app x) : a = b := by
  cases a with
  | mk aa an =>
    cases b with
    | mk ba bn =>
      have e : aa = ba := funext h
      cases e
      rfl

def id (F : Functor A B) : NatTrans F F where
  app a := B.id (F.obj a)
  natural f := by erw [B.comp_id, B.id_comp]

def comp (a : NatTrans F G) (b : NatTrans G H) : NatTrans F H where
  app x := B.comp (a.app x) (b.app x)
  natural {x y} f := by
    erw [← B.assoc, a.natural f, B.assoc, b.natural f, ← B.assoc]

def whisker (K : Functor C A) (a : NatTrans F G) : NatTrans (K.comp F) (K.comp G) where
  app x := a.app (K.obj x)
  natural f := a.natural (K.map f)

theorem id_comp (a : NatTrans F G) : (id F).comp a = a := by
  apply ext
  intro x
  exact B.id_comp _

theorem comp_id (a : NatTrans F G) : a.comp (id G) = a := by
  apply ext
  intro x
  exact B.comp_id _

theorem assoc (a : NatTrans F G) (b : NatTrans G H) (c : NatTrans H I) :
    (a.comp b).comp c = a.comp (b.comp c) := by
  apply ext
  intro x
  exact B.assoc _ _ _
end NatTrans

section Pointwise
variable {A B C : Cat.{u}} (K : Functor A B) (F : Functor A C)

/-- Cocone over (K ↓ b) with the diagram induced by F. -/
structure CommaCocone (b : B.Obj) where
  vertex : C.Obj
  leg : (a : A.Obj) → B.Hom (K.obj a) b → C.Hom (F.obj a) vertex
  compatible : ∀ {a a'} (h : A.Hom a a') (v : B.Hom (K.obj a') b),
    C.comp (F.map h) (leg a' v) = leg a (B.comp (K.map h) v)

variable {K F}

def CommaCocone.reindex {b b' : B.Obj} (q : CommaCocone K F b')
    (v : B.Hom b b') : CommaCocone K F b where
  vertex := q.vertex
  leg a u := q.leg a (B.comp u v)
  compatible h u := by
    erw [q.compatible, B.assoc]

def CommaCocone.ofTransformation (H : Functor B C)
    (α : NatTrans F (K.comp H)) (b : B.Obj) : CommaCocone K F b where
  vertex := H.obj b
  leg a u := C.comp (α.app a) (H.map u)
  compatible {a a'} h v := by
    erw [← C.assoc, α.natural h, C.assoc, H.map_comp] <;> rfl

/-- The representation predicate is an explicit hypothesis. It is meant
    to mean the component graph has the indicated finite grade. -/
structure CoconeStage where
  admitted : ∀ b, CommaCocone K F b → Prop
  selected : ∀ b, CommaCocone K F b
  selected_admitted : ∀ b, admitted b (selected b)
  reindex_closed : ∀ {b b'} (q : CommaCocone K F b') (v : B.Hom b b'),
    admitted b' q → admitted b (q.reindex v)
  universal : ∀ b (q : CommaCocone K F b), admitted b q →
    ∃ f : C.Hom (selected b).vertex q.vertex,
      (∀ a u, C.comp ((selected b).leg a u) f = q.leg a u) ∧
      ∀ g : C.Hom (selected b).vertex q.vertex,
        (∀ a u, C.comp ((selected b).leg a u) g = q.leg a u) → g = f

namespace CoconeStage
variable (S : CoconeStage (K := K) (F := F))

noncomputable def desc {b : B.Obj} (q : CommaCocone K F b) (hq : S.admitted b q) :
    C.Hom (S.selected b).vertex q.vertex :=
  Classical.choose (S.universal b q hq)

theorem desc_fac {b : B.Obj} (q : CommaCocone K F b) (hq : S.admitted b q)
    (a : A.Obj) (u : B.Hom (K.obj a) b) :
    C.comp ((S.selected b).leg a u) (S.desc q hq) = q.leg a u :=
  (Classical.choose_spec (S.universal b q hq)).1 a u

theorem desc_unique {b : B.Obj} (q : CommaCocone K F b) (hq : S.admitted b q)
    (g : C.Hom (S.selected b).vertex q.vertex)
    (hg : ∀ a u, C.comp ((S.selected b).leg a u) g = q.leg a u) :
    g = S.desc q hq :=
  (Classical.choose_spec (S.universal b q hq)).2 g hg

noncomputable def arrow {b b' : B.Obj} (v : B.Hom b b') :
    C.Hom (S.selected b).vertex (S.selected b').vertex :=
  S.desc ((S.selected b').reindex v)
    (S.reindex_closed _ _ (S.selected_admitted b'))


theorem arrow_fac {b b' : B.Obj} (v : B.Hom b b') (a : A.Obj)
    (u : B.Hom (K.obj a) b) :
    C.comp ((S.selected b).leg a u) (S.arrow v) =
      (S.selected b').leg a (B.comp u v) :=
  S.desc_fac _ _ a u

noncomputable def lan : Functor B C where
  obj b := (S.selected b).vertex
  map v := S.arrow v
  map_id b := by
    symm
    apply S.desc_unique _ (S.reindex_closed _ _ (S.selected_admitted _))
    intro a u
    change C.comp ((S.selected b).leg a u) (C.id (S.selected b).vertex) =
      (S.selected b).leg a (B.comp u (B.id b))
    erw [C.comp_id, B.comp_id]
  map_comp {b b' b''} v w := by
    symm
    apply S.desc_unique _ (S.reindex_closed _ _ (S.selected_admitted _))
    intro a u
    change C.comp ((S.selected b).leg a u) (C.comp (S.arrow v) (S.arrow w)) =
      (S.selected b'').leg a (B.comp u (B.comp v w))
    erw [← C.assoc, S.arrow_fac, S.arrow_fac, B.assoc]

noncomputable def unit : NatTrans F (K.comp S.lan) where
  app a := (S.selected (K.obj a)).leg a (B.id (K.obj a))
  natural {a b} h := by
    change C.comp (F.map h) ((S.selected (K.obj b)).leg b (B.id (K.obj b))) =
      C.comp ((S.selected (K.obj a)).leg a (B.id (K.obj a))) (S.arrow (K.map h))
    erw [(S.selected (K.obj b)).compatible, S.arrow_fac, B.comp_id, B.id_comp]


theorem unit_generates {b : B.Obj} (a : A.Obj) (u : B.Hom (K.obj a) b) :
    C.comp (S.unit.app a) (S.lan.map u) = (S.selected b).leg a u := by
  change C.comp ((S.selected (K.obj a)).leg a (B.id (K.obj a))) (S.arrow u) = _
  erw [S.arrow_fac, B.id_comp]

/-- A single-stage factorization, when the cocone induced by α is admitted. -/
noncomputable def factor (H : Functor B C) (α : NatTrans F (K.comp H))
    (ha : ∀ b, S.admitted b (CommaCocone.ofTransformation H α b)) :
    NatTrans S.lan H where
  app b := S.desc (CommaCocone.ofTransformation H α b) (ha b)
  natural {b b'} v := by
    let q := (CommaCocone.ofTransformation H α b').reindex v
    have hq : S.admitted b q := S.reindex_closed _ _ (ha b')
    have h₁ : C.comp (S.arrow v) (S.desc (CommaCocone.ofTransformation H α b') (ha b')) = S.desc q hq := by
      apply S.desc_unique q hq
      intro a u
      change C.comp ((S.selected b).leg a u)
        (C.comp (S.arrow v) (S.desc (CommaCocone.ofTransformation H α b') (ha b'))) =
        C.comp (α.app a) (H.map (B.comp u v))
      erw [← C.assoc, S.arrow_fac, S.desc_fac] <;> rfl
    have h₂ : C.comp (S.desc (CommaCocone.ofTransformation H α b) (ha b)) (H.map v) = S.desc q hq := by
      apply S.desc_unique q hq
      intro a u
      change C.comp ((S.selected b).leg a u)
        (C.comp (S.desc (CommaCocone.ofTransformation H α b) (ha b)) (H.map v)) =
        C.comp (α.app a) (H.map (B.comp u v))
      erw [← C.assoc, S.desc_fac]
      change C.comp (C.comp (α.app a) (H.map u)) (H.map v) = _
      erw [C.assoc, H.map_comp] <;> rfl
    exact h₁.trans h₂.symm

def read {H : Functor B C} (β : NatTrans S.lan H) : NatTrans F (K.comp H) :=
  S.unit.comp (NatTrans.whisker K β)

theorem read_factor (H : Functor B C) (α : NatTrans F (K.comp H))
    (ha : ∀ b, S.admitted b (CommaCocone.ofTransformation H α b)) :
    S.read (S.factor H α ha) = α := by
  apply NatTrans.ext
  intro a
  change C.comp ((S.selected (K.obj a)).leg a (B.id (K.obj a)))
    (S.desc (CommaCocone.ofTransformation H α (K.obj a)) (ha (K.obj a))) = _
  erw [S.desc_fac]
  change C.comp (α.app a) (H.map (B.id (K.obj a))) = α.app a
  erw [H.map_id, C.comp_id]

theorem read_leg {H : Functor B C} (β : NatTrans S.lan H)
    {b : B.Obj} (a : A.Obj) (u : B.Hom (K.obj a) b) :
    C.comp ((S.selected b).leg a u) (β.app b) =
      C.comp ((S.read β).app a) (H.map u) := by
  erw [← S.unit_generates a u, C.assoc, β.natural u, ← C.assoc] <;> rfl

theorem read_injective_of_admitted {H : Functor B C}
    (β γ : NatTrans S.lan H) (he : S.read β = S.read γ)
    (ha : ∀ b, S.admitted b (CommaCocone.ofTransformation H (S.read β) b)) : β = γ := by
  apply NatTrans.ext
  intro b
  have hβ : β.app b = S.desc (CommaCocone.ofTransformation H (S.read β) b) (ha b) := by
    apply S.desc_unique _ (ha b)
    intro a u
    exact S.read_leg β a u
  have hγ : γ.app b = S.desc (CommaCocone.ofTransformation H (S.read β) b) (ha b) := by
    apply S.desc_unique _ (ha b)
    intro a u
    change C.comp ((S.selected b).leg a u) (γ.app b) =
      C.comp ((S.read β).app a) (H.map u)
    erw [he]
    exact S.read_leg γ a u
  exact hβ.trans hγ.symm

/-- Comparison from a higher stage to a lower stage. -/
noncomputable def comparison (T : CoconeStage (K := K) (F := F))
    (h : ∀ b, S.admitted b (T.selected b)) : NatTrans S.lan T.lan where
  app b := S.desc (T.selected b) (h b)
  natural {b b'} v := by
    let q := (T.selected b').reindex v
    have hq : S.admitted b q := S.reindex_closed _ _ (h b')
    have h₁ : C.comp (S.arrow v) (S.desc (T.selected b') (h b')) = S.desc q hq := by
      apply S.desc_unique q hq
      intro a u
      change C.comp ((S.selected b).leg a u)
        (C.comp (S.arrow v) (S.desc (T.selected b') (h b'))) =
        (T.selected b').leg a (B.comp u v)
      erw [← C.assoc, S.arrow_fac, S.desc_fac]
    have h₂ : C.comp (S.desc (T.selected b) (h b)) (T.arrow v) = S.desc q hq := by
      apply S.desc_unique q hq
      intro a u
      change C.comp ((S.selected b).leg a u)
        (C.comp (S.desc (T.selected b) (h b)) (T.arrow v)) =
        (T.selected b').leg a (B.comp u v)
      erw [← C.assoc, S.desc_fac, T.arrow_fac]
    exact h₁.trans h₂.symm

theorem comparison_fac (T : CoconeStage (K := K) (F := F))
    (h : ∀ b, S.admitted b (T.selected b)) (b : B.Obj) (a : A.Obj)
    (u : B.Hom (K.obj a) b) :
    C.comp ((S.selected b).leg a u) ((S.comparison T h).app b) =
      (T.selected b).leg a u := S.desc_fac (T.selected b) (h b) a u

theorem comparison_read (T : CoconeStage (K := K) (F := F))
    (h : ∀ b, S.admitted b (T.selected b)) {H : Functor B C}
    (β : NatTrans T.lan H) : S.read ((S.comparison T h).comp β) = T.read β := by
  apply NatTrans.ext
  intro a
  change C.comp ((S.selected (K.obj a)).leg a (B.id (K.obj a)))
    (C.comp ((S.comparison T h).app (K.obj a)) (β.app (K.obj a))) =
    C.comp ((T.selected (K.obj a)).leg a (B.id (K.obj a))) (β.app (K.obj a))
  erw [← C.assoc, S.comparison_fac] <;> rfl

theorem comparison_identity (h : ∀ b, S.admitted b (S.selected b)) :
    S.comparison S h = NatTrans.id S.lan := by
  apply NatTrans.ext
  intro b
  symm
  apply S.desc_unique _ (h b)
  intro a u
  exact C.comp_id _

theorem comparison_comp (T W : CoconeStage (K := K) (F := F))
    (hst : ∀ b, S.admitted b (T.selected b))
    (htw : ∀ b, T.admitted b (W.selected b))
    (hsw : ∀ b, S.admitted b (W.selected b)) :
    (S.comparison T hst).comp (T.comparison W htw) = S.comparison W hsw := by
  apply NatTrans.ext
  intro b
  apply S.desc_unique _ (hsw b)
  intro a u
  change C.comp ((S.selected b).leg a u)
    (C.comp ((S.comparison T hst).app b) ((T.comparison W htw).app b)) =
      (W.selected b).leg a u
  erw [← C.assoc, S.comparison_fac, T.comparison_fac]

end CoconeStage

/-- Explicit representation bridge for the decoded categorical theorem.
    NatTrans representation here is not all Lean functions. These closure
    and selection/representation obligations must be established from MLEST.
    The theorem below proves the global direct-limit universal property
    conditional on this bridge and grade-relative cocompleteness. -/
structure GradedKanData where
  stage : Nat → CoconeStage (K := K) (F := F)
  monotone : ∀ r s, r ≤ s → ∀ b, (stage s).admitted b ((stage r).selected b)
  represented : ∀ {D E : Cat.{u}} {J H : Functor D E}, NatTrans J H → Prop
  read_closed : ∀ r (H : Functor B C) (β : NatTrans (stage r).lan H),
    represented β → represented ((stage r).read β)
  compare_closed : ∀ r s (h : r ≤ s) (H : Functor B C)
    (β : NatTrans (stage r).lan H), represented β →
      represented (((stage s).comparison (stage r) (monotone r s h)).comp β)
  eventually_admitted : ∀ (H : Functor B C) (α : NatTrans F (K.comp H)),
    represented α → ∃ n, ∀ r, n ≤ r → ∀ b,
      (stage r).admitted b (CommaCocone.ofTransformation H α b)
  factor_closed : ∀ r (H : Functor B C) (α : NatTrans F (K.comp H))
    (ha : ∀ b, (stage r).admitted b (CommaCocone.ofTransformation H α b)),
    represented α → represented ((stage r).factor H α ha)

namespace GradedKanData
variable (D : GradedKanData (K := K) (F := F)) (H : Functor B C)

def X (r : Nat) := {β : NatTrans (D.stage r).lan H // D.represented β}
def Y := {α : NatTrans F (K.comp H) // D.represented α}

noncomputable def raise (r s : Nat) (h : r ≤ s) (x : D.X H r) : D.X H s :=
  ⟨((D.stage s).comparison (D.stage r) (D.monotone r s h)).comp x.1,
    D.compare_closed r s h H x.1 x.2⟩

def read (r : Nat) (x : D.X H r) : D.Y H :=
  ⟨(D.stage r).read x.1, D.read_closed r H x.1 x.2⟩

theorem read_raise (r s : Nat) (h : r ≤ s) (x : D.X H r) :
    D.read H s (D.raise H r s h x) = D.read H r x := by
  apply Subtype.ext
  exact (D.stage s).comparison_read (D.stage r) (D.monotone r s h) x.1

noncomputable def system : GradedSystem (D.X H) (D.Y H) where
  raise := D.raise H
  raise_id r x := by
    apply Subtype.ext
    change ((D.stage r).comparison (D.stage r) (D.monotone r r (Nat.le_refl r))).comp x.1 = x.1
    erw [(D.stage r).comparison_identity, NatTrans.id_comp]
  raise_comp r s t hrs hst x := by
    apply Subtype.ext
    change ((D.stage t).comparison (D.stage s) (D.monotone s t hst)).comp
        (((D.stage s).comparison (D.stage r) (D.monotone r s hrs)).comp x.1) =
      ((D.stage t).comparison (D.stage r) (D.monotone r t (Nat.le_trans hrs hst))).comp x.1
    erw [← NatTrans.assoc, (D.stage t).comparison_comp]
  read := D.read H
  read_raise := D.read_raise H
  factor α := by
    obtain ⟨n, hn⟩ := D.eventually_admitted H α.1 α.2
    let ha := hn n (Nat.le_refl n)
    refine ⟨n, ⟨(D.stage n).factor H α.1 ha, D.factor_closed n H α.1 ha α.2⟩, ?_⟩
    apply Subtype.ext
    exact (D.stage n).read_factor H α.1 ha
  eventual_unique r s x z he := by
    obtain ⟨n, hn⟩ := D.eventually_admitted H (D.read H r x).1 (D.read H r x).2
    let t := max (max r s) n
    have hrt : r ≤ t := by dsimp [t]; omega
    have hst : s ≤ t := by dsimp [t]; omega
    have hnt : n ≤ t := by dsimp [t]; omega
    refine ⟨t, hrt, hst, ?_⟩
    apply Subtype.ext
    have hread : D.read H t (D.raise H r t hrt x) = D.read H t (D.raise H s t hst z) := by
      erw [D.read_raise, D.read_raise, he]
    apply (D.stage t).read_injective_of_admitted _ _ (congrArg Subtype.val hread)
    intro b
    have e := congrArg Subtype.val (D.read_raise H r t hrt x)
    change (D.stage t).admitted b (CommaCocone.ofTransformation H (D.read H t (D.raise H r t hrt x)).1 b)
    erw [e]
    exact hn t hnt b

/-- Global graded left Kan universal property on represented transformations. -/
theorem left_kan_bijective :
    (∀ a b, (D.system H).desc a = (D.system H).desc b → a = b) ∧
    (∀ y, ∃ a, (D.system H).desc a = y) :=
  (D.system H).direct_limit_universal

end GradedKanData
end Pointwise
end
end MLESTFeferman
