import MLEST.Feferman.Operational.RelationalCategory

/-! Full subcategories on any named represented object filter. At the
category's own grade, every defining formula reads only fixed containers.
The construction therefore does not quantify over an arbitrary external
predicate as though it were an object-language comprehension instance. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
variable {A : Type} {m : Membership A} {D : CatFields A} {S : A}

def FullOb (m : Membership A) (D : CatFields A) (S x : A) : Prop :=
  Ob m D x ∧ m 2 x S

def FullHom (m : Membership A) (D : CatFields A) (S a b f : A) : Prop :=
  FullOb m D S a ∧ FullOb m D S b ∧ Hom m D a b f

def FullAr (m : Membership A) (D : CatFields A) (S f : A) : Prop :=
  ∃ a b, FullHom m D S a b f

def FullSrc (m : Membership A) (D : CatFields A) (S f a : A) : Prop :=
  ∃ b, FullHom m D S a b f

def FullTgt (m : Membership A) (D : CatFields A) (S f b : A) : Prop :=
  ∃ a, FullHom m D S a b f

def FullId (m : Membership A) (D : CatFields A) (S a i : A) : Prop :=
  FullOb m D S a ∧ Id m D a i

def FullCo (m : Membership A) (D : CatFields A) (S g f h : A) : Prop :=
  ∃ a b c, FullHom m D S a b f ∧ FullHom m D S b c g ∧ Co m D g f h

theorem full_src_iff (L : CatLaws m D) {a b f : A}
    (H : FullHom m D S a b f) (x : A) : FullSrc m D S f x ↔ x=a := by
  constructor
  · rintro ⟨y,K⟩; exact (hom_ends L K.2.2 H.2.2).1
  · rintro rfl; exact ⟨b,H⟩

theorem full_tgt_iff (L : CatLaws m D) {a b f : A}
    (H : FullHom m D S a b f) (x : A) : FullTgt m D S f x ↔ x=b := by
  constructor
  · rintro ⟨y,K⟩; exact (hom_ends L K.2.2 H.2.2).2
  · rintro rfl; exact ⟨a,H⟩

theorem full_comp_hom (L : CatLaws m D) {a b c f g h : A}
    (F : FullHom m D S a b f) (G : FullHom m D S b c g) (H : Co m D g f h) :
    FullHom m D S a c h := ⟨F.1,G.2.1,co_hom L F.2.2 G.2.2 H⟩

set_option maxHeartbeats 16000000 in
theorem full_fields (U : GraphModel m) (D : CatFields A) (S : A) :
    ∃ d : CatFields A, Rep m 2 d.objects (FullOb m D S) ∧ Rep m 2 d.arrows (FullAr m D S) ∧
      ExactBin m 2 d.source (FullSrc m D S) ∧ ExactBin m 2 d.target (FullTgt m D S) ∧
      ExactBin m 2 d.ident (FullId m D S) ∧ ExactTer m 2 d.comp (FullCo m D S) := by
  have ho : ∃ x, Rep m 2 x (FullOb m D S) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have ha : ∃ x, Rep m 2 x (FullAr m D S) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have hs : ∃ x, ExactBin m 2 x (FullSrc m D S) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have ht : ∃ x, ExactBin m 2 x (FullTgt m D S) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have hi : ∃ x, ExactBin m 2 x (FullId m D S) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  have hc : ∃ x, ExactTer m 2 x (FullCo m D S) := by apply fixed_comprehend (U.fcc 2 le_rfl); fo_fixed
  obtain ⟨o,O⟩ := ho; obtain ⟨a,A'⟩ := ha
  obtain ⟨s,S'⟩ := hs; obtain ⟨t,T⟩ := ht
  obtain ⟨i,I⟩ := hi; obtain ⟨c,C⟩ := hc
  exact ⟨⟨o,a,s,t,i,c⟩,O,A',S',T,I,C⟩

def HasFullSubcategories (m : Membership A) : Prop :=
  ∀ D : CatFields A, CatLaws m D → ∀ S : A, ∃ a d,
    CatRecord m a d ∧ CatLaws m d ∧
    Rep m 2 d.objects (FullOb m D S) ∧ Rep m 2 d.arrows (FullAr m D S) ∧
    (∀ x y f, Hom m d x y f ↔ FullHom m D S x y f) ∧
    (∀ x i, Id m d x i ↔ FullId m D S x i) ∧
    (∀ g f h, Co m d g f h ↔ FullCo m D S g f h)

theorem has_full_subcategories (U : GraphModel m) : HasFullSubcategories m := by
  intro D L S
  obtain ⟨d,O,A',S',T,I,C⟩ := full_fields U D S
  have sr (f x : A) : Graph2 m d.source f x ↔ FullSrc m D S f x := bin_read U.finite S' f x
  have tr (f x : A) : Graph2 m d.target f x ↔ FullTgt m D S f x := bin_read U.finite T f x
  have ir (x i : A) : Id m d x i ↔ FullId m D S x i := bin_read U.finite I x i
  have cr (g f h : A) : Co m d g f h ↔ FullCo m D S g f h := ter_read U.finite C g f h
  have HR (x y f : A) : Hom m d x y f ↔ FullHom m D S x y f := by
    constructor
    · intro H
      obtain ⟨y',F⟩ := (sr f x).mp H.1
      obtain ⟨x',G⟩ := (tr f y).mp H.2
      have e := (hom_ends L F.2.2 G.2.2).2
      exact e ▸ F
    · intro H; exact ⟨(sr f x).mpr ⟨y,H⟩,(tr f y).mpr ⟨x,H⟩⟩
  have laws : CatLaws m d := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · constructor
      · intro p hp
        obtain ⟨f,x,hp',y,H⟩ := (S' p).mp hp
        exact ⟨f,x,hp',(A' f).mpr ⟨x,y,H⟩,(O x).mpr H.1⟩
      · intro f hf
        obtain ⟨x,y,H⟩ := (A' f).mp hf
        exact ⟨x,⟨(O x).mpr H.1,(sr f x).mpr ⟨y,H⟩⟩,
          fun x' hx => (full_src_iff L H x').mp ((sr f x').mp hx.2)⟩
    · constructor
      · intro p hp
        obtain ⟨f,y,hp',x,H⟩ := (T p).mp hp
        exact ⟨f,y,hp',(A' f).mpr ⟨x,y,H⟩,(O y).mpr H.2.1⟩
      · intro f hf
        obtain ⟨x,y,H⟩ := (A' f).mp hf
        exact ⟨y,⟨(O y).mpr H.2.1,(tr f y).mpr ⟨x,H⟩⟩,
          fun y' hy => (full_tgt_iff L H y').mp ((tr f y').mp hy.2)⟩
    · constructor
      · intro p hp
        obtain ⟨x,i,hp',H,hi⟩ := (I p).mp hp
        exact ⟨x,i,hp',(O x).mpr H,(A' i).mpr ⟨x,x,H,H,ident_hom L hi⟩⟩
      · intro x hx
        have H := (O x).mp hx
        obtain ⟨i,hi,hm⟩ := ident_exists L H.1
        exact ⟨i,⟨(A' i).mpr ⟨x,x,H,H,hm⟩,(ir x i).mpr ⟨H,hi⟩⟩,
          fun j hj => ident_unique L ((ir x j).mp hj.2).2 hi⟩
    · intro p hp
      obtain ⟨g,f,h,hp',x,y,z,F,G,H⟩ := (C p).mp hp
      exact ⟨g,f,h,hp',⟨(A' g).mpr ⟨y,z,G⟩,(A' f).mpr ⟨x,y,F⟩,
        y,(tr f y).mpr ⟨x,F⟩,(sr g y).mpr ⟨z,G⟩⟩,(A' h).mpr ⟨x,z,full_comp_hom L F G H⟩⟩
    · rintro g f ⟨_,_,y,ht,hs⟩
      obtain ⟨x,F⟩ := (tr f y).mp ht
      obtain ⟨z,G⟩ := (sr g y).mp hs
      obtain ⟨h,H,hm⟩ := co_exists L F.2.2 G.2.2
      refine ⟨h,⟨(A' h).mpr ⟨x,z,F.1,G.2.1,hm⟩,(cr g f h).mpr ⟨x,y,z,F,G,H⟩⟩,?_⟩
      intro k hk
      obtain ⟨_,_,_,_,_,K⟩ := (cr g f k).mp hk.2
      exact co_unique L K H
    · intro g f h x H
      obtain ⟨a,b,c,F,G,K⟩ := (cr g f h).mp H
      have W := full_comp_hom L F G K
      exact ⟨(sr h x).trans ((full_src_iff L W x).trans ((sr f x).trans (full_src_iff L F x)).symm),
        (tr h x).trans ((full_tgt_iff L W x).trans ((tr g x).trans (full_tgt_iff L G x)).symm)⟩
    · intro x i H
      obtain ⟨hx,hi⟩ := (ir x i).mp H
      exact (HR x x i).mpr ⟨hx,hx,ident_hom L hi⟩
    · intro f x i H I'
      obtain ⟨a,F⟩ := (tr f x).mp H
      obtain ⟨hx,hi⟩ := (ir x i).mp I'
      exact (cr i f f).mpr ⟨a,x,x,F,⟨hx,hx,ident_hom L hi⟩,co_leftId L F.2.2 hi⟩
    · intro f x i H I'
      obtain ⟨b,F⟩ := (sr f x).mp H
      obtain ⟨hx,hi⟩ := (ir x i).mp I'
      exact (cr f i f).mpr ⟨x,x,b,⟨hx,hx,ident_hom L hi⟩,F,co_rightId L F.2.2 hi⟩
    · intro k g f u v w z h1 h2 h3 h4
      obtain ⟨_,_,_,_,_,H1⟩ := (cr g f u).mp h1
      obtain ⟨_,_,_,_,_,H2⟩ := (cr k g v).mp h2
      obtain ⟨_,_,_,_,_,H3⟩ := (cr k u w).mp h3
      obtain ⟨_,_,_,_,_,H4⟩ := (cr v f z).mp h4
      exact L.2.2.2.2.2.2.2.2.2 k g f u v w z H1 H2 H3 H4
  obtain ⟨a,ha⟩ := catRecord_exists U.finite d
  exact ⟨a,d,ha,laws,O,A',HR,ir,cr⟩

theorem all_grade_full_subcategories (U : UnlimitedTheory m) :
    ∀ n : Nat, HasFullSubcategories (gradeView m n) :=
  fun n => has_full_subcategories (grade_view_model (of_unlimited U) n)

-- A genuine finite lower-language formula is enough to select the models
-- of a structural condition. There is no arbitrary external predicate
-- comprehension. The filter is at grade three, just like the category.
theorem relational_models_of_formula (U : GraphModel m) (sig : A)
    (H : SignatureAtTwo m sig) (p : Formula A) (hp : p.belowLevel 3) :
    ∃ a d, CatRecord (gradeView m 1) a d ∧ CatLaws (gradeView m 1) d ∧
      Rep m 3 d.objects (fun x => RelObject m sig x ∧ p.sat m x) ∧
      (∀ x y f, Hom (gradeView m 1) d x y f ↔
        RelMor m sig x y f ∧ p.sat m x ∧ p.sat m y) := by
  obtain ⟨_,E,_,LE,OE,_,SE,TE,_,_⟩ := has_relational_categories U sig H
  obtain ⟨S,F⟩ := U.core.comp 3 (by decide) p hp
  obtain ⟨a,d,hd,Ld,Od,_,HR,_,_⟩ := has_full_subcategories (grade_view_model U 1) E LE S
  refine ⟨a,d,hd,Ld,?_,?_⟩
  · intro x
    exact (Od x).trans (and_congr (OE x) (F x))
  · intro x y f
    have se : Graph2 (gradeView m 1) E.source f x ↔ RelSource m sig f x := bin_read U.finite SE f x
    have te : Graph2 (gradeView m 1) E.target f y ↔ RelTarget m sig f y := bin_read U.finite TE f y
    constructor
    · intro h
      obtain ⟨hx,hy,hs,ht⟩ := (HR x y f).mp h
      obtain ⟨y',M⟩ := se.mp hs
      obtain ⟨x',N⟩ := te.mp ht
      have eq := (relmor_endpoints M N).2
      exact ⟨eq ▸ M,(F x).mp hx.2,(F y).mp hy.2⟩
    · rintro ⟨M,hx,hy⟩
      have O := relmor_objects M
      exact (HR x y f).mpr ⟨⟨(OE x).mpr O.1,(F x).mpr hx⟩,
        ⟨(OE y).mpr O.2,(F y).mpr hy⟩,se.mpr ⟨y,M⟩,te.mpr ⟨x,M⟩⟩

end MLEST.Feferman.Operational
