module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough

/-!
# Structures of Nullhomotopies, Two-Sided Morphism Ideals, and Pre-Pointed Categories

Structures of nullhomotopies on a category `B`, two-sided and closed morphism ideals, the order
isomorphism between retract-closed object properties and closed ideals, the reflective embedding of
ideals as discrete nullhomotopy structures, functor and pre-(co)radical structures, pre-pointed
adjoint triples `C ⊣ U ⊣ D` with `U` fully faithful, and the diagonal-filler structure on `Arrow A`,
all proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.NullhomotopyStructure`,
  `PaperLib.CategoryTheory.NullhomotopyStructure.Hom`,
  `PaperLib.CategoryTheory.NullhomotopyStructure.IsDiscrete`: structures of nullhomotopies,
  morphisms, and discrete structures.
- `PaperLib.CategoryTheory.MorphismProperty.IsIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.trivialObj`,
  `PaperLib.CategoryTheory.ObjectProperty.idealOf`,
  `PaperLib.CategoryTheory.MorphismProperty.IsClosedIdeal`,
  `PaperLib.CategoryTheory.retractClosedOrderIsoClosedIdeal`: two-sided and closed morphism ideals
  and the order isomorphism with retract-closed object properties.
- `PaperLib.CategoryTheory.NullhomotopyStructure.associatedIdeal`,
  `PaperLib.CategoryTheory.MorphismProperty.toNullhomotopyStructure`,
  `PaperLib.CategoryTheory.nullhomotopyToIdeal`, `PaperLib.CategoryTheory.idealToNullhomotopy`,
  `PaperLib.CategoryTheory.idealEquivDiscreteNullhomotopy`: reflective embedding of ideals as
  discrete nullhomotopy structures.
- `PaperLib.CategoryTheory.NullhomotopyStructure.ofFunctor`,
  `PaperLib.CategoryTheory.NullhomotopyStructure.ofPreradical`,
  `PaperLib.CategoryTheory.NullhomotopyStructure.ofPrecoradical`,
  `PaperLib.CategoryTheory.NullhomotopyStructure.ofBipreradical`: functor and pre-(co)radical
  nullhomotopy structures.
- `PaperLib.CategoryTheory.Arrow.idFunc`, `PaperLib.CategoryTheory.Arrow.adjunctionTriple`,
  `PaperLib.CategoryTheory.Arrow.nullhomotopyStructure`,
  `PaperLib.CategoryTheory.Arrow.associatedIdeal`: pre-pointed adjoint triple and diagonal-filler
  nullhomotopy structure on `Arrow A`.

## Main results

- `PaperLib.CategoryTheory.NullhomotopyStructure.isIso_iff_bijective`: componentwise bijection
  characterization of isomorphisms in `NullhomotopyStructure B`.
- `PaperLib.CategoryTheory.ObjectProperty.trivialObj_idealOf_eq_retractClosure`,
  `PaperLib.CategoryTheory.MorphismProperty.le_idealOf_trivialObj_iff`: Galois correspondence
  properties of ideals and retract-closed object classes.
- `PaperLib.CategoryTheory.nullhomotopyIdealAdj`: reflection adjunction
  `nullhomotopyToIdeal B ⊣ idealToNullhomotopy B`.
- `PaperLib.CategoryTheory.Adjunction.Triple.bipreradicalIsoPrecoradical`,
  `PaperLib.CategoryTheory.Adjunction.Triple.bipreradicalIsoPreradical`,
  `PaperLib.CategoryTheory.Adjunction.Triple.precoradicalIsoPreradical`,
  `PaperLib.CategoryTheory.Adjunction.Triple.epi_adj₁_unit_iff_mono_adj₂_counit`,
  `PaperLib.CategoryTheory.Adjunction.Triple.associatedIdeal_ofPrecoradical_eq_ofFunctor`:
  comparison isomorphisms and associated ideals for pre-pointed adjoint triples.
- `PaperLib.CategoryTheory.isEmpty_precoradical_hom_ofFunctor_type`,
  `PaperLib.CategoryTheory.isEmpty_retract_precoradical_ofFunctor_type`: obstruction witnesses for
  global sections into factorization nullhomotopies.


## References

- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia Math. Appl. **50**, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
- Marco Grandis, *On the categorical foundations of homological and homotopical algebra*,
  Cah. Topol. Géom. Différ. Catég. **33** (1992), 135–175.
- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Grad. Texts in Math.
  **5**, Springer-Verlag, 1998, doi:10.1007/978-1-4757-4721-8.
- Daniel G. Quillen, *Homotopical Algebra*, Lecture Notes in Math. **43**, Springer-Verlag, 1967,
  doi:10.1007/bfb0097438.
* Sandra Mantovani, Mariano Messora, Enrico M. Vitale, *Homotopy torsion theories*,
  arXiv:2308.16843 (2023) (source licensed under CC BY 4.0).

## Tags

category theory, nullhomotopy, morphism ideal, pre-pointed category, adjoint triple
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/-! ## Structures of nullhomotopies -/

/-- A structure of nullhomotopies `Θ` on a category `B` assigns to every morphism `g : X ⟶ Y` a
type `Θ.hom g` of nullhomotopies on `g`, with associative and unital two-sided whiskering. -/
structure NullhomotopyStructure.{w, v, u} (B : Type u) [Category.{v} B] :
    Type (max u v (w + 1)) where
  /-- The type of nullhomotopies on a morphism `g : X ⟶ Y`. -/
  hom {X Y : B} (g : X ⟶ Y) : Type w
  /-- Two-sided whiskering of a nullhomotopy `φ` on `g` by `f : W ⟶ X` and `h : Y ⟶ Z`. -/
  whisker {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X) (φ : hom g) (h : Y ⟶ Z) : hom (f ≫ g ≫ h)
  /-- Whiskering by identity morphisms on both sides acts as the identity up to `HEq`. -/
  whisker_id {X Y : B} {g : X ⟶ Y} (φ : hom g) : HEq (whisker (𝟙 X) φ (𝟙 Y)) φ
  /-- Whiskering is compatible with composition on both sides up to `HEq`. -/
  whisker_comp {V W X Y Z U : B} {g : X ⟶ Y} (f' : V ⟶ W) (f : W ⟶ X) (φ : hom g)
      (h : Y ⟶ Z) (h' : Z ⟶ U) :
      HEq (whisker (f' ≫ f) φ (h ≫ h')) (whisker f' (whisker f φ h) h')

namespace NullhomotopyStructure
section Basic
universe w v u
variable {B : Type u} [Category.{v} B] (Θ : NullhomotopyStructure.{w} B) {V W X Y Z U : B}

/-- Reindex a nullhomotopy along an equality `g₁ = g₂` of parallel morphisms. -/
@[expose]
def congr {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (φ : Θ.hom g₁) : Θ.hom g₂ := h ▸ φ

lemma congr_def {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (φ : Θ.hom g₁) : Θ.congr h φ = h ▸ φ := rfl

@[simp, grind =] lemma congr_rfl {g : X ⟶ Y} (φ : Θ.hom g) : Θ.congr rfl φ = φ := rfl

@[simp, grind =] lemma congr_congr {g₁ g₂ g₃ : X ⟶ Y} (h₁ : g₁ = g₂) (h₂ : g₂ = g₃)
    (φ : Θ.hom g₁) : Θ.congr h₂ (Θ.congr h₁ φ) = Θ.congr (h₁.trans h₂) φ := by subst h₁ h₂; rfl

lemma congr_eq_iff_heq {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) {φ : Θ.hom g₁} {ψ : Θ.hom g₂} :
    Θ.congr h φ = ψ ↔ HEq φ ψ := by subst h; exact ⟨heq_of_eq, eq_of_heq⟩

lemma congr_eq_iff {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) {φ : Θ.hom g₁} {ψ : Θ.hom g₂} :
    Θ.congr h φ = ψ ↔ φ = Θ.congr h.symm ψ := by subst h; rfl

@[simp, grind =] lemma congr_inj {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) {φ₁ φ₂ : Θ.hom g₁} :
    Θ.congr h φ₁ = Θ.congr h φ₂ ↔ φ₁ = φ₂ := by subst h; rfl

@[simp] lemma congr_whisker_id {g : X ⟶ Y} (φ : Θ.hom g) (h : 𝟙 X ≫ g ≫ 𝟙 Y = g) :
    Θ.congr h (Θ.whisker (𝟙 X) φ (𝟙 Y)) = φ := (Θ.congr_eq_iff_heq h).2 (Θ.whisker_id φ)

@[simp] lemma congr_whisker_comp {g : X ⟶ Y} (f' : V ⟶ W) (f : W ⟶ X) (φ : Θ.hom g) (h : Y ⟶ Z)
    (h' : Z ⟶ U) (e : (f' ≫ f) ≫ g ≫ h ≫ h' = f' ≫ (f ≫ g ≫ h) ≫ h') :
    Θ.congr e (Θ.whisker (f' ≫ f) φ (h ≫ h')) = Θ.whisker f' (Θ.whisker f φ h) h' :=
  (Θ.congr_eq_iff_heq e).2 (Θ.whisker_comp f' f φ h h')

@[simp] lemma whisker_congr {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂) (f : W ⟶ X) (φ : Θ.hom g₁) (h : Y ⟶ Z) :
    Θ.whisker f (Θ.congr e φ) h = Θ.congr (by rw [e]) (Θ.whisker f φ h) := by subst e; rfl

/-- Left whiskering of a nullhomotopy `φ` on `g : X ⟶ Y` by `f : W ⟶ X`. -/
@[expose]
def whiskerLeft {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ.hom g) : Θ.hom (f ≫ g) :=
  Θ.congr (by rw [Category.comp_id]) (Θ.whisker f φ (𝟙 Y))

/-- Right whiskering of a nullhomotopy `φ` on `g : X ⟶ Y` by `h : Y ⟶ Z`. -/
@[expose]
def whiskerRight {g : X ⟶ Y} (φ : Θ.hom g) (h : Y ⟶ Z) : Θ.hom (g ≫ h) :=
  Θ.congr (by rw [Category.id_comp]) (Θ.whisker (𝟙 X) φ h)

lemma whiskerLeft_def {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ.hom g) :
    Θ.whiskerLeft f φ = Θ.congr (by rw [Category.comp_id]) (Θ.whisker f φ (𝟙 Y)) := rfl

lemma whiskerRight_def {g : X ⟶ Y} (φ : Θ.hom g) (h : Y ⟶ Z) :
    Θ.whiskerRight φ h = Θ.congr (by rw [Category.id_comp]) (Θ.whisker (𝟙 X) φ h) := rfl

private lemma heq_congr {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (φ : Θ.hom g₁) :
    HEq (Θ.congr h φ) φ := by subst h; rfl

private lemma heq_whisker {f₁ f₂ : W ⟶ X} {g₁ g₂ : X ⟶ Y} {h₁ h₂ : Y ⟶ Z}
    {φ₁ : Θ.hom g₁} {φ₂ : Θ.hom g₂} (hf : f₁ = f₂) (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂) (hh : h₁ = h₂) :
    HEq (Θ.whisker f₁ φ₁ h₁) (Θ.whisker f₂ φ₂ h₂) := by subst hf hg hh; cases eq_of_heq hφ; rfl

@[simp] lemma whiskerLeft_congr {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂) (f : W ⟶ X) (φ : Θ.hom g₁) :
    Θ.whiskerLeft f (Θ.congr e φ) = Θ.congr (by rw [e]) (Θ.whiskerLeft f φ) := by subst e; rfl

@[simp] lemma whiskerRight_congr {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂) (φ : Θ.hom g₁) (h : Y ⟶ Z) :
    Θ.whiskerRight (Θ.congr e φ) h = Θ.congr (by rw [e]) (Θ.whiskerRight φ h) := by subst e; rfl

@[simp] lemma congr_whiskerLeft_id {g : X ⟶ Y} (φ : Θ.hom g) (e : 𝟙 X ≫ g = g) :
    Θ.congr e (Θ.whiskerLeft (𝟙 X) φ) = φ := by simp [whiskerLeft]

@[simp] lemma congr_whiskerRight_id {g : X ⟶ Y} (φ : Θ.hom g) (e : g ≫ 𝟙 Y = g) :
    Θ.congr e (Θ.whiskerRight φ (𝟙 Y)) = φ := by simp [whiskerRight]

@[simp] lemma congr_whiskerLeft_comp {g : X ⟶ Y} (f' : V ⟶ W) (f : W ⟶ X) (φ : Θ.hom g)
    (e : (f' ≫ f) ≫ g = f' ≫ f ≫ g) :
    Θ.congr e (Θ.whiskerLeft (f' ≫ f) φ) = Θ.whiskerLeft f' (Θ.whiskerLeft f φ) :=
  (Θ.congr_eq_iff_heq e).2 <| ((Θ.heq_congr _ _).trans
    (Θ.heq_whisker rfl rfl HEq.rfl (Category.id_comp _).symm)).trans <|
    (Θ.whisker_comp f' f φ (𝟙 Y) (𝟙 Y)).trans <|
    (Θ.heq_whisker rfl (by simp) (Θ.heq_congr _ _).symm rfl).trans (Θ.heq_congr _ _).symm

@[simp] lemma congr_whiskerRight_comp {g : X ⟶ Y} (φ : Θ.hom g) (h : Y ⟶ Z) (h' : Z ⟶ U)
    (e : g ≫ h ≫ h' = (g ≫ h) ≫ h') :
    Θ.congr e (Θ.whiskerRight φ (h ≫ h')) = Θ.whiskerRight (Θ.whiskerRight φ h) h' :=
  (Θ.congr_eq_iff_heq e).2 <| ((Θ.heq_congr _ _).trans
    (Θ.heq_whisker (Category.id_comp _).symm rfl HEq.rfl rfl)).trans <|
    (Θ.whisker_comp (𝟙 X) (𝟙 X) φ h h').trans <|
    (Θ.heq_whisker rfl (by simp) (Θ.heq_congr _ _).symm rfl).trans (Θ.heq_congr _ _).symm

/-- Ternary whiskering equals iterated left and right whiskering. -/
lemma whisker_eq_whiskerLeft_whiskerRight {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ.hom g) (h : Y ⟶ Z) :
    Θ.whisker f φ h = Θ.whiskerLeft f (Θ.whiskerRight φ h) :=
  eq_of_heq <| (Θ.heq_whisker (Category.comp_id _).symm rfl HEq.rfl (Category.comp_id _).symm).trans
    ((Θ.whisker_comp f (𝟙 X) φ h (𝟙 Z)).trans
      ((Θ.heq_whisker rfl (by simp) (Θ.heq_congr _ _).symm rfl).trans (Θ.heq_congr _ _).symm))

@[simp] lemma congr_whiskerRight_whiskerLeft {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ.hom g) (h : Y ⟶ Z)
    (e : (f ≫ g) ≫ h = f ≫ g ≫ h) :
    Θ.congr e (Θ.whiskerRight (Θ.whiskerLeft f φ) h) = Θ.whiskerLeft f (Θ.whiskerRight φ h) := by
  rw [← Θ.whisker_eq_whiskerLeft_whiskerRight]
  exact (Θ.congr_eq_iff_heq e).2 <| ((Θ.heq_congr _ _).trans
    (Θ.heq_whisker rfl (by simp) (Θ.heq_congr _ _) rfl)).trans <|
    (Θ.whisker_comp (𝟙 W) f φ (𝟙 Y) h).symm.trans
      (Θ.heq_whisker (Category.id_comp _) rfl HEq.rfl (Category.id_comp _))

/-- Combine two successive reindexed left whiskerings into a single left whiskering. -/
lemma congr_whiskerLeft_congr_whiskerLeft {g : X ⟶ Y} {k : W ⟶ Y} {l : V ⟶ Y}
    (f' : V ⟶ W) (f : W ⟶ X) (hk : f ≫ g = k) (hl : f' ≫ k = l) (φ : Θ.hom g) :
    Θ.congr hl (Θ.whiskerLeft f' (Θ.congr hk (Θ.whiskerLeft f φ))) =
      Θ.congr (by rw [Category.assoc, hk, hl]) (Θ.whiskerLeft (f' ≫ f) φ) := by
  rw [whiskerLeft_congr, congr_congr, ← congr_whiskerLeft_comp (e := Category.assoc f' f g),
    congr_congr]

/-- Combine two successive reindexed right whiskerings into a single right whiskering. -/
lemma congr_whiskerRight_congr_whiskerRight {g : X ⟶ Y} {k : X ⟶ Z} {l : X ⟶ U}
    (h : Y ⟶ Z) (h' : Z ⟶ U) (hk : g ≫ h = k) (hl : k ≫ h' = l) (φ : Θ.hom g) :
    Θ.congr hl (Θ.whiskerRight (Θ.congr hk (Θ.whiskerRight φ h)) h') =
      Θ.congr (by rw [← Category.assoc, hk, hl]) (Θ.whiskerRight φ (h ≫ h')) := by
  rw [whiskerRight_congr, congr_congr,
    ← congr_whiskerRight_comp (e := (Category.assoc g h h').symm), congr_congr]

/-- Construct a `NullhomotopyStructure` from binary left and right whiskering operations. -/
@[expose, implicit_reducible]
def ofWhiskerLeftRight (hom : ∀ {X Y : B}, (X ⟶ Y) → Type w)
    (wL : ∀ {W X Y : B} {g : X ⟶ Y} (f : W ⟶ X), hom g → hom (f ≫ g))
    (wR : ∀ {X Y Z : B} {g : X ⟶ Y}, hom g → (h : Y ⟶ Z) → hom (g ≫ h))
    (hLi : ∀ {X Y : B} {g : X ⟶ Y} (φ : hom g), HEq (wL (𝟙 X) φ) φ)
    (hRi : ∀ {X Y : B} {g : X ⟶ Y} (φ : hom g), HEq (wR φ (𝟙 Y)) φ)
    (hLc : ∀ {V W X Y : B} {g : X ⟶ Y} (f' : V ⟶ W) (f : W ⟶ X) (φ : hom g),
      HEq (wL (f' ≫ f) φ) (wL f' (wL f φ)))
    (hRc : ∀ {X Y Z U : B} {g : X ⟶ Y} (φ : hom g) (h : Y ⟶ Z) (h' : Z ⟶ U),
      HEq (wR φ (h ≫ h')) (wR (wR φ h) h'))
    (hLR : ∀ {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X) (φ : hom g) (h : Y ⟶ Z),
      HEq (wR (wL f φ) h) (wL f (wR φ h))) : NullhomotopyStructure.{w} B where
  hom := @hom
  whisker f φ h := wL f (wR φ h)
  whisker_id φ := (hLi (wR φ (𝟙 _))).trans (hRi φ)
  whisker_comp f' f φ h h' := by
    have hwL : ∀ {A C D : B} (k : A ⟶ C) {m₁ m₂ : C ⟶ D} {a₁ : hom m₁} {a₂ : hom m₂},
        m₁ = m₂ → HEq a₁ a₂ → HEq (wL k a₁) (wL k a₂) := by
      rintro _ _ _ _ _ _ _ _ rfl ha; cases eq_of_heq ha; rfl
    exact (hLc f' f (wR φ (h ≫ h'))).trans <|
      (hwL f' (by rw [Category.assoc]) (hwL f (Category.assoc _ h h').symm (hRc φ h h'))).trans
        (hwL f' (Category.assoc f _ h').symm (hLR f (wR φ h) h').symm)

@[simp] lemma ofWhiskerLeftRight_whiskerLeft
    {hom : ∀ {X Y : B}, (X ⟶ Y) → Type w} {wL wR hLi hRi hLc hRc hLR} {g : X ⟶ Y} (f : W ⟶ X)
    (φ : hom g) : (ofWhiskerLeftRight hom wL wR hLi hRi hLc hRc hLR).whiskerLeft f φ = wL f φ := by
  have hwL : ∀ {m : X ⟶ Y} (a : hom m), m = g → HEq a φ → HEq (wL f a) (wL f φ) := by
    rintro _ _ rfl ha; cases eq_of_heq ha; rfl
  exact eq_of_heq ((heq_congr _ _ _).trans (hwL _ (Category.comp_id g) (hRi φ)))

@[simp] lemma ofWhiskerLeftRight_whiskerRight
    {hom : ∀ {X Y : B}, (X ⟶ Y) → Type w} {wL wR hLi hRi hLc hRc hLR} {g : X ⟶ Y} (φ : hom g)
    (h : Y ⟶ Z) : (ofWhiskerLeftRight hom wL wR hLi hRi hLc hRc hLR).whiskerRight φ h = wR φ h :=
  eq_of_heq ((heq_congr _ _ _).trans (hLi (wR φ h)))
end Basic

section Category
universe w v u
variable {B : Type u} [Category.{v} B] {W X Y Z : B}

/-- A morphism `I : Θ ⟶ Θ'` of structures of nullhomotopies on `B` is a family of maps
`I.app g : Θ.hom g → Θ'.hom g` commuting with two-sided whiskering. -/
@[ext]
structure Hom (Θ Θ' : NullhomotopyStructure.{w} B) : Type (max u v w) where
  /-- The component map on nullhomotopies over `g : X ⟶ Y`. -/
  app {X Y : B} (g : X ⟶ Y) : Θ.hom g → Θ'.hom g
  /-- Compatibility with two-sided whiskering. -/
  map_whisker {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ.hom g) (h : Y ⟶ Z) :
      app (f ≫ g ≫ h) (Θ.whisker f φ h) = Θ'.whisker f (app g φ) h := by cat_disch
attribute [simp] Hom.map_whisker
instance : Category.{max u v w} (NullhomotopyStructure.{w} B) where
  Hom := Hom
  id _ := ⟨fun _ φ ↦ φ, fun _ _ _ ↦ rfl⟩
  comp I J := ⟨fun g φ ↦ J.app g (I.app g φ), fun f φ h ↦ by rw [I.map_whisker, J.map_whisker]⟩

@[simp] lemma id_app (Θ : NullhomotopyStructure.{w} B) (g : X ⟶ Y) (φ : Θ.hom g) :
    (𝟙 Θ : Θ ⟶ Θ).app g φ = φ := rfl

@[simp] lemma comp_app {Θ₁ Θ₂ Θ₃ : NullhomotopyStructure.{w} B} (I : Θ₁ ⟶ Θ₂) (J : Θ₂ ⟶ Θ₃)
    (g : X ⟶ Y) (φ : Θ₁.hom g) : (I ≫ J).app g φ = J.app g (I.app g φ) := rfl

@[ext] lemma hom_ext {Θ Θ' : NullhomotopyStructure.{w} B} {I J : Θ ⟶ Θ'}
    (h : ∀ ⦃X Y : B⦄ (g : X ⟶ Y) (φ : Θ.hom g), I.app g φ = J.app g φ) : I = J :=
  Hom.ext (funext fun _ ↦ funext fun _ ↦ funext fun g ↦ funext fun φ ↦ h g φ)

@[simp] lemma Hom.map_congr {Θ Θ' : NullhomotopyStructure.{w} B} (I : Θ ⟶ Θ')
    {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂) (φ : Θ.hom g₁) :
    I.app g₂ (Θ.congr h φ) = Θ'.congr h (I.app g₁ φ) := by subst h; rfl

@[simp] lemma Hom.map_whiskerLeft {Θ Θ' : NullhomotopyStructure.{w} B} (I : Θ ⟶ Θ') {g : X ⟶ Y}
    (f : W ⟶ X) (φ : Θ.hom g) :
    I.app (f ≫ g) (Θ.whiskerLeft f φ) = Θ'.whiskerLeft f (I.app g φ) := by simp [whiskerLeft]

@[simp] lemma Hom.map_whiskerRight {Θ Θ' : NullhomotopyStructure.{w} B} (I : Θ ⟶ Θ') {g : X ⟶ Y}
    (φ : Θ.hom g) (h : Y ⟶ Z) :
    I.app (g ≫ h) (Θ.whiskerRight φ h) = Θ'.whiskerRight (I.app g φ) h := by simp [whiskerRight]

/-- Construct an isomorphism in `NullhomotopyStructure B` from compatible equivalences. -/
@[expose]
def isoOfEquiv {Θ Θ' : NullhomotopyStructure.{w} B}
    (e : ∀ ⦃X Y : B⦄ (g : X ⟶ Y), Θ.hom g ≃ Θ'.hom g)
    (h : ∀ ⦃W X Y Z : B⦄ ⦃g : X ⟶ Y⦄ (f : W ⟶ X) (φ : Θ.hom g) (k : Y ⟶ Z),
      e (f ≫ g ≫ k) (Θ.whisker f φ k) = Θ'.whisker f (e g φ) k) : Θ ≅ Θ' where
  hom := ⟨fun g ↦ e g, fun f φ k ↦ h f φ k⟩
  inv := ⟨fun g ↦ (e g).symm, fun f ψ k ↦ (e _).injective (by simp [h])⟩
  hom_inv_id := by ext X Y g φ; simp
  inv_hom_id := by ext X Y g ψ; simp

/-- A morphism of nullhomotopy structures is an isomorphism iff every component is bijective. -/
theorem isIso_iff_bijective {Θ Θ' : NullhomotopyStructure.{w} B} (I : Θ ⟶ Θ') :
    IsIso I ↔ ∀ ⦃X Y : B⦄ (g : X ⟶ Y), Function.Bijective (I.app g) := by
  refine ⟨fun _ _ _ g ↦ ⟨fun φ₁ φ₂ h ↦ ?_, fun ψ ↦ ⟨(inv I).app g ψ, ?_⟩⟩, fun hI ↦ ?_⟩
  · have h1 : (I ≫ inv I).app g φ₁ = φ₁ := by rw [IsIso.hom_inv_id]; rfl
    have h2 : (I ≫ inv I).app g φ₂ = φ₂ := by rw [IsIso.hom_inv_id]; rfl
    rw [← h1, ← h2, comp_app, comp_app, h]
  · change (inv I ≫ I).app g ψ = ψ; rw [IsIso.inv_hom_id]; rfl
  · classical
    let iso := isoOfEquiv (fun _ _ g ↦ Equiv.ofBijective (I.app g) (hI g))
      (fun _ _ _ _ _ f φ k ↦ I.map_whisker f φ k)
    exact (show I = iso.hom by ext X Y g φ; rfl) ▸ inferInstance

/-- Lift a structure of nullhomotopies to a higher universe. -/
@[expose, implicit_reducible]
def ulift.{w₁, w₂, v', u'} {B : Type u'} [Category.{v'} B]
    (Θ : NullhomotopyStructure.{w₂} B) : NullhomotopyStructure.{max w₂ w₁} B where
  hom g := ULift.{w₁} (Θ.hom g)
  whisker f φ h := ULift.up (Θ.whisker f φ.down h)
  whisker_id φ := by
    have hu : ∀ {X Y : B} {g₁ g₂ : X ⟶ Y} {a : Θ.hom g₁} {b : Θ.hom g₂},
        g₁ = g₂ → HEq a b → HEq (ULift.up.{w₁} a) (ULift.up.{w₁} b) := by
      rintro _ _ _ _ _ _ rfl h; cases eq_of_heq h; rfl
    exact hu (by simp) (Θ.whisker_id φ.down)
  whisker_comp f' f φ h h' := by
    have hu : ∀ {X Y : B} {g₁ g₂ : X ⟶ Y} {a : Θ.hom g₁} {b : Θ.hom g₂},
        g₁ = g₂ → HEq a b → HEq (ULift.up.{w₁} a) (ULift.up.{w₁} b) := by
      rintro _ _ _ _ _ _ rfl h; cases eq_of_heq h; rfl
    exact hu (by simp only [Category.assoc]) (Θ.whisker_comp f' f φ.down h h')

@[simp] lemma ulift_whisker_down.{w₁, w₂, v', u'} {B : Type u'} [Category.{v'} B]
    (Θ : NullhomotopyStructure.{w₂} B) {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X)
    (φ : (Θ.ulift.{w₁}).hom g) (h : Y ⟶ Z) :
    ((Θ.ulift.{w₁}).whisker f φ h).down = Θ.whisker f φ.down h := rfl

/-- The terminal structure of nullhomotopies on `B`, assigning `PUnit` to every morphism. -/
@[expose, implicit_reducible]
def terminal.{w₁, v', u'} (B : Type u') [Category.{v'} B] : NullhomotopyStructure.{w₁} B where
  hom _ := PUnit.{w₁ + 1}
  whisker _ _ _ := PUnit.unit
  whisker_id _ := HEq.rfl
  whisker_comp _ _ _ _ _ := HEq.rfl

/-- `NullhomotopyStructure.terminal B` is a terminal object in `NullhomotopyStructure B`. -/
@[expose]
def isTerminalTerminal.{w₁, v', u'} (B : Type u') [Category.{v'} B] :
    Limits.IsTerminal (NullhomotopyStructure.terminal.{w₁} B) :=
  Limits.IsTerminal.ofUniqueHom (fun _ ↦ ⟨fun _ _ ↦ PUnit.unit, fun _ _ _ ↦ rfl⟩)
    (fun _ _ ↦ by ext X Y g φ; rfl)

/-- Any nullhomotopy structure whose fibers are all `Unique` is terminal. -/
@[expose]
def isTerminalOfUnique (Θ : NullhomotopyStructure.{w} B)
    (h : ∀ ⦃X Y : B⦄ (g : X ⟶ Y), Unique (Θ.hom g)) : Limits.IsTerminal Θ :=
  (isTerminalTerminal.{w} B).ofIso
    (isoOfEquiv (fun _ _ g ↦ ⟨fun _ ↦ (h g).default, fun _ ↦ PUnit.unit, fun _ ↦ rfl,
        fun φ ↦ ((h g).uniq φ).symm⟩)
      (fun _ _ _ _ _ _ _ _ ↦ ((h _).uniq _).trans ((h _).uniq _).symm))

/-- A nullhomotopy structure `Θ` on `B` is discrete if every `Θ.hom g` is subsingleton. -/
@[expose]
def IsDiscrete (Θ : NullhomotopyStructure.{w} B) : Prop :=
  ∀ ⦃X Y : B⦄ (g : X ⟶ Y), Subsingleton (Θ.hom g)

@[grind =] lemma isDiscrete_iff (Θ : NullhomotopyStructure.{w} B) :
    Θ.IsDiscrete ↔ ∀ ⦃X Y : B⦄ (g : X ⟶ Y) (φ ψ : Θ.hom g), φ = ψ :=
  ⟨fun h _ _ g φ ψ ↦ (h g).elim φ ψ, fun h _ _ g ↦ ⟨h g⟩⟩

@[expose]
instance : ObjectProperty.IsStableUnderRetracts (NullhomotopyStructure.IsDiscrete (B := B)) where
  of_retract r hΘ _ _ g := ⟨fun φ ψ ↦ by
    have := hΘ g
    have h1 : (r.i ≫ r.r).app g φ = φ := by rw [r.retract]; rfl
    have h2 : (r.i ≫ r.r).app g ψ = ψ := by rw [r.retract]; rfl
    rw [← h1, ← h2, comp_app, comp_app, Subsingleton.elim (r.i.app g φ) (r.i.app g ψ)]⟩

/-- Discreteness is inherited by retracts in `NullhomotopyStructure B`. -/
lemma IsDiscrete.of_retract {Θ Θ' : NullhomotopyStructure.{w} B} (r : Retract Θ Θ')
    (hΘ' : Θ'.IsDiscrete) : Θ.IsDiscrete := ObjectProperty.prop_of_retract _ r hΘ'

/-- Discreteness is invariant under isomorphism in `NullhomotopyStructure B`. -/
lemma isDiscrete_iff_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') :
    Θ.IsDiscrete ↔ Θ'.IsDiscrete :=
  ⟨IsDiscrete.of_retract (Retract.ofIso e.symm), IsDiscrete.of_retract (Retract.ofIso e)⟩

@[simp] lemma isDiscrete_terminal.{w₁, v', u'} (B : Type u') [Category.{v'} B] :
    (NullhomotopyStructure.terminal.{w₁} B).IsDiscrete := fun _ _ _ ↦ ⟨fun _ _ ↦ rfl⟩

@[simp] lemma isDiscrete_ulift_iff.{w₁, w₂, v', u'} {B : Type u'} [Category.{v'} B]
    (Θ : NullhomotopyStructure.{w₂} B) : (Θ.ulift.{w₁}).IsDiscrete ↔ Θ.IsDiscrete :=
  ⟨fun h _ _ g ↦ ⟨fun φ ψ ↦ congrArg ULift.down ((h g).elim (ULift.up φ) (ULift.up ψ))⟩,
    fun h _ _ g ↦ ⟨fun φ ψ ↦ ULift.ext ((h g).elim φ.down ψ.down)⟩⟩
end Category
end NullhomotopyStructure

/-! ## Two-sided ideals of morphisms and closed ideals -/

section Ideals
universe v u
variable {B : Type u} [Category.{v} B]

namespace MorphismProperty
/-- A morphism property `Z` is a two-sided ideal if closed under pre- and post-composition. -/
class IsIdeal (Z : MorphismProperty B) : Prop where
  /-- Closure under precomposition with an arbitrary morphism. -/
  precomp {W X Y : B} {g : X ⟶ Y} (f : W ⟶ X) (hg : Z g) : Z (f ≫ g)
  /-- Closure under postcomposition with an arbitrary morphism. -/
  postcomp {X Y Z' : B} {g : X ⟶ Y} (hg : Z g) (h : Y ⟶ Z') : Z (g ≫ h)

/-- Two-sided whiskering preserves membership in an ideal. -/
lemma IsIdeal.whisker {Z : MorphismProperty B} [IsIdeal Z]
    {W X Y Z' : B} {g : X ⟶ Y} (f : W ⟶ X) (hg : Z g) (h : Y ⟶ Z') : Z (f ≫ g ≫ h) :=
  IsIdeal.precomp f (IsIdeal.postcomp hg h)

/-- Construct `IsIdeal Z` from closure under two-sided whiskering. -/
lemma IsIdeal.of_whisker (Z : MorphismProperty B)
    (h : ∀ ⦃W X Y Z' : B⦄ (f : W ⟶ X) ⦃g : X ⟶ Y⦄, Z g → ∀ (k : Y ⟶ Z'), Z (f ≫ g ≫ k)) :
    IsIdeal Z := ⟨fun f hg ↦ by simpa using h f hg (𝟙 _), fun hg k ↦ by simpa using h (𝟙 _) hg k⟩
section
open scoped PaperLib.CategoryTheory.MorphismProperty
scoped instance (Z : MorphismProperty B) [IsIdeal Z] : Z.RespectsLeft ⊤ :=
  ⟨fun i _ _ hf ↦ IsIdeal.precomp i hf⟩

scoped instance (Z : MorphismProperty B) [IsIdeal Z] : Z.RespectsRight ⊤ :=
  ⟨fun i _ _ hf ↦ IsIdeal.postcomp hf i⟩

scoped instance (Z : MorphismProperty B) [IsIdeal Z] : Z.Respects ⊤ := ⟨⟩

/-- A morphism property is a two-sided ideal if and only if it respects `⊤` on both sides. -/
theorem isIdeal_iff_respects_top (Z : MorphismProperty B) : IsIdeal Z ↔ Z.Respects ⊤ :=
  ⟨fun _ ↦ inferInstance, fun h ↦ ⟨fun f hg ↦ h.precomp f trivial _ hg,
    fun hg k ↦ h.postcomp k trivial _ hg⟩⟩

scoped instance (Z : MorphismProperty B) [IsIdeal Z] :
    Z.RespectsLeft (CategoryTheory.MorphismProperty.isomorphisms B) :=
  ⟨fun e _ _ hf ↦ IsIdeal.precomp e hf⟩

scoped instance (Z : MorphismProperty B) [IsIdeal Z] :
    Z.RespectsRight (CategoryTheory.MorphismProperty.isomorphisms B) :=
  ⟨fun e _ _ hf ↦ IsIdeal.postcomp hf e⟩

scoped instance (Z : MorphismProperty B) [IsIdeal Z] : Z.RespectsIso := ⟨⟩
end
@[expose]
instance : IsIdeal (⊥ : MorphismProperty B) := ⟨fun _ hg ↦ hg.elim, fun hg _ ↦ hg.elim⟩

@[expose]
instance : IsIdeal (⊤ : MorphismProperty B) := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

@[expose]
instance (Z₁ Z₂ : MorphismProperty B) [IsIdeal Z₁] [IsIdeal Z₂] : IsIdeal (Z₁ ⊓ Z₂) :=
  ⟨fun f hg ↦ ⟨IsIdeal.precomp f hg.1, IsIdeal.precomp f hg.2⟩,
    fun hg h ↦ ⟨IsIdeal.postcomp hg.1 h, IsIdeal.postcomp hg.2 h⟩⟩

@[expose]
instance (Z₁ Z₂ : MorphismProperty B) [IsIdeal Z₁] [IsIdeal Z₂] : IsIdeal (Z₁ ⊔ Z₂) :=
  ⟨fun f hg ↦ hg.imp (IsIdeal.precomp f) (IsIdeal.precomp f),
    fun hg h ↦ hg.imp (fun h₁ ↦ IsIdeal.postcomp h₁ h) (fun h₂ ↦ IsIdeal.postcomp h₂ h)⟩

/-- The object property of `Z`-trivial objects: objects `X` with `Z (𝟙 X)`. -/
@[expose]
def trivialObj (Z : MorphismProperty B) : ObjectProperty B := fun X ↦ Z (𝟙 X)

@[simp, grind =] lemma trivialObj_iff (Z : MorphismProperty B) (X : B) :
    trivialObj Z X ↔ Z (𝟙 X) := Iff.rfl

/-- `trivialObj` is monotone with respect to inclusion of morphism properties. -/
lemma monotone_trivialObj : Monotone (trivialObj (B := B)) := fun _ _ h _ hX ↦ h _ hX

@[expose]
instance isStableUnderRetracts_trivialObj (Z : MorphismProperty B) [IsIdeal Z] :
    (trivialObj Z).IsStableUnderRetracts :=
  ⟨fun r hY ↦ by simpa [trivialObj] using IsIdeal.whisker r.i hY r.r⟩
end MorphismProperty

namespace ObjectProperty
/-- The two-sided ideal of morphisms factoring through an object satisfying `P`. -/
@[expose]
def idealOf (P : ObjectProperty B) : MorphismProperty B := fun _ _ g ↦ P.FactorsThrough g

@[simp, grind =] lemma idealOf_iff (P : ObjectProperty B) {X Y : B} (g : X ⟶ Y) :
    idealOf P g ↔ P.FactorsThrough g := Iff.rfl

/-- `idealOf` is monotone with respect to inclusion of object properties. -/
lemma monotone_idealOf : Monotone (idealOf (B := B)) := fun _ _ h _ _ _ hg ↦ hg.mono h

@[expose]
instance isIdeal_idealOf (P : ObjectProperty B) : MorphismProperty.IsIdeal (idealOf P) :=
  ⟨fun f hg ↦ hg.comp_left f, fun hg h ↦ hg.comp_right h⟩

/-- Every object in `P` is `(idealOf P)`-trivial. -/
lemma le_trivialObj_idealOf (P : ObjectProperty B) :
    P ≤ MorphismProperty.trivialObj (idealOf P) := fun X hX ↦ by
  simpa [MorphismProperty.trivialObj, idealOf] using
    CategoryTheory.ObjectProperty.factorsThrough_comp P hX (𝟙 X) (𝟙 X)

/-- The `(idealOf P)`-trivial objects coincide with the retract closure `P.retractClosure`. -/
theorem trivialObj_idealOf_eq_retractClosure (P : ObjectProperty B) :
    MorphismProperty.trivialObj (idealOf P) = P.retractClosure := by
  ext X; simp only [MorphismProperty.trivialObj_iff, idealOf_iff,
    CategoryTheory.ObjectProperty.factorsThrough_iff,
    CategoryTheory.ObjectProperty.prop_retractClosure_iff]
  exact ⟨fun ⟨Q, hQ, i, p, h⟩ ↦ ⟨Q, hQ, ⟨⟨i, p, h.symm⟩⟩⟩,
    fun ⟨Q, hQ, ⟨r⟩⟩ ↦ ⟨Q, hQ, r.i, r.r, r.retract.symm⟩⟩

@[simp] lemma trivialObj_idealOf_eq_self (P : ObjectProperty B) [P.IsStableUnderRetracts] :
    MorphismProperty.trivialObj (idealOf P) = P := by
  rw [trivialObj_idealOf_eq_retractClosure, CategoryTheory.ObjectProperty.retractClosure_eq_self]

/-- `MorphismProperty.trivialObj (idealOf P)` is the smallest retract-closed object property
containing `P`. -/
lemma trivialObj_idealOf_le_iff (P Q : ObjectProperty B) [Q.IsStableUnderRetracts] :
    MorphismProperty.trivialObj (idealOf P) ≤ Q ↔ P ≤ Q := by
  rw [trivialObj_idealOf_eq_retractClosure, CategoryTheory.ObjectProperty.retractClosure_le_iff]
end ObjectProperty

namespace MorphismProperty
/-- Any morphism factoring through a `Z`-trivial object belongs to the ideal `Z`. -/
lemma idealOf_trivialObj_le (Z : MorphismProperty B) [IsIdeal Z] :
    ObjectProperty.idealOf (trivialObj Z) ≤ Z := by
  intro _ _ g hg
  obtain ⟨_, hQ, i, p, rfl⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ g).1 hg
  simpa using IsIdeal.whisker i hQ p

/-- A two-sided ideal `Z` is closed if every arrow in `Z` factors through `trivialObj Z`. -/
class IsClosedIdeal (Z : MorphismProperty B) : Prop extends IsIdeal Z where
  /-- Every morphism in `Z` factors through a `Z`-trivial object. -/
  le_idealOf_trivialObj : Z ≤ ObjectProperty.idealOf (trivialObj Z)

/-- A morphism property is a closed ideal iff it is an ideal equal to
`ObjectProperty.idealOf (trivialObj Z)`. -/
@[grind =] theorem isClosedIdeal_iff (Z : MorphismProperty B) :
    IsClosedIdeal Z ↔ IsIdeal Z ∧ Z = ObjectProperty.idealOf (trivialObj Z) :=
  ⟨fun h ↦ ⟨h.toIsIdeal, le_antisymm h.le_idealOf_trivialObj (idealOf_trivialObj_le Z)⟩,
    fun ⟨hI, hEq⟩ ↦ { toIsIdeal := hI, le_idealOf_trivialObj := hEq.le }⟩

lemma IsClosedIdeal.idealOf_trivialObj_eq (Z : MorphismProperty B) [IsClosedIdeal Z] :
    ObjectProperty.idealOf (trivialObj Z) = Z := ((isClosedIdeal_iff Z).1 inferInstance).2.symm

lemma IsClosedIdeal.mem_iff_factorsThrough_trivialObj (Z : MorphismProperty B) [IsClosedIdeal Z]
    {X Y : B} (g : X ⟶ Y) : Z g ↔ (trivialObj Z).FactorsThrough g := by
  rw [← ObjectProperty.idealOf_iff, IsClosedIdeal.idealOf_trivialObj_eq]

@[expose]
instance (P : ObjectProperty B) : IsClosedIdeal (ObjectProperty.idealOf P) :=
  ⟨ObjectProperty.monotone_idealOf (ObjectProperty.le_trivialObj_idealOf P)⟩

/-- For any two-sided ideal `Z'`, `ObjectProperty.idealOf (trivialObj Z')` is the greatest closed
ideal `≤ Z'`. -/
theorem le_idealOf_trivialObj_iff {Z Z' : MorphismProperty B} [IsClosedIdeal Z] [IsIdeal Z'] :
    Z ≤ ObjectProperty.idealOf (trivialObj Z') ↔ Z ≤ Z' :=
  ⟨fun h ↦ h.trans (idealOf_trivialObj_le Z'), fun h ↦ by
    rw [← IsClosedIdeal.idealOf_trivialObj_eq Z]
    exact ObjectProperty.monotone_idealOf (monotone_trivialObj h)⟩
end MorphismProperty

/-- Order isomorphism between retract-closed object properties and closed ideals on `B`. -/
@[expose]
def retractClosedOrderIsoClosedIdeal (B : Type u) [Category.{v} B] :
    { P : ObjectProperty B // P.IsStableUnderRetracts } ≃o
      { Z : MorphismProperty B // MorphismProperty.IsClosedIdeal Z } where
  toFun P := ⟨ObjectProperty.idealOf P.val, inferInstance⟩
  invFun Z := ⟨MorphismProperty.trivialObj Z.val, by have := Z.property.toIsIdeal; infer_instance⟩
  left_inv P := Subtype.ext (by
    have := P.property
    exact ObjectProperty.trivialObj_idealOf_eq_self P.val)
  right_inv Z := Subtype.ext (by
    have := Z.property
    exact MorphismProperty.IsClosedIdeal.idealOf_trivialObj_eq Z.val)
  map_rel_iff' {P Q} :=
    ⟨fun h ↦ by
      have := P.property
      have := Q.property
      simpa using MorphismProperty.monotone_trivialObj h,
      fun h ↦ ObjectProperty.monotone_idealOf h⟩

@[simp] lemma retractClosedOrderIsoClosedIdeal_apply (B : Type u) [Category.{v} B]
    (P : { P : ObjectProperty B // P.IsStableUnderRetracts }) :
    (retractClosedOrderIsoClosedIdeal B P).val = ObjectProperty.idealOf P.val := rfl

@[simp] lemma retractClosedOrderIsoClosedIdeal_symm_apply (B : Type u) [Category.{v} B]
    (Z : { Z : MorphismProperty B // MorphismProperty.IsClosedIdeal Z }) :
    ((retractClosedOrderIsoClosedIdeal B).symm Z).val = MorphismProperty.trivialObj Z.val := rfl
end Ideals

/-! ## Discrete structures of nullhomotopies as a reflective subcategory -/

namespace NullhomotopyStructure
universe w v u
variable {B : Type u} [Category.{v} B]

/-- The two-sided ideal of morphisms admitting at least one nullhomotopy in `Θ`. -/
@[expose]
def associatedIdeal (Θ : NullhomotopyStructure.{w} B) : MorphismProperty B :=
  fun _ _ g ↦ Nonempty (Θ.hom g)

@[simp, grind =] lemma associatedIdeal_iff (Θ : NullhomotopyStructure.{w} B) {X Y : B}
    (g : X ⟶ Y) : Θ.associatedIdeal g ↔ Nonempty (Θ.hom g) := Iff.rfl

@[expose]
instance isIdeal_associatedIdeal (Θ : NullhomotopyStructure.{w} B) :
    MorphismProperty.IsIdeal Θ.associatedIdeal :=
  ⟨fun f ⟨φ⟩ ↦ ⟨Θ.whiskerLeft f φ⟩, fun ⟨φ⟩ h ↦ ⟨Θ.whiskerRight φ h⟩⟩

/-- Any morphism of nullhomotopy structures induces an inclusion of associated ideals. -/
lemma associatedIdeal_mono_of_hom {Θ Θ' : NullhomotopyStructure.{w} B} (I : Θ ⟶ Θ') :
    Θ.associatedIdeal ≤ Θ'.associatedIdeal := fun _ _ g ⟨φ⟩ ↦ ⟨I.app g φ⟩

/-- Retracts in `NullhomotopyStructure B` have the same associated ideal. -/
lemma associatedIdeal_eq_of_retract {Θ Θ' : NullhomotopyStructure.{w} B} (r : Retract Θ Θ') :
    Θ.associatedIdeal = Θ'.associatedIdeal :=
  le_antisymm (associatedIdeal_mono_of_hom r.i) (associatedIdeal_mono_of_hom r.r)

/-- Isomorphic structures of nullhomotopies have the same associated ideal. -/
lemma associatedIdeal_eq_of_iso {Θ Θ' : NullhomotopyStructure.{w} B} (e : Θ ≅ Θ') :
    Θ.associatedIdeal = Θ'.associatedIdeal := associatedIdeal_eq_of_retract (Retract.ofIso e)

@[simp] lemma associatedIdeal_ulift.{w₁, w₂, v', u'} {B : Type u'} [Category.{v'} B]
    (Θ : NullhomotopyStructure.{w₂} B) : (Θ.ulift.{w₁}).associatedIdeal = Θ.associatedIdeal := by
  ext X Y g; exact ⟨fun ⟨φ⟩ ↦ ⟨φ.down⟩, fun ⟨φ⟩ ↦ ⟨ULift.up φ⟩⟩
end NullhomotopyStructure

namespace MorphismProperty
/-- The discrete structure of nullhomotopies associated to a two-sided ideal `Z`. -/
@[expose, implicit_reducible]
def toNullhomotopyStructure.{w, v, u} {B : Type u} [Category.{v} B]
    (Z : MorphismProperty B) [IsIdeal Z] : NullhomotopyStructure.{w} B where
  hom g := ULift.{w} (PLift (Z g))
  whisker f φ h := ULift.up (PLift.up (IsIdeal.whisker f φ.down.down h))
  whisker_id _ := by
    have hu : ∀ {X Y : B} {g₁ g₂ : X ⟶ Y} (a : ULift.{w} (PLift (Z g₁)))
        (b : ULift.{w} (PLift (Z g₂))), g₁ = g₂ → HEq a b := by
      rintro _ _ _ _ a b rfl; exact heq_of_eq (ULift.ext (Subsingleton.elim a.down b.down))
    exact hu _ _ (by simp)
  whisker_comp _ _ _ _ _ := by
    have hu : ∀ {X Y : B} {g₁ g₂ : X ⟶ Y} (a : ULift.{w} (PLift (Z g₁)))
        (b : ULift.{w} (PLift (Z g₂))), g₁ = g₂ → HEq a b := by
      rintro _ _ _ _ a b rfl; exact heq_of_eq (ULift.ext (Subsingleton.elim a.down b.down))
    exact hu _ _ (by simp only [Category.assoc])

@[simp] lemma isDiscrete_toNullhomotopyStructure.{w, v, u} {B : Type u} [Category.{v} B]
    (Z : MorphismProperty B) [IsIdeal Z] : (toNullhomotopyStructure.{w} Z).IsDiscrete :=
  fun _ _ _ ↦ ⟨fun φ ψ ↦ ULift.ext (Subsingleton.elim φ.down ψ.down)⟩

@[simp] lemma associatedIdeal_toNullhomotopyStructure.{w, v, u} {B : Type u} [Category.{v} B]
    (Z : MorphismProperty B) [IsIdeal Z] : (toNullhomotopyStructure.{w} Z).associatedIdeal = Z := by
  ext X Y g; exact ⟨fun ⟨φ⟩ ↦ φ.down.down, fun hg ↦ ⟨ULift.up (PLift.up hg)⟩⟩
end MorphismProperty

section IdealReflection
universe w v u
/-- The reflection functor sending a nullhomotopy structure to its associated two-sided ideal. -/
@[expose, implicit_reducible]
def nullhomotopyToIdeal.{w', v', u'} (B : Type u') [Category.{v'} B] :
    NullhomotopyStructure.{w'} B ⥤ { Z : MorphismProperty B // MorphismProperty.IsIdeal Z } where
  obj Θ := ⟨Θ.associatedIdeal, inferInstance⟩
  map I := homOfLE (NullhomotopyStructure.associatedIdeal_mono_of_hom I)

/-- The fully faithful inclusion sending a two-sided ideal to its discrete structure. -/
@[expose, implicit_reducible]
def idealToNullhomotopy.{w', v', u'} (B : Type u') [Category.{v'} B] :
    { Z : MorphismProperty B // MorphismProperty.IsIdeal Z } ⥤ NullhomotopyStructure.{w'} B where
  obj Z := @MorphismProperty.toNullhomotopyStructure.{w'} B _ Z.val Z.property
  map h := ⟨fun g φ ↦ ULift.up (PLift.up (leOfHom h g φ.down.down)), fun _ _ _ ↦ rfl⟩

/-- `idealToNullhomotopy B` is fully faithful. -/
@[expose]
def idealToNullhomotopyFullyFaithful.{w', v', u'} (B : Type u') [Category.{v'} B] :
    (idealToNullhomotopy.{w'} B).FullyFaithful where
  preimage I := homOfLE (fun _ _ g hg ↦ (I.app g (ULift.up (PLift.up hg))).down.down)
  map_preimage _ := by ext X Y g φ; exact ULift.ext (Subsingleton.elim _ _)
  preimage_map _ := Subsingleton.elim _ _

@[expose]
instance (B : Type u) [Category.{v} B] : (idealToNullhomotopy.{w} B).Full :=
  (idealToNullhomotopyFullyFaithful.{w} B).full

@[expose]
instance (B : Type u) [Category.{v} B] : (idealToNullhomotopy.{w} B).Faithful :=
  (idealToNullhomotopyFullyFaithful.{w} B).faithful

/-- The adjunction `nullhomotopyToIdeal B ⊣ idealToNullhomotopy B`. -/
@[expose]
def nullhomotopyIdealAdj.{w', v', u'} (B : Type u') [Category.{v'} B] :
    nullhomotopyToIdeal.{w'} B ⊣ idealToNullhomotopy.{w'} B :=
  Adjunction.mkOfUnitCounit
    { unit := { app _ := ⟨fun _ φ ↦ ULift.up (PLift.up ⟨φ⟩), fun _ _ _ ↦ rfl⟩
                naturality _ _ _ := by ext X Y g φ; exact ULift.ext (Subsingleton.elim _ _) }
      counit := { app _ := homOfLE (fun _ _ _ ⟨φ⟩ ↦ φ.down.down)
                  naturality _ _ _ := Subsingleton.elim _ _ }
      left_triangle := by ext _; exact Subsingleton.elim _ _
      right_triangle := by ext Z X Y g φ; exact ULift.ext (Subsingleton.elim _ _) }

instance (B : Type u) [Category.{v} B] : Reflective (idealToNullhomotopy.{w} B) :=
  ⟨nullhomotopyToIdeal.{w} B, nullhomotopyIdealAdj.{w} B⟩

/-- Equivalence between two-sided morphism ideals on `B` and discrete nullhomotopy structures. -/
@[expose]
noncomputable def idealEquivDiscreteNullhomotopy.{w', v', u'} (B : Type u') [Category.{v'} B] :
    { Z : MorphismProperty B // MorphismProperty.IsIdeal Z } ≌
      CategoryTheory.ObjectProperty.FullSubcategory
        (NullhomotopyStructure.IsDiscrete.{w'} (B := B)) where
  functor := { obj Z := ⟨(idealToNullhomotopy.{w'} B).obj Z,
                 @MorphismProperty.isDiscrete_toNullhomotopyStructure.{w'} B _ Z.val Z.property⟩
               map h := CategoryTheory.ObjectProperty.homMk ((idealToNullhomotopy.{w'} B).map h) }
  inverse := { obj Θ := ⟨Θ.obj.associatedIdeal, inferInstance⟩
               map I := homOfLE (NullhomotopyStructure.associatedIdeal_mono_of_hom I.hom) }
  unitIso := NatIso.ofComponents (fun _ ↦ eqToIso (Subtype.ext (by
      ext X Y g; exact ⟨fun hg ↦ ⟨ULift.up (PLift.up hg)⟩, fun ⟨φ⟩ ↦ φ.down.down⟩)))
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun Θ ↦ CategoryTheory.ObjectProperty.isoMk
      (P := NullhomotopyStructure.IsDiscrete.{w'} (B := B))
      { hom := ⟨fun _ φ ↦ φ.down.down.some, fun _ _ _ ↦ (Θ.property _).elim _ _⟩
        inv := ⟨fun _ φ ↦ ULift.up (PLift.up ⟨φ⟩), fun _ _ _ ↦ rfl⟩
        hom_inv_id := by ext X Y g φ; exact ULift.ext (Subsingleton.elim _ _)
        inv_hom_id := by ext X Y g φ; exact (Θ.property g).elim _ _ })
    (fun {Θ₁ Θ₂} _ ↦ by
      apply CategoryTheory.ObjectProperty.hom_ext; ext X Y g φ; exact (Θ₂.property g).elim _ _)
  functor_unitIso_comp _ := by
    apply CategoryTheory.ObjectProperty.hom_ext
    ext X Y g φ
    exact ULift.ext (Subsingleton.elim _ _)
end IdealReflection

/-! ## Subcategory and pre-(co)radical structures of nullhomotopies -/

namespace NullhomotopyStructure
section Constructors
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {W X Y Z : B}

/-- The nullhomotopy structure on `B` induced by `U : A ⥤ B` (factorizations through `U.obj`). -/
@[expose, implicit_reducible]
def ofFunctor (U : A ⥤ B) : NullhomotopyStructure.{max u₁ v₂} B where
  hom {X Y} g := { f : Σ (Z : A), (X ⟶ U.obj Z) × (U.obj Z ⟶ Y) // f.2.1 ≫ f.2.2 = g }
  whisker f φ h :=
    ⟨⟨φ.val.1, f ≫ φ.val.2.1, φ.val.2.2 ≫ h⟩, by rw [Category.assoc, ← Category.assoc φ.val.2.1,
      φ.property]⟩
  whisker_id φ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2
    (Sigma.ext rfl (heq_of_eq (Prod.ext (Category.id_comp _) (Category.comp_id _))))
  whisker_comp f' f φ h h' := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [Category.assoc])).2
    (Sigma.ext rfl (heq_of_eq (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm)))

@[simp] lemma ofFunctor_congr_fst (U : A ⥤ B) {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂)
    (φ : (ofFunctor U).hom g₁) : ((ofFunctor U).congr h φ).val.1 = φ.val.1 := by subst h; rfl

/-- The associated ideal of `ofFunctor U` consists of morphisms factoring through `U.obj`. -/
theorem associatedIdeal_ofFunctor_eq_ofObj (U : A ⥤ B) :
    (ofFunctor U).associatedIdeal =
      ObjectProperty.idealOf (CategoryTheory.ObjectProperty.ofObj U.obj) := by
  ext X Y g; simp only [associatedIdeal_iff, ObjectProperty.idealOf_iff,
    CategoryTheory.ObjectProperty.factorsThrough_iff, CategoryTheory.ObjectProperty.ofObj_iff]
  exact ⟨fun ⟨⟨⟨Z, g₁, g₂⟩, hg⟩⟩ ↦ ⟨U.obj Z, ⟨Z, rfl⟩, g₁, g₂, hg.symm⟩,
    fun ⟨_, ⟨Z, rfl⟩, g₁, g₂, hg⟩ ↦ ⟨⟨⟨Z, g₁, g₂⟩, hg.symm⟩⟩⟩

/-- The associated ideal of `ofFunctor U` coincides with `ObjectProperty.idealOf U.essImage`. -/
theorem associatedIdeal_ofFunctor_eq_essImage (U : A ⥤ B) :
    (ofFunctor U).associatedIdeal = ObjectProperty.idealOf U.essImage := by
  rw [associatedIdeal_ofFunctor_eq_ofObj]; ext X Y g
  simp only [ObjectProperty.idealOf_iff, CategoryTheory.ObjectProperty.factorsThrough_iff,
    CategoryTheory.ObjectProperty.ofObj_iff]
  exact ⟨fun ⟨_, ⟨Z, rfl⟩, g₁, g₂, hg⟩ ↦ ⟨U.obj Z, U.obj_mem_essImage Z, g₁, g₂, hg⟩,
    fun ⟨_, ⟨Z, ⟨e⟩⟩, g₁, g₂, hg⟩ ↦ ⟨U.obj Z, ⟨Z, rfl⟩, g₁ ≫ e.inv, e.hom ≫ g₂, by simp [hg]⟩⟩

/-- The structure of nullhomotopies on `B` induced by a pre-radical `β : R ⟶ 𝟭 B`. -/
@[expose, implicit_reducible]
def ofPreradical {R : B ⥤ B} (β : R ⟶ 𝟭 B) : NullhomotopyStructure.{v₂} B where
  hom {X Y} g := { ψ : X ⟶ R.obj Y // ψ ≫ β.app Y = g }
  whisker f ψ h :=
    ⟨f ≫ ψ.val ≫ R.map h, by simp [Category.assoc, β.naturality, reassoc_of% ψ.property]⟩
  whisker_id _ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 (by simp)
  whisker_comp _ _ _ _ _ :=
    (Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [Category.assoc])).2 (by simp)

@[simp] lemma ofPreradical_whisker_val {R : B ⥤ B} (β : R ⟶ 𝟭 B) {g : X ⟶ Y} (f : W ⟶ X)
    (ψ : (ofPreradical β).hom g) (h : Y ⟶ Z) :
    ((ofPreradical β).whisker f ψ h).val = f ≫ ψ.val ≫ R.map h := rfl

/-- The structure of nullhomotopies on `B` induced by a pre-coradical `γ : 𝟭 B ⟶ S`. -/
@[expose, implicit_reducible]
def ofPrecoradical {S : B ⥤ B} (γ : 𝟭 B ⟶ S) : NullhomotopyStructure.{v₂} B where
  hom {X Y} g := { φ : S.obj X ⟶ Y // γ.app X ≫ φ = g }
  whisker f φ h := ⟨S.map f ≫ φ.val ≫ h, by simp [← γ.naturality_assoc, reassoc_of% φ.property]⟩
  whisker_id _ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 (by simp)
  whisker_comp _ _ _ _ _ :=
    (Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [Category.assoc])).2 (by simp)

@[simp] lemma ofPrecoradical_whisker_val {S : B ⥤ B} (γ : 𝟭 B ⟶ S) {g : X ⟶ Y} (f : W ⟶ X)
    (φ : (ofPrecoradical γ).hom g) (h : Y ⟶ Z) :
    ((ofPrecoradical γ).whisker f φ h).val = S.map f ≫ φ.val ≫ h := rfl

/-- The structure of nullhomotopies on `B` induced jointly by `γ : 𝟭 B ⟶ S` and `β : R ⟶ 𝟭 B`. -/
@[expose, implicit_reducible]
def ofBipreradical {S R : B ⥤ B} (γ : 𝟭 B ⟶ S) (β : R ⟶ 𝟭 B) : NullhomotopyStructure.{v₂} B where
  hom {X Y} g := { lam : S.obj X ⟶ R.obj Y // γ.app X ≫ lam ≫ β.app Y = g }
  whisker f lam h := ⟨S.map f ≫ lam.val ≫ R.map h, by
    simp [Category.assoc, β.naturality, ← γ.naturality_assoc, reassoc_of% lam.property]⟩
  whisker_id _ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 (by simp)
  whisker_comp _ _ _ _ _ :=
    (Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [Category.assoc])).2 (by simp)

@[simp] lemma ofBipreradical_whisker_val {S R : B ⥤ B} (γ : 𝟭 B ⟶ S) (β : R ⟶ 𝟭 B) {g : X ⟶ Y}
    (f : W ⟶ X) (lam : (ofBipreradical γ β).hom g) (h : Y ⟶ Z) :
    ((ofBipreradical γ β).whisker f lam h).val = S.map f ≫ lam.val ≫ R.map h := rfl

/-- If `β : R ⟶ 𝟭 B` is a natural isomorphism, then `ofPreradical β` is terminal. -/
@[expose]
noncomputable def isTerminalOfPreradical {R : B ⥤ B} (β : R ⟶ 𝟭 B) [IsIso β] :
    Limits.IsTerminal (ofPreradical β) :=
  isTerminalOfUnique _ fun _ Y g ↦ ⟨⟨⟨g ≫ inv (β.app Y), by simp⟩⟩, fun ψ ↦ Subtype.ext <| by
    rw [← Category.comp_id ψ.val, ← IsIso.hom_inv_id (β.app Y), ← Category.assoc, ψ.property]; rfl⟩

/-- If `γ : 𝟭 B ⟶ S` is a natural isomorphism, then `ofPrecoradical γ` is terminal. -/
@[expose]
noncomputable def isTerminalOfPrecoradical {S : B ⥤ B} (γ : 𝟭 B ⟶ S) [IsIso γ] :
    Limits.IsTerminal (ofPrecoradical γ) :=
  isTerminalOfUnique _ fun X _ g ↦ ⟨⟨⟨inv (γ.app X) ≫ g, by simp⟩⟩, fun φ ↦ Subtype.ext <| by
    rw [← Category.id_comp φ.val, ← IsIso.inv_hom_id (γ.app X), Category.assoc, φ.property]; rfl⟩

/-- If both `γ` and `β` are natural isomorphisms, then `ofBipreradical γ β` is terminal. -/
@[expose]
noncomputable def isTerminalOfBipreradical {S R : B ⥤ B} (γ : 𝟭 B ⟶ S) (β : R ⟶ 𝟭 B)
    [IsIso γ] [IsIso β] : Limits.IsTerminal (ofBipreradical γ β) :=
  isTerminalOfUnique _ fun X Y g ↦ ⟨⟨⟨inv (γ.app X) ≫ g ≫ inv (β.app Y), by simp⟩⟩, fun lam ↦
    Subtype.ext (by
      calc lam.val = inv (γ.app X) ≫ (γ.app X ≫ lam.val ≫ β.app Y) ≫ inv (β.app Y) := by simp
        _ = inv (γ.app X) ≫ g ≫ inv (β.app Y) := by rw [lam.property])⟩

/-- `ofPreradical β` is discrete if and only if every component `β.app Y` is a monomorphism. -/
theorem isDiscrete_ofPreradical_iff {R : B ⥤ B} (β : R ⟶ 𝟭 B) :
    (ofPreradical β).IsDiscrete ↔ ∀ Y : B, Mono (β.app Y) :=
  ⟨fun h Y ↦ ⟨fun f₁ f₂ hf ↦ congrArg Subtype.val ((h _).elim ⟨f₁, rfl⟩ ⟨f₂, hf.symm⟩)⟩,
    fun h _ Y _ ↦ ⟨fun ψ₁ ψ₂ ↦ by
      have :=
        h Y; exact Subtype.ext ((cancel_mono (β.app Y)).1 (ψ₁.property.trans ψ₂.property.symm))⟩⟩

/-- `ofPrecoradical γ` is discrete if and only if every component `γ.app X` is an epimorphism. -/
theorem isDiscrete_ofPrecoradical_iff {S : B ⥤ B} (γ : 𝟭 B ⟶ S) :
    (ofPrecoradical γ).IsDiscrete ↔ ∀ X : B, Epi (γ.app X) :=
  ⟨fun h X ↦ ⟨fun f₁ f₂ hf ↦ congrArg Subtype.val ((h _).elim ⟨f₁, rfl⟩ ⟨f₂, hf.symm⟩)⟩,
    fun h X _ _ ↦ ⟨fun φ₁ φ₂ ↦ by
      have :=
        h X; exact Subtype.ext ((cancel_epi (γ.app X)).1 (φ₁.property.trans φ₂.property.symm))⟩⟩
end Constructors
end NullhomotopyStructure

/-! ## Pre-pointed adjoint triples -/

namespace Adjunction.Triple
open NullhomotopyStructure

section General
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {C D : B ⥤ A} {U : A ⥤ B} (t : Adjunction.Triple C U D)

/-- The canonical morphism `ofFunctor U ⟶ (ofPrecoradical t.adj₁.unit).ulift`. -/
@[expose]
def ofFunctorToPrecoradical : ofFunctor U ⟶ (ofPrecoradical t.adj₁.unit).ulift.{u₁} where
  app {X _} _ σ := ULift.up ⟨U.map ((t.adj₁.homEquiv X σ.val.1).symm σ.val.2.1) ≫ σ.val.2.2, by
    have h1 : t.adj₁.unit.app X ≫ U.map ((t.adj₁.homEquiv X σ.val.1).symm σ.val.2.1) = σ.val.2.1 :=
      (t.adj₁.homEquiv_unit X σ.val.1 _).symm.trans (Equiv.apply_symm_apply _ _)
    rw [← Category.assoc, h1, σ.property]⟩
  map_whisker f σ h := ULift.ext <| Subtype.ext <| by
    simp [ofFunctor, Adjunction.homEquiv_naturality_left_symm, U.map_comp, Category.assoc]

/-- Pointwise section of `ofFunctorToPrecoradical` on every arrow `g : X ⟶ Y`. -/
@[expose]
def precoradicalToOfFunctorApp {X Y : B} (g : X ⟶ Y) (φ : (ofPrecoradical t.adj₁.unit).hom g) :
    (ofFunctor U).hom g := ⟨⟨C.obj X, t.adj₁.unit.app X, φ.val⟩, φ.property⟩

@[simp] lemma ofFunctorToPrecoradical_precoradicalToOfFunctorApp {X Y : B} (g : X ⟶ Y)
    (φ : (ofPrecoradical t.adj₁.unit).hom g) :
    ((ofFunctorToPrecoradical t).app g (precoradicalToOfFunctorApp t g φ)).down = φ := by
  apply Subtype.ext
  have h : (t.adj₁.homEquiv X (C.obj X)).symm (t.adj₁.unit.app X) = 𝟙 (C.obj X) :=
    (t.adj₁.homEquiv X (C.obj X)).injective (by simp [Adjunction.homEquiv_unit])
  simp [ofFunctorToPrecoradical, precoradicalToOfFunctorApp, h]

/-- `ofFunctorToPrecoradical` is surjective on every morphism `g : X ⟶ Y`. -/
lemma ofFunctorToPrecoradical_surjective {X Y : B} (g : X ⟶ Y) :
    Function.Surjective ((ofFunctorToPrecoradical t).app g) :=
  fun φ ↦ ⟨precoradicalToOfFunctorApp t g φ.down,
    ULift.ext (ofFunctorToPrecoradical_precoradicalToOfFunctorApp t g φ.down)⟩

/-- `ofPrecoradical t.adj₁.unit` and `ofFunctor U` generate the same associated ideal. -/
theorem associatedIdeal_ofPrecoradical_eq_ofFunctor :
    (ofPrecoradical t.adj₁.unit).associatedIdeal = (ofFunctor U).associatedIdeal := by
  ext X Y g; exact ⟨fun ⟨φ⟩ ↦ ⟨precoradicalToOfFunctorApp t g φ⟩,
    fun ⟨σ⟩ ↦ ⟨((ofFunctorToPrecoradical t).app g σ).down⟩⟩

/-- When `A` is subsingleton with subsingleton hom-types, `(ofPrecoradical t.adj₁.unit).ulift`
is a retract of `ofFunctor U` in `NullhomotopyStructure B`. -/
@[expose]
def retractOfFunctorOfSubsingleton [Subsingleton A] [∀ a b : A, Subsingleton (a ⟶ b)] :
    Retract (ofPrecoradical t.adj₁.unit).ulift.{u₁} (ofFunctor U) where
  i := { app g φ := precoradicalToOfFunctorApp t g φ.down
         map_whisker {W X Y Z} {_} f φ h := Subtype.ext <| by
           have aux : ∀ {a₁ a₂ : A} (k : a₁ ⟶ a₂) (u₁ : W ⟶ U.obj a₁) (u₂ : X ⟶ U.obj a₂)
               (v : U.obj a₂ ⟶ Y), f ≫ u₂ = u₁ ≫ U.map k →
               (⟨a₁, u₁, U.map k ≫ v ≫ h⟩ : Σ P : A, (W ⟶ U.obj P) × (U.obj P ⟶ Z)) =
                 ⟨a₂, f ≫ u₂, v ≫ h⟩ := by
             rintro a₁ a₂ k u₁ u₂ v hnat; obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
             obtain rfl : k = 𝟙 a₁ := Subsingleton.elim _ _
             simp only [U.map_id, Category.comp_id, Category.id_comp] at hnat ⊢
             exact Sigma.ext rfl (heq_of_eq (Prod.ext hnat.symm rfl))
           exact aux (C.map f) _ _ _ (t.adj₁.unit.naturality f) }
  r := ofFunctorToPrecoradical t
  retract := by
    ext X Y g φ; exact ULift.ext (ofFunctorToPrecoradical_precoradicalToOfFunctorApp t g φ.down)
end General

section PrePointed
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {C D : B ⥤ A} {U : A ⥤ B} (t : Adjunction.Triple C U D) [U.Full] [U.Faithful]

/-- In a pre-pointed triple with `U` fully faithful, `ofPreradical t.adj₁.counit` is terminal. -/
@[expose]
noncomputable def isTerminalOfPreradicalAdj₁Counit :
    Limits.IsTerminal (ofPreradical t.adj₁.counit) := isTerminalOfPreradical t.adj₁.counit

/-- In a pre-pointed triple with `U` fully faithful, `ofPrecoradical t.adj₂.unit` is terminal. -/
@[expose]
noncomputable def isTerminalOfPrecoradicalAdj₂Unit :
    Limits.IsTerminal (ofPrecoradical t.adj₂.unit) := isTerminalOfPrecoradical t.adj₂.unit

/-- With `U` fully faithful, `ofBipreradical t.adj₂.unit t.adj₁.counit` is terminal. -/
@[expose]
noncomputable def isTerminalOfBipreradicalAdj₂UnitAdj₁Counit :
    Limits.IsTerminal (ofBipreradical t.adj₂.unit t.adj₁.counit) :=
  isTerminalOfBipreradical t.adj₂.unit t.adj₁.counit

private lemma map_D_adj₂_counit_eq (Y : B) :
    U.map (D.map (t.adj₂.counit.app Y)) = t.adj₂.counit.app (U.obj (D.obj Y)) := by
  have h1 : U.map (t.adj₂.unit.app (D.obj Y)) ≫ U.map (D.map (t.adj₂.counit.app Y)) =
      𝟙 (U.obj (D.obj Y)) := by
    rw [← U.map_comp, t.adj₂.right_triangle_components]; exact U.map_id _
  exact (cancel_epi (U.map (t.adj₂.unit.app (D.obj Y)))).1
    (h1.trans (t.adj₂.left_triangle_components (D.obj Y)).symm)

private lemma map_C_adj₁_unit_eq (X : B) :
    U.map (C.map (t.adj₁.unit.app X)) = t.adj₁.unit.app (U.obj (C.obj X)) := by
  have h1 : U.map (C.map (t.adj₁.unit.app X)) ≫ U.map (t.adj₁.counit.app (C.obj X)) =
      𝟙 (U.obj (C.obj X)) := by simp [← U.map_comp]
  exact (cancel_mono (U.map (t.adj₁.counit.app (C.obj X)))).1
    (h1.trans (t.adj₁.right_triangle_components (C.obj X)).symm)

/-- Isomorphism `ofBipreradical t.adj₁.unit t.adj₂.counit ≅ ofPrecoradical t.adj₁.unit`. -/
@[expose]
def bipreradicalIsoPrecoradical :
    ofBipreradical t.adj₁.unit t.adj₂.counit ≅ ofPrecoradical t.adj₁.unit where
  hom := { app _ lam := ⟨lam.val ≫ t.adj₂.counit.app _, lam.property⟩
           map_whisker _ _ _ := Subtype.ext (by simp [Category.assoc]) }
  inv := { app _ φ := ⟨U.map (t.adj₂.unit.app (C.obj _)) ≫ U.map (D.map φ.val), by
             have hnat := t.adj₂.counit.naturality φ.val; dsimp at hnat
             rw [Category.assoc, hnat, ← Category.assoc (U.map _),
               t.adj₂.left_triangle_components, Category.id_comp, φ.property]⟩
           map_whisker f φ h := Subtype.ext (by
             have hu := t.adj₂.unit.naturality (C.map f); dsimp at hu
             simp only [ofPrecoradical_whisker_val, ofBipreradical_whisker_val, Functor.comp_map,
               Functor.map_comp, Category.assoc]
             rw [← U.map_comp_assoc, ← hu, U.map_comp_assoc]) }
  hom_inv_id := by
    ext X Y g lam; apply Subtype.ext; have hnat := t.adj₂.counit.naturality lam.val; dsimp at hnat
    simp only [comp_app, id_app, Functor.map_comp]
    rw [map_D_adj₂_counit_eq t Y, hnat, ← Category.assoc, t.adj₂.left_triangle_components]
    exact Category.id_comp _
  inv_hom_id := by
    ext X Y g φ; apply Subtype.ext; have hnat := t.adj₂.counit.naturality φ.val; dsimp at hnat
    simp only [comp_app, id_app, Category.assoc]
    rw [hnat, ← Category.assoc, t.adj₂.left_triangle_components]; exact Category.id_comp _

/-- Isomorphism `ofBipreradical t.adj₁.unit t.adj₂.counit ≅ ofPreradical t.adj₂.counit`. -/
@[expose]
def bipreradicalIsoPreradical :
    ofBipreradical t.adj₁.unit t.adj₂.counit ≅ ofPreradical t.adj₂.counit where
  hom := { app _ lam := ⟨t.adj₁.unit.app _ ≫ lam.val, by rw [Category.assoc, lam.property]⟩
           map_whisker _ _ _ := Subtype.ext (by simp) }
  inv := { app _ ψ := ⟨U.map (C.map ψ.val) ≫ U.map (t.adj₁.counit.app (D.obj _)), by
             have hnat := t.adj₁.unit.naturality ψ.val; dsimp at hnat
             rw [← Category.assoc, ← Category.assoc, ← hnat, Category.assoc, Category.assoc,
               ← Category.assoc (t.adj₁.unit.app _), t.adj₁.right_triangle_components,
               ← Category.assoc, Category.comp_id, ψ.property]⟩
           map_whisker f ψ h := Subtype.ext (by
             have hc := t.adj₁.counit.naturality (D.map h); dsimp at hc
             simp only [ofPreradical_whisker_val, ofBipreradical_whisker_val, Functor.comp_map,
               Functor.map_comp, Category.assoc]
             congr 2; rw [← U.map_comp, hc, U.map_comp]) }
  hom_inv_id := by
    ext X Y g lam; apply Subtype.ext; have hnat := t.adj₁.unit.naturality lam.val; dsimp at hnat
    simp only [comp_app, id_app, Functor.map_comp, Category.assoc]
    rw [map_C_adj₁_unit_eq t X, ← Category.assoc, ← hnat, Category.assoc,
      t.adj₁.right_triangle_components]; exact Category.comp_id _
  inv_hom_id := by
    ext X Y g ψ; apply Subtype.ext; have hnat := t.adj₁.unit.naturality ψ.val; dsimp at hnat
    simp only [comp_app, id_app, ← Category.assoc]
    rw [← hnat, Category.assoc, t.adj₁.right_triangle_components]; exact Category.comp_id _

/-- Canonical isomorphism `ofPrecoradical t.adj₁.unit ≅ ofPreradical t.adj₂.counit`. -/
@[expose]
def precoradicalIsoPreradical : ofPrecoradical t.adj₁.unit ≅ ofPreradical t.adj₂.counit :=
  (bipreradicalIsoPrecoradical t).symm ≪≫ bipreradicalIsoPreradical t

/-- Every component of `t.adj₁.unit` is epi iff every component of `t.adj₂.counit` is mono. -/
theorem epi_adj₁_unit_iff_mono_adj₂_counit :
    (∀ X : B, Epi (t.adj₁.unit.app X)) ↔ (∀ Y : B, Mono (t.adj₂.counit.app Y)) := by
  rw [← isDiscrete_ofPrecoradical_iff, isDiscrete_iff_of_iso (precoradicalIsoPreradical t),
    isDiscrete_ofPreradical_iff]

/-- `ofPreradical t.adj₂.counit` and `ofPrecoradical t.adj₁.unit` have the same associated ideal. -/
theorem associatedIdeal_ofPreradical_eq_ofPrecoradical :
    (ofPreradical t.adj₂.counit).associatedIdeal = (ofPrecoradical t.adj₁.unit).associatedIdeal :=
  associatedIdeal_eq_of_iso (precoradicalIsoPreradical t).symm

/-- `ofBipreradical t.adj₁.unit t.adj₂.counit` and `ofPrecoradical t.adj₁.unit` share an ideal. -/
theorem associatedIdeal_ofBipreradical_eq_ofPrecoradical :
    (ofBipreradical t.adj₁.unit t.adj₂.counit).associatedIdeal =
      (ofPrecoradical t.adj₁.unit).associatedIdeal :=
  associatedIdeal_eq_of_iso (bipreradicalIsoPrecoradical t)
end PrePointed
end Adjunction.Triple

/-! ## The arrow category as a pre-pointed category -/

namespace Arrow
section PrePointed
universe v u
variable (A : Type u) [Category.{v} A]

/-- The unit functor `A ⥤ Arrow A` sending an object `X` to `𝟙 X`. -/
@[expose, implicit_reducible]
def idFunc : A ⥤ CategoryTheory.Arrow A where
  obj X := CategoryTheory.Arrow.mk (𝟙 X)
  map f := CategoryTheory.Arrow.homMk f f (by simp)

@[simp] lemma idFunc_obj_left (X : A) : ((idFunc A).obj X).left = X := rfl

@[simp] lemma idFunc_obj_right (X : A) : ((idFunc A).obj X).right = X := rfl

@[simp] lemma idFunc_obj_hom (X : A) : ((idFunc A).obj X).hom = 𝟙 X := rfl

@[simp] lemma idFunc_map_left {X Y : A} (f : X ⟶ Y) : ((idFunc A).map f).left = f := rfl

@[simp] lemma idFunc_map_right {X Y : A} (f : X ⟶ Y) : ((idFunc A).map f).right = f := rfl

/-- `Arrow.idFunc A` is fully faithful. -/
@[expose]
def idFuncFullyFaithful : (idFunc A).FullyFaithful where
  preimage f := f.left
  map_preimage f := CategoryTheory.Arrow.hom_ext _ _ rfl (by simpa using f.w)
  preimage_map _ := rfl

@[expose]
instance : (idFunc A).Full := (idFuncFullyFaithful A).full

@[expose]
instance : (idFunc A).Faithful := (idFuncFullyFaithful A).faithful

/-- The adjunction `CategoryTheory.Arrow.rightFunc ⊣ Arrow.idFunc A`. -/
@[expose]
def rightFuncIdAdj :
    (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow A ⥤ A) ⊣ idFunc A :=
  Adjunction.mkOfUnitCounit {
    unit := { app x := CategoryTheory.Arrow.homMk x.hom (𝟙 x.right) (by simp)
              naturality _ _ _ := by apply CategoryTheory.Arrow.hom_ext <;> simp }
    counit := { app X := 𝟙 X, naturality _ _ _ := by simp }
    left_triangle := by ext x; simp
    right_triangle := by ext X <;> simp }

@[simp] lemma rightFuncIdAdj_unit_app_left (x : CategoryTheory.Arrow A) :
    ((rightFuncIdAdj A).unit.app x).left = x.hom := rfl

@[simp] lemma rightFuncIdAdj_unit_app_right (x : CategoryTheory.Arrow A) :
    ((rightFuncIdAdj A).unit.app x).right = 𝟙 x.right := rfl

@[simp] lemma rightFuncIdAdj_counit_app (X : A) : (rightFuncIdAdj A).counit.app X = 𝟙 X := rfl

/-- The adjunction `Arrow.idFunc A ⊣ CategoryTheory.Arrow.leftFunc`. -/
@[expose]
def idLeftFuncAdj : idFunc A ⊣ (CategoryTheory.Arrow.leftFunc : CategoryTheory.Arrow A ⥤ A) :=
  Adjunction.mkOfUnitCounit {
    unit := { app X := 𝟙 X, naturality _ _ _ := by simp }
    counit := { app y := CategoryTheory.Arrow.homMk (𝟙 y.left) y.hom (by simp)
                naturality _ _ _ := by apply CategoryTheory.Arrow.hom_ext <;> simp }
    left_triangle := by ext X <;> simp
    right_triangle := by ext y; simp }

@[simp] lemma idLeftFuncAdj_unit_app (X : A) : (idLeftFuncAdj A).unit.app X = 𝟙 X := rfl

@[simp] lemma idLeftFuncAdj_counit_app_left (y : CategoryTheory.Arrow A) :
    ((idLeftFuncAdj A).counit.app y).left = 𝟙 y.left := rfl

@[simp] lemma idLeftFuncAdj_counit_app_right (y : CategoryTheory.Arrow A) :
    ((idLeftFuncAdj A).counit.app y).right = y.hom := rfl

/-- The canonical pre-pointed adjoint triple
`CategoryTheory.Arrow.rightFunc ⊣ Arrow.idFunc A ⊣ CategoryTheory.Arrow.leftFunc`. -/
@[expose]
def adjunctionTriple :
    CategoryTheory.Adjunction.Triple
      (CategoryTheory.Arrow.rightFunc : CategoryTheory.Arrow A ⥤ A) (idFunc A)
      CategoryTheory.Arrow.leftFunc :=
  ⟨rightFuncIdAdj A, idLeftFuncAdj A⟩

/-- The diagonal-filler nullhomotopy structure on `CategoryTheory.Arrow A`. -/
@[expose, implicit_reducible]
def nullhomotopyStructure : NullhomotopyStructure.{v} (CategoryTheory.Arrow A) where
  hom {x y} sq := { d : x.right ⟶ y.left // x.hom ≫ d = sq.left ∧ d ≫ y.hom = sq.right }
  whisker sq₁ d sq₂ := ⟨sq₁.right ≫ d.val ≫ sq₂.left,
    ⟨by simp [← CategoryTheory.Arrow.w_assoc, reassoc_of% d.property.1],
     by simp [Category.assoc, CategoryTheory.Arrow.w, reassoc_of% d.property.2]⟩⟩
  whisker_id d := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 (by simp)
  whisker_comp _ _ _ _ _ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [Category.assoc])).2 (by simp)

@[simp] lemma nullhomotopyStructure_whisker_val {w x y z : CategoryTheory.Arrow A} {sq : x ⟶ y}
    (sq₁ : w ⟶ x) (d : (nullhomotopyStructure A).hom sq) (sq₂ : y ⟶ z) :
    ((nullhomotopyStructure A).whisker sq₁ d sq₂).val = sq₁.right ≫ d.val ≫ sq₂.left := rfl

/-- Canonical isomorphism `Arrow.nullhomotopyStructure A ≅ ofBipreradical ...`. -/
@[expose]
def nullhomotopyStructureIsoBipreradical :
    nullhomotopyStructure A ≅
      NullhomotopyStructure.ofBipreradical (rightFuncIdAdj A).unit (idLeftFuncAdj A).counit where
  hom := { app _ d := ⟨CategoryTheory.Arrow.homMk d.val d.val (by simp),
             CategoryTheory.Arrow.hom_ext _ _ (by simpa using d.property.1)
               (by simpa using d.property.2)⟩
           map_whisker _ _ _ := Subtype.ext (by apply CategoryTheory.Arrow.hom_ext <;> simp) }
  inv := { app _ lam :=
    ⟨lam.val.left, ⟨by simpa using congrArg CategoryTheory.Arrow.Hom.left lam.property,
             by
             have hlr : lam.val.left = lam.val.right := by simpa using lam.val.w
             simpa [hlr] using congrArg CategoryTheory.Arrow.Hom.right lam.property⟩⟩
           map_whisker _ _ _ := Subtype.ext (by simp) }
  hom_inv_id := by ext x y sq d; rfl
  inv_hom_id := by
    ext x y sq lam
    exact Subtype.ext (CategoryTheory.Arrow.hom_ext _ _ rfl (by simpa using lam.val.w))

/-- Canonical isomorphism `Arrow.nullhomotopyStructure A ≅ ofPrecoradical ...`. -/
@[expose]
def nullhomotopyStructureIsoPrecoradical :
    nullhomotopyStructure A ≅ NullhomotopyStructure.ofPrecoradical (rightFuncIdAdj A).unit :=
  nullhomotopyStructureIsoBipreradical A ≪≫
    Adjunction.Triple.bipreradicalIsoPrecoradical (adjunctionTriple A)

/-- Canonical isomorphism `Arrow.nullhomotopyStructure A ≅ ofPreradical ...`. -/
@[expose]
def nullhomotopyStructureIsoPreradical :
    nullhomotopyStructure A ≅ NullhomotopyStructure.ofPreradical (idLeftFuncAdj A).counit :=
  nullhomotopyStructureIsoBipreradical A ≪≫
    Adjunction.Triple.bipreradicalIsoPreradical (adjunctionTriple A)

/-- The two-sided morphism ideal on `CategoryTheory.Arrow A` of commutative squares admitting a
diagonal filler. -/
@[expose]
def associatedIdeal : CategoryTheory.MorphismProperty (CategoryTheory.Arrow A) :=
  (nullhomotopyStructure A).associatedIdeal

@[grind =] lemma associatedIdeal_iff {x y : CategoryTheory.Arrow A} (sq : x ⟶ y) :
    associatedIdeal A sq ↔ ∃ d : x.right ⟶ y.left, x.hom ≫ d = sq.left ∧ d ≫ y.hom = sq.right :=
  ⟨fun ⟨d⟩ ↦ ⟨d.val, d.property⟩, fun ⟨d, hd⟩ ↦ ⟨⟨d, hd⟩⟩⟩

/-- `Arrow.associatedIdeal A` is the closed ideal of squares factoring through identity arrows. -/
theorem associatedIdeal_eq_essImage_idealOf :
    associatedIdeal A = ObjectProperty.idealOf (idFunc A).essImage :=
  (NullhomotopyStructure.associatedIdeal_eq_of_iso (nullhomotopyStructureIsoPrecoradical A)).trans
    ((Adjunction.Triple.associatedIdeal_ofPrecoradical_eq_ofFunctor (adjunctionTriple A)).trans
      (NullhomotopyStructure.associatedIdeal_ofFunctor_eq_essImage (idFunc A)))

@[expose]
instance : MorphismProperty.IsClosedIdeal (associatedIdeal A) := by
  rw [associatedIdeal_eq_essImage_idealOf]; infer_instance
end PrePointed
end Arrow

/-! ## Non-vacuity, non-tautology, and section-obstruction witnesses -/

section Witnesses
universe u

/-- `Arrow.nullhomotopyStructure Type` is not discrete: a square can have distinct diagonals. -/
theorem not_isDiscrete_arrow_nullhomotopyStructure_type :
    ¬ (Arrow.nullhomotopyStructure Type).IsDiscrete := by
  intro h
  let sq : CategoryTheory.Arrow.mk (TypeCat.ofHom (PEmpty.elim : PEmpty → Bool)) ⟶
      CategoryTheory.Arrow.mk (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)) :=
    CategoryTheory.Arrow.homMk (TypeCat.ofHom PEmpty.elim) (TypeCat.ofHom (fun _ ↦ PUnit.unit))
      (by ext e; exact e.elim)
  let d₁ : (Arrow.nullhomotopyStructure Type).hom sq :=
    ⟨TypeCat.ofHom id, ⟨by ext e; exact e.elim, by ext _; rfl⟩⟩
  let d₂ : (Arrow.nullhomotopyStructure Type).hom sq :=
    ⟨TypeCat.ofHom (fun _ ↦ true), ⟨by ext e; exact e.elim, by ext _; rfl⟩⟩
  exact Bool.false_ne_true
    (congrArg (fun f : Bool ⟶ Bool ↦ f false) (congrArg Subtype.val ((h sq).elim d₁ d₂)))

/-- The class of isomorphisms in `Type` is not a two-sided ideal. -/
theorem not_isIdeal_isomorphisms_type :
    ¬ MorphismProperty.IsIdeal (CategoryTheory.MorphismProperty.isomorphisms Type) := by
  intro h
  let f : Bool ⟶ PUnit.{1} := TypeCat.ofHom (fun _ ↦ PUnit.unit)
  have hf : IsIso f := by
    simpa using MorphismProperty.IsIdeal.precomp
      (Z := CategoryTheory.MorphismProperty.isomorphisms Type) f
      (inferInstance : IsIso (𝟙 PUnit.{1}))
  have hinv : ∀ a : Bool, inv f (f a) = a := fun a ↦
    congrArg (fun k : Bool ⟶ Bool ↦ k a) (IsIso.hom_inv_id f)
  exact Bool.false_ne_true ((hinv false).symm.trans (hinv true))

/-- In the preorder category `Bool`, the non-identity morphisms form a non-closed ideal. -/
theorem exists_isIdeal_not_isClosedIdeal_bool :
    ∃ Z : CategoryTheory.MorphismProperty Bool,
      MorphismProperty.IsIdeal Z ∧ ¬ MorphismProperty.IsClosedIdeal Z := by
  refine ⟨fun X Y _ ↦ X ≠ Y,
    ⟨fun {_ _ _} {g} f hg e ↦ by subst e; exact hg (le_antisymm (leOfHom g) (leOfHom f)),
     fun {_ _ _} {g} hg h e ↦ by subst e; exact hg (le_antisymm (leOfHom g) (leOfHom h))⟩,
    fun hC ↦ ?_⟩
  obtain ⟨_, hQ, _, _, _⟩ := (CategoryTheory.ObjectProperty.factorsThrough_iff _ _).1
    (hC.le_idealOf_trivialObj (homOfLE (Bool.false_le true)) Bool.false_ne_true)
  exact hQ rfl

/-- Obstruction to a global section into factorization nullhomotopies: for `𝟭 (Type u)`, there is
no morphism `(ofPrecoradical (𝟙 (𝟭 (Type u)))).ulift ⟶ ofFunctor (𝟭 (Type u))`. -/
theorem isEmpty_precoradical_hom_ofFunctor_type :
    IsEmpty ((NullhomotopyStructure.ofPrecoradical (𝟙 (𝟭 (Type u)))).ulift.{u + 1} ⟶
      NullhomotopyStructure.ofFunctor (𝟭 (Type u))) := by
  refine ⟨fun I ↦ ?_⟩
  let Θ₁ := (NullhomotopyStructure.ofPrecoradical (𝟙 (𝟭 (Type u)))).ulift.{u + 1}
  let f : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom PEmpty.elim
  let φE : Θ₁.hom (𝟙 PEmpty.{u + 1}) := ULift.up ⟨𝟙 _, Category.id_comp _⟩
  let φU : Θ₁.hom (𝟙 PUnit.{u + 1}) := ULift.up ⟨𝟙 _, Category.id_comp _⟩
  have hEq : Θ₁.congr (by simp : 𝟙 PEmpty.{u + 1} ≫ 𝟙 PEmpty.{u + 1} ≫ f = f)
        (Θ₁.whisker (𝟙 PEmpty.{u + 1}) φE f) =
      Θ₁.congr (by simp : f ≫ 𝟙 PUnit.{u + 1} ≫ 𝟙 PUnit.{u + 1} = f)
        (Θ₁.whisker f φU (𝟙 PUnit.{u + 1})) := by apply ULift.ext; apply Subtype.ext; ext e
  have hApp := congrArg (fun φ ↦ (I.app f φ).val.1) hEq
  dsimp only [Θ₁] at hApp
  rw [NullhomotopyStructure.Hom.map_congr, NullhomotopyStructure.Hom.map_congr,
    NullhomotopyStructure.Hom.map_whisker, NullhomotopyStructure.Hom.map_whisker,
    NullhomotopyStructure.ofFunctor_congr_fst, NullhomotopyStructure.ofFunctor_congr_fst] at hApp
  exact ((I.app (𝟙 PEmpty.{u + 1}) φE).val.2.2
    (hApp ▸ (I.app (𝟙 PUnit.{u + 1}) φU).val.2.1 PUnit.unit)).elim

/-- For `𝟭 (Type u)`, `(ofPrecoradical (𝟙 (𝟭 (Type u)))).ulift` is not a retract of
`ofFunctor (𝟭 (Type u))` in `NullhomotopyStructure (Type u)`. -/
theorem isEmpty_retract_precoradical_ofFunctor_type :
    IsEmpty (Retract (NullhomotopyStructure.ofPrecoradical (𝟙 (𝟭 (Type u)))).ulift.{u + 1}
      (NullhomotopyStructure.ofFunctor (𝟭 (Type u)))) :=
  ⟨fun r ↦ isEmpty_precoradical_hom_ofFunctor_type.false r.i⟩
end Witnesses

end PaperLib.CategoryTheory
