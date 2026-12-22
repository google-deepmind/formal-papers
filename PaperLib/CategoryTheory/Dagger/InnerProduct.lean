module

public import PaperLib.CategoryTheory.Dagger.Unitary

/-!
# Inner Product Categories and Bijection with Unitary Structures

This module formalizes inner product categories over achiral involutive categories, the bijection
between unitary structures and inner product structures, redundancy of `[IP.2](b)`, preservation of
inner products by involutive functors, and the strict 2-category `CategoryTheory.InnerProductCat`.

## Main declarations

- `CategoryTheory.dualInnerProdFor`, `CategoryTheory.ip2_equiv_double_dagger`,
  `CategoryTheory.InnerProductCategory`, `CategoryTheory.innerProd`,
  `CategoryTheory.dualInnerProd`: inner product combinators, dual inner products, double-dagger
  reformulation, and inner product categories.
- `CategoryTheory.UnitaryCategory.toInnerProductCategory`,
  `CategoryTheory.InnerProductCategory.toUnitaryCategory`,
  `CategoryTheory.InnerProductCategory.ofIP2a`, `CategoryTheory.unitaryEquivInnerProduct`:
  bijection between unitary and inner product structures and redundancy of `[IP.2](b)`.
- `CategoryTheory.InvolutiveFunctor.PreservesInnerProduct`,
  `CategoryTheory.InnerProductFunctor`, `CategoryTheory.InnerProductCat`,
  `CategoryTheory.InnerProductCat.toUnitaryCat`,
  `CategoryTheory.UnitaryCat.toInnerProductCat`: functorial preservation and the strict 2-category
  `InnerProductCat`.

## References

* Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan, *Unitary, Inner product, and Dagger
  categories*, arXiv:2603.27614 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open _root_.Opposite Bicategory
open scoped DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### Inner product combinators, dual inner products, and inner product categories -/

/-- Dual inner product `⟨h | k⟩^ι := ι_{A†} ≫ ⟨k† | h†⟩† ≫ ι_B⁻¹ : A† ⟶ B` induced by a raw
inner product combinator `ip` on an achiral involutive category `C`. -/
def dualInnerProdFor {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    (ip : ∀ {A B X : C}, (A ⟶ X) → (B ⟶ X) → (A ⟶ daggerObj B))
    {X A B : C} (h : X ⟶ A) (k : X ⟶ B) : daggerObj A ⟶ B :=
  (involutorIso (daggerObj A)).hom ≫ daggerMap (ip (daggerMap k) (daggerMap h)) ≫
    (involutorIso B).inv

/-- Equivalence between `((IP.2(a) ∨ IP.2(b)) ∧ IP.2(c))` and `(IP.2(a) ∧ IP.2(b))` for any inner
product combinator `ip` on an achiral involutive category `C`. -/
theorem ip2_equiv_double_dagger {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    (ip : ∀ {A B X : C}, (A ⟶ X) → (B ⟶ X) → (A ⟶ daggerObj B)) :
    (((∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
          (involutorIso A).hom ≫ dualInnerProdFor ip (daggerMap f) (daggerMap g) = ip f g) ∨
        (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
          (involutorIso B).hom ≫ daggerMap (ip f g) = ip g f)) ∧
      (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
        ip (daggerMap (daggerMap f)) (daggerMap (daggerMap g)) =
          (involutorIso A).inv ≫ ip f g ≫ (involutorIso (daggerObj B)).hom)) ↔
    ((∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
        (involutorIso A).hom ≫ dualInnerProdFor ip (daggerMap f) (daggerMap g) = ip f g) ∧
      (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
        (involutorIso B).hom ≫ daggerMap (ip f g) = ip g f)) := by
  constructor
  · rintro ⟨hab, hc⟩
    rcases hab with ha | hb
    · refine ⟨ha, fun {A B X} f g ↦ ?_⟩
      rw [← ha g f]
      unfold dualInnerProdFor
      dsimp only
      rw [hc f g]
      simp only [daggerMap_comp, Category.assoc]
      have hB : (involutorIso (daggerObj (daggerObj B))).hom ≫
          daggerMap (involutorIso (daggerObj B)).hom = 𝟙 _ :=
        involutorIso_dagger_hom_comp_daggerMap_hom (daggerObj B)
      have hA : daggerMap (involutorIso A).inv ≫ (involutorIso (daggerObj A)).inv = 𝟙 _ := by
        rw [daggerMap_involutorIso_inv, Iso.hom_inv_id]
      rw [reassoc_of% hB, hA, Category.comp_id]
    · refine ⟨fun {A B X} f g ↦ ?_, hb⟩
      unfold dualInnerProdFor
      dsimp only
      rw [hc g f]
      simp only [daggerMap_comp, Category.assoc]
      have hA : (involutorIso (daggerObj (daggerObj A))).hom ≫
          daggerMap (involutorIso (daggerObj A)).hom = 𝟙 _ :=
        involutorIso_dagger_hom_comp_daggerMap_hom (daggerObj A)
      have hB : daggerMap (involutorIso B).inv ≫ (involutorIso (daggerObj B)).inv = 𝟙 _ := by
        rw [daggerMap_involutorIso_inv, Iso.hom_inv_id]
      rw [reassoc_of% hA, hB, Category.comp_id, hb g f]
  · rintro ⟨ha, hb⟩
    refine ⟨Or.inl ha, fun {A B X} f g ↦ ?_⟩
    rw [← ha f g, ← Category.assoc (involutorIso A).inv, Iso.inv_hom_id_assoc]
    unfold dualInnerProdFor
    dsimp only
    simp only [Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id, hb (daggerMap (daggerMap g)) (daggerMap (daggerMap f))]

/-- An inner product category is an achiral involutive category `C` equipped with a cospan inner
product combinator `innerProd f g : A ⟶ daggerObj B` for `f : A ⟶ X` and `g : B ⟶ X` satisfying
axioms `[IP.1]`--`[IP.4]`. -/
class InnerProductCategory (C : Type u) [Category.{v} C] [InvolutiveCategory C] where
  /-- The inner product combinator `⟨f | g⟩ : A ⟶ B†` of `f : A ⟶ X` and `g : B ⟶ X`. -/
  innerProd {A B X : C} : (A ⟶ X) → (B ⟶ X) → (A ⟶ daggerObj B)
  /-- Axiom `[IP.1]` (pre-composition): `⟨h ≫ f | k ≫ g⟩ = h ≫ ⟨f | g⟩ ≫ k†`. -/
  innerProd_precomp {Y Z A B X : C} (h : Y ⟶ A) (f : A ⟶ X) (k : Z ⟶ B) (g : B ⟶ X) :
    innerProd (h ≫ f) (k ≫ g) = h ≫ innerProd f g ≫ daggerMap k := by cat_disch
  /-- Axiom `[IP.2](a)`: `ι_A ≫ ⟨f† | g†⟩^ι = ⟨f | g⟩`. -/
  involutor_comp_dualInnerProd_dagger {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    (involutorIso A).hom ≫ dualInnerProdFor (@innerProd) (daggerMap f) (daggerMap g) =
      innerProd f g := by cat_disch
  /-- Axiom `[IP.2](b)`: `ι_B ≫ ⟨f | g⟩† = ⟨g | f⟩`. -/
  involutor_comp_daggerMap_innerProd {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    (involutorIso B).hom ≫ daggerMap (innerProd f g) = innerProd g f := by cat_disch
  /-- Axiom `[IP.3]`: when `h ≫ g = 𝟙 X`, `⟨f | g⟩ ≫ ⟨h | k⟩^ι = f ≫ k`. -/
  innerProd_comp_dualInnerProd {A B X : C} (f : A ⟶ X) (g : B ⟶ X) (h k : X ⟶ B) :
    h ≫ g = 𝟙 X →
      innerProd f g ≫ dualInnerProdFor (@innerProd) h k = f ≫ k := by cat_disch
  /-- Axiom `[IP.4]`: when `g ≫ h = 𝟙 A`, `⟨f | g⟩^ι ≫ ⟨h | k⟩ = (k ≫ f)†`. -/
  dualInnerProd_comp_innerProd {A Z X : C} (f : A ⟶ Z) (g : A ⟶ X) (h k : X ⟶ A) :
    g ≫ h = 𝟙 A →
      dualInnerProdFor (@innerProd) f g ≫ innerProd h k = daggerMap (k ≫ f) := by cat_disch

/-- Inner product `⟨f | g⟩ : A ⟶ daggerObj B` of `f : A ⟶ X` and `g : B ⟶ X` in an
`InnerProductCategory`. -/
@[implicit_reducible]
def innerProd {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {A B X : C} (f : A ⟶ X) (g : B ⟶ X) : A ⟶ daggerObj B :=
  InnerProductCategory.innerProd f g

/-- Dual inner product `⟨h | k⟩^ι : daggerObj A ⟶ B` of `h : X ⟶ A` and `k : X ⟶ B` in an
`InnerProductCategory`. -/
@[implicit_reducible]
def dualInnerProd {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X A B : C} (h : X ⟶ A) (k : X ⟶ B) : daggerObj A ⟶ B :=
  dualInnerProdFor (@InnerProductCategory.innerProd C _ _ _) h k

namespace InnerProductCategory

/-- Extensionality for `InnerProductCategory` structures on `C`. -/
@[ext]
theorem ext {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    {I₁ I₂ : InnerProductCategory C}
    (h : ∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
      @InnerProductCategory.innerProd C _ _ I₁ A B X f g =
        @InnerProductCategory.innerProd C _ _ I₂ A B X f g) :
    I₁ = I₂ := by
  cases I₁ with
  | mk ip₁ _ _ _ _ _ =>
    cases I₂ with
    | mk ip₂ _ _ _ _ _ =>
      have hip : @ip₁ = @ip₂ := by
        funext A B X f g
        exact h f g
      subst hip
      rfl

end InnerProductCategory

/-- Definitional unfolding of `dualInnerProd`. -/
theorem dualInnerProd_def {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X A B : C} (h : X ⟶ A) (k : X ⟶ B) :
    dualInnerProd h k =
      (involutorIso (daggerObj A)).hom ≫ daggerMap (innerProd (daggerMap k) (daggerMap h)) ≫
        (involutorIso B).inv :=
  rfl

/-- Pre-composition law `[IP.1]` for `CategoryTheory.innerProd`. -/
@[reassoc]
theorem innerProd_precomp {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {Y Z A B X : C} (h : Y ⟶ A) (f : A ⟶ X) (k : Z ⟶ B) (g : B ⟶ X) :
    innerProd (h ≫ f) (k ≫ g) = h ≫ innerProd f g ≫ daggerMap k :=
  InnerProductCategory.innerProd_precomp h f k g

/-- Axiom `[IP.2](a)` for `CategoryTheory.innerProd` and `CategoryTheory.dualInnerProd`. -/
@[reassoc]
theorem involutor_comp_dualInnerProd_dagger {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    (involutorIso A).hom ≫ dualInnerProd (daggerMap f) (daggerMap g) = innerProd f g :=
  InnerProductCategory.involutor_comp_dualInnerProd_dagger f g

/-- Axiom `[IP.2](b)` for `CategoryTheory.innerProd`. -/
@[reassoc]
theorem involutor_comp_daggerMap_innerProd {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    (involutorIso B).hom ≫ daggerMap (innerProd f g) = innerProd g f :=
  InnerProductCategory.involutor_comp_daggerMap_innerProd f g

/-- Axiom `[IP.3]` for `CategoryTheory.innerProd` and `CategoryTheory.dualInnerProd`. -/
theorem innerProd_comp_dualInnerProd {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) (h k : X ⟶ B)
    (hhg : h ≫ g = 𝟙 X) :
    innerProd f g ≫ dualInnerProd h k = f ≫ k :=
  InnerProductCategory.innerProd_comp_dualInnerProd f g h k hhg

/-- Axiom `[IP.4]` for `CategoryTheory.innerProd` and `CategoryTheory.dualInnerProd`. -/
theorem dualInnerProd_comp_innerProd {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A Z X : C} (f : A ⟶ Z) (g : A ⟶ X) (h k : X ⟶ A)
    (hgh : g ≫ h = 𝟙 A) :
    dualInnerProd f g ≫ innerProd h k = daggerMap (k ≫ f) :=
  InnerProductCategory.dualInnerProd_comp_innerProd f g h k hgh

/-- Dual inner product identity `(i)`: `⟨h ≫ f | k ≫ g⟩^ι = f† ≫ ⟨h | k⟩^ι ≫ g`. -/
theorem dualInnerProd_precomp {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {B A₁ A₂ X₁ X₂ : C} (h : B ⟶ A₁) (k : B ⟶ A₂) (f : A₁ ⟶ X₁)
    (g : A₂ ⟶ X₂) :
    dualInnerProd (h ≫ f) (k ≫ g) = daggerMap f ≫ dualInnerProd h k ≫ g := by
  rw [dualInnerProd_def, daggerMap_comp, daggerMap_comp,
    innerProd_precomp (daggerMap g) (daggerMap k) (daggerMap f) (daggerMap h)]
  simp only [daggerMap_comp, Category.assoc]
  rw [← involutorIso_hom_naturality_assoc (daggerMap f), involutorIso_inv_naturality g,
    dualInnerProd_def]
  simp only [Category.assoc]

/-- Dual inner product identity `(ii)`: `⟨g† | f†⟩ = (⟨f | g⟩^ι)†`. -/
theorem innerProd_dagger_dagger {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    innerProd (daggerMap g) (daggerMap f) = daggerMap (dualInnerProd f g) := by
  apply daggerMap_injective
  apply (cancel_epi (involutorIso (daggerObj A)).hom).mp
  have hnat := involutorIso_hom_naturality (dualInnerProd f g)
  rw [← hnat, dualInnerProd_def]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]

/-- Dual inner product identity `(iii)`: `⟨f | g⟩† = ⟨g† | f†⟩^ι`. -/
theorem daggerMap_innerProd {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    daggerMap (innerProd f g) = dualInnerProd (daggerMap g) (daggerMap f) := by
  apply (cancel_epi (involutorIso B).hom).mp
  rw [involutor_comp_daggerMap_innerProd, involutor_comp_dualInnerProd_dagger]

namespace DaggerCategory

/-- Canonical `InnerProductCategory` structure on any strict dagger category with
`⟨f | g⟩ := f ≫ g†`. -/
@[instance_reducible, instance 100]
def instInnerProductCategory (C : Type u) [DaggerCategory.{v} C] :
    InnerProductCategory C where
  innerProd f g := f ≫ g†
  innerProd_precomp _ _ _ _ := by simp
  involutor_comp_dualInnerProd_dagger _ _ := by simp [dualInnerProdFor]
  involutor_comp_daggerMap_innerProd _ _ := by simp
  innerProd_comp_dualInnerProd f g h k hhg := by
    suffices f ≫ g† ≫ h† ≫ k = f ≫ k by
      simpa [dualInnerProdFor] using this
    rw [← Category.assoc (g†), ← dagger_comp, hhg, dagger_id, Category.id_comp]
  dualInnerProd_comp_innerProd f g h k hgh := by
    suffices f† ≫ g ≫ h ≫ k† = f† ≫ k† by
      simpa [dualInnerProdFor] using this
    rw [← Category.assoc g, hgh, Category.id_comp]

/-- On a `DaggerCategory`, `innerProd f g` simplifies to `f ≫ g†`. -/
@[simp, grind =]
theorem innerProd_eq {C : Type u} [DaggerCategory.{v} C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    innerProd f g = f ≫ g† :=
  rfl

end DaggerCategory

/-! ### Bijection between unitary structures and inner product structures -/

namespace UnitaryCategory

private theorem unitary_dualInnerProdFor_eq {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [UnitaryCategory C] {X A B : C} (h : X ⟶ A) (k : X ⟶ B) :
    dualInnerProdFor
        (fun {_ _ Z} f g ↦ f ≫ (CategoryTheory.unitaryIso Z).hom ≫ daggerMap g) h k =
      daggerMap h ≫ (CategoryTheory.unitaryIso X).inv ≫ k := by
  unfold dualInnerProdFor
  simp only [daggerMap_comp, Category.assoc]
  rw [← involutorIso_hom_naturality_assoc (daggerMap h), involutorIso_inv_naturality k]
  have huv := UnitaryCategory.involutor_comp_daggerMap_unitaryIso_daggerObj_comp_inv X
  rw [reassoc_of% huv]

/-- Every `UnitaryCategory` induces an `InnerProductCategory` with
`⟨f | g⟩ := f ≫ (unitaryIso X).hom ≫ g†`. -/
@[instance_reducible]
def toInnerProductCategory (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [UnitaryCategory C] : InnerProductCategory C where
  innerProd {_ _ X} f g := f ≫ (CategoryTheory.unitaryIso X).hom ≫ daggerMap g
  innerProd_precomp _ _ _ _ := by
    simp only [daggerMap_comp, Category.assoc]
  involutor_comp_dualInnerProd_dagger {_ _ X} f g := by
    rw [unitary_dualInnerProdFor_eq, ← involutorIso_hom_naturality_assoc f]
    have hφ : (involutorIso X).hom ≫ (CategoryTheory.unitaryIso (daggerObj X)).inv =
        (CategoryTheory.unitaryIso X).hom := by
      have hcomp := UnitaryCategory.unitaryIso_hom_comp_daggerObj_hom X
      rw [← hcomp, Category.assoc, (CategoryTheory.unitaryIso (daggerObj X)).hom_inv_id,
        Category.comp_id]
    rw [reassoc_of% hφ]
  involutor_comp_daggerMap_innerProd {_ _ X} f g := by
    simp only [daggerMap_comp, Category.assoc]
    rw [← involutorIso_hom_naturality_assoc g]
    have hφ := (UnitaryCategory.unitaryIso_hom_eq_involutor_comp_daggerMap X).symm
    rw [reassoc_of% hφ]
  innerProd_comp_dualInnerProd {_ _ X} f g h k hhg := by
    rw [unitary_dualInnerProdFor_eq]
    simp only [Category.assoc]
    have hgh : daggerMap g ≫ daggerMap h = 𝟙 (daggerObj X) := by
      rw [← daggerMap_comp, hhg, daggerMap_id]
    rw [reassoc_of% hgh, Iso.hom_inv_id_assoc]
  dualInnerProd_comp_innerProd {A _ _} f g h k hgh := by
    rw [unitary_dualInnerProdFor_eq]
    simp only [daggerMap_comp, Category.assoc]
    rw [reassoc_of% hgh, Iso.inv_hom_id_assoc]

/-- In `UnitaryCategory.toInnerProductCategory C`, the dual inner product equals
`h† ≫ (unitaryIso X).inv ≫ k`. -/
theorem dualInnerProd_eq (C : Type u) [Category.{v} C] [InvolutiveCategory C] [UnitaryCategory C]
    {X A B : C} (h : X ⟶ A) (k : X ⟶ B) :
    @dualInnerProd C _ _ (toInnerProductCategory C) X A B h k =
      daggerMap h ≫ (CategoryTheory.unitaryIso X).inv ≫ k :=
  unitary_dualInnerProdFor_eq h k

end UnitaryCategory

namespace InnerProductCategory

/-- Unitary structure isomorphism `φ_X := ⟨𝟙 X | 𝟙 X⟩ : X ≅ daggerObj X` with inverse
`⟨𝟙 X | 𝟙 X⟩^ι` in an `InnerProductCategory`. -/
def ipUnitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    (X : C) : X ≅ daggerObj X where
  hom := CategoryTheory.innerProd (𝟙 X) (𝟙 X)
  inv := CategoryTheory.dualInnerProd (𝟙 X) (𝟙 X)
  hom_inv_id := by
    rw [CategoryTheory.innerProd_comp_dualInnerProd (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _),
      Category.id_comp]
  inv_hom_id := by
    rw [CategoryTheory.dualInnerProd_comp_innerProd (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _),
      Category.id_comp, daggerMap_id]

/-- Formula `⟨f | g⟩ = f ≫ (ipUnitaryIso X).hom ≫ g†` in any `InnerProductCategory`. -/
theorem innerProd_eq_comp_ipUnitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    CategoryTheory.innerProd f g = f ≫ (ipUnitaryIso X).hom ≫ daggerMap g := by
  have hf : f = f ≫ 𝟙 X := (Category.comp_id f).symm
  have hg : g = g ≫ 𝟙 X := (Category.comp_id g).symm
  conv_lhs => rw [hf, hg]
  exact CategoryTheory.innerProd_precomp f (𝟙 X) g (𝟙 X)

/-- Formula `⟨h | k⟩^ι = h† ≫ (ipUnitaryIso X).inv ≫ k` in any `InnerProductCategory`. -/
theorem dualInnerProd_eq_comp_ipUnitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X A B : C} (h : X ⟶ A) (k : X ⟶ B) :
    CategoryTheory.dualInnerProd h k = daggerMap h ≫ (ipUnitaryIso X).inv ≫ k := by
  have hh : h = 𝟙 X ≫ h := (Category.id_comp h).symm
  have hk : k = 𝟙 X ≫ k := (Category.id_comp k).symm
  conv_lhs => rw [hh, hk]
  exact CategoryTheory.dualInnerProd_precomp (𝟙 X) (𝟙 X) h k

/-- Every `InnerProductCategory` induces a `UnitaryCategory` with `unitaryIso X := ipUnitaryIso X`
(`φ_X = ⟨𝟙 X | 𝟙 X⟩`). -/
@[instance_reducible]
def toUnitaryCategory (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] : UnitaryCategory C where
  unitaryIso := ipUnitaryIso
  unitaryIso_daggerObj X := by
    change CategoryTheory.innerProd (𝟙 (daggerObj X)) (𝟙 (daggerObj X)) =
      daggerMap (CategoryTheory.dualInnerProd (𝟙 X) (𝟙 X))
    rw [← daggerMap_id X, CategoryTheory.innerProd_dagger_dagger]
  unitaryIso_comp_daggerObj X := by
    apply (cancel_mono (ipUnitaryIso (daggerObj X)).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change CategoryTheory.innerProd (𝟙 X) (𝟙 X) =
      (involutorIso X).hom ≫ CategoryTheory.dualInnerProd (𝟙 (daggerObj X)) (𝟙 (daggerObj X))
    rw [← daggerMap_id X, CategoryTheory.involutor_comp_dualInnerProd_dagger]

/-- Redundancy of `[IP.2](b)`: an inner product combinator satisfying `[IP.1]`, `[IP.2](a)`,
`[IP.3]`, and `[IP.4]` automatically satisfies `[IP.2](b)` and forms an `InnerProductCategory`. -/
@[instance_reducible]
def ofIP2a {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    (ip : ∀ {A B X : C}, (A ⟶ X) → (B ⟶ X) → (A ⟶ daggerObj B))
    (h1 : ∀ {Y Z A B X : C} (h : Y ⟶ A) (f : A ⟶ X) (k : Z ⟶ B) (g : B ⟶ X),
      ip (h ≫ f) (k ≫ g) = h ≫ ip f g ≫ daggerMap k)
    (h2a : ∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
      (involutorIso A).hom ≫ dualInnerProdFor ip (daggerMap f) (daggerMap g) = ip f g)
    (h3 : ∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X) (h k : X ⟶ B),
      h ≫ g = 𝟙 X → ip f g ≫ dualInnerProdFor ip h k = f ≫ k)
    (h4 : ∀ {A Z X : C} (f : A ⟶ Z) (g : A ⟶ X) (h k : X ⟶ A),
      g ≫ h = 𝟙 A → dualInnerProdFor ip f g ≫ ip h k = daggerMap (k ≫ f)) :
    InnerProductCategory C := by
  let φ : ∀ X : C, X ≅ daggerObj X := fun X ↦
    { hom := ip (𝟙 X) (𝟙 X)
      inv := dualInnerProdFor ip (𝟙 X) (𝟙 X)
      hom_inv_id := by
        rw [h3 (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _), Category.id_comp]
      inv_hom_id := by
        rw [h4 (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) (Category.id_comp _), Category.id_comp, daggerMap_id] }
  have hdd : ∀ X : C, ip (daggerMap (𝟙 X)) (daggerMap (𝟙 X)) = daggerMap (φ X).inv := by
    intro X
    apply CategoryTheory.daggerMap_injective
    apply (cancel_epi (involutorIso (daggerObj X)).hom).mp
    have hnat := involutorIso_hom_naturality (dualInnerProdFor ip (𝟙 X) (𝟙 X))
    rw [← hnat]
    unfold dualInnerProdFor
    simp only [Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id]
  let U : UnitaryCategory C :=
    { unitaryIso := φ
      unitaryIso_daggerObj := fun X ↦ by
        change ip (𝟙 (daggerObj X)) (𝟙 (daggerObj X)) = daggerMap (φ X).inv
        rw [← daggerMap_id X, hdd X]
      unitaryIso_comp_daggerObj := fun X ↦ by
        have h2 : (φ X).hom = (involutorIso X).hom ≫ (φ (daggerObj X)).inv := by
          change ip (𝟙 X) (𝟙 X) =
            (involutorIso X).hom ≫ dualInnerProdFor ip (𝟙 (daggerObj X)) (𝟙 (daggerObj X))
          rw [← daggerMap_id X, h2a (𝟙 X) (𝟙 X)]
        rw [h2, Category.assoc, (φ (daggerObj X)).inv_hom_id, Category.comp_id] }
  have hip : ∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
      ip f g =
        @InnerProductCategory.innerProd C _ _ (@UnitaryCategory.toInnerProductCategory C _ _ U)
          A B X f g := by
    intro A B X f g
    have hf : f = f ≫ 𝟙 X := (Category.comp_id f).symm
    have hg : g = g ≫ 𝟙 X := (Category.comp_id g).symm
    conv_lhs => rw [hf, hg]
    exact h1 f (𝟙 X) g (𝟙 X)
  have hip_eq : @ip = @InnerProductCategory.innerProd C _ _
      (@UnitaryCategory.toInnerProductCategory C _ _ U) := by
    funext A B X f g
    exact hip f g
  refine
    { innerProd := ip
      innerProd_precomp := h1
      involutor_comp_dualInnerProd_dagger := h2a
      involutor_comp_daggerMap_innerProd := fun f g ↦ ?_
      innerProd_comp_dualInnerProd := h3
      dualInnerProd_comp_innerProd := h4 }
  rw [hip_eq]
  exact @InnerProductCategory.involutor_comp_daggerMap_innerProd C _ _
    (@UnitaryCategory.toInnerProductCategory C _ _ U) _ _ _ f g

end InnerProductCategory

/-- Canonical bijection between `UnitaryCategory C` structures and `InnerProductCategory C`
structures on any achiral involutive category `C`. -/
def unitaryEquivInnerProduct (C : Type u) [Category.{v} C] [InvolutiveCategory C] :
    UnitaryCategory C ≃ InnerProductCategory C where
  toFun := fun U ↦ @UnitaryCategory.toInnerProductCategory C _ _ U
  invFun := fun I ↦ @InnerProductCategory.toUnitaryCategory C _ _ I
  left_inv U := by
    apply UnitaryCategory.ext
    intro X
    change 𝟙 X ≫ (@unitaryIso C _ _ U X).hom ≫ daggerMap (𝟙 X) = (@unitaryIso C _ _ U X).hom
    rw [daggerMap_id, Category.id_comp, Category.comp_id]
  right_inv I := by
    apply InnerProductCategory.ext
    intro A B X f g
    exact (@InnerProductCategory.innerProd_eq_comp_ipUnitaryIso C _ _ I A B X f g).symm

/-! ### Inner-product-preserving functors and `InnerProductCat` -/

namespace InvolutiveFunctor

/-- An involutive functor `(F, γ) : C → D` between inner product categories preserves the inner
product if `⟨F(f) | F(g)⟩ = F(⟨f | g⟩) ≫ γ_B` for all cospans `f : A ⟶ X` and `g : B ⟶ X`. -/
def PreservesInnerProduct {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] (F : InvolutiveFunctor C D) : Prop :=
  ∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
    innerProd (F.toFunctor.map f) (F.toFunctor.map g) =
      F.toFunctor.map (innerProd f g) ≫ (F.preservatorIso B).hom

/-- `F` preserves the inner product if and only if it is unitary relative to the induced unitary
structures on `C` and `D`. -/
theorem preservesInnerProduct_iff_isUnitary {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] (F : InvolutiveFunctor C D) :
    F.PreservesInnerProduct ↔
      @InvolutiveFunctor.IsUnitary C _ _ (InnerProductCategory.toUnitaryCategory C)
        D _ _ (InnerProductCategory.toUnitaryCategory D) F := by
  constructor
  · intro h X
    have hX := h (𝟙 X) (𝟙 X)
    rw [F.toFunctor.map_id] at hX
    exact hX.symm
  · intro hU A B X f g
    have hUX : F.toFunctor.map (InnerProductCategory.ipUnitaryIso X).hom ≫
        (F.preservatorIso X).hom =
        (InnerProductCategory.ipUnitaryIso (F.toFunctor.obj X)).hom := hU X
    have hnat : F.toFunctor.map (daggerMap g) ≫ (F.preservatorIso B).hom =
        (F.preservatorIso X).hom ≫ daggerMap (F.toFunctor.map g) :=
      F.preservator_hom_naturality g
    rw [InnerProductCategory.innerProd_eq_comp_ipUnitaryIso (F.toFunctor.map f) (F.toFunctor.map g),
      InnerProductCategory.innerProd_eq_comp_ipUnitaryIso f g,
      F.toFunctor.map_comp, F.toFunctor.map_comp, Category.assoc, Category.assoc,
      hnat, reassoc_of% hUX]

/-- Preservation of the inner product on all cospans is equivalent to preservation on parallel
cospans `f, g : A ⟶ X` (`⟨F(f) | F(g)⟩ = F(⟨f | g⟩) ≫ γ_A`). -/
theorem preservesInnerProduct_iff_parallel {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] (F : InvolutiveFunctor C D) :
    F.PreservesInnerProduct ↔
      ∀ {A X : C} (f g : A ⟶ X),
        innerProd (F.toFunctor.map f) (F.toFunctor.map g) =
          F.toFunctor.map (innerProd f g) ≫ (F.preservatorIso A).hom := by
  constructor
  · intro h A X f g
    exact h f g
  · intro hpar
    rw [preservesInnerProduct_iff_isUnitary]
    intro X
    have hX := hpar (𝟙 X) (𝟙 X)
    rw [F.toFunctor.map_id] at hX
    exact hX.symm

end InvolutiveFunctor

/-- Bundled inner-product-preserving involutive functor between inner product categories. -/
structure InnerProductFunctor (C : Type u₁) [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] (D : Type u₂) [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] where
  /-- Underlying involutive functor. -/
  toInvolutiveFunctor : InvolutiveFunctor C D
  /-- Preservation of the inner product combinator. -/
  preservesInnerProduct : toInvolutiveFunctor.PreservesInnerProduct := by cat_disch

namespace InnerProductFunctor

/-- Convert `InnerProductFunctor C D` to `UnitaryFunctor C D` for the induced unitary structures. -/
@[implicit_reducible]
def toUnitaryFunctor {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [InnerProductCategory D]
    (F : InnerProductFunctor C D) :
    @UnitaryFunctor C _ _ (InnerProductCategory.toUnitaryCategory C)
      D _ _ (InnerProductCategory.toUnitaryCategory D) :=
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  let _ : UnitaryCategory D := InnerProductCategory.toUnitaryCategory D
  { toInvolutiveFunctor := F.toInvolutiveFunctor
    isUnitary := (InvolutiveFunctor.preservesInnerProduct_iff_isUnitary F.toInvolutiveFunctor).mp
      F.preservesInnerProduct }

/-- Convert `UnitaryFunctor C D` (for the induced unitary structures) to
`InnerProductFunctor C D`. -/
@[implicit_reducible]
def ofUnitaryFunctor {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [InnerProductCategory D]
    (F : @UnitaryFunctor C _ _ (InnerProductCategory.toUnitaryCategory C)
      D _ _ (InnerProductCategory.toUnitaryCategory D)) :
    InnerProductFunctor C D :=
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  let _ : UnitaryCategory D := InnerProductCategory.toUnitaryCategory D
  { toInvolutiveFunctor := F.toInvolutiveFunctor
    preservesInnerProduct :=
      (InvolutiveFunctor.preservesInnerProduct_iff_isUnitary F.toInvolutiveFunctor).mpr
        F.isUnitary }

/-- Extensionality of `InnerProductFunctor` via `toInvolutiveFunctor`. -/
@[ext]
theorem ext {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [InnerProductCategory D]
    {F G : InnerProductFunctor C D}
    (h : F.toInvolutiveFunctor = G.toInvolutiveFunctor) : F = G := by
  cases F
  cases G
  congr

/-- Extensionality of `InnerProductFunctor` via equality of underlying functors `toFunctor`. -/
theorem ext_toFunctor {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] {F G : InnerProductFunctor C D}
    (h : F.toInvolutiveFunctor.toFunctor = G.toInvolutiveFunctor.toFunctor) : F = G := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  let _ : UnitaryCategory D := InnerProductCategory.toUnitaryCategory D
  exact ext (InvolutiveFunctor.eq_of_toFunctor_eq_of_isUnitary
    F.toUnitaryFunctor.isUnitary G.toUnitaryFunctor.isUnitary h)

/-- Identity inner-product-preserving functor. -/
@[implicit_reducible]
def id (C : Type u₁) [Category.{v₁} C] [InvolutiveCategory C] [InnerProductCategory C] :
    InnerProductFunctor C C where
  toInvolutiveFunctor := InvolutiveFunctor.id C
  preservesInnerProduct {_ B _} f g := by
    change innerProd f g = innerProd f g ≫ 𝟙 (daggerObj B)
    exact (Category.comp_id _).symm

/-- Composition of inner-product-preserving functors. -/
@[implicit_reducible]
def comp {B : Type u₁} [Category.{v₁} B] [InvolutiveCategory B] [InnerProductCategory B]
    {C : Type u₂} [Category.{v₂} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₃} [Category.{v₃} D] [InvolutiveCategory D] [InnerProductCategory D]
    (F : InnerProductFunctor B C) (G : InnerProductFunctor C D) :
    InnerProductFunctor B D where
  toInvolutiveFunctor := F.toInvolutiveFunctor.comp G.toInvolutiveFunctor
  preservesInnerProduct {_ A _} f g := by
    change innerProd (G.toInvolutiveFunctor.toFunctor.map (F.toInvolutiveFunctor.toFunctor.map f))
        (G.toInvolutiveFunctor.toFunctor.map (F.toInvolutiveFunctor.toFunctor.map g)) =
      G.toInvolutiveFunctor.toFunctor.map (F.toInvolutiveFunctor.toFunctor.map (innerProd f g)) ≫
        (G.toInvolutiveFunctor.toFunctor.map (F.toInvolutiveFunctor.preservatorIso A).hom ≫
          (G.toInvolutiveFunctor.preservatorIso (F.toInvolutiveFunctor.toFunctor.obj A)).hom)
    rw [G.preservesInnerProduct, F.preservesInnerProduct, Functor.map_comp, Category.assoc]

/-- Left unit law for `InnerProductFunctor.comp`. -/
@[simp, grind =]
theorem id_comp {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [InnerProductCategory D]
    (F : InnerProductFunctor C D) : (InnerProductFunctor.id C).comp F = F :=
  ext (InvolutiveFunctor.id_comp F.toInvolutiveFunctor)

/-- Right unit law for `InnerProductFunctor.comp`. -/
@[simp, grind =]
theorem comp_id {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [InnerProductCategory D]
    (F : InnerProductFunctor C D) : F.comp (InnerProductFunctor.id D) = F :=
  ext (InvolutiveFunctor.comp_id F.toInvolutiveFunctor)

/-- Associativity of `InnerProductFunctor.comp`. -/
@[simp, grind =]
theorem comp_assoc {B : Type u₁} [Category.{v₁} B] [InvolutiveCategory B] [InnerProductCategory B]
    {C : Type u₂} [Category.{v₂} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₃} [Category.{v₃} D] [InvolutiveCategory D] [InnerProductCategory D]
    {E : Type u} [Category.{v} E] [InvolutiveCategory E] [InnerProductCategory E]
    (F : InnerProductFunctor B C) (G : InnerProductFunctor C D) (H : InnerProductFunctor D E) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext (InvolutiveFunctor.comp_assoc F.toInvolutiveFunctor G.toInvolutiveFunctor
    H.toInvolutiveFunctor)

/-- Category of inner-product-preserving functors and achiral transformations. -/
instance instCategory {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] : Category (InnerProductFunctor C D) where
  Hom F G := AchiralTrans F.toInvolutiveFunctor G.toInvolutiveFunctor
  id F := AchiralTrans.id F.toInvolutiveFunctor
  comp α β := AchiralTrans.comp α β
  id_comp α := AchiralTrans.ext (Category.id_comp α.toNatTrans)
  comp_id α := AchiralTrans.ext (Category.comp_id α.toNatTrans)
  assoc α β γ := AchiralTrans.ext (Category.assoc α.toNatTrans β.toNatTrans γ.toNatTrans)

/-- Extensionality of 2-cells in `InnerProductFunctor C D`. -/
@[ext]
theorem hom_ext {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [InnerProductCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [InnerProductCategory D]
    {F G : InnerProductFunctor C D} {α β : F ⟶ G}
    (h : α.toNatTrans = β.toNatTrans) : α = β :=
  AchiralTrans.ext h

/-- Componentwise evaluation of `eqToHom h` in `InnerProductFunctor C D`. -/
theorem eqToHom_toNatTrans_app_of_eq {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] {F G : InnerProductFunctor C D} (h : F = G) (X : C)
    (hX : F.toInvolutiveFunctor.toFunctor.obj X = G.toInvolutiveFunctor.toFunctor.obj X) :
    (eqToHom h : F ⟶ G).toNatTrans.app X = eqToHom hX := by
  cases h
  cases Subsingleton.elim hX rfl
  rfl

/-- Sandwiching a morphism between `eqToHom`s in `InnerProductFunctor C D`. -/
theorem eq_eqToHom_sandwich_app {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [InnerProductCategory D] {F₁ G₁ F₂ G₂ : InnerProductFunctor C D}
    (h₁ : F₁ = G₁) (h₂ : G₂ = F₂) (X : C)
    (hX₁ : F₁.toInvolutiveFunctor.toFunctor.obj X = G₁.toInvolutiveFunctor.toFunctor.obj X)
    (hX₂ : G₂.toInvolutiveFunctor.toFunctor.obj X = F₂.toInvolutiveFunctor.toFunctor.obj X)
    (m : G₁.toInvolutiveFunctor.toFunctor.obj X ⟶ G₂.toInvolutiveFunctor.toFunctor.obj X) :
    eqToHom hX₁ ≫ m ≫ eqToHom hX₂ =
      (eqToHom h₁ : F₁ ⟶ G₁).toNatTrans.app X ≫ m ≫
        (eqToHom h₂ : G₂ ⟶ F₂).toNatTrans.app X := by
  cases h₁
  cases h₂
  cases Subsingleton.elim hX₁ rfl
  cases Subsingleton.elim hX₂ rfl
  rfl

end InnerProductFunctor

/-- Bundled inner product category, serving as the 0-cells of `InnerProductCat`. -/
structure InnerProductCat : Type (max (u + 1) (v + 1)) where
  /-- Bundle an inner product category into `InnerProductCat`. -/
  of ::
  /-- The underlying object type. -/
  carrier : Type u
  /-- Category structure on `carrier`. -/
  [instCategory : Category.{v} carrier]
  /-- Achiral involutive structure on `carrier`. -/
  [instInvolutiveCategory : InvolutiveCategory carrier]
  /-- Inner product structure on `carrier`. -/
  [instInnerProductCategory : InnerProductCategory carrier]

namespace InnerProductCat

/-- Coerce an object of `InnerProductCat` to its underlying type. -/
instance instCoeSort : CoeSort InnerProductCat.{v, u} (Type u) :=
  ⟨InnerProductCat.carrier⟩

/-- Category instance on `C.carrier` for `C : InnerProductCat`. -/
instance category (C : InnerProductCat.{v, u}) : Category.{v} C.carrier :=
  C.instCategory

/-- Achiral involutive category instance on `C.carrier` for `C : InnerProductCat`. -/
instance involutiveCategory (C : InnerProductCat.{v, u}) : InvolutiveCategory C.carrier :=
  C.instInvolutiveCategory

/-- Inner product category instance on `C.carrier` for `C : InnerProductCat`. -/
instance innerProductCategory (C : InnerProductCat.{v, u}) : InnerProductCategory C.carrier :=
  C.instInnerProductCategory

/-- Default one-object terminal inner product category. -/
instance instInhabited : Inhabited InnerProductCat.{v, u} :=
  let _ : DaggerCategory.{v} TerminalDaggerObj.{u} := TerminalDaggerObj.daggerCategory.{v, u}
  ⟨InnerProductCat.of TerminalDaggerObj.{u}⟩

/-- Bicategory structure on `InnerProductCat`. -/
instance instBicategory : Bicategory.{max v u, max v u} InnerProductCat.{v, u} where
  Hom C D := InnerProductFunctor C.carrier D.carrier
  id C := InnerProductFunctor.id C.carrier
  comp F G := InnerProductFunctor.comp F G
  homCategory _ _ := InnerProductFunctor.instCategory
  whiskerLeft {_ _ _} V {_ _} α := AchiralTrans.whiskerLeft V.toInvolutiveFunctor α
  whiskerRight {_ _ _} {_ _} α W := AchiralTrans.whiskerRight α W.toInvolutiveFunctor
  associator {_ _ _ _} F G H :=
    @Iso.mk _ InnerProductFunctor.instCategory
      (InnerProductFunctor.comp (InnerProductFunctor.comp F G) H)
      (InnerProductFunctor.comp F (InnerProductFunctor.comp G H))
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).hom
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).inv
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).hom_inv_id
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).inv_hom_id
  leftUnitor {C _} F :=
    @Iso.mk _ InnerProductFunctor.instCategory
      (InnerProductFunctor.comp (InnerProductFunctor.id C.carrier) F) F
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).hom
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).inv
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).hom_inv_id
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).inv_hom_id
  rightUnitor {_ D} F :=
    @Iso.mk _ InnerProductFunctor.instCategory
      (InnerProductFunctor.comp F (InnerProductFunctor.id D.carrier)) F
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).hom
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).inv
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).hom_inv_id
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).inv_hom_id
  whiskerLeft_id {_ _ _} _ _ := AchiralTrans.ext rfl
  whiskerLeft_comp {_ _ _} _ {_ _ _} _ _ := AchiralTrans.ext rfl
  id_whiskerLeft {_ _} {_ _} α := AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  comp_whiskerLeft {_ _ _ _} V W {_ _} α :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change α.toNatTrans.app (W.toInvolutiveFunctor.toFunctor.obj
          (V.toInvolutiveFunctor.toFunctor.obj X)) =
        𝟙 _ ≫ α.toNatTrans.app (W.toInvolutiveFunctor.toFunctor.obj
          (V.toInvolutiveFunctor.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  id_whiskerRight {_ _ _} F W :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦
      W.toInvolutiveFunctor.toFunctor.map_id (F.toInvolutiveFunctor.toFunctor.obj X)))
  comp_whiskerRight {_ _ _} {_ _ _} α β W :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦
      W.toInvolutiveFunctor.toFunctor.map_comp (α.toNatTrans.app X) (β.toNatTrans.app X)))
  whiskerRight_id {_ _} {_ _} α := AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  whiskerRight_comp {_ _ _ _} {_ _} α W U :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change U.toInvolutiveFunctor.toFunctor.map
          (W.toInvolutiveFunctor.toFunctor.map (α.toNatTrans.app X)) =
        𝟙 _ ≫ U.toInvolutiveFunctor.toFunctor.map
          (W.toInvolutiveFunctor.toFunctor.map (α.toNatTrans.app X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_assoc {_ _ _ _} V {_ _} α W :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change W.toInvolutiveFunctor.toFunctor.map
          (α.toNatTrans.app (V.toInvolutiveFunctor.toFunctor.obj X)) =
        𝟙 _ ≫ W.toInvolutiveFunctor.toFunctor.map
          (α.toNatTrans.app (V.toInvolutiveFunctor.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_exchange {_ _ _} {_ _} {_ _} η θ :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦
      (θ.toNatTrans.naturality (η.toNatTrans.app X)).symm))
  pentagon {_ _ _ _ _} _ _ _ K := AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ by
    change K.toInvolutiveFunctor.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Functor.map_id, Category.id_comp]))
  triangle {_ _ _} _ G := AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ by
    change 𝟙 _ ≫ 𝟙 _ = G.toInvolutiveFunctor.toFunctor.map (𝟙 _)
    rw [Functor.map_id, Category.id_comp]))

/-- `InnerProductCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict InnerProductCat.{v, u} where
  id_comp {_ _} F := InnerProductFunctor.id_comp F
  comp_id {_ _} F := InnerProductFunctor.comp_id F
  assoc {_ _ _ _} F G H := InnerProductFunctor.comp_assoc F G H
  leftUnitor_eqToIso {_ _} F :=
    Iso.ext (InnerProductFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (InnerProductFunctor.eqToHom_toNatTrans_app_of_eq
        (InnerProductFunctor.id_comp F) X rfl).symm)))
  rightUnitor_eqToIso {_ _} F :=
    Iso.ext (InnerProductFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (InnerProductFunctor.eqToHom_toNatTrans_app_of_eq
        (InnerProductFunctor.comp_id F) X rfl).symm)))
  associator_eqToIso {_ _ _ _} F G H :=
    Iso.ext (InnerProductFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (InnerProductFunctor.eqToHom_toNatTrans_app_of_eq
        (InnerProductFunctor.comp_assoc F G H) X rfl).symm)))

/-- Exposed 1-category instance on `InnerProductCat` induced by `instStrict`. -/
instance instLargeCategory : LargeCategory.{max v u} InnerProductCat.{v, u} where
  id_comp := Bicategory.Strict.id_comp
  comp_id := Bicategory.Strict.comp_id
  assoc := Bicategory.Strict.assoc

/-- Canonical strict 2-functor `InnerProductCat ⥤ UnitaryCat` sending an inner product category to
its induced unitary category. -/
@[implicit_reducible]
def toUnitaryCat : StrictPseudofunctor InnerProductCat.{v, u} UnitaryCat.{v, u} :=
  StrictPseudofunctor.mkImplicit
    { obj := fun C ↦
        let _ : UnitaryCategory C.carrier := InnerProductCategory.toUnitaryCategory C.carrier
        UnitaryCat.of C.carrier
      map := fun F ↦ F.toUnitaryFunctor
      map₂ := fun η ↦ η
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun f _ _ η ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (η.toNatTrans.app (f.toInvolutiveFunctor.toFunctor.obj X))).symm.trans
            (Category.id_comp _).symm))
      map₂_whisker_right := fun η g ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (g.toInvolutiveFunctor.toFunctor.map (η.toNatTrans.app X))).symm.trans
            (Category.id_comp _).symm)) }

end InnerProductCat

namespace UnitaryFunctor

/-- Convert a `UnitaryFunctor C D` to an `InnerProductFunctor C D` relative to
`UnitaryCategory.toInnerProductCategory`. -/
@[implicit_reducible]
def toInnerProductFunctor {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [UnitaryCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    [UnitaryCategory D] (F : UnitaryFunctor C D) :
    @InnerProductFunctor C _ _ (UnitaryCategory.toInnerProductCategory C)
      D _ _ (UnitaryCategory.toInnerProductCategory D) :=
  let _ : InnerProductCategory C := UnitaryCategory.toInnerProductCategory C
  let _ : InnerProductCategory D := UnitaryCategory.toInnerProductCategory D
  { toInvolutiveFunctor := F.toInvolutiveFunctor
    preservesInnerProduct := fun {_ B X} f g ↦ by
      have hFX : F.toInvolutiveFunctor.toFunctor.map (unitaryIso X).hom ≫
          (F.toInvolutiveFunctor.preservatorIso X).hom =
          (unitaryIso (F.toInvolutiveFunctor.toFunctor.obj X)).hom :=
        F.isUnitary X
      have hnat : F.toInvolutiveFunctor.toFunctor.map (daggerMap g) ≫
          (F.toInvolutiveFunctor.preservatorIso B).hom =
          (F.toInvolutiveFunctor.preservatorIso X).hom ≫
            daggerMap (F.toInvolutiveFunctor.toFunctor.map g) :=
        F.toInvolutiveFunctor.preservator_hom_naturality g
      change F.toInvolutiveFunctor.toFunctor.map f ≫
          (unitaryIso (F.toInvolutiveFunctor.toFunctor.obj X)).hom ≫
          daggerMap (F.toInvolutiveFunctor.toFunctor.map g) =
        F.toInvolutiveFunctor.toFunctor.map (f ≫ (unitaryIso X).hom ≫ daggerMap g) ≫
          (F.toInvolutiveFunctor.preservatorIso B).hom
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hnat,
        ← Category.assoc (F.toInvolutiveFunctor.toFunctor.map (unitaryIso X).hom), hFX] }

end UnitaryFunctor

namespace UnitaryCat

/-- Canonical strict 2-functor `UnitaryCat ⥤ InnerProductCat` sending a unitary category to its
induced inner product category. -/
@[implicit_reducible]
def toInnerProductCat : StrictPseudofunctor UnitaryCat.{v, u} InnerProductCat.{v, u} :=
  StrictPseudofunctor.mkImplicit
    { obj := fun U ↦
        let _ : InnerProductCategory U.carrier := UnitaryCategory.toInnerProductCategory U.carrier
        InnerProductCat.of U.carrier
      map := fun F ↦ F.toInnerProductFunctor
      map₂ := fun η ↦ η
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun f _ _ η ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (η.toNatTrans.app (f.toInvolutiveFunctor.toFunctor.obj X))).symm.trans
            (Category.id_comp _).symm))
      map₂_whisker_right := fun η g ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (g.toInvolutiveFunctor.toFunctor.map (η.toNatTrans.app X))).symm.trans
            (Category.id_comp _).symm)) }

end UnitaryCat

end CategoryTheory

