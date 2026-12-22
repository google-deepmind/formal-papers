module

public import PaperLib.AlgebraicGeometry.Scheme.Group.Separated
public import PaperLib.AlgebraicGeometry.Scheme.GroupAction.ActionGraph
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Family
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Finite

import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.MonoidAlgebra.Etale
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Shear Automorphisms, Division Morphisms, Separatedness, and Unramified Homogeneity

In a cartesian monoidal category `C`, every group object `G` carries internal left and right shear
morphisms `CategoryTheory.GrpObj.leftShear` and `CategoryTheory.GrpObj.rightShear` on `G ⊗ G`
with explicit inverses `CategoryTheory.GrpObj.leftInvShear` and
`CategoryTheory.GrpObj.rightInvShear` assembling into `CategoryTheory.GrpObj.leftShearIso` and
`CategoryTheory.GrpObj.rightShearIso`, together with right and left division morphisms
`CategoryTheory.GrpObj.rightDiv` and `CategoryTheory.GrpObj.leftDiv`. Under inverse shears, the
diagonal `PaperLib.CategoryTheory.CartesianMonoidalCategory.diag G` corresponds to the unit-graph
embeddings, realizing `diag G` as the pullback of `η[G] : 𝟙_ C ⟶ G` along either `rightDiv G` or
`leftDiv G` and realizing equalizers of arbitrary pairs `u, v : X ⟶ G` as pullbacks of `η[G]` along
`lift u v ≫ rightDiv G`.

In `Over S` for an arbitrary base scheme `S` (`TauCeti.GroupScheme`), `η[G].left` is always a
locally closed immersion and unramified (and quasi-compact when `G.hom` is quasi-separated);
separatedness of `G.hom` is equivalent to closedness of `η[G].left` (`isSeparated_tfae`); the
kernel pair of `f : G ⟶ H` in `Grp (Over S)` is isomorphic over `G` to `((kernel f).X ⊗ G.X).left`
(`kernelPairIso`), making unramifiedness of any locally-of-finite-type `f` equivalent to
unramifiedness of `(kernel f).X.hom` and openness of `η[(kernel f).X].left` (`unramified_tfae`);
and `RootsOfUnityGroup.groupScheme R 2` over `ℚ` and `ZMod 2` separates these properties.

## Main declarations

* `CategoryTheory.GrpObj.leftShear`, `CategoryTheory.GrpObj.leftShearIso`,
  `CategoryTheory.GrpObj.rightShear`, `CategoryTheory.GrpObj.rightShearIso`,
  `CategoryTheory.GrpObj.rightDiv`, `CategoryTheory.GrpObj.leftDiv`,
  `CategoryTheory.GrpObj.isPullback_diag_rightDiv`,
  `CategoryTheory.GrpObj.isPullback_diag_leftDiv`,
  `CategoryTheory.GrpObj.isLimitForkOfIsPullbackRightDiv`.
* `TauCeti.GroupScheme.instIsImmersionUnitLeft`, `TauCeti.GroupScheme.isSeparated_tfae`,
  `PaperLib.AlgebraicGeometry.isSeparated_iff_isClosedImmersion_one` (re-exported from
  `PaperLib.AlgebraicGeometry.Scheme.Group.Separated`),
  `PaperLib.AlgebraicGeometry.Grp.isSeparated_iff_isClosedImmersion_one` (re-exported from
  `PaperLib.AlgebraicGeometry.Scheme.Group.Separated`),
  `TauCeti.GroupScheme.instIsClosedImmersionUnitLeftOfIsSeparated`,
  `TauCeti.GroupScheme.kernelPairIso`, `TauCeti.GroupScheme.unramified_tfae`,
  `TauCeti.GroupScheme.unramified_hom_tfae`,
  `PaperLib.AlgebraicGeometry.unramified_iff_isOpenImmersion_one` (re-exported from
  `PaperLib.AlgebraicGeometry.Scheme.Group.Separated`),
  `TauCeti.GroupScheme.etale_hom_iff_isOpenImmersion_unit`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open CategoryTheory.Limits hiding diag

namespace CategoryTheory.GrpObj

open PaperLib.CategoryTheory.CartesianMonoidalCategory

/-! ### Shear automorphisms, division morphisms, and diagonal pullbacks in cartesian categories -/

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The left shear morphism `(x, y) ↦ (x, x * y)` on `G ⊗ G` for a group object `G`. -/
def leftShear (G : C) [GrpObj G] : G ⊗ G ⟶ G ⊗ G := lift (fst G G) μ[G]

/-- Explicit `lift` formula for `CategoryTheory.GrpObj.leftShear`. -/
theorem leftShear_def (G : C) [GrpObj G] : leftShear G = lift (fst G G) μ[G] := by rfl

/-- The first projection after `leftShear G` is `fst G G`. -/
@[reassoc (attr := simp), grind =]
theorem leftShear_fst (G : C) [GrpObj G] : leftShear G ≫ fst G G = fst G G := lift_fst _ _

/-- The second projection after `leftShear G` is `μ[G]`. -/
@[reassoc (attr := simp), grind =]
theorem leftShear_snd (G : C) [GrpObj G] : leftShear G ≫ snd G G = μ[G] := lift_snd _ _

/-- On `T`-valued points `(x, y)`, `leftShear G` acts as `(x, x * y)`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_leftShear {T G : C} [GrpObj G] (x y : T ⟶ G) :
    lift x y ≫ leftShear G = lift x (x * y) := by
  ext <;> simp [leftShear_def, Hom.mul_def]

/-- The left inverse-shear morphism `(x, y) ↦ (x, x⁻¹ * y)` on `G ⊗ G` for a group object `G`. -/
def leftInvShear (G : C) [GrpObj G] : G ⊗ G ⟶ G ⊗ G := lift (fst G G) ((fst G G)⁻¹ * snd G G)

/-- Explicit `lift` formula for `CategoryTheory.GrpObj.leftInvShear`. -/
theorem leftInvShear_def (G : C) [GrpObj G] :
    leftInvShear G = lift (fst G G) ((fst G G)⁻¹ * snd G G) := by rfl

/-- The first projection after `leftInvShear G` is `fst G G`. -/
@[reassoc (attr := simp), grind =]
theorem leftInvShear_fst (G : C) [GrpObj G] : leftInvShear G ≫ fst G G = fst G G := lift_fst _ _

/-- The second projection after `leftInvShear G` is `(fst G G)⁻¹ * snd G G`. -/
@[reassoc (attr := simp), grind =]
theorem leftInvShear_snd (G : C) [GrpObj G] :
    leftInvShear G ≫ snd G G = (fst G G)⁻¹ * snd G G := lift_snd _ _

/-- On `T`-valued points `(x, y)`, `leftInvShear G` acts as `(x, x⁻¹ * y)`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_leftInvShear {T G : C} [GrpObj G] (x y : T ⟶ G) :
    lift x y ≫ leftInvShear G = lift x (x⁻¹ * y) := by
  ext <;> simp [leftInvShear_def, MonObj.comp_mul, GrpObj.comp_inv]

/-- The left shear automorphism `(x, y) ↦ (x, x * y)` of `G ⊗ G`, with inverse `leftInvShear G`. -/
def leftShearIso (G : C) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := leftShear G
  inv := leftInvShear G
  hom_inv_id := by ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
  inv_hom_id := by ext <;> simp [MonObj.comp_mul, MonObj.mul_eq_mul]

/-- The forward morphism of `leftShearIso G` is `leftShear G`. -/
@[simp, grind =]
theorem leftShearIso_hom (G : C) [GrpObj G] : (leftShearIso G).hom = leftShear G := by rfl

/-- The inverse morphism of `leftShearIso G` is `leftInvShear G`. -/
@[simp, grind =]
theorem leftShearIso_inv (G : C) [GrpObj G] : (leftShearIso G).inv = leftInvShear G := by rfl

/-- Composing `leftShear G` with `leftInvShear G` is the identity on `G ⊗ G`. -/
@[reassoc (attr := simp), grind =]
theorem leftShear_comp_leftInvShear (G : C) [GrpObj G] :
    leftShear G ≫ leftInvShear G = 𝟙 (G ⊗ G) := (leftShearIso G).hom_inv_id

/-- Composing `leftInvShear G` with `leftShear G` is the identity on `G ⊗ G`. -/
@[reassoc (attr := simp), grind =]
theorem leftInvShear_comp_leftShear (G : C) [GrpObj G] :
    leftInvShear G ≫ leftShear G = 𝟙 (G ⊗ G) := (leftShearIso G).inv_hom_id

/-- `leftShear G` is an isomorphism in `C`. -/
instance instIsIsoLeftShear (G : C) [GrpObj G] : IsIso (leftShear G) := (leftShearIso G).isIso_hom

/-- `leftInvShear G` is an isomorphism in `C`. -/
instance instIsIsoLeftInvShear (G : C) [GrpObj G] : IsIso (leftInvShear G) :=
  (leftShearIso G).isIso_inv

/-- Every homomorphism of group objects intertwines the left shear morphisms. -/
@[reassoc]
theorem leftShear_comp_tensorHom {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    leftShear G ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ leftShear H := by
  ext <;> simp [IsMonHom.mul_hom]

/-- Every homomorphism of group objects intertwines the left inverse-shear morphisms. -/
@[reassoc]
theorem leftInvShear_comp_tensorHom {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    leftInvShear G ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ leftInvShear H := by
  ext <;> simp [MonObj.mul_comp, MonObj.comp_mul, GrpObj.inv_comp, GrpObj.comp_inv]

/-- The right shear morphism `(x, y) ↦ (x * y, y)` on `G ⊗ G` for a group object `G`. -/
def rightShear (G : C) [GrpObj G] : G ⊗ G ⟶ G ⊗ G := lift μ[G] (snd G G)

/-- Explicit `lift` formula for `CategoryTheory.GrpObj.rightShear`. -/
theorem rightShear_def (G : C) [GrpObj G] : rightShear G = lift μ[G] (snd G G) := by rfl

/-- The first projection after `rightShear G` is `μ[G]`. -/
@[reassoc (attr := simp), grind =]
theorem rightShear_fst (G : C) [GrpObj G] : rightShear G ≫ fst G G = μ[G] := lift_fst _ _

/-- The second projection after `rightShear G` is `snd G G`. -/
@[reassoc (attr := simp), grind =]
theorem rightShear_snd (G : C) [GrpObj G] : rightShear G ≫ snd G G = snd G G := lift_snd _ _

/-- On `T`-valued points `(x, y)`, `rightShear G` acts as `(x * y, y)`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_rightShear {T G : C} [GrpObj G] (x y : T ⟶ G) :
    lift x y ≫ rightShear G = lift (x * y) y := by
  ext <;> simp [rightShear_def, Hom.mul_def]

/-- The right inverse-shear morphism `(x, y) ↦ (x * y⁻¹, y)` on `G ⊗ G` for a group object `G`. -/
def rightInvShear (G : C) [GrpObj G] : G ⊗ G ⟶ G ⊗ G := lift (fst G G * (snd G G)⁻¹) (snd G G)

/-- Explicit `lift` formula for `CategoryTheory.GrpObj.rightInvShear`. -/
theorem rightInvShear_def (G : C) [GrpObj G] :
    rightInvShear G = lift (fst G G * (snd G G)⁻¹) (snd G G) := by rfl

/-- The first projection after `rightInvShear G` is `fst G G * (snd G G)⁻¹`. -/
@[reassoc (attr := simp), grind =]
theorem rightInvShear_fst (G : C) [GrpObj G] :
    rightInvShear G ≫ fst G G = fst G G * (snd G G)⁻¹ := lift_fst _ _

/-- The second projection after `rightInvShear G` is `snd G G`. -/
@[reassoc (attr := simp), grind =]
theorem rightInvShear_snd (G : C) [GrpObj G] : rightInvShear G ≫ snd G G = snd G G := lift_snd _ _

/-- On `T`-valued points `(x, y)`, `rightInvShear G` acts as `(x * y⁻¹, y)`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_rightInvShear {T G : C} [GrpObj G] (x y : T ⟶ G) :
    lift x y ≫ rightInvShear G = lift (x * y⁻¹) y := by
  ext <;> simp [rightInvShear_def, MonObj.comp_mul, GrpObj.comp_inv]

/-- The right shear automorphism `(x, y) ↦ (x * y, y)` of `G ⊗ G`, with inverse
`rightInvShear G`. -/
def rightShearIso (G : C) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := rightShear G
  inv := rightInvShear G
  hom_inv_id := by ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
  inv_hom_id := by ext <;> simp [MonObj.comp_mul, MonObj.mul_eq_mul]

/-- The forward morphism of `rightShearIso G` is `rightShear G`. -/
@[simp, grind =]
theorem rightShearIso_hom (G : C) [GrpObj G] : (rightShearIso G).hom = rightShear G := by rfl

/-- The inverse morphism of `rightShearIso G` is `rightInvShear G`. -/
@[simp, grind =]
theorem rightShearIso_inv (G : C) [GrpObj G] : (rightShearIso G).inv = rightInvShear G := by rfl

/-- Composing `rightShear G` with `rightInvShear G` is the identity on `G ⊗ G`. -/
@[reassoc (attr := simp), grind =]
theorem rightShear_comp_rightInvShear (G : C) [GrpObj G] :
    rightShear G ≫ rightInvShear G = 𝟙 (G ⊗ G) := (rightShearIso G).hom_inv_id

/-- Composing `rightInvShear G` with `rightShear G` is the identity on `G ⊗ G`. -/
@[reassoc (attr := simp), grind =]
theorem rightInvShear_comp_rightShear (G : C) [GrpObj G] :
    rightInvShear G ≫ rightShear G = 𝟙 (G ⊗ G) := (rightShearIso G).inv_hom_id

/-- `rightShear G` is an isomorphism in `C`. -/
instance instIsIsoRightShear (G : C) [GrpObj G] : IsIso (rightShear G) :=
  (rightShearIso G).isIso_hom

/-- `rightInvShear G` is an isomorphism in `C`. -/
instance instIsIsoRightInvShear (G : C) [GrpObj G] : IsIso (rightInvShear G) :=
  (rightShearIso G).isIso_inv

/-- Every homomorphism of group objects intertwines the right shear morphisms. -/
@[reassoc]
theorem rightShear_comp_tensorHom {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    rightShear G ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ rightShear H := by
  ext <;> simp [IsMonHom.mul_hom]

/-- Every homomorphism of group objects intertwines the right inverse-shear morphisms. -/
@[reassoc]
theorem rightInvShear_comp_tensorHom {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    rightInvShear G ≫ (f ⊗ₘ f) = (f ⊗ₘ f) ≫ rightInvShear H := by
  ext <;> simp [MonObj.mul_comp, MonObj.comp_mul, GrpObj.inv_comp, GrpObj.comp_inv]

/-- The internal right division morphism `(x, y) ↦ x * y⁻¹` on `G ⊗ G`. -/
def rightDiv (G : C) [GrpObj G] : G ⊗ G ⟶ G := fst G G * (snd G G)⁻¹

/-- Explicit projection formula for `CategoryTheory.GrpObj.rightDiv`. -/
theorem rightDiv_def (G : C) [GrpObj G] : rightDiv G = fst G G * (snd G G)⁻¹ := by rfl

/-- On `T`-valued points `(x, y)`, `rightDiv G` evaluates to `x * y⁻¹`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_rightDiv {T G : C} [GrpObj G] (x y : T ⟶ G) :
    lift x y ≫ rightDiv G = x * y⁻¹ := by
  simp [rightDiv_def, MonObj.comp_mul, GrpObj.comp_inv]

/-- Right division equals the first projection after `rightInvShear G`. -/
theorem rightInvShear_fst_eq_rightDiv (G : C) [GrpObj G] :
    rightInvShear G ≫ fst G G = rightDiv G := rightInvShear_fst G

/-- The internal left division morphism `(x, y) ↦ x⁻¹ * y` on `G ⊗ G`. -/
def leftDiv (G : C) [GrpObj G] : G ⊗ G ⟶ G := (fst G G)⁻¹ * snd G G

/-- Explicit projection formula for `CategoryTheory.GrpObj.leftDiv`. -/
theorem leftDiv_def (G : C) [GrpObj G] : leftDiv G = (fst G G)⁻¹ * snd G G := by rfl

/-- On `T`-valued points `(x, y)`, `leftDiv G` evaluates to `x⁻¹ * y`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp_leftDiv {T G : C} [GrpObj G] (x y : T ⟶ G) :
    lift x y ≫ leftDiv G = x⁻¹ * y := by
  simp [leftDiv_def, MonObj.comp_mul, GrpObj.comp_inv]

/-- Left division equals the second projection after `leftInvShear G`. -/
theorem leftInvShear_snd_eq_leftDiv (G : C) [GrpObj G] :
    leftInvShear G ≫ snd G G = leftDiv G := leftInvShear_snd G

/-- Every homomorphism of group objects intertwines `rightDiv`. -/
@[reassoc]
theorem rightDiv_comp {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    rightDiv G ≫ f = (f ⊗ₘ f) ≫ rightDiv H := by
  simp [rightDiv_def, MonObj.mul_comp, MonObj.comp_mul, GrpObj.inv_comp, GrpObj.comp_inv]

/-- Every homomorphism of group objects intertwines `leftDiv`. -/
@[reassoc]
theorem leftDiv_comp {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    leftDiv G ≫ f = (f ⊗ₘ f) ≫ leftDiv H := by
  simp [leftDiv_def, MonObj.mul_comp, MonObj.comp_mul, GrpObj.inv_comp, GrpObj.comp_inv]

/-- Right division vanishes (takes the unit value) along the diagonal `diag G`. -/
@[reassoc (attr := simp), grind =]
theorem diag_comp_rightDiv (G : C) [GrpObj G] : diag G ≫ rightDiv G = toUnit G ≫ η[G] := by
  simp [rightDiv_def, MonObj.comp_mul, GrpObj.comp_inv, ← Hom.one_def]

/-- Left division vanishes (takes the unit value) along the diagonal `diag G`. -/
@[reassoc (attr := simp), grind =]
theorem diag_comp_leftDiv (G : C) [GrpObj G] : diag G ≫ leftDiv G = toUnit G ≫ η[G] := by
  simp [leftDiv_def, MonObj.comp_mul, GrpObj.comp_inv, ← Hom.one_def]

/-- Composing the diagonal `diag G` with `leftInvShear G` gives `lift (𝟙 G) (toUnit G ≫ η[G])`. -/
@[reassoc (attr := simp), grind =]
theorem diag_comp_leftInvShear (G : C) [GrpObj G] :
    diag G ≫ leftInvShear G = lift (𝟙 G) (toUnit G ≫ η[G]) := by
  ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, ← Hom.one_def]

/-- Under `(leftShearIso G).inv`, the diagonal `diag G` maps to `(𝟙 G, toUnit G ≫ η[G])`. -/
@[reassoc]
theorem diag_comp_leftShearIso_inv (G : C) [GrpObj G] :
    diag G ≫ (leftShearIso G).inv = lift (𝟙 G) (toUnit G ≫ η[G]) := by simp

/-- Composing the diagonal `diag G` with `rightInvShear G` gives
`lift (toUnit G ≫ η[G]) (𝟙 G)`. -/
@[reassoc (attr := simp), grind =]
theorem diag_comp_rightInvShear (G : C) [GrpObj G] :
    diag G ≫ rightInvShear G = lift (toUnit G ≫ η[G]) (𝟙 G) := by
  ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv, ← Hom.one_def]

/-- Under `(rightShearIso G).inv`, the diagonal `diag G` maps to `(toUnit G ≫ η[G], 𝟙 G)`. -/
@[reassoc]
theorem diag_comp_rightShearIso_inv (G : C) [GrpObj G] :
    diag G ≫ (rightShearIso G).inv = lift (toUnit G ≫ η[G]) (𝟙 G) := by simp

/-- The diagonal `diag G : G ⟶ G ⊗ G` is the pullback of `η[G] : 𝟙_ C ⟶ G` along `rightDiv G`. -/
theorem isPullback_diag_rightDiv (G : C) [GrpObj G] :
    IsPullback (diag G) (toUnit G) (rightDiv G) η[G] := by
  refine IsPullback.of_isLimit' ⟨diag_comp_rightDiv G⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ snd G G)
    (fun s ↦ ?_) (fun s ↦ toUnit_unique _ _)
    (fun s m hm₁ _ ↦ by simpa using congrArg (· ≫ snd G G) hm₁)
  have hs : (s.fst ≫ fst G G) * (s.fst ≫ snd G G)⁻¹ = 1 := by
    simpa [rightDiv_def, MonObj.comp_mul, GrpObj.comp_inv,
      toUnit_unique s.snd (toUnit s.pt), ← Hom.one_def] using s.condition
  have heq : s.fst ≫ fst G G = s.fst ≫ snd G G := mul_inv_eq_one.mp hs
  ext <;> simp [heq]

/-- The diagonal `diag G : G ⟶ G ⊗ G` is the pullback of `η[G] : 𝟙_ C ⟶ G` along `leftDiv G`. -/
theorem isPullback_diag_leftDiv (G : C) [GrpObj G] :
    IsPullback (diag G) (toUnit G) (leftDiv G) η[G] := by
  refine IsPullback.of_isLimit' ⟨diag_comp_leftDiv G⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst G G)
    (fun s ↦ ?_) (fun s ↦ toUnit_unique _ _)
    (fun s m hm₁ _ ↦ by simpa using congrArg (· ≫ fst G G) hm₁)
  have hs : (s.fst ≫ fst G G)⁻¹ * (s.fst ≫ snd G G) = 1 := by
    simpa [leftDiv_def, MonObj.comp_mul, GrpObj.comp_inv,
      toUnit_unique s.snd (toUnit s.pt), ← Hom.one_def] using s.condition
  have heq : s.fst ≫ fst G G = s.fst ≫ snd G G := inv_mul_eq_one.mp hs
  ext <;> simp [heq]

/-- For morphisms `u, v : X ⟶ G` into a group object `G`, a morphism `h : T ⟶ X` equalizes `u`
and `v` if and only if `h ≫ lift u v ≫ rightDiv G` equals the constant unit morphism
`toUnit T ≫ η[G]`. -/
theorem comp_eq_iff_comp_rightDiv_eq_one {T X G : C} [GrpObj G] (u v : X ⟶ G) (h : T ⟶ X) :
    h ≫ u = h ≫ v ↔ h ≫ lift u v ≫ rightDiv G = toUnit T ≫ η[G] := by
  simp [MonObj.comp_mul, GrpObj.comp_inv, ← Hom.one_def, mul_inv_eq_one]

/-- Any pullback of the unit `η[G] : 𝟙_ C ⟶ G` along `lift u v ≫ rightDiv G : X ⟶ G` forms an
equalizer fork of `u, v : X ⟶ G`. -/
noncomputable def isLimitForkOfIsPullbackRightDiv {E X G : C} [GrpObj G]
    {u v : X ⟶ G} {i : E ⟶ X} (hp : IsPullback i (toUnit E) (lift u v ≫ rightDiv G) η[G]) :
    IsLimit (Fork.ofι i ((comp_eq_iff_comp_rightDiv_eq_one u v i).mpr hp.w)) :=
  Fork.IsLimit.mk _
    (fun s ↦ hp.lift s.ι (toUnit s.pt)
      ((comp_eq_iff_comp_rightDiv_eq_one u v s.ι).mp s.condition))
    (fun s ↦ hp.lift_fst _ _ _)
    (fun s m hm ↦ hp.hom_ext (by simpa [hp.lift_fst] using hm) (toUnit_unique _ _))

end CategoryTheory.GrpObj

namespace TauCeti.GroupScheme

open PaperLib.CategoryTheory.CartesianMonoidalCategory

universe u

section SeparatedUnit

/-! ### Identity-section immersions and separatedness criterion for group schemes -/

variable {S : Scheme.{u}}

/-- In `Over S`, the underlying scheme morphism of
`PaperLib.CategoryTheory.CartesianMonoidalCategory.diag X` is the relative diagonal
`pullback.diagonal X.hom`. -/
theorem diag_left_eq_diagonal (X : Over S) : (diag X).left = pullback.diagonal X.hom := by
  apply pullback.hom_ext <;> simp [diag_def]

/-- The identity section `η[G].left` of an `S`-monoid scheme `G` is a split monomorphism with
retraction `G.hom`. -/
instance instIsSplitMonoUnitLeft (G : Over S) [MonObj G] : IsSplitMono η[G].left :=
  IsSplitMono.mk' { retraction := G.hom, id := (Over.w η[G]).trans Over.tensorUnit_hom }

/-- The identity section `η[G].left` of an `S`-monoid scheme `G` is a monomorphism of schemes. -/
instance instMonoUnitLeft (G : Over S) [MonObj G] : Mono η[G].left := inferInstance

/-- The identity section `η[G].left` of an `S`-monoid scheme `G` is always a locally closed
immersion (`IsImmersion`). -/
instance instIsImmersionUnitLeft (G : Over S) [MonObj G] : IsImmersion η[G].left := by
  have : IsImmersion (η[G].left ≫ G.hom) := by
    rw [Over.w η[G], Over.tensorUnit_hom]; exact inferInstanceAs (IsImmersion (𝟙 S))
  exact IsImmersion.of_comp η[G].left G.hom

/-- The identity section `η[G].left` of an `S`-monoid scheme `G` is always locally of finite
type. -/
instance instLocallyOfFiniteTypeUnitLeft (G : Over S) [MonObj G] :
    LocallyOfFiniteType η[G].left := inferInstance

/-- The identity section `η[G].left` of an `S`-monoid scheme `G` is always unramified. -/
instance instUnramifiedUnitLeft (G : Over S) [MonObj G] :
    TauCeti.AlgebraicGeometry.Unramified η[G].left := inferInstance

/-- When `G.hom` is quasi-separated, the identity section `η[G].left` is quasi-compact. -/
theorem quasiCompact_unit_left (G : Over S) [MonObj G] [QuasiSeparated G.hom] :
    QuasiCompact η[G].left := by
  have : QuasiCompact (η[G].left ≫ G.hom) := by
    rw [Over.w η[G], Over.tensorUnit_hom]; exact inferInstanceAs (QuasiCompact (𝟙 S))
  exact QuasiCompact.of_comp η[G].left G.hom

/-- On underlying schemes, the relative diagonal `pullback.diagonal G.hom` of an `S`-group scheme
is the pullback of the identity section `η[G].left` along `(GrpObj.rightDiv G).left`. -/
theorem isPullback_diagonal_rightDiv_left (G : Over S) [GrpObj G] :
    IsPullback (pullback.diagonal G.hom) G.hom (GrpObj.rightDiv G).left η[G].left := by
  simpa [diag_left_eq_diagonal] using (GrpObj.isPullback_diag_rightDiv G).map (Over.forget S)

/-- On underlying schemes, the relative diagonal `pullback.diagonal G.hom` of an `S`-group scheme
is the pullback of the identity section `η[G].left` along `(GrpObj.leftDiv G).left`. -/
theorem isPullback_diagonal_leftDiv_left (G : Over S) [GrpObj G] :
    IsPullback (pullback.diagonal G.hom) G.hom (GrpObj.leftDiv G).left η[G].left := by
  simpa [diag_left_eq_diagonal] using (GrpObj.isPullback_diag_leftDiv G).map (Over.forget S)

/-- **Separatedness criterion for group schemes.** For any group scheme `G` over `S`, the
following three conditions are equivalent:
1. the structural morphism `G.hom : G.left ⟶ S` is separated;
2. the relative diagonal `pullback.diagonal G.hom` is a closed immersion;
3. the identity section `η[G].left` is a closed immersion. -/
theorem isSeparated_tfae (G : Over S) [GrpObj G] :
    List.TFAE [IsSeparated G.hom, IsClosedImmersion (pullback.diagonal G.hom),
      IsClosedImmersion η[G].left] := by
  tfae_have 1 ↔ 2 := isSeparated_iff G.hom
  tfae_have 1 → 3 := fun _ ↦ by
    have : IsClosedImmersion (η[G].left ≫ G.hom) := by
      rw [Over.w η[G], Over.tensorUnit_hom]; exact inferInstanceAs (IsClosedImmersion (𝟙 S))
    exact IsClosedImmersion.of_comp η[G].left G.hom
  tfae_have 3 → 2 := fun _ ↦
    MorphismProperty.of_isPullback (isPullback_diagonal_rightDiv_left G).flip inferInstance
  tfae_finish

/-- For a group scheme `G` over `S`, the relative diagonal `pullback.diagonal G.hom` is a closed
immersion if and only if the identity section `η[G].left` is a closed immersion. -/
theorem isClosedImmersion_diagonal_iff_isClosedImmersion_unit (G : Over S) [GrpObj G] :
    IsClosedImmersion (pullback.diagonal G.hom) ↔ IsClosedImmersion η[G].left :=
  (isSeparated_tfae G).out 2 3

/-- The identity section `η[G].left` of a separated `S`-group scheme `G` is a closed immersion. -/
theorem isClosedImmersion_unit_of_isSeparated (G : Over S) [GrpObj G] [IsSeparated G.hom] :
    IsClosedImmersion η[G].left :=
  (PaperLib.AlgebraicGeometry.isSeparated_iff_isClosedImmersion_one G).mp inferInstance

/-- Typeclass instance supplying `IsClosedImmersion η[G].left` from `[IsSeparated G.hom]`. -/
instance instIsClosedImmersionUnitLeftOfIsSeparated (G : Over S) [GrpObj G] [IsSeparated G.hom] :
    IsClosedImmersion η[G].left := isClosedImmersion_unit_of_isSeparated G

/-- Bundled `Grp (Over S)` form of `isSeparated_tfae`. -/
theorem isSeparated_grp_tfae (G : Grp (Over S)) :
    List.TFAE [IsSeparated G.X.hom, IsClosedImmersion (pullback.diagonal G.X.hom),
      IsClosedImmersion η[G.X].left] := isSeparated_tfae G.X

/-- Over a base scheme `S` with at most one point (`[Subsingleton S]`), the identity section of
every `S`-monoid scheme `G` is a closed immersion. -/
theorem isClosedImmersion_unit_of_subsingleton [Subsingleton S] (G : Over S) [MonObj G] :
    IsClosedImmersion η[G].left := by
  have : Subsingleton (𝟙_ (Over S)).left := by rw [Over.tensorUnit_left]; infer_instance
  exact isClosedImmersion_of_comp_eq_id G.hom η[G].left ((Over.w η[G]).trans Over.tensorUnit_hom)

/-- Over a base scheme `S` with at most one point (`[Subsingleton S]`), every `S`-group scheme `G`
is separated (with no affineness or finite-type assumption). -/
theorem isSeparated_of_subsingleton [Subsingleton S] (G : Over S) [GrpObj G] :
    IsSeparated G.hom :=
  (PaperLib.AlgebraicGeometry.isSeparated_iff_isClosedImmersion_one G).mpr
    (isClosedImmersion_unit_of_subsingleton G)

/-- Over `Spec (.of K)` for any field `K`, the identity section of every group scheme `G` is a
closed immersion. -/
theorem isClosedImmersion_unit_spec_field {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] : IsClosedImmersion η[G].left :=
  isClosedImmersion_unit_of_subsingleton G

/-- Over `Spec (.of K)` for any field `K`, every group scheme `G` is separated (with no affineness
or finite-type assumption). -/
theorem isSeparated_spec_field {K : Type u} [Field K] (G : Over (Spec (.of K))) [GrpObj G] :
    IsSeparated G.hom := isSeparated_of_subsingleton G

/-- If the structural morphism `G.hom` of an `S`-monoid scheme is affine, then its identity section
`η[G].left` is a closed immersion. -/
theorem isClosedImmersion_unit_of_isAffineHom (G : Over S) [MonObj G] [IsAffineHom G.hom] :
    IsClosedImmersion η[G].left := by
  have : IsClosedImmersion (η[G].left ≫ G.hom) := by
    rw [Over.w η[G], Over.tensorUnit_hom]; exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  exact IsClosedImmersion.of_comp η[G].left G.hom

/-- If the structural morphism `G.X.hom` of `G : Grp (Over S)` is affine, then `G.X.hom` is
separated and `η[G.X].left` is a closed immersion. -/
theorem isSeparated_and_isClosedImmersion_unit_of_isAffineHom (G : Grp (Over S))
    [IsAffineHom G.X.hom] : IsSeparated G.X.hom ∧ IsClosedImmersion η[G.X].left :=
  ⟨inferInstance, isClosedImmersion_unit_of_isAffineHom G.X⟩

end SeparatedUnit

section UnramifiedKernel

/-! ### Kernel-pair isomorphism and unconditional unramified homogeneity -/

variable {S : Scheme.{u}}

/-- For any homomorphism `f : G ⟶ H` in `Grp (Over S)`, the underlying fiber product
`((kernel f).X ⊗ G.X).left = pullback (kernel f).X.hom G.X.hom` forms a cartesian kernel-pair
square for `f.hom.hom.left` via `(k, g) ↦ ι_K(k) * g` and the second projection. -/
theorem isPullback_kernelPair_left {G H : Grp (Over S)} (f : G ⟶ H) :
    IsPullback ((fst (kernel f).X G.X ≫ (kernel.ι f).hom.hom) * snd (kernel f).X G.X).left
      (pullback.snd (kernel f).X.hom G.X.hom) f.hom.hom.left f.hom.hom.left := by
  simpa [Over.snd_left] using
    (TauCeti.isPullback_mul_of_isPullback_one f.hom.hom (kernel.ι f).hom.hom
      (isPullback_kernel_hom f)).map (Over.forget S)

/-- Canonical isomorphism `((kernel f).X ⊗ G.X).left ≅ pullback f.hom.hom.left f.hom.hom.left`
between `K ×_S G` and the kernel pair `G ×_H G` of `f : G ⟶ H` in `Grp (Over S)`. -/
noncomputable def kernelPairIso {G H : Grp (Over S)} (f : G ⟶ H) :
    ((kernel f).X ⊗ G.X).left ≅ pullback f.hom.hom.left f.hom.hom.left :=
  (isPullback_kernelPair_left f).isoPullback

/-- Explicit `isoPullback` formula for `TauCeti.GroupScheme.kernelPairIso`. -/
theorem kernelPairIso_def {G H : Grp (Over S)} (f : G ⟶ H) :
    kernelPairIso f = (isPullback_kernelPair_left f).isoPullback := by rfl

/-- The first projection of `(kernelPairIso f).hom` is `(k, g) ↦ ι_K(k) * g`. -/
@[reassoc (attr := simp), grind =]
theorem kernelPairIso_hom_fst {G H : Grp (Over S)} (f : G ⟶ H) :
    (kernelPairIso f).hom ≫ pullback.fst f.hom.hom.left f.hom.hom.left =
      ((fst (kernel f).X G.X ≫ (kernel.ι f).hom.hom) * snd (kernel f).X G.X).left :=
  (isPullback_kernelPair_left f).isoPullback_hom_fst

/-- The second projection of `(kernelPairIso f).hom` is `pullback.snd (kernel f).X.hom G.X.hom`. -/
@[reassoc (attr := simp), grind =]
theorem kernelPairIso_hom_snd {G H : Grp (Over S)} (f : G ⟶ H) :
    (kernelPairIso f).hom ≫ pullback.snd f.hom.hom.left f.hom.hom.left =
      pullback.snd (kernel f).X.hom G.X.hom :=
  (isPullback_kernelPair_left f).isoPullback_hom_snd

/-- The second projection of `(kernelPairIso f).inv` is
`pullback.snd f.hom.hom.left f.hom.hom.left`. -/
@[reassoc (attr := simp), grind =]
theorem kernelPairIso_inv_snd {G H : Grp (Over S)} (f : G ⟶ H) :
    (kernelPairIso f).inv ≫ pullback.snd (kernel f).X.hom G.X.hom =
      pullback.snd f.hom.hom.left f.hom.hom.left := by
  rw [Iso.inv_comp_eq, kernelPairIso_hom_snd]

/-- The unit-kernel section `(e_K ∘ π_G, id_G) : G.X ⟶ (kernel f).X ⊗ G.X` in `Over S`. -/
noncomputable def unitKernelSection {G H : Grp (Over S)} (f : G ⟶ H) : G.X ⟶ (kernel f).X ⊗ G.X :=
  lift (toUnit G.X ≫ η[(kernel f).X]) (𝟙 G.X)

/-- Explicit `lift` formula for `TauCeti.GroupScheme.unitKernelSection`. -/
theorem unitKernelSection_def {G H : Grp (Over S)} (f : G ⟶ H) :
    unitKernelSection f = lift (toUnit G.X ≫ η[(kernel f).X]) (𝟙 G.X) := by rfl

/-- The first projection after `unitKernelSection f` is `toUnit G.X ≫ η[(kernel f).X]`. -/
@[reassoc (attr := simp), grind =]
theorem unitKernelSection_fst {G H : Grp (Over S)} (f : G ⟶ H) :
    unitKernelSection f ≫ fst (kernel f).X G.X = toUnit G.X ≫ η[(kernel f).X] := lift_fst _ _

/-- The second projection after `unitKernelSection f` is `𝟙 G.X`. -/
@[reassoc (attr := simp), grind =]
theorem unitKernelSection_snd {G H : Grp (Over S)} (f : G ⟶ H) :
    unitKernelSection f ≫ snd (kernel f).X G.X = 𝟙 G.X := lift_snd _ _

/-- Under `kernelPairIso f`, the unit-kernel section `(unitKernelSection f).left` corresponds to
the relative diagonal `pullback.diagonal f.hom.hom.left`. -/
@[reassoc (attr := simp)]
theorem unitKernelSection_left_comp_kernelPairIso_hom {G H : Grp (Over S)} (f : G ⟶ H) :
    (unitKernelSection f).left ≫ (kernelPairIso f).hom = pullback.diagonal f.hom.hom.left := by
  apply pullback.hom_ext
  · rw [Category.assoc, kernelPairIso_hom_fst, pullback.diagonal_fst, ← Over.comp_left]
    have hmul :
        unitKernelSection f ≫ ((fst (kernel f).X G.X ≫ (kernel.ι f).hom.hom) *
          snd (kernel f).X G.X) = 𝟙 G.X := by
      simp [MonObj.comp_mul, ← Hom.one_def]
    rw [hmul, Over.id_left]
  · rw [Category.assoc, kernelPairIso_hom_snd, pullback.diagonal_snd, ← Over.snd_left,
      ← Over.comp_left]
    simp

/-- On underlying schemes, `(unitKernelSection f).left` is the base change of the kernel identity
section `η[(kernel f).X].left` along `G.X.hom`. -/
theorem isPullback_unitKernelSection_left {G H : Grp (Over S)} (f : G ⟶ H) :
    IsPullback (unitKernelSection f).left G.X.hom
      (pullback.fst (kernel f).X.hom G.X.hom) η[(kernel f).X].left := by
  refine IsPullback.of_isLimit' ⟨by rw [← Over.fst_left, ← Over.comp_left]; simp⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ pullback.snd (kernel f).X.hom G.X.hom)
    (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm₁ _ ↦ by
      simpa [unitKernelSection_def] using
        congrArg (· ≫ pullback.snd (kernel f).X.hom G.X.hom) hm₁)
  · have hs2 : (s.fst ≫ pullback.snd (kernel f).X.hom G.X.hom) ≫ G.X.hom = s.snd := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, s.condition,
        Category.assoc, Over.w η[(kernel f).X], Over.tensorUnit_hom, Category.comp_id]
    apply pullback.hom_ext
    · simp [unitKernelSection_def, reassoc_of% hs2, s.condition]
    · simp [unitKernelSection_def]
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, s.condition,
      Category.assoc, Over.w η[(kernel f).X], Over.tensorUnit_hom, Category.comp_id]

/-- The kernel of a group-scheme homomorphism locally of finite type is locally of finite type over
the base. -/
instance locallyOfFiniteType_kernel_hom {G H : Grp (Over S)} (f : G ⟶ H)
    [LocallyOfFiniteType f.hom.hom.left] : LocallyOfFiniteType (kernel f).X.hom :=
  MorphismProperty.of_isPullback (isPullback_kernel_left f) ‹_›

/-- **Unramified homogeneity for group-scheme homomorphisms.** For any homomorphism `f : G ⟶ H` in
`Grp (Over S)` whose underlying morphism `f.hom.hom.left` is locally of finite type (with no
flatness, surjectivity, or quasi-compactness assumption), the following five conditions are
equivalent:
1. `f.hom.hom.left` is unramified;
2. `f.hom.hom.left` is formally unramified;
3. `(kernel f).X.hom` is unramified;
4. `(kernel f).X.hom` is formally unramified;
5. the kernel identity section `η[(kernel f).X].left` is an open immersion. -/
theorem unramified_tfae {G H : Grp (Over S)} (f : G ⟶ H) [LocallyOfFiniteType f.hom.hom.left] :
    List.TFAE [TauCeti.AlgebraicGeometry.Unramified f.hom.hom.left,
      FormallyUnramified f.hom.hom.left, TauCeti.AlgebraicGeometry.Unramified (kernel f).X.hom,
      FormallyUnramified (kernel f).X.hom, IsOpenImmersion η[(kernel f).X].left] := by
  tfae_have 1 ↔ 2 := by
    rw [TauCeti.AlgebraicGeometry.unramified_iff]; exact and_iff_right inferInstance
  tfae_have 3 ↔ 4 := by
    rw [TauCeti.AlgebraicGeometry.unramified_iff]; exact and_iff_right inferInstance
  tfae_have 1 → 3 := fun h ↦
    MorphismProperty.of_isPullback (P := @TauCeti.AlgebraicGeometry.Unramified)
      (isPullback_kernel_left f) h
  tfae_have 3 → 5 := fun _ ↦ by
    have hid : IsOpenImmersion (η[(kernel f).X].left ≫ (kernel f).X.hom) := by
      rw [Over.w η[(kernel f).X], Over.tensorUnit_hom]
      exact inferInstanceAs (IsOpenImmersion (𝟙 S))
    exact MorphismProperty.of_postcomp @IsOpenImmersion
      (W' := @TauCeti.AlgebraicGeometry.Unramified) η[(kernel f).X].left (kernel f).X.hom
      inferInstance hid
  tfae_have 5 → 2 := fun _ ↦ by
    have hsec : IsOpenImmersion (unitKernelSection f).left :=
      MorphismProperty.of_isPullback (isPullback_unitKernelSection_left f).flip inferInstance
    have _ : IsOpenImmersion (pullback.diagonal f.hom.hom.left) := by
      rw [← unitKernelSection_left_comp_kernelPairIso_hom f,
        MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)]
      exact hsec
    infer_instance
  tfae_finish

/-- A homomorphism `f : G ⟶ H` locally of finite type in `Grp (Over S)` is unramified if and only
if its kernel `(kernel f).X.hom` is unramified over `S`. -/
theorem unramified_iff_unramified_kernel {G H : Grp (Over S)} (f : G ⟶ H)
    [LocallyOfFiniteType f.hom.hom.left] :
    TauCeti.AlgebraicGeometry.Unramified f.hom.hom.left ↔
      TauCeti.AlgebraicGeometry.Unramified (kernel f).X.hom :=
  (unramified_tfae f).out 1 3

/-- A homomorphism `f : G ⟶ H` locally of finite type in `Grp (Over S)` is unramified if and only
if the identity section `η[(kernel f).X].left` of its kernel is an open immersion. -/
theorem unramified_iff_isOpenImmersion_kernel_unit {G H : Grp (Over S)} (f : G ⟶ H)
    [LocallyOfFiniteType f.hom.hom.left] :
    TauCeti.AlgebraicGeometry.Unramified f.hom.hom.left ↔ IsOpenImmersion η[(kernel f).X].left :=
  (unramified_tfae f).out 1 5

/-- A homomorphism `f : G ⟶ H` locally of finite type in `Grp (Over S)` is formally unramified if
and only if `(kernel f).X.hom` is formally unramified. -/
theorem formallyUnramified_iff_formallyUnramified_kernel {G H : Grp (Over S)} (f : G ⟶ H)
    [LocallyOfFiniteType f.hom.hom.left] :
    FormallyUnramified f.hom.hom.left ↔ FormallyUnramified (kernel f).X.hom :=
  (unramified_tfae f).out 2 4

/-- A homomorphism `f : G ⟶ H` locally of finite type in `Grp (Over S)` is formally unramified if
and only if the identity section `η[(kernel f).X].left` of its kernel is an open immersion. -/
theorem formallyUnramified_iff_isOpenImmersion_kernel_unit {G H : Grp (Over S)} (f : G ⟶ H)
    [LocallyOfFiniteType f.hom.hom.left] :
    FormallyUnramified f.hom.hom.left ↔ IsOpenImmersion η[(kernel f).X].left :=
  (unramified_tfae f).out 2 5

/-- For a group scheme `G` over `S` locally of finite type, unramifiedness of `G.hom`, formal
unramifiedness of `G.hom`, and openness of the identity section `η[G].left` are equivalent. -/
theorem unramified_hom_tfae (G : Over S) [GrpObj G] [LocallyOfFiniteType G.hom] :
    List.TFAE [TauCeti.AlgebraicGeometry.Unramified G.hom, FormallyUnramified G.hom,
      IsOpenImmersion η[G].left] := by
  let f : Grp.mk G ⟶ Grp.trivial (Over S) := 0
  have hf : f.hom.hom.left = G.hom := by
    change (toUnit G ≫ η[(Grp.trivial (Over S)).X]).left = G.hom
    rw [Over.comp_left, Over.toUnit_left]; exact Category.comp_id G.hom
  have : LocallyOfFiniteType f.hom.hom.left := by rwa [hf]
  have hker_iso : IsIso (kernel.ι f) :=
    ⟨kernel.lift f (𝟙 (Grp.mk G)) (Subsingleton.elim _ _),
      (cancel_mono (kernel.ι f)).mp (by simp), by simp⟩
  have _ : IsIso (kernel.ι f).hom.hom.left := inferInstance
  have hunit : η[(kernel f).X].left ≫ (kernel.ι f).hom.hom.left = η[G].left := by
    rw [← Over.comp_left, IsMonHom.one_hom]
  have hopen_iff : IsOpenImmersion η[(kernel f).X].left ↔ IsOpenImmersion η[G].left := by
    rw [← hunit, MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)]
  tfae_have 1 ↔ 2 := by
    rw [TauCeti.AlgebraicGeometry.unramified_iff]; exact and_iff_right inferInstance
  tfae_have 1 ↔ 3 := by
    rw [← hf, ← hopen_iff]; exact unramified_iff_isOpenImmersion_kernel_unit f
  tfae_finish

/-- A group scheme `G` locally of finite type over `S` is formally unramified over `S` if and only
if its identity section `η[G].left` is an open immersion. -/
theorem formallyUnramified_hom_iff_isOpenImmersion_unit (G : Over S) [GrpObj G]
    [LocallyOfFiniteType G.hom] :
    FormallyUnramified G.hom ↔ IsOpenImmersion η[G].left := (unramified_hom_tfae G).out 2 3

/-- A flat, locally finitely presented group scheme `G` over `S` is étale over `S` if and only if
its identity section `η[G].left` is an open immersion. -/
theorem etale_hom_iff_isOpenImmersion_unit (G : Over S) [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    Etale G.hom ↔ IsOpenImmersion η[G].left := by
  rw [Etale.iff_flat_and_formallyUnramified,
    and_iff_right (inferInstance : Flat G.hom),
    and_iff_left (inferInstance : LocallyOfFinitePresentation G.hom),
    formallyUnramified_hom_iff_isOpenImmersion_unit G]

/-- Bundled `Grp (Over S)` form of `etale_hom_iff_isOpenImmersion_unit`. -/
theorem etale_grp_iff_isOpenImmersion_unit (G : Grp (Over S)) [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] : Etale G.X.hom ↔ IsOpenImmersion η[G.X].left :=
  etale_hom_iff_isOpenImmersion_unit G.X

end UnramifiedKernel

section Witnesses

/-! ### Roots-of-unity separation witnesses over `ℚ` and `ZMod 2` -/

private lemma rootsOfUnity_groupScheme_eq (R : Type u) [CommRing R] (n : ℕ) :
    RootsOfUnityGroup.groupScheme R n =
      DiagonalizableGroup.groupScheme R (RootsOfUnityGroup.characterGroup n) := rfl

private lemma card_ulift_multiplicative_zmod (n : ℕ) :
    Nat.card (ULift.{u} (Multiplicative (ZMod n))) = n :=
  (Nat.card_congr Equiv.ulift).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n))

/-- For every commutative ring `R` and `n : ℕ`, `RootsOfUnityGroup.groupScheme R n` is separated
over `Spec (.of R)`. -/
theorem isSeparated_rootsOfUnity_hom (R : Type u) [CommRing R] (n : ℕ) :
    IsSeparated (RootsOfUnityGroup.groupScheme R n).X.hom := by
  have : IsAffineHom (RootsOfUnityGroup.groupScheme R n).X.hom :=
    isAffineHom_of_isAffine (RootsOfUnityGroup.groupScheme R n).X.hom
  exact (isSeparated_and_isClosedImmersion_unit_of_isAffineHom
    (RootsOfUnityGroup.groupScheme R n)).1

/-- For every commutative ring `R` and `n : ℕ`, the identity section of
`RootsOfUnityGroup.groupScheme R n` is a closed immersion. -/
theorem isClosedImmersion_unit_rootsOfUnity (R : Type u) [CommRing R] (n : ℕ) :
    IsClosedImmersion η[(RootsOfUnityGroup.groupScheme R n).X].left := by
  have := isSeparated_rootsOfUnity_hom R n
  exact isClosedImmersion_unit_of_isSeparated (RootsOfUnityGroup.groupScheme R n).X

/-- For every commutative ring `R` and nonzero `n : ℕ`, `(RootsOfUnityGroup.groupScheme R n).X.hom`
is finite. -/
theorem isFinite_rootsOfUnity_hom (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    IsFinite (RootsOfUnityGroup.groupScheme R n).X.hom := by
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_def,
    ← moduleFinite_iff_isFinite_hopfSpec]
  change Module.Finite R (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n))))
  infer_instance

/-- For every commutative ring `R` and `n : ℕ`, `(RootsOfUnityGroup.groupScheme R n).X.hom` is
flat. -/
theorem flat_rootsOfUnity_hom (R : Type u) [CommRing R] (n : ℕ) :
    Flat (RootsOfUnityGroup.groupScheme R n).X.hom := by
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_def,
    ← moduleFlat_iff_flat_hopfSpec]
  change Module.Flat R (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n))))
  infer_instance

/-- For every commutative ring `R` and nonzero `n : ℕ`, `(RootsOfUnityGroup.groupScheme R n).X.hom`
is locally of finite presentation. -/
theorem locallyOfFinitePresentation_rootsOfUnity_hom (R : Type u) [CommRing R]
    (n : ℕ) [NeZero n] :
    LocallyOfFinitePresentation (RootsOfUnityGroup.groupScheme R n).X.hom := by
  have : Module.Finite R
      (DiagonalizableGroup.coordinateRing R (RootsOfUnityGroup.characterGroup.{u} n)).obj := by
    change Module.Finite R (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n)))); infer_instance
  have hp : Module.Projective R
      (DiagonalizableGroup.coordinateRing R (RootsOfUnityGroup.characterGroup.{u} n)).obj := by
    change Module.Projective R (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n))))
    infer_instance
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_def]
  exact ((moduleProjective_iff_flat_and_locallyOfFinitePresentation_hopfSpec R
    (DiagonalizableGroup.coordinateRing R (RootsOfUnityGroup.characterGroup.{u} n)).obj).mp hp).2

/-- Over any nontrivial commutative ring `R` and nonzero `n : ℕ`, the structural morphism of
`RootsOfUnityGroup.groupScheme R n` has local rank `n` at every prime of `Spec (.of R)`. -/
theorem finrank_rootsOfUnity_hom (R : Type u) [CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] (x : PrimeSpectrum R) :
    (RootsOfUnityGroup.groupScheme R n).X.hom.finrank x = n := by
  have : Module.Finite R
      (DiagonalizableGroup.coordinateRing R (RootsOfUnityGroup.characterGroup.{u} n)).obj := by
    change Module.Finite R (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n)))); infer_instance
  have : Module.Flat R
      (DiagonalizableGroup.coordinateRing R (RootsOfUnityGroup.characterGroup.{u} n)).obj := by
    change Module.Flat R (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n)))); infer_instance
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_def, finrank_hopfSpec]
  change Module.rankAtStalk (R := R) (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n)))) x = n
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank R (MonoidAlgebra R (ULift.{u} (Multiplicative (ZMod n)))) = n
  rw [Module.finrank_eq_nat_card_basis
    (MonoidAlgebra.basis (ULift.{u} (Multiplicative (ZMod n))) R)]
  exact card_ulift_multiplicative_zmod n

private def signCharULiftZMod2 : RootsOfUnityGroup.characterGroup.{0} 2 →* ℚˣ where
  toFun g := (-1 : ℚˣ) ^ g.down.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change (-1 : ℚˣ) ^ (x * y).toAdd.val = (-1 : ℚˣ) ^ x.toAdd.val * (-1 : ℚˣ) ^ y.toAdd.val
    rw [toAdd_mul, ZMod.val_add]
    have hmod := Nat.div_add_mod (x.toAdd.val + y.toAdd.val) 2
    have hsq : (-1 : ℚˣ) ^ 2 = 1 := by ext; norm_num
    calc (-1 : ℚˣ) ^ ((x.toAdd.val + y.toAdd.val) % 2)
      _ = ((-1 : ℚˣ) ^ 2) ^ ((x.toAdd.val + y.toAdd.val) / 2) *
          (-1 : ℚˣ) ^ ((x.toAdd.val + y.toAdd.val) % 2) := by rw [hsq, one_pow, _root_.one_mul]
      _ = (-1 : ℚˣ) ^ x.toAdd.val * (-1 : ℚˣ) ^ y.toAdd.val := by
        rw [← pow_mul, ← pow_add, hmod, pow_add]

/-- Over `ℚ`, the underlying scheme of `μ₂ = RootsOfUnityGroup.groupScheme ℚ 2` has at least two
distinct points (`Nontrivial`). -/
instance instNontrivialRootsOfUnityTwoRat :
    Nontrivial (RootsOfUnityGroup.groupScheme ℚ 2).X.left := by
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_X_left]
  obtain ⟨pt0⟩ : Nonempty (Spec (.of ℚ)) := inferInstance
  let G := RootsOfUnityGroup.characterGroup.{0} 2
  let φ₁ : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
    MonoidAlgebra.liftNCAlgHom (AlgHom.id ℚ ℚ) 1 (fun _ _ ↦ mul_comm _ _)
  let φ₂ : MonoidAlgebra ℚ G →ₐ[ℚ] ℚ :=
    MonoidAlgebra.liftNCAlgHom (AlgHom.id ℚ ℚ)
      ((Units.coeHom ℚ).comp signCharULiftZMod2) (fun _ _ ↦ mul_comm _ _)
  let x₁ : Spec (.of (MonoidAlgebra ℚ G)) := Spec.map (CommRingCat.ofHom φ₁.toRingHom) pt0
  let x₂ : Spec (.of (MonoidAlgebra ℚ G)) := Spec.map (CommRingCat.ofHom φ₂.toRingHom) pt0
  refine ⟨⟨x₁, x₂, fun h ↦ ?_⟩⟩
  let u : MonoidAlgebra ℚ G :=
    MonoidAlgebra.single (ULift.up (Multiplicative.ofAdd (1 : ZMod 2))) 1 - 1
  have hp₁ : u ∈ x₁.asIdeal := by
    change φ₁ u ∈ pt0.asIdeal
    have hev : φ₁ u = 0 := by simp [u, φ₁, MonoidAlgebra.liftNCAlgHom]
    rw [hev]; exact pt0.asIdeal.zero_mem
  have hp₂ : u ∉ x₂.asIdeal := by
    change φ₂ u ∉ pt0.asIdeal
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hev : φ₂ u = -2 := by
      simp [u, φ₂, signCharULiftZMod2, MonoidAlgebra.liftNCAlgHom, hv1]; norm_num
    rw [hev]
    exact fun hm ↦ pt0.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hm (IsUnit.mk0 (-2 : ℚ) (by norm_num)))
  exact hp₂ (congrArg PrimeSpectrum.asIdeal h ▸ hp₁)

/-- Over `ℚ`, `μ₂ = RootsOfUnityGroup.groupScheme ℚ 2` is separated over `Spec (.of ℚ)`. -/
theorem isSeparated_rootsOfUnity_two_rat : IsSeparated (RootsOfUnityGroup.groupScheme ℚ 2).X.hom :=
  isSeparated_rootsOfUnity_hom ℚ 2

/-- Over `ℚ`, the identity section of `μ₂` is a closed immersion. -/
theorem isClosedImmersion_unit_rootsOfUnity_two_rat :
    IsClosedImmersion η[(RootsOfUnityGroup.groupScheme ℚ 2).X].left :=
  isClosedImmersion_unit_rootsOfUnity ℚ 2

/-- Over `ℚ`, `μ₂ = RootsOfUnityGroup.groupScheme ℚ 2` is étale over `Spec (.of ℚ)`. -/
theorem etale_rootsOfUnity_two_rat :
    Etale (RootsOfUnityGroup.groupScheme ℚ 2).X.hom := by
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_def,
    morphismProperty_hopfSpec_obj_X_hom_iff ℚ (P := @Etale),
    HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap ℚ (MonoidAlgebra ℚ (ULift.{0} (Multiplicative (ZMod 2))))).Etale
  rw [RingHom.etale_algebraMap]
  refine TauCeti.MonoidAlgebra.etale_of_isUnit_card ℚ (ULift.{0} (Multiplicative (ZMod 2))) ?_
  rw [card_ulift_multiplicative_zmod.{0} 2]
  exact IsUnit.mk0 (2 : ℚ) (by norm_num)

/-- Over `ℚ`, `μ₂ = RootsOfUnityGroup.groupScheme ℚ 2` is unramified over `Spec (.of ℚ)`. -/
theorem unramified_rootsOfUnity_two_rat :
    TauCeti.AlgebraicGeometry.Unramified (RootsOfUnityGroup.groupScheme ℚ 2).X.hom := by
  have := etale_rootsOfUnity_two_rat; infer_instance

/-- Over `ℚ`, the identity section of `μ₂` is an open immersion. -/
theorem isOpenImmersion_unit_rootsOfUnity_two_rat :
    IsOpenImmersion η[(RootsOfUnityGroup.groupScheme ℚ 2).X].left :=
  (PaperLib.AlgebraicGeometry.unramified_iff_isOpenImmersion_one
    (RootsOfUnityGroup.groupScheme ℚ 2).X).mp unramified_rootsOfUnity_two_rat

/-- Over `ZMod 2`, the global sections ring
`Γ((RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.left, ⊤)` is nontrivial. -/
instance instNontrivialGammaRootsOfUnityTwoZMod2 :
    Nontrivial Γ((RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.left, ⊤) := by
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_X_left]
  let A := MonoidAlgebra (ZMod 2) (RootsOfUnityGroup.characterGroup.{0} 2)
  have : Nontrivial A := inferInstance
  exact (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.toEquiv.nontrivial

/-- Over `ZMod 2`, `μ₂` is separated over `Spec (.of (ZMod 2))`. -/
theorem isSeparated_rootsOfUnity_two_zmod2 :
    IsSeparated (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom :=
  isSeparated_rootsOfUnity_hom (ZMod 2) 2

/-- Over `ZMod 2`, the identity section of `μ₂` is a closed immersion. -/
theorem isClosedImmersion_unit_rootsOfUnity_two_zmod2 :
    IsClosedImmersion η[(RootsOfUnityGroup.groupScheme (ZMod 2) 2).X].left :=
  isClosedImmersion_unit_rootsOfUnity (ZMod 2) 2

/-- Over `ZMod 2`, `μ₂` is finite over `Spec (.of (ZMod 2))`. -/
theorem isFinite_rootsOfUnity_two_zmod2 :
    IsFinite (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom :=
  isFinite_rootsOfUnity_hom (ZMod 2) 2

/-- Over `ZMod 2`, `μ₂` is flat over `Spec (.of (ZMod 2))`. -/
theorem flat_rootsOfUnity_two_zmod2 :
    Flat (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom := flat_rootsOfUnity_hom (ZMod 2) 2

/-- Over `ZMod 2`, `μ₂` is locally of finite presentation over `Spec (.of (ZMod 2))`. -/
theorem locallyOfFinitePresentation_rootsOfUnity_two_zmod2 :
    LocallyOfFinitePresentation (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom :=
  locallyOfFinitePresentation_rootsOfUnity_hom (ZMod 2) 2

/-- Over `ZMod 2`, `μ₂` has constant rank `2` over `Spec (.of (ZMod 2))`. -/
theorem finrank_rootsOfUnity_two_zmod2 (x : PrimeSpectrum (ZMod 2)) :
    (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom.finrank x = 2 :=
  finrank_rootsOfUnity_hom (ZMod 2) 2 x

/-- Over `ZMod 2`, the underlying scheme of `μ₂` is not reduced. -/
theorem not_isReduced_rootsOfUnity_two_zmod2 :
    ¬ IsReduced (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.left := by
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_X_left]
  intro _
  let A := MonoidAlgebra (ZMod 2) (ULift.{0} (Multiplicative (ZMod 2)))
  let e := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
  have hring : IsReduced A := isReduced_of_injective e.symm.toRingHom e.symm.injective
  have hg : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) :
      ULift.{0} (Multiplicative (ZMod 2))) ≠ 1 :=
    fun h ↦ one_ne_zero (ofAdd_eq_one.mp (congrArg ULift.down h))
  have hgp : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) :
      ULift.{0} (Multiplicative (ZMod 2))) ^ 2 ^ 1 = 1 := by
    rw [pow_one]; ext1; exact RootsOfUnityGroup.generator_pow_eq_one 2
  exact TauCeti.not_isReduced_monoidAlgebra (R := ZMod 2) 2 hg hgp hring

/-- Over `ZMod 2`, `μ₂` is not étale over `Spec (.of (ZMod 2))`. -/
theorem not_etale_rootsOfUnity_two_zmod2 :
    ¬ Etale (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [rootsOfUnity_groupScheme_eq, DiagonalizableGroup.groupScheme_def,
    morphismProperty_hopfSpec_obj_X_hom_iff (ZMod 2) (P := @Etale),
    HasRingHomProperty.Spec_iff (P := @Etale)]
  change ¬ (algebraMap (ZMod 2)
    (MonoidAlgebra (ZMod 2) (ULift.{0} (Multiplicative (ZMod 2))))).Etale
  rw [RingHom.etale_algebraMap,
    TauCeti.MonoidAlgebra.etale_iff_isUnit_card (ULift.{0} (Multiplicative (ZMod 2))) (ZMod 2),
    card_ulift_multiplicative_zmod.{0} 2, CharP.cast_eq_zero (ZMod 2) 2]
  exact not_isUnit_zero

/-- Over `ZMod 2`, `μ₂` is not formally unramified over `Spec (.of (ZMod 2))`. -/
theorem not_formallyUnramified_rootsOfUnity_two_zmod2 :
    ¬ FormallyUnramified (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom := by
  intro _
  have := flat_rootsOfUnity_two_zmod2
  have := locallyOfFinitePresentation_rootsOfUnity_two_zmod2
  exact not_etale_rootsOfUnity_two_zmod2
    (Etale.of_formallyUnramified_of_flat (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom)

/-- Over `ZMod 2`, `μ₂` is not unramified over `Spec (.of (ZMod 2))`. -/
theorem not_unramified_rootsOfUnity_two_zmod2 :
    ¬ TauCeti.AlgebraicGeometry.Unramified (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X.hom :=
  fun h ↦ not_formallyUnramified_rootsOfUnity_two_zmod2 h.toFormallyUnramified

/-- Over `ZMod 2`, the identity section of `μ₂` is not an open immersion. -/
theorem not_isOpenImmersion_unit_rootsOfUnity_two_zmod2 :
    ¬ IsOpenImmersion η[(RootsOfUnityGroup.groupScheme (ZMod 2) 2).X].left := by
  rw [← formallyUnramified_hom_iff_isOpenImmersion_unit
    (RootsOfUnityGroup.groupScheme (ZMod 2) 2).X]
  exact not_formallyUnramified_rootsOfUnity_two_zmod2

end Witnesses

end TauCeti.GroupScheme
