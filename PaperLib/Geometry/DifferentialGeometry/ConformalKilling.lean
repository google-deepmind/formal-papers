module

public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Conformal Killing Vector Fields, Homotheties, and Bochner's Vanishing Theorem

This module develops conformal Killing vector fields and homothetic vector fields on smooth
Riemannian manifolds directly over `TauCeti.Manifold.IsKillingField`, establishes their real
vector space and Lie algebra closure properties together with the covariant conformal Killing
equations and divergence formulas, exhibits domain-authentic Euclidean witnesses separating
Killing, homothetic, conformal Killing, and general smooth vector fields, bridging directly to
`TauCeti.Manifold.IsKillingField`.

Global homothetic rigidity and Bochner's 1946 vanishing theorem on closed Riemannian manifolds are
developed in `PaperLib.Geometry.DifferentialGeometry.BochnerKilling`.

## Main declarations

- `TauCeti.Manifold.IsConformalKillingFieldWith`, `TauCeti.Manifold.IsConformalKillingField`,
  `TauCeti.Manifold.IsHomotheticFieldWith`, `TauCeti.Manifold.IsHomotheticField`: conformal
  Killing and homothetic fields, bridging to `TauCeti.Manifold.IsKillingField` at `0`.
- `TauCeti.Manifold.IsConformalKillingFieldWith.mlieBracket`,
  `TauCeti.Manifold.IsHomotheticField.isKillingField_mlieBracket`,
  `TauCeti.Manifold.IsKillingField.mlieBracket`: Lie bracket closure and derived-bracket theorem.
- `CovariantDerivative.IsMetricCompatible.isConformalKillingFieldWith_iff`,
  `CovariantDerivative.IsMetricCompatible.isConformalKillingFieldWith_iff_inner_self`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.divergence_eq`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.conformalFactor_unique`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.contMDiff_conformalFactor`,
  `TauCeti.Manifold.isConformalKillingFieldWith_mgradient_iff`: covariant conformal Killing
  equations, divergence `div X = n σ`, uniqueness and smoothness of `σ`, and gradient Hessians.
- `TauCeti.Manifold.isHomotheticFieldWith_euclideanRadial`,
  `TauCeti.Manifold.isConformalKillingFieldWith_kelvin`,
  `TauCeti.Manifold.not_isConformalKillingField_euclideanAnisotropic`: Euclidean witnesses.

## Source correspondence

- `TauCeti.Manifold.IsConformalKillingFieldWith`,
  `TauCeti.Manifold.IsConformalKillingField`, `TauCeti.Manifold.IsHomotheticFieldWith`,
  `TauCeti.Manifold.IsHomotheticField`, `TauCeti.Manifold.IsConformalKillingFieldWith.mlieBracket`,
  `CovariantDerivative.IsMetricCompatible.isConformalKillingFieldWith_iff`
- `TauCeti.Manifold.IsConformalKillingFieldWith`,
  `TauCeti.Manifold.isConformalKillingFieldWith_iff`, `TauCeti.Manifold.IsConformalKillingField`,
  `TauCeti.Manifold.isConformalKillingField_def`, `TauCeti.Manifold.isConformalKillingField_iff`,
  `TauCeti.Manifold.IsHomotheticFieldWith`, `TauCeti.Manifold.isHomotheticFieldWith_def`,
  `TauCeti.Manifold.isHomotheticFieldWith_iff`, `TauCeti.Manifold.IsHomotheticField`,
  `TauCeti.Manifold.isHomotheticField_def`, `TauCeti.Manifold.isHomotheticField_iff`,
  `TauCeti.Manifold.isConformalKillingFieldWith_zero_iff`,
  `TauCeti.Manifold.isHomotheticFieldWith_zero_iff`,
  `TauCeti.Manifold.IsKillingField.isHomotheticField`,
  `TauCeti.Manifold.IsHomotheticField.isConformalKillingField`
-
  `TauCeti.Manifold.isConformalKillingFieldWith_zero_right`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.neg`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.add`, `TauCeti.Manifold.IsKillingField.mlieBracket`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.const_smul`,
  `TauCeti.Manifold.IsHomotheticFieldWith.add`, `TauCeti.Manifold.IsHomotheticFieldWith.const_smul`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.mlieBracket`,
  `TauCeti.Manifold.IsHomotheticField.isKillingField_mlieBracket`,
  `CovariantDerivative.IsMetricCompatible.isConformalKillingFieldWith_iff`,
  `CovariantDerivative.IsMetricCompatible.isConformalKillingFieldWith_iff_inner_self`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.divergence_eq`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.conformalFactor_unique`,
  `TauCeti.Manifold.IsConformalKillingFieldWith.contMDiff_conformalFactor`,
  `TauCeti.Manifold.isConformalKillingFieldWith_mgradient_iff`,
  `TauCeti.Manifold.isHomotheticFieldWith_euclideanRadial`,
  `TauCeti.Manifold.isConformalKillingFieldWith_kelvin`,
  `TauCeti.Manifold.not_isConformalKillingField_euclideanAnisotropic`
-/

public section

open Bundle CovariantDerivative Set VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Conformal and homothetic vector fields -/
section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ σ' : M → ℝ} {c : ℝ} {X : Π x : M, TangentSpace I x}

variable (I σ X) in
/-- A **conformal Killing vector field** with conformal factor `σ : M → ℝ`: a smooth vector field
`X` along which the Lie derivative of the Riemannian metric equals `2 σ g`, that is, `X ⟪Y, Z⟫ =
⟪[X, Y], Z⟫ + ⟪Y, [X, Z]⟫ + 2 σ ⟪Y, Z⟫` for all smooth vector fields `Y`, `Z`. -/
structure IsConformalKillingFieldWith : Prop where
  /-- A conformal Killing vector field is smooth. -/
  contMDiff : CMDiff ∞ (T% X)
  /-- The Lie derivative of the Riemannian metric along `X` equals `2 σ g`. -/
  mvfderiv_inner : ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
    ∀ x : M, mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) =
      inner ℝ (mlieBracket I X Y x) (Z x) + inner ℝ (Y x) (mlieBracket I X Z x) +
        2 * σ x * inner ℝ (Y x) (Z x)

/-- Unpacked characterization of `IsConformalKillingFieldWith`. -/
@[grind =]
theorem isConformalKillingFieldWith_iff : IsConformalKillingFieldWith I σ X ↔
      CMDiff ∞ (T% X) ∧
        ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
          ∀ x : M, mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) =
            inner ℝ (mlieBracket I X Y x) (Z x) + inner ℝ (Y x) (mlieBracket I X Z x) +
              2 * σ x * inner ℝ (Y x) (Z x) :=
  ⟨fun h ↦ ⟨h.contMDiff, h.mvfderiv_inner⟩, fun ⟨hX, h⟩ ↦ ⟨hX, h⟩⟩

/-- Pointwise congruence of conformal factors preserves `IsConformalKillingFieldWith`. -/
theorem IsConformalKillingFieldWith.congr (h : IsConformalKillingFieldWith I σ X)
    (hσ : ∀ x, σ x = σ' x) : IsConformalKillingFieldWith I σ' X where
  contMDiff := h.contMDiff
  mvfderiv_inner Y Z hY hZ x := by rw [h.mvfderiv_inner hY hZ x, hσ x]

/-- Logical equivalence of `IsConformalKillingFieldWith` under pointwise equal conformal factors. -/
theorem isConformalKillingFieldWith_congr (hσ : ∀ x, σ x = σ' x) :
    IsConformalKillingFieldWith I σ X ↔ IsConformalKillingFieldWith I σ' X :=
  ⟨fun h ↦ h.congr hσ, fun h ↦ h.congr fun x ↦ (hσ x).symm⟩

variable (I X) in
/-- A **conformal Killing vector field**: a smooth vector field `X` admitting some scalar
conformal factor `σ : M → ℝ` with `IsConformalKillingFieldWith I σ X`. -/
def IsConformalKillingField : Prop := ∃ σ : M → ℝ, IsConformalKillingFieldWith I σ X

/-- Definitional unfolding of `IsConformalKillingField`. -/
theorem isConformalKillingField_def :
    IsConformalKillingField I X = ∃ σ : M → ℝ, IsConformalKillingFieldWith I σ X := by
  rw [IsConformalKillingField]

/-- Existential characterization of `IsConformalKillingField`. -/
@[simp, grind =]
theorem isConformalKillingField_iff :
    IsConformalKillingField I X ↔ ∃ σ : M → ℝ, IsConformalKillingFieldWith I σ X := by
  rw [IsConformalKillingField]

/-- Forgetting the explicit conformal factor yields `IsConformalKillingField`. -/
theorem IsConformalKillingFieldWith.isConformalKillingField
    (h : IsConformalKillingFieldWith I σ X) : IsConformalKillingField I X :=
  isConformalKillingField_iff.2 ⟨σ, h⟩

/-- Every conformal Killing vector field is smooth. -/
theorem IsConformalKillingField.contMDiff (h : IsConformalKillingField I X) : CMDiff ∞ (T% X) :=
  let ⟨_, hσ⟩ := isConformalKillingField_iff.1 h; hσ.contMDiff

variable (I c X) in
/-- A **homothetic vector field** with homothety constant `c : ℝ`: a conformal Killing vector
field whose conformal factor is the constant function `fun _ ↦ c`. -/
def IsHomotheticFieldWith : Prop := IsConformalKillingFieldWith I (fun _ ↦ c) X

/-- Definitional unfolding of `IsHomotheticFieldWith`. -/
theorem isHomotheticFieldWith_def :
    IsHomotheticFieldWith I c X = IsConformalKillingFieldWith I (fun _ ↦ c) X := by
  rw [IsHomotheticFieldWith]

/-- Characterization of `IsHomotheticFieldWith` as `IsConformalKillingFieldWith` for a constant
conformal factor. -/
@[grind =]
theorem isHomotheticFieldWith_iff :
    IsHomotheticFieldWith I c X ↔ IsConformalKillingFieldWith I (fun _ ↦ c) X := by
  rw [IsHomotheticFieldWith]

/-- A homothetic vector field with constant `c` is conformal Killing with constant factor `c`. -/
theorem IsHomotheticFieldWith.isConformalKillingFieldWith (h : IsHomotheticFieldWith I c X) :
    IsConformalKillingFieldWith I (fun _ ↦ c) X := isHomotheticFieldWith_iff.1 h

/-- Every homothetic vector field with constant `c` is smooth. -/
theorem IsHomotheticFieldWith.contMDiff (h : IsHomotheticFieldWith I c X) : CMDiff ∞ (T% X) :=
  h.isConformalKillingFieldWith.contMDiff

variable (I X) in
/-- A **homothetic vector field**: a smooth vector field `X` that is homothetic with some
constant factor `c : ℝ`. -/
def IsHomotheticField : Prop := ∃ c : ℝ, IsHomotheticFieldWith I c X

/-- Definitional unfolding of `IsHomotheticField`. -/
theorem isHomotheticField_def :
    IsHomotheticField I X = ∃ c : ℝ, IsHomotheticFieldWith I c X := by rw [IsHomotheticField]

/-- Existential characterization of `IsHomotheticField`. -/
@[simp, grind =]
theorem isHomotheticField_iff :
    IsHomotheticField I X ↔ ∃ c : ℝ, IsHomotheticFieldWith I c X := by rw [IsHomotheticField]

/-- Forgetting the explicit homothety constant yields `IsHomotheticField`. -/
theorem IsHomotheticFieldWith.isHomotheticField (h : IsHomotheticFieldWith I c X) :
    IsHomotheticField I X := isHomotheticField_iff.2 ⟨c, h⟩

/-- Every homothetic vector field is a conformal Killing vector field. -/
theorem IsHomotheticField.isConformalKillingField (h : IsHomotheticField I X) :
    IsConformalKillingField I X :=
  let ⟨_, hc⟩ := isHomotheticField_iff.1 h; hc.isConformalKillingFieldWith.isConformalKillingField

/-- Every homothetic vector field is smooth. -/
theorem IsHomotheticField.contMDiff (h : IsHomotheticField I X) : CMDiff ∞ (T% X) :=
  h.isConformalKillingField.contMDiff

/-- A conformal Killing vector field with zero conformal factor is precisely a Killing vector
field. -/
@[simp, grind =]
theorem isConformalKillingFieldWith_zero_iff :
    IsConformalKillingFieldWith I 0 X ↔ IsKillingField I X := by
  refine ⟨fun h ↦ ⟨h.contMDiff, fun Y Z hY hZ x ↦ ?_⟩,
    fun h ↦ ⟨h.contMDiff, fun Y Z hY hZ x ↦ ?_⟩⟩
  · simpa using h.mvfderiv_inner hY hZ x
  · simpa using h.mvfderiv_inner hY hZ x

/-- A conformal Killing field with constant factor `0` is a Killing vector field. -/
theorem isConformalKillingFieldWith_const_zero_iff :
    IsConformalKillingFieldWith I (fun _ ↦ (0 : ℝ)) X ↔ IsKillingField I X := by
  rw [show (fun _ : M ↦ (0 : ℝ)) = 0 from rfl, isConformalKillingFieldWith_zero_iff]

/-- A homothetic vector field with homothety constant `0` is precisely a Killing vector field. -/
@[simp, grind =]
theorem isHomotheticFieldWith_zero_iff : IsHomotheticFieldWith I 0 X ↔ IsKillingField I X := by
  rw [isHomotheticFieldWith_iff, isConformalKillingFieldWith_const_zero_iff]

/-- Every Killing vector field is conformal Killing with conformal factor `0`. -/
theorem IsKillingField.isConformalKillingFieldWith_zero (h : IsKillingField I X) :
    IsConformalKillingFieldWith I 0 X := isConformalKillingFieldWith_zero_iff.2 h

/-- Every Killing vector field is homothetic with homothety constant `0`. -/
theorem IsKillingField.isHomotheticFieldWith_zero (h : IsKillingField I X) :
    IsHomotheticFieldWith I 0 X := isHomotheticFieldWith_zero_iff.2 h

/-- Every Killing vector field is a homothetic vector field. -/
theorem IsKillingField.isHomotheticField (h : IsKillingField I X) :
    IsHomotheticField I X := h.isHomotheticFieldWith_zero.isHomotheticField

/-- Every Killing vector field is a conformal Killing vector field. -/
theorem IsKillingField.isConformalKillingField (h : IsKillingField I X) :
    IsConformalKillingField I X := h.isHomotheticField.isConformalKillingField
end Definitions

/-! ### 2. Linear combinations, Lie bracket closure, covariant equations, and witnesses -/
section LinearStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ σ' : M → ℝ} {c c' : ℝ} {X X' : Π x : M, TangentSpace I x}

/-- The zero vector field is conformal Killing with conformal factor `0`. -/
theorem isConformalKillingFieldWith_zero_right :
    IsConformalKillingFieldWith I 0 (0 : Π x : M, TangentSpace I x) :=
  isKillingField_zero.isConformalKillingFieldWith_zero

/-- The zero vector field is homothetic with homothety constant `0`. -/
theorem isHomotheticFieldWith_zero_right :
    IsHomotheticFieldWith I 0 (0 : Π x : M, TangentSpace I x) :=
  isKillingField_zero.isHomotheticFieldWith_zero

/-- The zero vector field is a homothetic vector field. -/
theorem isHomotheticField_zero :
    IsHomotheticField I (0 : Π x : M, TangentSpace I x) := isKillingField_zero.isHomotheticField

/-- The zero vector field is a conformal Killing vector field. -/
theorem isConformalKillingField_zero : IsConformalKillingField I (0 : Π x : M, TangentSpace I x) :=
  isKillingField_zero.isConformalKillingField

/-- Negating a conformal Killing vector field negates its conformal factor. -/
theorem IsConformalKillingFieldWith.neg (h : IsConformalKillingFieldWith I σ X) :
    IsConformalKillingFieldWith I (-σ) (-X) where
  contMDiff := h.contMDiff.neg_section
  mvfderiv_inner Y Z hY hZ x := by
    rw [Pi.neg_apply, map_neg, h.mvfderiv_inner hY hZ x, mlieBracket_neg_left,
      mlieBracket_neg_left, inner_neg_left, inner_neg_right, Pi.neg_apply]
    ring

/-- The negation of a conformal Killing vector field is conformal Killing. -/
theorem IsConformalKillingField.neg (h : IsConformalKillingField I X) :
    IsConformalKillingField I (-X) :=
  let ⟨_, hσ⟩ := isConformalKillingField_iff.1 h; hσ.neg.isConformalKillingField

/-- Negating a homothetic vector field negates its homothety constant. -/
theorem IsHomotheticFieldWith.neg (h : IsHomotheticFieldWith I c X) :
    IsHomotheticFieldWith I (-c) (-X) :=
  isHomotheticFieldWith_iff.2 h.isConformalKillingFieldWith.neg

/-- The negation of a homothetic vector field is homothetic. -/
theorem IsHomotheticField.neg (h : IsHomotheticField I X) : IsHomotheticField I (-X) :=
  let ⟨_, hc⟩ := isHomotheticField_iff.1 h; hc.neg.isHomotheticField

/-- The negation of a Killing vector field is a Killing vector field. -/
theorem IsKillingField.neg (h : IsKillingField I X) : IsKillingField I (-X) :=
  isHomotheticFieldWith_zero_iff.1 (by simpa only [neg_zero] using h.isHomotheticFieldWith_zero.neg)
section CompleteSpace

variable [CompleteSpace E]

/-- Adding two conformal Killing vector fields adds their conformal factors. -/
theorem IsConformalKillingFieldWith.add (h : IsConformalKillingFieldWith I σ X)
    (h' : IsConformalKillingFieldWith I σ' X') :
    IsConformalKillingFieldWith I (σ + σ') (X + X') where
  contMDiff := h.contMDiff.add_section h'.contMDiff
  mvfderiv_inner Y Z hY hZ x := by
    have hX := h.contMDiff.mdifferentiable (by simp) x
    have hX' := h'.contMDiff.mdifferentiable (by simp) x
    rw [Pi.add_apply, map_add, h.mvfderiv_inner hY hZ x, h'.mvfderiv_inner hY hZ x,
      mlieBracket_add_left hX hX', mlieBracket_add_left hX hX', inner_add_left, inner_add_right,
      Pi.add_apply]
    ring

/-- The sum of two conformal Killing vector fields is conformal Killing. -/
theorem IsConformalKillingField.add (h : IsConformalKillingField I X)
    (h' : IsConformalKillingField I X') : IsConformalKillingField I (X + X') :=
  let ⟨_, hσ⟩ := isConformalKillingField_iff.1 h
  let ⟨_, hσ'⟩ := isConformalKillingField_iff.1 h'
  (hσ.add hσ').isConformalKillingField

/-- Adding two homothetic vector fields adds their homothety constants. -/
theorem IsHomotheticFieldWith.add (h : IsHomotheticFieldWith I c X)
    (h' : IsHomotheticFieldWith I c' X') :
    IsHomotheticFieldWith I (c + c') (X + X') :=
  isHomotheticFieldWith_iff.2 (h.isConformalKillingFieldWith.add h'.isConformalKillingFieldWith)

/-- The sum of two homothetic vector fields is homothetic. -/
theorem IsHomotheticField.add (h : IsHomotheticField I X)
    (h' : IsHomotheticField I X') : IsHomotheticField I (X + X') :=
  let ⟨_, hc⟩ := isHomotheticField_iff.1 h
  let ⟨_, hc'⟩ := isHomotheticField_iff.1 h'
  (hc.add hc').isHomotheticField

/-- Subtracting two conformal Killing vector fields subtracts their conformal factors. -/
theorem IsConformalKillingFieldWith.sub (h : IsConformalKillingFieldWith I σ X)
    (h' : IsConformalKillingFieldWith I σ' X') :
    IsConformalKillingFieldWith I (σ - σ') (X - X') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Subtracting two homothetic vector fields subtracts their homothety constants. -/
theorem IsHomotheticFieldWith.sub (h : IsHomotheticFieldWith I c X)
    (h' : IsHomotheticFieldWith I c' X') :
    IsHomotheticFieldWith I (c - c') (X - X') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Scaling a conformal Killing vector field by a real constant scales its conformal factor. -/
theorem IsConformalKillingFieldWith.const_smul (h : IsConformalKillingFieldWith I σ X) (a : ℝ) :
    IsConformalKillingFieldWith I (a • σ) (a • X) where
  contMDiff := h.contMDiff.const_smul_section
  mvfderiv_inner Y Z hY hZ x := by
    have hX := h.contMDiff.mdifferentiable (by simp) x
    rw [Pi.smul_apply, map_smul, h.mvfderiv_inner hY hZ x, mlieBracket_const_smul_left hX,
      mlieBracket_const_smul_left hX, inner_smul_left, inner_smul_right, Pi.smul_apply,
      smul_eq_mul, RCLike.conj_to_real]
    ring

/-- Scaling a conformal Killing field by a real constant preserves `IsConformalKillingField`. -/
theorem IsConformalKillingField.const_smul (h : IsConformalKillingField I X) (a : ℝ) :
    IsConformalKillingField I (a • X) :=
  let ⟨_, hσ⟩ := isConformalKillingField_iff.1 h; (hσ.const_smul a).isConformalKillingField

/-- Scaling a homothetic vector field by a real constant multiplies its homothety constant. -/
theorem IsHomotheticFieldWith.const_smul (h : IsHomotheticFieldWith I c X) (a : ℝ) :
    IsHomotheticFieldWith I (a * c) (a • X) :=
  isHomotheticFieldWith_iff.2 (h.isConformalKillingFieldWith.const_smul a)

/-- Scaling a homothetic vector field by a real constant preserves `IsHomotheticField`. -/
theorem IsHomotheticField.const_smul (h : IsHomotheticField I X) (a : ℝ) :
    IsHomotheticField I (a • X) :=
  let ⟨_, hc⟩ := isHomotheticField_iff.1 h; (hc.const_smul a).isHomotheticField
end CompleteSpace
end LinearStructure
section LieBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {σ τ : M → ℝ} {c₁ c₂ : ℝ} {X Y : Π x : M, TangentSpace I x}

/-- **Lie bracket closure of conformal Killing vector fields.** If `X` and `Y` are conformal
Killing vector fields with differentiable conformal factors `σ` and `τ` on a manifold with a `C²`
Riemannian metric, then their Lie bracket `[X, Y]` is conformal Killing with conformal factor `x
↦ dτ_x(X x) - dσ_x(Y x)`. -/
theorem IsConformalKillingFieldWith.mlieBracket
    (hX : IsConformalKillingFieldWith I σ X) (hY : IsConformalKillingFieldWith I τ Y)
    (hσ : MDifferentiable I 𝓘(ℝ) σ) (hτ : MDifferentiable I 𝓘(ℝ) τ) :
    IsConformalKillingFieldWith I (fun x ↦ mvfderiv I τ x (X x) - mvfderiv I σ x (Y x))
      (VectorField.mlieBracket I X Y) where
  contMDiff := contMDiff_mlieBracket hX.contMDiff hY.contMDiff
  mvfderiv_inner U V hU hV x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
    have mdInner {A B : Π y : M, TangentSpace I y}
        (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
        MDiffAt (fun y ↦ inner ℝ (A y) (B y)) x := by
      have hAB : CMDiff 2 fun y ↦ inner ℝ (A y) (B y) :=
        ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
          (hA.of_le (by simp)) (hB.of_le (by simp))
      exact hAB.mdifferentiableAt (by simp)
    have hUV2 : CMDiff 2 fun y ↦ inner ℝ (U y) (V y) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        (hU.of_le (by simp)) (hV.of_le (by simp))
    have hcomm := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := 2)
      hUV2.contMDiffAt (by simp)
      (hX.contMDiff.mdifferentiable (by simp) x)
      (hY.contMDiff.mdifferentiable (by simp) x)
    have hYU := contMDiff_mlieBracket hY.contMDiff hU
    have hYV := contMDiff_mlieBracket hY.contMDiff hV
    have hXU := contMDiff_mlieBracket hX.contMDiff hU
    have hXV := contMDiff_mlieBracket hX.contMDiff hV
    have hYfun : (fun y ↦ mvfderiv I (fun z ↦ inner ℝ (U z) (V z)) y (Y y)) =
        ((fun y ↦ inner ℝ (VectorField.mlieBracket I Y U y) (V y)) +
          (fun y ↦ inner ℝ (U y) (VectorField.mlieBracket I Y V y))) +
          ((fun y ↦ 2 * τ y) * (fun y ↦ inner ℝ (U y) (V y))) := by
      funext y
      exact hY.mvfderiv_inner hU hV y
    have hXfun : (fun y ↦ mvfderiv I (fun z ↦ inner ℝ (U z) (V z)) y (X y)) =
        ((fun y ↦ inner ℝ (VectorField.mlieBracket I X U y) (V y)) +
          (fun y ↦ inner ℝ (U y) (VectorField.mlieBracket I X V y))) +
          ((fun y ↦ 2 * σ y) * (fun y ↦ inner ℝ (U y) (V y))) := by
      funext y
      exact hX.mvfderiv_inner hU hV y
    rw [hcomm, hYfun, hXfun]
    have hdτ : MDiffAt (fun y ↦ 2 * τ y) x := mdifferentiableAt_const.mul (hτ x)
    have hdσ : MDiffAt (fun y ↦ 2 * σ y) x := mdifferentiableAt_const.mul (hσ x)
    rw [mvfderiv_add ((mdInner hYU hV).add (mdInner hU hYV)) (hdτ.mul (mdInner hU hV)),
      mvfderiv_add (mdInner hYU hV) (mdInner hU hYV),
      mvfderiv_mul hdτ (mdInner hU hV),
      mvfderiv_add ((mdInner hXU hV).add (mdInner hU hXV)) (hdσ.mul (mdInner hU hV)),
      mvfderiv_add (mdInner hXU hV) (mdInner hU hXV),
      mvfderiv_mul hdσ (mdInner hU hV)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      show (fun y ↦ 2 * τ y) = (2 : ℝ) • τ from rfl,
      show (fun y ↦ 2 * σ y) = (2 : ℝ) • σ from rfl,
      TauCeti.mvfderiv_const_smul_field]
    rw [hX.mvfderiv_inner hYU hV x, hX.mvfderiv_inner hU hYV x, hX.mvfderiv_inner hU hV x,
      hY.mvfderiv_inner hXU hV x, hY.mvfderiv_inner hU hXV x, hY.mvfderiv_inner hU hV x,
      leibniz_identity_mlieBracket_apply (hX.contMDiff.of_le (by simp) x)
        (hY.contMDiff.of_le (by simp) x) (hU.of_le (by simp) x),
      leibniz_identity_mlieBracket_apply (hX.contMDiff.of_le (by simp) x)
        (hY.contMDiff.of_le (by simp) x) (hV.of_le (by simp) x),
      inner_add_left, inner_add_right]
    ring

/-- The Lie bracket of two homothetic vector fields with explicit constants is a Killing vector
field, since both constant conformal factors have vanishing differential. -/
theorem IsHomotheticFieldWith.isKillingField_mlieBracket
    (hX : IsHomotheticFieldWith I c₁ X) (hY : IsHomotheticFieldWith I c₂ Y) :
    IsKillingField I (VectorField.mlieBracket I X Y) := by
  rw [← isConformalKillingFieldWith_zero_iff]
  refine (hX.isConformalKillingFieldWith.mlieBracket hY.isConformalKillingFieldWith
    mdifferentiable_const mdifferentiable_const).congr fun x ↦ ?_
  simp only [mvfderiv_const, zero_apply, sub_self, Pi.zero_apply]

/-- **Derived bracket of homothetic fields is Killing.** The Lie bracket of any two homothetic
vector fields on a manifold with a `C²` Riemannian metric is a Killing vector field; thus the
Killing vector fields contain the derived subalgebra of the homothetic Lie algebra. -/
theorem IsHomotheticField.isKillingField_mlieBracket
    (hX : IsHomotheticField I X) (hY : IsHomotheticField I Y) :
    IsKillingField I (VectorField.mlieBracket I X Y) :=
  let ⟨_, hc₁⟩ := isHomotheticField_iff.1 hX
  let ⟨_, hc₂⟩ := isHomotheticField_iff.1 hY
  hc₁.isKillingField_mlieBracket hc₂

/-- **Lie bracket closure of Killing vector fields.** The Lie bracket of two Killing vector
fields on a manifold with a `C²` Riemannian metric is a Killing vector field. -/
theorem IsKillingField.mlieBracket (hX : IsKillingField I X) (hY : IsKillingField I Y) :
    IsKillingField I (VectorField.mlieBracket I X Y) :=
  hX.isHomotheticField.isKillingField_mlieBracket hY.isHomotheticField
end LieBracket
section CovariantAndDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {σ σ₁ σ₂ : M → ℝ} {X : Π x : M, TangentSpace I x}

/-- **The covariant conformal Killing equation.** For a metric-compatible torsion-free connection
`∇` (such as the Levi-Civita connection), a vector field `X` is conformal Killing with conformal
factor `σ` if and only if `X` is smooth and `⟪∇_u X, v⟫ + ⟪u, ∇_v X⟫ = 2 σ(x) ⟪u, v⟫` for every
`x : M` and `u, v ∈ T_x M`. -/
theorem _root_.CovariantDerivative.IsMetricCompatible.isConformalKillingFieldWith_iff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) :
    IsConformalKillingFieldWith I σ X ↔ CMDiff ∞ (T% X) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        inner ℝ (cov X x u) v + inner ℝ u (cov X x v) = 2 * σ x * inner ℝ u v := by
  refine ⟨fun h ↦ ⟨h.contMDiff, fun x u v ↦ ?_⟩, fun ⟨hX, h⟩ ↦ ⟨hX, fun Y Z hY hZ x ↦ ?_⟩⟩
  · obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hLie := hcov.mvfderiv_inner_sub_inner_mlieBracket ht
      (h.contMDiff.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
      (hZ.mdifferentiable (by simp) x)
    rw [h.mvfderiv_inner hY hZ x] at hLie
    linarith
  · have hLie := hcov.mvfderiv_inner_sub_inner_mlieBracket ht
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
      (hZ.mdifferentiable (by simp) x)
    rw [h x (Y x) (Z x)] at hLie
    linarith

/-- **The diagonal conformal Killing equation.** For a metric-compatible torsion-free connection
`∇`, a vector field `X` is conformal Killing with conformal factor `σ` if and only if `X` is
smooth and `⟪∇_u X, u⟫ = σ(x) ‖u‖²` for every `x : M` and `u ∈ T_x M`. -/
theorem _root_.CovariantDerivative.IsMetricCompatible.isConformalKillingFieldWith_iff_inner_self
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) :
    IsConformalKillingFieldWith I σ X ↔ CMDiff ∞ (T% X) ∧
      ∀ (x : M) (u : TangentSpace I x), inner ℝ (cov X x u) u = σ x * ‖u‖ ^ 2 := by
  rw [hcov.isConformalKillingFieldWith_iff ht]
  refine and_congr_right fun _ ↦ ⟨fun h x u ↦ ?_, fun h x u v ↦ ?_⟩
  · have hd := h x u u
    have hc := real_inner_comm u (cov X x u)
    rw [real_inner_self_eq_norm_sq] at hd
    linarith
  · have hd := h x (u + v)
    rw [norm_add_sq_real, map_add, inner_add_left, inner_add_right, inner_add_right,
      h x u, h x v] at hd
    have hc := real_inner_comm u (cov X x v)
    linarith

/-- Covariant conformal Killing identity `⟪∇_u X, v⟫ + ⟪u, ∇_v X⟫ = 2 σ(x) ⟪u, v⟫` for a
metric-compatible torsion-free connection. -/
theorem IsConformalKillingFieldWith.add_inner_covariantDerivative_eq
    (h : IsConformalKillingFieldWith I σ X)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    inner ℝ (cov X x u) v + inner ℝ u (cov X x v) = 2 * σ x * inner ℝ u v :=
  ((hcov.isConformalKillingFieldWith_iff ht).1 h).2 x u v

/-- Diagonal covariant conformal Killing identity `⟪∇_u X, u⟫ = σ(x) ‖u‖²` for a
metric-compatible torsion-free connection. -/
theorem IsConformalKillingFieldWith.inner_covariantDerivative_self
    (h : IsConformalKillingFieldWith I σ X)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (u : TangentSpace I x) :
    inner ℝ (cov X x u) u = σ x * ‖u‖ ^ 2 :=
  ((hcov.isConformalKillingFieldWith_iff_inner_self ht).1 h).2 x u

/-- **Divergence of a conformal Killing vector field.** Tracing the diagonal conformal Killing
equation in an orthonormal basis gives `div X(x) = dim(E) * σ(x)` in all dimensions, including
dimension zero. -/
theorem IsConformalKillingFieldWith.divergence_eq (h : IsConformalKillingFieldWith I σ X) (x : M) :
    divergence I X x = (Module.finrank ℝ E : ℝ) * σ x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hself := h.inner_covariantDerivative_self
    (isMetricCompatible_leviCivitaConnection (M := M) I)
    (torsion_leviCivitaConnection_eq_zero (M := M) I) x
  rw [divergence_eq_sum_inner I X x b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      inner ℝ (leviCivitaConnection I M X x (b i)) (b i) = σ x := by
    rw [hself (b i), b.orthonormal.1 i, one_pow, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    TauCeti.finrank_tangentSpace, nsmul_eq_mul]

/-- In positive dimension `0 < dim(E)`, the conformal factor of a conformal Killing vector field
is uniquely recovered as `σ(x) = div X(x) / dim(E)`. -/
theorem IsConformalKillingFieldWith.conformalFactor_eq_divergence_div
    (h : IsConformalKillingFieldWith I σ X) (hdim : 0 < Module.finrank ℝ E) (x : M) :
    σ x = divergence I X x / (Module.finrank ℝ E : ℝ) := by
  have hne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hdim.ne'
  rw [h.divergence_eq x, mul_div_cancel_left₀ _ hne]

/-- **Uniqueness of the conformal factor** on a positive-dimensional Riemannian manifold. -/
theorem IsConformalKillingFieldWith.conformalFactor_unique
    (h₁ : IsConformalKillingFieldWith I σ₁ X) (h₂ : IsConformalKillingFieldWith I σ₂ X)
    (hdim : 0 < Module.finrank ℝ E) : σ₁ = σ₂ := by
  funext x
  rw [h₁.conformalFactor_eq_divergence_div hdim x, h₂.conformalFactor_eq_divergence_div hdim x]
end CovariantAndDivergence
section SmoothMetricConsequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Automatic smoothness of the conformal factor.** On a positive-dimensional manifold with a
smooth Riemannian metric, any scalar function `σ` satisfying `IsConformalKillingFieldWith I σ X`
is automatically `C^∞`, since `σ = div X / dim(E)`. -/
theorem IsConformalKillingFieldWith.contMDiff_conformalFactor
    {σ : M → ℝ} {X : Π x : M, TangentSpace I x}
    (h : IsConformalKillingFieldWith I σ X) (hdim : 0 < Module.finrank ℝ E) :
    ContMDiff I 𝓘(ℝ) ∞ σ := by
  have hdiv : ContMDiff I 𝓘(ℝ) ∞ (divergence I X) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) (by simpa using h.contMDiff)
  have heq : σ = (fun _ : M ↦ (Module.finrank ℝ E : ℝ)⁻¹) * divergence I X := by
    funext x
    rw [Pi.mul_apply, inv_mul_eq_div, h.conformalFactor_eq_divergence_div hdim x]
  rw [heq]
  exact contMDiff_const.mul hdiv

/-- On a finite-dimensional Hausdorff manifold with a smooth Riemannian metric, conformal Killing
vector fields are closed under the manifold Lie bracket in all dimensions (without assuming a
priori differentiability of the conformal factors). -/
theorem IsConformalKillingField.mlieBracket {X Y : Π x : M, TangentSpace I x}
    (hX : IsConformalKillingField I X) (hY : IsConformalKillingField I Y) :
    IsConformalKillingField I (VectorField.mlieBracket I X Y) := by
  obtain ⟨σ, hσ⟩ := isConformalKillingField_iff.1 hX
  obtain ⟨τ, hτ⟩ := isConformalKillingField_iff.1 hY
  by_cases hdim : 0 < Module.finrank ℝ E
  · exact (hσ.mlieBracket hτ
      ((hσ.contMDiff_conformalFactor hdim).mdifferentiable (by simp))
      ((hτ.contMDiff_conformalFactor hdim).mdifferentiable (by simp))).isConformalKillingField
  · have hzero : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
    have hsub (x : M) : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hzero])
    have hbr : VectorField.mlieBracket I X Y = 0 := by
      funext x
      exact (hsub x).elim _ _
    rw [hbr]
    exact isConformalKillingField_zero

/-- **Hessian characterization of gradient conformal vector fields.** For a smooth scalar
function `f : M → ℝ`, its Riemannian gradient `grad f` is conformal Killing with conformal factor
`σ` if and only if its Hessian satisfies `Hess f(u, v) = σ(x) ⟪u, v⟫` everywhere. -/
theorem isConformalKillingFieldWith_mgradient_iff {f σ : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    IsConformalKillingFieldWith I σ (mgradient I f) ↔
      ∀ (x : M) (u v : TangentSpace I x), hessian I f x u v = σ x * inner ℝ u v := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  rw [(isMetricCompatible_leviCivitaConnection (M := M) I).isConformalKillingFieldWith_iff
    (torsion_leviCivitaConnection_eq_zero (M := M) I)]
  refine ⟨fun ⟨_, h⟩ x u v ↦ ?_, fun h ↦ ⟨hG, fun x u v ↦ ?_⟩⟩
  · have hpair := h x u v
    rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      real_inner_comm (leviCivitaConnection I M (mgradient I f) x v) u,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      hessian_symm x hf2.contMDiffAt v u] at hpair
    linarith
  · rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      real_inner_comm (leviCivitaConnection I M (mgradient I f) x v) u,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      hessian_symm x hf2.contMDiffAt v u, h x u v]
    ring
end SmoothMetricConsequences

/-! ### Flat model-space characterization and Euclidean witnesses -/
section EuclideanWitnesses

/-- **Conformal Killing characterization on a flat inner-product space.** On a finite-dimensional
real inner-product space `F` equipped with its canonical Euclidean Riemannian metric, a vector
field `V` is conformal Killing with conformal factor `σ` if and only if `V` is `C^∞` and
`⟪DV_x(u), u⟫ = σ(x) ‖u‖²` for all `x, u : F`. -/
theorem isConformalKillingFieldWith_model_space_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {σ : F → ℝ} {V : ∀ y : F, TangentSpace 𝓘(ℝ, F) y} :
    IsConformalKillingFieldWith 𝓘(ℝ, F) σ V ↔
      ContDiff ℝ ∞ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) ∧
        ∀ x u : F, inner ℝ (fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) x u) u =
          σ x * ‖u‖ ^ 2 := by
  have hcompat := isMetricCompatible_leviCivitaConnection (M := F) 𝓘(ℝ, F)
  have htor := torsion_leviCivitaConnection_eq_zero (M := F) 𝓘(ℝ, F)
  rw [hcompat.isConformalKillingFieldWith_iff_inner_self htor]
  have hcmd : CMDiff ∞ (T% V) ↔
      ContDiff ℝ ∞ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (V y)) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    rfl
  rw [hcmd]
  refine and_congr_right fun hV ↦ ⟨fun h x u ↦ ?_, fun h x u ↦ ?_⟩
  · have hu := h x ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm u)
    rw [inner_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace] at hu
    have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V)
      (hV.differentiable (by simp) x) u
    simpa [NormedSpace.fromTangentSpace] using hconn.symm ▸ hu
  · have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V)
      (hV.differentiable (by simp) x) (tangentSpaceCastModel 𝓘(ℝ, F) x u)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hconn
    rw [inner_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
    change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x _) (tangentSpaceCastModel 𝓘(ℝ, F) x u) =
      σ x * ‖tangentSpaceCastModel 𝓘(ℝ, F) x u‖ ^ 2
    rw [hconn]
    exact h x _

/-- The radial dilation vector field `X(x) = x` on `EuclideanSpace ℝ (Fin 2)` is homothetic with
homothety constant `1`. -/
theorem isHomotheticFieldWith_euclideanRadial :
    IsHomotheticFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm x) := by
  rw [isHomotheticFieldWith_iff, isConformalKillingFieldWith_model_space_iff]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨contDiff_id, fun x u ↦ ?_⟩
  simp

/-- The radial dilation vector field `X(x) = x` on `EuclideanSpace ℝ (Fin 2)` is homothetic. -/
theorem isHomotheticField_euclideanRadial : IsHomotheticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm x) :=
  isHomotheticFieldWith_euclideanRadial.isHomotheticField

/-- The radial vector field `X(x) = x` on `EuclideanSpace ℝ (Fin 2)` is not a Killing vector
field. -/
theorem not_isKillingField_euclideanRadial : ¬ IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm x) := by
  intro hK
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp [finrank_euclideanSpace]
  have h1 := isHomotheticFieldWith_euclideanRadial.isConformalKillingFieldWith
  have heq := h1.conformalFactor_unique hK.isConformalKillingFieldWith_zero hdim
  exact one_ne_zero (congrFun heq 0)

/-- Strict separation witness: on `EuclideanSpace ℝ (Fin 2)`, there exists a homothetic vector
field that is not a Killing vector field. -/
theorem exists_isHomotheticField_not_isKillingField_euclideanSpace :
    ∃ X : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      IsHomotheticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X ∧
        ¬ IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X :=
  ⟨_, isHomotheticField_euclideanRadial, not_isKillingField_euclideanRadial⟩

/-- **Kelvin / inversion-generator conformal Killing vector field.** On any finite-dimensional
real inner-product space `F` and for any vector `a : F`, the quadratic vector field `X(x) = ⟪a,
x⟫ • x - (‖x‖² / 2) • a` is conformal Killing with linear conformal factor `σ(x) = ⟪a, x⟫`. -/
theorem isConformalKillingFieldWith_kelvin
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (a : F) :
    IsConformalKillingFieldWith 𝓘(ℝ, F) (fun x : F ↦ inner ℝ a x)
      (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm
        (inner ℝ a x • x - (‖x‖ ^ 2 / 2) • a)) := by
  rw [isConformalKillingFieldWith_model_space_iff]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  have hcd : ContDiff ℝ ∞ (fun x : F ↦ inner ℝ a x • x - (‖x‖ ^ 2 / 2) • a) := by
    refine ContDiff.sub ?_ ?_
    · exact ((innerSL ℝ a).contDiff).smul contDiff_id
    · exact ((contDiff_norm_sq ℝ).div_const 2).smul contDiff_const
  refine ⟨hcd, fun x u ↦ ?_⟩
  have hd1 : HasFDerivAt (fun y : F ↦ inner ℝ a y • y)
      (inner ℝ a x • ContinuousLinearMap.id ℝ F + (innerSL ℝ a).smulRight x) x :=
    (innerSL ℝ a).hasFDerivAt.smul (hasFDerivAt_id x)
  have hd2 : HasFDerivAt (fun y : F ↦ (‖y‖ ^ 2 / 2) • a)
      ((2 • innerSL ℝ x).smulRight ((1 / 2 : ℝ) • a)) x := by
    have hns : HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
      simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
    have heq : (fun y : F ↦ (‖y‖ ^ 2 / 2) • a) = fun y : F ↦ ‖y‖ ^ 2 • ((1 / 2 : ℝ) • a) := by
      funext y
      rw [smul_smul, div_eq_mul_inv, one_div]
    rw [heq]
    exact hns.smul_const ((1 / 2 : ℝ) • a)
  have hsub := (hd1.sub hd2).fderiv
  change inner ℝ (fderiv ℝ ((fun y : F ↦ inner ℝ a y • y) -
    (fun y : F ↦ (‖y‖ ^ 2 / 2) • a)) x u) u = _
  rw [hsub]
  simp only [div_eq_inv_mul, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
  have hc := real_inner_comm x u
  linarith

/-- On `EuclideanSpace ℝ (Fin 2)`, the Kelvin conformal Killing vector field along `a =
EuclideanSpace.single 0 1` is not homothetic, because its conformal factor `x ↦ ⟪a, x⟫` is
nonconstant. -/
theorem not_isHomotheticField_euclideanKelvin :
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ¬ IsHomotheticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (inner ℝ a x • x - (‖x‖ ^ 2 / 2) • a)) := by
  intro a hH
  obtain ⟨c, hc⟩ := isHomotheticField_iff.1 hH
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp [finrank_euclideanSpace]
  have heq := (isConformalKillingFieldWith_kelvin a).conformalFactor_unique
    hc.isConformalKillingFieldWith hdim
  have h0 : inner ℝ a (0 : EuclideanSpace ℝ (Fin 2)) = c := congrFun heq 0
  have ha : inner ℝ a a = c := congrFun heq a
  rw [inner_zero_right] at h0
  rw [real_inner_self_eq_norm_sq, ← h0] at ha
  have hnorm : ‖a‖ = 1 := by simp [a]
  rw [hnorm, one_pow] at ha
  exact one_ne_zero ha

/-- Strict separation witness: on `EuclideanSpace ℝ (Fin 2)`, there exists a conformal Killing
vector field that is not homothetic. -/
theorem exists_isConformalKillingField_not_isHomotheticField_euclideanSpace :
    ∃ X : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X ∧
        ¬ IsHomotheticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X :=
  ⟨_, (isConformalKillingFieldWith_kelvin (EuclideanSpace.single 0 1)).isConformalKillingField,
    not_isHomotheticField_euclideanKelvin⟩

/-- **Non-conformal smooth witness.** The anisotropic quadratic vector field `X(x) = (x 0 ^ 2) •
EuclideanSpace.single 0 1` on `EuclideanSpace ℝ (Fin 2)` stretches the first coordinate direction
while leaving the orthogonal coordinate direction unscaled, and hence is not a conformal Killing
vector field. -/
theorem not_isConformalKillingField_euclideanAnisotropic :
    ¬ IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          ((x 0 ^ 2) • EuclideanSpace.single 0 1)) := by
  intro hC
  obtain ⟨σ, hσ⟩ := isConformalKillingField_iff.1 hC
  rw [isConformalKillingFieldWith_model_space_iff] at hσ
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hσ
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (L x ^ 2) • e₀
  change ContDiff ℝ ∞ W ∧
    ∀ x u : EuclideanSpace ℝ (Fin 2), inner ℝ (fderiv ℝ W x u) u = σ x * ‖u‖ ^ 2 at hσ
  obtain ⟨_, hderiv⟩ := hσ
  have hd (u : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ W e₀ u = (2 * L e₀ * L u) • e₀ := by
    have h1 : HasFDerivAt W (((2 * L e₀) • L).smulRight e₀) e₀ := by
      simpa [W, pow_one] using (L.hasFDerivAt.pow 2).smul_const e₀
    rw [h1.fderiv]
    simp [mul_assoc]
  have h0 := hderiv e₀ e₀
  have h1 := hderiv e₀ e₁
  rw [hd e₀] at h0
  rw [hd e₁] at h1
  have hLe0 : L e₀ = 1 := by simp [L, e₀]
  have hLe1 : L e₁ = 0 := by simp [L, e₁]
  have hne0 : ‖e₀‖ = 1 := by simp [e₀]
  have hne1 : ‖e₁‖ = 1 := by simp [e₁]
  rw [hLe0, mul_one, mul_one, real_inner_smul_left, real_inner_self_eq_norm_sq, hne0,
    one_pow, mul_one, mul_one] at h0
  rw [hLe1, mul_zero, zero_smul, inner_zero_left, hne1, one_pow, mul_one] at h1
  linarith

/-- Non-triviality witness: on `EuclideanSpace ℝ (Fin 2)`, there exists a smooth vector field
that is not conformal Killing. -/
theorem exists_contMDiff_not_isConformalKillingField_euclideanSpace :
    ∃ X : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      CMDiff ∞ (T% X) ∧ ¬ IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) X := by
  refine ⟨fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
    ((x 0 ^ 2) • EuclideanSpace.single 0 1), ?_,
    not_isConformalKillingField_euclideanAnisotropic⟩
  rw [contMDiff_vectorSpace_iff_contDiff]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) ↦
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
        ((L x ^ 2) • EuclideanSpace.single 0 1))
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact ((L.contDiff).pow 2).smul contDiff_const
end EuclideanWitnesses

end TauCeti.Manifold
