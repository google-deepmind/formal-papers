/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Four-Dimensional Walker Manifolds, Neutral Frames, Quadrics, and Ternary Cross Product

This module develops the differential-geometric and algebraic foundations of four-dimensional
Walker manifolds of neutral signature `(2, 2)`:

- **Walker four-manifolds (`PseudoRiemannian.IsWalkerFourManifold`)**: smooth four-dimensional
  pseudo-Riemannian manifolds of signature `(2, 2)` admitting a smooth rank-2 null parallel
  distribution with respect to the Levi-Civita connection.
- **One-function strictly Walker local model (`PseudoRiemannian.walkerNondegenerateMetric`)**: the
  strictly Walker metric subfamily ($g_{22} = g_{33} = 0$, $g_{23} = f(x^2, x^3)$) with line
  element $ds^2 = 2\,dx^0\,dx^2 + 2\,dx^1\,dx^3 + 2\,f(x^2, x^3)\,dx^2\,dx^3$ on open subsets
  `U : TopologicalSpace.Opens (Fin 4 → ℝ)`, its metric matrix `walkerMetricMatrix` with
  determinant `1`, explicit inverse `walkerInvMetricMatrix`, neutral orthogonal frame
  `walkerNeutralFrame` of norms `(+2, +2, -2, -2)`, signature `(2, 2)`, and parallel
  null plane distribution `walkerNullPlaneDistribution`.
- **Levi-Civita connection and covariant derivative along a curve**: explicit Christoffel symbols
  `walkerChristoffel` ($\Gamma^1_{22} = f_3$, $\Gamma^0_{33} = f_4$), vector field helper
  `walkerOpenVectorField`, Levi-Civita covariant derivative
  `leviCivitaConnection_walkerNondegenerateMetric_openVectorField`, coordinate basis formulas
  `leviCivitaConnection_walkerNondegenerateMetric_coordBasis`, certification
  `isWalkerFourManifold_walkerNondegenerateMetric`, and coordinate expression
  `alongCurve_walkerNondegenerateMetric` for `CovariantDerivative.alongCurve`.
- **Quadrics, light cones, and ternary cross product**: de Sitter quadrics, hyperbolic quadrics,
  and light cones on `Fin 4 → ℝ` and on tangent spaces, together with the cofactor-induced ternary
  cross product `walkerCross` satisfying the determinant pairing identity, orthogonality to its
  arguments, and the Lagrange–Gram norm identity `walkerBilin_walkerCross_self_eq_gramDet`.

## Main declarations

- `PseudoRiemannian.IsWalkerFourManifold`, `isWalkerFourManifold_def`, `isWalkerFourManifold_iff`
- `PseudoRiemannian.walkerMetricMatrix`, `walkerMetricMatrix_def`, `walkerInvMetricMatrix`,
  `walkerInvMetricMatrix_def`, `isSymm_walkerMetricMatrix`, `isSymm_walkerInvMetricMatrix`,
  `det_walkerMetricMatrix`, `walkerMetricMatrix_mul_walkerInvMetricMatrix`,
  `walkerInvMetricMatrix_mul_walkerMetricMatrix`, `inv_walkerMetricMatrix`
- `PseudoRiemannian.walkerBilin`, `walkerBilin_def`, `walkerBilin_eq`, `walkerBilin_self`,
  `walkerBilin_comm`, `walkerBilin_add_left`, `walkerBilin_add_right`, `walkerBilin_sub_left`,
  `walkerBilin_sub_right`, `walkerBilin_smul_left`, `walkerBilin_smul_right`,
  `walkerBilin_zero_left`, `walkerBilin_zero_right`
- `PseudoRiemannian.walkerNeutralFrame`, `walkerNeutralFrame_def`,
  `walkerBilin_walkerNeutralFrame`
- `PseudoRiemannian.walkerNondegenerateMetric`, `walkerNondegenerateMetric_apply`,
  `signature_walkerNondegenerateMetric`
- `PseudoRiemannian.walkerOpenVectorField`, `walkerOpenVectorField_apply`
- `PseudoRiemannian.walkerNullPlaneDistribution`, `mem_walkerNullPlaneDistribution_iff`,
  `isContMDiffDistribution_walkerNullPlaneDistribution`
- `PseudoRiemannian.walkerF3`, `walkerF3_def`, `walkerF4`, `walkerF4_def`,
  `walkerChristoffel`, `walkerChristoffel_def`, `walkerChristoffel_comm`,
  `walkerChristoffel_one_two_two`, `walkerChristoffel_zero_three_three`,
  `walkerChristoffel_eq_zero_of_ne`,
  `leviCivitaConnection_walkerNondegenerateMetric_openVectorField`,
  `leviCivitaConnection_walkerNondegenerateMetric_coordBasis`,
  `isWalkerFourManifold_walkerNondegenerateMetric`, `alongCurve_walkerNondegenerateMetric`
- `PseudoRiemannian.walkerDeSitterQuadric`, `walkerHyperbolicQuadric`, `walkerLightCone`,
  `mem_walkerDeSitterQuadric_iff`, `mem_walkerHyperbolicQuadric_iff`, `mem_walkerLightCone_iff`,
  `walkerTangentDeSitterQuadric`, `walkerTangentHyperbolicQuadric`, `walkerTangentLightCone`,
  `mem_walkerTangentDeSitterQuadric_iff`, `mem_walkerTangentHyperbolicQuadric_iff`,
  `mem_walkerTangentLightCone_iff`,
  `walkerCrossCofactor`, `walkerCrossCofactor_def`, `walkerCross`, `walkerCross_def`,
  `walkerCross_apply`, `walkerBilin_walkerCross`, `walkerBilin_left_walkerCross`,
  `walkerBilin_mid_walkerCross`, `walkerBilin_right_walkerCross`,
  `walkerBilin_walkerCross_self`, `walkerBilin_walkerCross_self_eq_gramDet`
-/

public section

open Bundle FiberBundle Filter Function Manifold Module Set TauCeti TauCeti.Manifold
  TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Walker Four-Manifolds -/

section WalkerDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth nondegenerate metric `g` on a 4-dimensional smooth manifold `M` defines a **Walker
four-manifold** if `g` has neutral signature `(2, 2)` everywhere and admits a smooth rank-2
distribution `D` that is totally null (`g|_{D × D} = 0`) and parallel with respect to the
Levi-Civita connection of `g`. -/
def IsWalkerFourManifold (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  Module.finrank ℝ E = 4 ∧
    (∀ x : M, g.signature x = (2, 2)) ∧
    ∃ D : Π x : M, Submodule ℝ (TangentSpace I x),
      TauCeti.IsContMDiffDistribution I ∞ 2 D ∧
        (∀ (x : M) (u v : TangentSpace I x), u ∈ D x → v ∈ D x → g x u v = 0) ∧
        (∀ (V : Set M) (X Y : Π x : M, TangentSpace I x),
          IsOpen V → CMDiff[V] 1 (T% Y) → (∀ x ∈ V, Y x ∈ D x) →
            ∀ x ∈ V, g.leviCivitaConnection Y x (X x) ∈ D x)

/-- Unfolding lemma for `PseudoRiemannian.IsWalkerFourManifold`. -/
theorem isWalkerFourManifold_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsWalkerFourManifold g ↔
      Module.finrank ℝ E = 4 ∧
        (∀ x : M, g.signature x = (2, 2)) ∧
        ∃ D : Π x : M, Submodule ℝ (TangentSpace I x),
          TauCeti.IsContMDiffDistribution I ∞ 2 D ∧
            (∀ (x : M) (u v : TangentSpace I x), u ∈ D x → v ∈ D x → g x u v = 0) ∧
            (∀ (V : Set M) (X Y : Π x : M, TangentSpace I x),
              IsOpen V → CMDiff[V] 1 (T% Y) → (∀ x ∈ V, Y x ∈ D x) →
                ∀ x ∈ V, g.leviCivitaConnection Y x (X x) ∈ D x) :=
  Iff.rfl

/-- Characterization of `PseudoRiemannian.IsWalkerFourManifold` via signature `(2, 2)` and a
smooth rank-2 totally null parallel distribution. -/
theorem isWalkerFourManifold_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsWalkerFourManifold g ↔
      Module.finrank ℝ E = 4 ∧
        (∀ x : M, g.signature x = (2, 2)) ∧
        ∃ D : Π x : M, Submodule ℝ (TangentSpace I x),
          TauCeti.IsContMDiffDistribution I ∞ 2 D ∧
            (∀ (x : M) (u v : TangentSpace I x), u ∈ D x → v ∈ D x → g x u v = 0) ∧
            (∀ (V : Set M) (X Y : Π x : M, TangentSpace I x),
              IsOpen V → CMDiff[V] 1 (T% Y) → (∀ x ∈ V, Y x ∈ D x) →
                ∀ x ∈ V, g.leviCivitaConnection Y x (X x) ∈ D x) :=
  Iff.rfl

end WalkerDefinition

/-! ### 2. Strictly Walker Coordinate Matrix, Inverse, and Bilinear Form -/

section WalkerMatrix

/-- Local coordinate matrix of the one-function strictly Walker 4-metric (`g_{22} = g_{33} = 0`)
with potential `f(x², x³)`: `g_{02} = g_{20} = 1`, `g_{13} = g_{31} = 1`,
`g_{23} = g_{32} = f (x 2) (x 3)`, and all other entries `0`. -/
def walkerMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, f (x 2) (x 3)], ![0, 1, f (x 2) (x 3), 0]]

/-- Unfolding lemma for `PseudoRiemannian.walkerMetricMatrix`. -/
theorem walkerMetricMatrix_def (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerMetricMatrix f x =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, f (x 2) (x 3)],
        ![0, 1, f (x 2) (x 3), 0]] := by
  rfl

/-- Explicit inverse matrix of `walkerMetricMatrix f x`. -/
def walkerInvMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, -f (x 2) (x 3), 1, 0], ![-f (x 2) (x 3), 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

/-- Unfolding lemma for `PseudoRiemannian.walkerInvMetricMatrix`. -/
theorem walkerInvMetricMatrix_def (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerInvMetricMatrix f x =
      Matrix.of ![![0, -f (x 2) (x 3), 1, 0], ![-f (x 2) (x 3), 0, 0, 1],
        ![1, 0, 0, 0], ![0, 1, 0, 0]] := by
  rfl

/-- `walkerMetricMatrix f x` is symmetric. -/
theorem isSymm_walkerMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (walkerMetricMatrix f x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `walkerInvMetricMatrix f x` is symmetric. -/
theorem isSymm_walkerInvMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (walkerInvMetricMatrix f x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `walkerMetricMatrix f x` equals `1`. -/
theorem det_walkerMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (walkerMetricMatrix f x).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [walkerMetricMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.succ]
  norm_num

/-- Right inverse identity `walkerMetricMatrix f x * walkerInvMetricMatrix f x = 1`. -/
theorem walkerMetricMatrix_mul_walkerInvMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerMetricMatrix f x * walkerInvMetricMatrix f x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkerMetricMatrix, walkerInvMetricMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Left inverse identity `walkerInvMetricMatrix f x * walkerMetricMatrix f x = 1`. -/
theorem walkerInvMetricMatrix_mul_walkerMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerInvMetricMatrix f x * walkerMetricMatrix f x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkerMetricMatrix, walkerInvMetricMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Matrix inverse formula `(walkerMetricMatrix f x)⁻¹ = walkerInvMetricMatrix f x`. -/
theorem inv_walkerMetricMatrix (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (walkerMetricMatrix f x)⁻¹ = walkerInvMetricMatrix f x :=
  Matrix.inv_eq_right_inv (walkerMetricMatrix_mul_walkerInvMetricMatrix f x)

/-- Pointwise Walker symmetric bilinear form `u ⬝ᵥ (walkerMetricMatrix f x *ᵥ v)` on `Fin 4 → ℝ`. -/
def walkerBilin (f : ℝ → ℝ → ℝ) (x u v : Fin 4 → ℝ) : ℝ :=
  u ⬝ᵥ (walkerMetricMatrix f x *ᵥ v)

/-- Unfolding lemma for `PseudoRiemannian.walkerBilin`. -/
theorem walkerBilin_def (f : ℝ → ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    walkerBilin f x u v = u ⬝ᵥ (walkerMetricMatrix f x *ᵥ v) := by
  rfl

/-- Coordinate expansion of `walkerBilin f x u v`. -/
theorem walkerBilin_eq (f : ℝ → ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    walkerBilin f x u v =
      u 0 * v 2 + u 1 * v 3 + u 2 * v 0 + u 3 * v 1 +
        f (x 2) (x 3) * (u 2 * v 3 + u 3 * v 2) := by
  simp only [walkerBilin, dotProduct, Matrix.mulVec, Fin.sum_univ_four, walkerMetricMatrix,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Quadratic form expansion of `walkerBilin f x u u`. -/
theorem walkerBilin_self (f : ℝ → ℝ → ℝ) (x u : Fin 4 → ℝ) :
    walkerBilin f x u u =
      2 * (u 0 * u 2 + u 1 * u 3 + f (x 2) (x 3) * u 2 * u 3) := by
  rw [walkerBilin_eq]
  ring

/-- Symmetry of `walkerBilin f x`. -/
theorem walkerBilin_comm (f : ℝ → ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    walkerBilin f x u v = walkerBilin f x v u := by
  rw [walkerBilin_eq, walkerBilin_eq]
  ring

theorem walkerBilin_add_left (f : ℝ → ℝ → ℝ) (x u₁ u₂ v : Fin 4 → ℝ) :
    walkerBilin f x (u₁ + u₂) v = walkerBilin f x u₁ v + walkerBilin f x u₂ v := by
  simp only [walkerBilin_eq, Pi.add_apply]; ring

theorem walkerBilin_add_right (f : ℝ → ℝ → ℝ) (x u v₁ v₂ : Fin 4 → ℝ) :
    walkerBilin f x u (v₁ + v₂) = walkerBilin f x u v₁ + walkerBilin f x u v₂ := by
  simp only [walkerBilin_eq, Pi.add_apply]; ring

theorem walkerBilin_sub_left (f : ℝ → ℝ → ℝ) (x u₁ u₂ v : Fin 4 → ℝ) :
    walkerBilin f x (u₁ - u₂) v = walkerBilin f x u₁ v - walkerBilin f x u₂ v := by
  simp only [walkerBilin_eq, Pi.sub_apply]; ring

theorem walkerBilin_sub_right (f : ℝ → ℝ → ℝ) (x u v₁ v₂ : Fin 4 → ℝ) :
    walkerBilin f x u (v₁ - v₂) = walkerBilin f x u v₁ - walkerBilin f x u v₂ := by
  simp only [walkerBilin_eq, Pi.sub_apply]; ring

theorem walkerBilin_smul_left (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (c : ℝ) (u v : Fin 4 → ℝ) :
    walkerBilin f x (c • u) v = c * walkerBilin f x u v := by
  simp only [walkerBilin_eq, Pi.smul_apply, smul_eq_mul]; ring

theorem walkerBilin_smul_right (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (c : ℝ) (u v : Fin 4 → ℝ) :
    walkerBilin f x u (c • v) = c * walkerBilin f x u v := by
  simp only [walkerBilin_eq, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem walkerBilin_zero_left (f : ℝ → ℝ → ℝ) (x v : Fin 4 → ℝ) :
    walkerBilin f x 0 v = 0 := by
  simp [walkerBilin_eq]

@[simp, grind =]
theorem walkerBilin_zero_right (f : ℝ → ℝ → ℝ) (x u : Fin 4 → ℝ) :
    walkerBilin f x u 0 = 0 := by
  simp [walkerBilin_eq]

/-! ### 3. Neutral Frame, Smooth Metric, and Canonical Parallel Null Distribution -/

/-- Explicit `walkerBilin`-orthogonal neutral frame of norms `(+2, +2, -2, -2)` at `x`. -/
def walkerNeutralFrame (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![ ![1, 0, 1, 0], ![-f (x 2) (x 3), 1, 0, 1], ![1, 0, -1, 0], ![f (x 2) (x 3), 1, 0, -1] ]

/-- Unfolding lemma for `PseudoRiemannian.walkerNeutralFrame`. -/
theorem walkerNeutralFrame_def (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerNeutralFrame f x =
      ![ ![1, 0, 1, 0], ![-f (x 2) (x 3), 1, 0, 1], ![1, 0, -1, 0],
        ![f (x 2) (x 3), 1, 0, -1] ] := by
  rfl

/-- `walkerNeutralFrame f x` is mutually orthogonal under `walkerBilin f x` with squared norms
`+2, +2, -2, -2`. -/
theorem walkerBilin_walkerNeutralFrame (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    walkerBilin f x (walkerNeutralFrame f x i) (walkerNeutralFrame f x j) =
      if i = j then (![2, 2, -2, -2] : Fin 4 → ℝ) i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [walkerBilin_eq, walkerNeutralFrame] <;> ring

private abbrev walkerProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private def walkerBilin0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (walkerProj 0).smulRight (walkerProj 2) + (walkerProj 2).smulRight (walkerProj 0) +
    (walkerProj 1).smulRight (walkerProj 3) + (walkerProj 3).smulRight (walkerProj 1)

private def walkerBilin1 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (walkerProj 2).smulRight (walkerProj 3) + (walkerProj 3).smulRight (walkerProj 2)

private def walkerBilinCLM (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  walkerBilin0 + f (x 2) (x 3) • walkerBilin1

private theorem walkerBilinCLM_apply (f : ℝ → ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    walkerBilinCLM f x u v = walkerBilin f x u v := by
  simp only [walkerBilinCLM, walkerBilin0, walkerBilin1, walkerBilin_eq,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem isSymm_walkerBilinCLM (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (walkerBilinCLM f x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, walkerBilinCLM_apply]
    exact walkerBilin_comm f x u v⟩

private theorem nondegenerate_walkerBilinCLM (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (walkerBilinCLM f x).toBilinForm.Nondegenerate := by
  have hsep : (walkerBilinCLM f x).toBilinForm.SeparatingLeft := by
    intro u hu
    have h0 := hu (Pi.single 0 1)
    have h1 := hu (Pi.single 1 1)
    have h2 := hu (Pi.single 2 1)
    have h3 := hu (Pi.single 3 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, walkerBilinCLM_apply, walkerBilin_eq,
      Pi.single_apply] at h0 h1 h2 h3
    have hu2 : u 2 = 0 := by simpa [Fin.ext_iff] using h0
    have hu3 : u 3 = 0 := by simpa [Fin.ext_iff] using h1
    have hu0 : u 0 = 0 := by simpa [Fin.ext_iff, hu3] using h2
    have hu1 : u 1 = 0 := by simpa [Fin.ext_iff, hu2] using h3
    ext i
    fin_cases i <;> simp [hu0, hu1, hu2, hu3]
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    have := hv u
    simpa [ContinuousLinearMap.toBilinForm_apply, walkerBilinCLM_apply,
      walkerBilin_comm] using this⟩

private theorem open4_chartAt_source {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x : U) :
    (chartAt (Fin 4 → ℝ) x).source = Set.univ := by
  ext y
  simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]

private theorem open4_extChartAt_source {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x : U) :
    (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).source = Set.univ := by
  rw [extChartAt_source, open4_chartAt_source]

private theorem open4_extChartAt_symm_coe {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x : U)
    {z : Fin 4 → ℝ} (hz : z ∈ U) :
    ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z : Fin 4 → ℝ) = z :=
  Opens.coe_extChartAt_symm_apply U x (by rwa [Opens.extChartAt_opens_target])

private theorem open4_extChartAt_symm_eq {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x : U)
    {z : Fin 4 → ℝ} (hz : z ∈ U) :
    (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z = ⟨z, hz⟩ :=
  Subtype.ext (open4_extChartAt_symm_coe x hz)

private theorem open4_tangentCoordChange_eq_id {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (a z q : U) :
    tangentCoordChange 𝓘(ℝ, Fin 4 → ℝ) a z q = ContinuousLinearMap.id ℝ (Fin 4 → ℝ) := by
  have hev : (extChartAt 𝓘(ℝ, Fin 4 → ℝ) z ∘
      (extChartAt 𝓘(ℝ, Fin 4 → ℝ) a).symm) =ᶠ[𝓝 (q : Fin 4 → ℝ)] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with r hr
    simp only [Function.comp_apply, id_eq]
    exact open4_extChartAt_symm_coe a hr
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ 𝓘(ℝ, Fin 4 → ℝ),
    fderivWithin_univ]
  change fderiv ℝ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) z ∘ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) a).symm)
    (q : Fin 4 → ℝ) = ContinuousLinearMap.id ℝ (Fin 4 → ℝ)
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_id (q : Fin 4 → ℝ)).fderiv

private theorem open4_trivializationAt_baseSet {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x : U) :
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).baseSet = Set.univ := by
  rw [TangentBundle.trivializationAt_baseSet, open4_chartAt_source]

private theorem open4_trivializationAt_symmL {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (x y : U) (v : Fin 4 → ℝ) :
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symmL ℝ y v = v := by
  have hy : y ∈ (chartAt (Fin 4 → ℝ) x).source := by
    rw [open4_chartAt_source]; exact Set.mem_univ y
  rw [TangentBundle.symmL_trivializationAt_eq_core hy, tangentBundleCore_coordChange_achart]
  exact DFunLike.congr_fun (open4_tangentCoordChange_eq_id x y y) v

private theorem open4_trivializationAt_symm {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (x y : U) (v : Fin 4 → ℝ) :
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symm y v = v := by
  have hy : y ∈ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).baseSet := by
    rw [open4_trivializationAt_baseSet]; exact Set.mem_univ y
  rw [← (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).symmL_apply
    (R := ℝ) hy v]
  exact open4_trivializationAt_symmL x y v

private theorem open4_trivializationAt_continuousLinearMapAt
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (x y : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).continuousLinearMapAt ℝ y v =
      v := by
  have hy : y ∈ (chartAt (Fin 4 → ℝ) x).source := by
    rw [open4_chartAt_source]; exact Set.mem_univ y
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
    tangentBundleCore_coordChange_achart]
  exact DFunLike.congr_fun (open4_tangentCoordChange_eq_id y x y) v

/-- Smooth nondegenerate one-function strictly Walker metric (`g_{22} = g_{33} = 0`) on an open
subset `U : TopologicalSpace.Opens (Fin 4 → ℝ)` with smooth potential `f(x², x³)` on `U`. -/
def walkerNondegenerateMetric (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) where
  toContMDiffSection :=
    ⟨fun x ↦ walkerBilinCLM f (x : Fin 4 → ℝ), by
      intro x₀
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, ?_⟩
      let G' : (y : U) → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ :=
        fun y ↦ walkerBilinCLM f (y : Fin 4 → ℝ)
      have heq : (fun y : U ↦ ContinuousLinearMap.inCoordinates (Fin 4 → ℝ)
          (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) ((Fin 4 → ℝ) →L[ℝ] ℝ)
          (fun z : U ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) z →L[ℝ] ℝ) x₀ y x₀ y (G' y)) =
          fun y : U ↦ walkerBilinCLM f (y : Fin 4 → ℝ) := by
        funext y
        ext u v
        have hy : y ∈
            (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).baseSet := by
          rw [open4_trivializationAt_baseSet]; exact Set.mem_univ y
        have hy_triv : y ∈ (trivializationAt ℝ (Trivial U ℝ) x₀).baseSet := by simp
        rw [inCoordinates_apply_eq₂ hy hy hy_triv, open4_trivializationAt_symm,
          open4_trivializationAt_symm]
        simp [Trivial.eq_trivialization, G']
        rfl
      rw [heq]
      have hG : ContDiffOn ℝ ∞ (walkerBilinCLM f) U := by
        have hfun : walkerBilinCLM f =
            fun x ↦ walkerBilin0 + f (x 2) (x 3) • walkerBilin1 := rfl
        rw [hfun]
        exact contDiffOn_const.add (hf.smul contDiffOn_const)
      exact (hG.contDiffAt (U.isOpen.mem_nhds x₀.property)).contMDiffAt.comp x₀
        contMDiff_subtypeVal.contMDiffAt⟩
  symm x := isSymm_walkerBilinCLM f (x : Fin 4 → ℝ)
  nondegenerate x := nondegenerate_walkerBilinCLM f (x : Fin 4 → ℝ)

@[simp, grind =]
theorem walkerNondegenerateMetric_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    walkerNondegenerateMetric U f hf x u v = walkerBilin f (x : Fin 4 → ℝ) u v := by
  let u' : Fin 4 → ℝ := u
  let v' : Fin 4 → ℝ := v
  change walkerBilinCLM f (x : Fin 4 → ℝ) u' v' = walkerBilin f (x : Fin 4 → ℝ) u' v'
  exact walkerBilinCLM_apply f (x : Fin 4 → ℝ) u' v'

private def walkerOrthoVec (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  (Real.sqrt 2 / 2) • walkerNeutralFrame f x i

private theorem walkerBilin_walkerOrthoVec (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    walkerBilin f x (walkerOrthoVec f x i) (walkerOrthoVec f x j) =
      if i = j then (![1, 1, -1, -1] : Fin 4 → ℝ) i else 0 := by
  simp only [walkerOrthoVec, walkerBilin_smul_left, walkerBilin_smul_right,
    walkerBilin_walkerNeutralFrame]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  split_ifs with hij
  · subst hij
    fin_cases i <;> simp <;> linear_combination (1 / 2 : ℝ) * hsq
  · simp

private theorem linearIndependent_walkerOrthoVec (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    LinearIndependent ℝ (walkerOrthoVec f x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : walkerBilin f x (∑ i : Fin 4, c i • walkerOrthoVec f x i) (walkerOrthoVec f x j) =
      0 := by
    rw [hc, walkerBilin_zero_left]
  simp only [Fin.sum_univ_four, walkerBilin_add_left, walkerBilin_smul_left,
    walkerBilin_walkerOrthoVec] at h0
  fin_cases j <;> (simp at h0; simpa using h0)

private def walkerOrthoBasis (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ) (x : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_walkerOrthoVec f (x : Fin 4 → ℝ))
    (by
      change Fintype.card (Fin 4) = Module.finrank ℝ (Fin 4 → ℝ)
      rw [Fintype.card_fin, Module.finrank_fin_fun])

private theorem walkerOrthoBasis_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : ℝ → ℝ → ℝ) (x : U) (i : Fin 4) :
    (walkerOrthoBasis U f x i : Fin 4 → ℝ) = walkerOrthoVec f (x : Fin 4 → ℝ) i := by
  dsimp only [walkerOrthoBasis]
  erw [coe_basisOfLinearIndependentOfCardEqFinrank]

private theorem walker_signature_eq_of_ortho_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    g.signature x =
      ((Finset.univ.filter fun i ↦ 0 < ε i).card,
        (Finset.univ.filter fun i ↦ ε i < 0).card) := by
  classical
  have : FiniteDimensional ℝ (TangentSpace I x) := Module.Finite.of_basis b
  let B := (g x).toBilinForm
  let Q := B.toQuadraticMap
  let P : Finset ι := Finset.univ.filter fun i ↦ 0 < ε i
  let N : Finset ι := Finset.univ.filter fun i ↦ ε i < 0
  have hP_le : P.card ≤ sigPos Q := by
    rw [← Fintype.card_coe]
    refine LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B (v :=
      fun i : P ↦ b i.val)
      (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
      simp only [Function.onFun, B, ContinuousLinearMap.toBilinForm_apply]
      rw [hb, ite_eq_right_iff.2 fun h ↦ (hij' h).elim]
    · have hi : 0 < ε i.val := (Finset.mem_filter.mp i.property).2
      simpa only [B, ContinuousLinearMap.toBilinForm_apply, hb, ite_true] using hi
  have hN_le : N.card ≤ sigNeg Q := by
    rw [← Fintype.card_coe]
    refine LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B (v :=
      fun i : N ↦ b i.val)
      (fun i j hij ↦ ?_) (fun i ↦ ?_)
    · have hij' : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
      simp only [Function.onFun, B, ContinuousLinearMap.toBilinForm_apply]
      rw [hb, ite_eq_right_iff.2 fun h ↦ (hij' h).elim]
    · have hi : ε i.val < 0 := (Finset.mem_filter.mp i.property).2
      simpa only [B, ContinuousLinearMap.toBilinForm_apply, hb, ite_true] using hi
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : P ∪ N = Finset.univ := by
    ext i
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases sq_eq_one_iff.mp (hε i) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hcard : P.card + N.card = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hQnd : Q.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum : sigPos Q + sigNeg Q = Fintype.card ι := by
    rw [QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQnd, Module.finrank_eq_card_basis b]
  have hsig_pos : sigPos Q = P.card := by omega
  have hsig_neg : sigNeg Q = N.card := by omega
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst]; exact hsig_pos)
    (by rw [ContMDiffNondegenerateMetric.signature_snd]; exact hsig_neg)

/-- The local strictly Walker metric `walkerNondegenerateMetric U f hf` has neutral signature
`(2, 2)` at every point of `U`. -/
theorem signature_walkerNondegenerateMetric (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U) :
    (walkerNondegenerateMetric U f hf).signature x = (2, 2) := by
  let ε : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [ε]
  have hb : ∀ i j,
      walkerNondegenerateMetric U f hf x (walkerOrthoBasis U f x i) (walkerOrthoBasis U f x j) =
        if i = j then ε i else 0 := by
    intro i j
    rw [walkerNondegenerateMetric_apply, walkerOrthoBasis_apply, walkerOrthoBasis_apply]
    exact walkerBilin_walkerOrthoVec f (x : Fin 4 → ℝ) i j
  rw [walker_signature_eq_of_ortho_basis (walkerNondegenerateMetric U f hf)
    (walkerOrthoBasis U f x) ε hε hb]
  have hP : (Finset.univ.filter fun i : Fin 4 ↦ 0 < ε i) = {0, 1} := by
    ext i; fin_cases i <;> simp [ε]
  have hN : (Finset.univ.filter fun i : Fin 4 ↦ ε i < 0) = {2, 3} := by
    ext i; fin_cases i <;> simp [ε]
  rw [hP, hN]
  decide

/-- View a vector-valued map `V : (Fin 4 → ℝ) → Fin 4 → ℝ` as a tangent vector field on an open
subset `U : TopologicalSpace.Opens (Fin 4 → ℝ)`. -/
def walkerOpenVectorField (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ) : Π x : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  fun x ↦ V (x : Fin 4 → ℝ)

/-- Evaluation formula for `PseudoRiemannian.walkerOpenVectorField`. -/
@[simp]
theorem walkerOpenVectorField_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (V : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : U) :
    walkerOpenVectorField U V x = V (x : Fin 4 → ℝ) := by
  rfl

private theorem contMDiff_walkerOpenVectorField {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {V : (Fin 4 → ℝ) → Fin 4 → ℝ} (hV : ContDiffOn ℝ ∞ V U) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞
      (T% (walkerOpenVectorField U V)) := by
  intro x
  rw [Bundle.contMDiffAt_section_iff]
  have heq : (fun y : U ↦ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x
      ⟨y, walkerOpenVectorField U V y⟩).2) = fun y : U ↦ V (y : Fin 4 → ℝ) := by
    funext y
    have hy : y ∈
        (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).baseSet := by
      rw [open4_trivializationAt_baseSet]; exact Set.mem_univ y
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy]
    exact open4_trivializationAt_continuousLinearMapAt x y (walkerOpenVectorField U V y)
  rw [heq]
  exact (hV.contDiffAt (U.isOpen.mem_nhds x.property)).contMDiffAt.comp x
    contMDiff_subtypeVal.contMDiffAt

/-- The canonical rank-2 null plane distribution `span {e₀, e₁}` on `U : Opens (Fin 4 → ℝ)`. -/
def walkerNullPlaneDistribution (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    Π x : U, Submodule ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  fun _ ↦ Submodule.span ℝ {Pi.single 0 1, Pi.single 1 1}

/-- Membership in `walkerNullPlaneDistribution U x` is characterized by vanishing of the last two
coordinates `v 2 = 0` and `v 3 = 0`. -/
@[simp, grind =]
theorem mem_walkerNullPlaneDistribution_iff (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v ∈ walkerNullPlaneDistribution U x ↔ v 2 = 0 ∧ v 3 = 0 := by
  let v' : Fin 4 → ℝ := v
  change v' ∈ Submodule.span ℝ ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 4 → ℝ)) ↔
    v' 2 = 0 ∧ v' 3 = 0
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, hab⟩
    rw [← hab]
    simp
  · rintro ⟨hv2, hv3⟩
    refine ⟨v' 0, v' 1, ?_⟩
    ext i
    fin_cases i <;> simp [hv2, hv3]

/-- `walkerNullPlaneDistribution U` is a smooth rank-2 distribution on `U`. -/
theorem isContMDiffDistribution_walkerNullPlaneDistribution
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, Fin 4 → ℝ) ∞ 2 (walkerNullPlaneDistribution U) := by
  let X : Fin 2 → Π x : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
    ![walkerOpenVectorField U (fun _ ↦ Pi.single 0 1),
      walkerOpenVectorField U (fun _ ↦ Pi.single 1 1)]
  refine IsDistributionFrameOn.isContMDiffDistribution (X := X)
    ⟨fun i ↦ ?_, fun {x} _ ↦ ?_, fun {x} _ ↦ ?_⟩
  · fin_cases i <;> exact (contMDiff_walkerOpenVectorField contDiffOn_const).contMDiffOn
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc_fn : c 0 • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) +
        c 1 • (Pi.single 1 (1 : ℝ) : Fin 4 → ℝ) = 0 := by
      have hc0 : c 0 • X 0 x + c 1 • X 1 x = 0 := by
        simpa [Fin.sum_univ_two] using hc
      have hX0 : (X 0 x : Fin 4 → ℝ) = Pi.single 0 1 := by
        change walkerOpenVectorField U (fun _ ↦ Pi.single 0 1) x = _
        rw [walkerOpenVectorField_apply]
      have hX1 : (X 1 x : Fin 4 → ℝ) = Pi.single 1 1 := by
        change walkerOpenVectorField U (fun _ ↦ Pi.single 1 1) x = _
        rw [walkerOpenVectorField_apply]
      change c 0 • (X 0 x : Fin 4 → ℝ) + c 1 • (X 1 x : Fin 4 → ℝ) = 0 at hc0
      rwa [← hX0, ← hX1]
    have h0 : c 0 = 0 := by
      have h := congr_fun hc_fn 0
      simpa [Pi.single_apply] using h
    have h1 : c 1 = 0 := by
      have h := congr_fun hc_fn 1
      simpa [Pi.single_apply] using h
    fin_cases i
    · simpa using h0
    · simpa using h1
  · have hrange : Set.range (fun i : Fin 2 ↦ X i x) =
        ({Pi.single 0 (1 : ℝ), Pi.single 1 (1 : ℝ)} :
          Set (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)) := by
      ext w
      simp only [Set.mem_range, Fin.exists_fin_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
        walkerOpenVectorField_apply]
      constructor
      · rintro (h | h)
        · rw [← h]; exact Set.mem_insert _ _
        · rw [← h]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · intro hw
        rcases Set.mem_insert_iff.mp hw with h | hw'
        · exact Or.inl h.symm
        · exact Or.inr (Set.mem_singleton_iff.mp hw').symm
    rw [walkerNullPlaneDistribution, hrange]

end WalkerMatrix

/-! ### 4. Christoffel Symbols, Levi-Civita Connection, and Covariant Derivative Along a Curve -/

section WalkerLeviCivita

/-- Partial derivative `∂f/∂x² (x², x³)` (denoted `f₃` in 1-based coordinate indexing). -/
def walkerF3 (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t ↦ f t (x 3)) (x 2)

/-- Unfolding lemma for `PseudoRiemannian.walkerF3`. -/
theorem walkerF3_def (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerF3 f x = deriv (fun t ↦ f t (x 3)) (x 2) := by
  rfl

/-- Partial derivative `∂f/∂x³ (x², x³)` (denoted `f₄` in 1-based coordinate indexing). -/
def walkerF4 (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t ↦ f (x 2) t) (x 3)

/-- Unfolding lemma for `PseudoRiemannian.walkerF4`. -/
theorem walkerF4_def (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerF4 f x = deriv (fun t ↦ f (x 2) t) (x 3) := by
  rfl

/-- Coordinate Christoffel symbols `Γ^k_{ij}` of the Walker metric: `Γ¹₂₂ = f₃`, `Γ⁰₃₃ = f₄`,
and all other components `0`. -/
def walkerChristoffel (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 4) : ℝ :=
  if k = 1 ∧ i = 2 ∧ j = 2 then walkerF3 f x
  else if k = 0 ∧ i = 3 ∧ j = 3 then walkerF4 f x
  else 0

/-- Unfolding lemma for `PseudoRiemannian.walkerChristoffel`. -/
theorem walkerChristoffel_def (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 4) :
    walkerChristoffel f x k i j =
      if k = 1 ∧ i = 2 ∧ j = 2 then walkerF3 f x
      else if k = 0 ∧ i = 3 ∧ j = 3 then walkerF4 f x
      else 0 := by
  rfl

/-- Symmetry of `walkerChristoffel f x k i j` in the lower indices `i` and `j`. -/
theorem walkerChristoffel_comm (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 4) :
    walkerChristoffel f x k i j = walkerChristoffel f x k j i := by
  simp only [walkerChristoffel_def]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem walkerChristoffel_one_two_two (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerChristoffel f x 1 2 2 = walkerF3 f x := by
  simp [walkerChristoffel]

@[simp, grind =]
theorem walkerChristoffel_zero_three_three (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    walkerChristoffel f x 0 3 3 = walkerF4 f x := by
  simp [walkerChristoffel]

/-- Vanishing of `walkerChristoffel f x k i j` outside `(1, 2, 2)` and `(0, 3, 3)`. -/
theorem walkerChristoffel_eq_zero_of_ne (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) {k i j : Fin 4}
    (h1 : ¬(k = 1 ∧ i = 2 ∧ j = 2)) (h0 : ¬(k = 0 ∧ i = 3 ∧ j = 3)) :
    walkerChristoffel f x k i j = 0 := by
  simp [walkerChristoffel_def, h1, h0]

private theorem walkerMetric_eq_walkerBilinCLM (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U)
    (x : U) (u v : Fin 4 → ℝ) :
    walkerNondegenerateMetric U f hf x u v = walkerBilinCLM f (x : Fin 4 → ℝ) u v := by
  let u' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := u
  let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := v
  change walkerNondegenerateMetric U f hf x u' v' = walkerBilinCLM f (x : Fin 4 → ℝ) u v
  rw [walkerNondegenerateMetric_apply, walkerBilinCLM_apply]

private theorem fderiv_potential_apply {U : TopologicalSpace.Opens (Fin 4 → ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (w : Fin 4 → ℝ) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ f (y 2) (y 3)) x w =
      w 2 * walkerF3 f x + w 3 * walkerF4 f x := by
  let gφ : (Fin 4 → ℝ) → ℝ := fun y ↦ f (y 2) (y 3)
  have hgφ : DifferentiableAt ℝ gφ x :=
    (hf.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hline (i : Fin 4) :
      HasDerivAt (fun t : ℝ ↦ gφ (x + t • Pi.single i 1))
        (fderiv ℝ gφ x (Pi.single i 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add x
    have hg0 : HasFDerivAt gφ (fderiv ℝ gφ x) (x + (0 : ℝ) • Pi.single i 1) := by
      rw [zero_smul, add_zero]
      exact hgφ.hasFDerivAt
    exact hg0.comp_hasDerivAt 0 h1
  have h0 : fderiv ℝ gφ x (Pi.single 0 1) = 0 := by
    have heq : (fun t : ℝ ↦ gφ (x + t • Pi.single 0 1)) = fun _ ↦ f (x 2) (x 3) := by
      ext t; simp [gφ]
    have hd := hline 0
    rw [heq] at hd
    exact ((hasDerivAt_const 0 (f (x 2) (x 3))).unique hd).symm
  have h1 : fderiv ℝ gφ x (Pi.single 1 1) = 0 := by
    have heq : (fun t : ℝ ↦ gφ (x + t • Pi.single 1 1)) = fun _ ↦ f (x 2) (x 3) := by
      ext t; simp [gφ]
    have hd := hline 1
    rw [heq] at hd
    exact ((hasDerivAt_const 0 (f (x 2) (x 3))).unique hd).symm
  have h2 : fderiv ℝ gφ x (Pi.single 2 1) = walkerF3 f x := by
    have heq : (fun t : ℝ ↦ gφ (x + t • Pi.single 2 1)) = fun t ↦ f (x 2 + t) (x 3) := by
      ext t; simp [gφ]
    have hd := hline 2
    rw [heq] at hd
    have hsub : HasDerivAt (fun s : ℝ ↦ s - x 2) 1 (x 2) := by
      simpa using (hasDerivAt_id (x 2)).sub_const (x 2)
    have hd0 : HasDerivAt (fun t : ℝ ↦ f (x 2 + t) (x 3))
        (fderiv ℝ gφ x (Pi.single 2 1)) (x 2 - x 2) := by
      rw [sub_self]; exact hd
    have hd' : HasDerivAt (fun s : ℝ ↦ f s (x 3)) (fderiv ℝ gφ x (Pi.single 2 1)) (x 2) := by
      have hc := HasDerivAt.comp (x 2) (h := fun s : ℝ ↦ s - x 2) hd0 hsub
      rw [mul_one] at hc
      convert hc using 1
      ext s
      simp [add_sub_cancel]
    exact hd'.deriv.symm
  have h3 : fderiv ℝ gφ x (Pi.single 3 1) = walkerF4 f x := by
    have heq : (fun t : ℝ ↦ gφ (x + t • Pi.single 3 1)) = fun t ↦ f (x 2) (x 3 + t) := by
      ext t; simp [gφ]
    have hd := hline 3
    rw [heq] at hd
    have hsub : HasDerivAt (fun s : ℝ ↦ s - x 3) 1 (x 3) := by
      simpa using (hasDerivAt_id (x 3)).sub_const (x 3)
    have hd0 : HasDerivAt (fun t : ℝ ↦ f (x 2) (x 3 + t))
        (fderiv ℝ gφ x (Pi.single 3 1)) (x 3 - x 3) := by
      rw [sub_self]; exact hd
    have hd' : HasDerivAt (fun s : ℝ ↦ f (x 2) s) (fderiv ℝ gφ x (Pi.single 3 1)) (x 3) := by
      have hc := HasDerivAt.comp (x 3) (h := fun s : ℝ ↦ s - x 3) hd0 hsub
      rw [mul_one] at hc
      convert hc using 1
      ext s
      simp [add_sub_cancel]
    exact hd'.deriv.symm
  have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 +
      w 2 • Pi.single 2 1 + w 3 • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp
  calc
    fderiv ℝ gφ x w =
        fderiv ℝ gφ x (w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 +
          w 2 • Pi.single 2 1 + w 3 • Pi.single 3 1) := by rw [← hw]
    _ = w 0 * fderiv ℝ gφ x (Pi.single 0 1) + w 1 * fderiv ℝ gφ x (Pi.single 1 1) +
          w 2 * fderiv ℝ gφ x (Pi.single 2 1) + w 3 * fderiv ℝ gφ x (Pi.single 3 1) := by
        simp only [map_add, map_smul, smul_eq_mul]
    _ = w 2 * walkerF3 f x + w 3 * walkerF4 f x := by
        rw [h0, h1, h2, h3]; ring

private theorem fderiv_walkerBilinCLM {U : TopologicalSpace.Opens (Fin 4 → ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (a u v : Fin 4 → ℝ) :
    fderiv ℝ (walkerBilinCLM f) x a u v =
      (a 2 * walkerF3 f x + a 3 * walkerF4 f x) * (u 2 * v 3 + u 3 * v 2) := by
  let gφ : (Fin 4 → ℝ) → ℝ := fun y ↦ f (y 2) (y 3)
  have hgφ : DifferentiableAt ℝ gφ x :=
    (hf.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  let L : ℝ →L[ℝ] ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight walkerBilin1
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ L (gφ y)) (L.comp (fderiv ℝ gφ x)) x :=
    L.hasFDerivAt.comp x hgφ.hasFDerivAt
  have hfun : (fun y : Fin 4 → ℝ ↦ walkerBilin0 + L (gφ y)) = walkerBilinCLM f := by
    ext y p q
    simp [L, walkerBilinCLM, gφ]
  have hG : HasFDerivAt (walkerBilinCLM f) (L.comp (fderiv ℝ gφ x)) x := by
    rw [← hfun]
    exact h1.const_add walkerBilin0
  rw [hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, L]
  rw [fderiv_potential_apply hf hx]
  simp only [walkerBilin1, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

private def walkerGamma (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (walkerProj 3).smulRight ((walkerProj 3).smulRight (walkerF4 f x • Pi.single 0 1)) +
    (walkerProj 2).smulRight ((walkerProj 2).smulRight (walkerF3 f x • Pi.single 1 1))

private theorem walkerGamma_apply (f : ℝ → ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    walkerGamma f x u v =
      ![walkerF4 f x * u 3 * v 3, walkerF3 f x * u 2 * v 2, 0, 0] := by
  ext i
  fin_cases i <;> simp [walkerGamma] <;> ring

private theorem walkerGamma_symm (f : ℝ → ℝ → ℝ) (x u v : Fin 4 → ℝ) :
    walkerGamma f x u v = walkerGamma f x v u := by
  ext i
  rw [walkerGamma_apply, walkerGamma_apply]
  fin_cases i <;> simp <;> ring

private theorem walkerGamma_compat {U : TopologicalSpace.Opens (Fin 4 → ℝ)} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (u v w : Fin 4 → ℝ) :
    fderiv ℝ (walkerBilinCLM f) x u v w =
      walkerBilinCLM f x (walkerGamma f x u v) w +
        walkerBilinCLM f x v (walkerGamma f x u w) := by
  rw [fderiv_walkerBilinCLM hf hx, walkerBilinCLM_apply, walkerBilinCLM_apply,
    walkerBilin_eq, walkerBilin_eq, walkerGamma_apply, walkerGamma_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem mvfderiv_open4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (f : (Fin 4 → ℝ) → F) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : U ↦ f (y : Fin 4 → ℝ)) x v =
      fderiv ℝ f (x : Fin 4 → ℝ) v := by
  let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (x : Fin 4 → ℝ) := v
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  change NormedSpace.fromTangentSpace (f ↑x)
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, F) (f ∘ (Subtype.val : U → Fin 4 → ℝ)) x v) = _
  rw [mfderiv_comp_subtype_val_apply]
  change NormedSpace.fromTangentSpace (f ↑x)
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, F) f (x : Fin 4 → ℝ) v') = _
  rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]

private theorem open4_inCoordinates_apply {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    (a x : U) (u v : Fin 4 → ℝ) : g.inCoordinates a x u v = g x u v := by
  have hx : x ∈ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) a).baseSet := by
    rw [open4_trivializationAt_baseSet]; exact Set.mem_univ x
  rw [g.inCoordinates_apply a hx, open4_trivializationAt_symm, open4_trivializationAt_symm]

private theorem open4_chartMetric_apply {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    (x₀ : U) {z : Fin 4 → ℝ} (hz : z ∈ U) (u v : Fin 4 → ℝ) :
    g.chartMetric x₀ z u v = g ⟨z, hz⟩ u v := by
  rw [g.chartMetric_def, open4_extChartAt_symm_eq x₀ hz, open4_inCoordinates_apply]

private theorem open4_chartMetric_eventuallyEq {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {G : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hg : ∀ x : U, ∀ u v : Fin 4 → ℝ, g x u v = G (x : Fin 4 → ℝ) u v)
    (x₀ y : U) : g.chartMetric x₀ =ᶠ[𝓝 (y : Fin 4 → ℝ)] G := by
  filter_upwards [U.isOpen.mem_nhds y.property] with z hz
  ext u v
  rw [open4_chartMetric_apply g x₀ hz u v, hg ⟨z, hz⟩ u v]

private theorem open4_isSymm {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {G : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hg : ∀ x : U, ∀ u v : Fin 4 → ℝ, g x u v = G (x : Fin 4 → ℝ) u v)
    (x : U) : (G (x : Fin 4 → ℝ)).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    let u' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := u
    let v' : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := v
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      ← hg x u v, ← hg x v u]
    exact g.apply_comm x u' v'⟩

private theorem open4_nondegenerate {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {G : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hg : ∀ x : U, ∀ u v : Fin 4 → ℝ, g x u v = G (x : Fin 4 → ℝ) u v)
    (x : U) : (G (x : Fin 4 → ℝ)).toBilinForm.Nondegenerate := by
  have heq : (G (x : Fin 4 → ℝ)).toBilinForm = (g x).toBilinForm :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ (hg x u v).symm
  rw [heq]; exact g.nondegenerate x

private theorem open4_christoffelSecondKind_chartMetric_eq {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {G : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hg : ∀ x : U, ∀ u v : Fin 4 → ℝ, g x u v = G (x : Fin 4 → ℝ) u v)
    (x₀ y : U) :
    christoffelSecondKind (g.chartMetric x₀) (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ y) =
      christoffelSecondKind G (y : Fin 4 → ℝ) := by
  have hev := open4_chartMetric_eventuallyEq g hg x₀ y
  have hext : extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ y = (y : Fin 4 → ℝ) := rfl
  rw [christoffelSecondKind_def, christoffelSecondKind_def, hext,
    hev.self_of_nhds, hev.fderiv_eq]

private theorem open4_christoffelMap_eq_christoffelSecondKind
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {G : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hg : ∀ x : U, ∀ u v : Fin 4 → ℝ, g x u v = G (x : Fin 4 → ℝ) u v)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (Fin 4 → ℝ)) (x₀ x : U) (v u : Fin 4 → ℝ) :
    christoffelMap b
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).baseSet)) x v u =
      christoffelSecondKind G (x : Fin 4 → ℝ) v u := by
  have hx : x ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀).source := by
    rw [open4_extChartAt_source]; exact Set.mem_univ x
  have hint : extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ x ∈ interior (Set.range 𝓘(ℝ, Fin 4 → ℝ)) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact Set.mem_univ _
  have hsymm : ∀ᶠ y in 𝓝 (x : Fin 4 → ℝ), (G y).toBilinForm.IsSymm :=
    eventually_of_mem (U.isOpen.mem_nhds x.property) fun y hy ↦ open4_isSymm g hg ⟨y, hy⟩
  rw [g.isLeviCivitaConnection_leviCivitaConnection.christoffelMap_apply_eq_christoffelSecondKind
    b hx hint, open4_christoffelSecondKind_chartMetric_eq g hg x₀ x,
    christoffelSecondKind_comm hsymm]

private theorem open4_christoffelMap_eq {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {G : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hg : ∀ x : U, ∀ u v : Fin 4 → ℝ, g x u v = G (x : Fin 4 → ℝ) u v)
    {Γ : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)} {x₀ x : U}
    (hΓ_symm : ∀ u v : Fin 4 → ℝ, Γ (x : Fin 4 → ℝ) u v = Γ (x : Fin 4 → ℝ) v u)
    (hΓ_compat : ∀ u v w : Fin 4 → ℝ,
      fderiv ℝ G (x : Fin 4 → ℝ) u v w =
        G (x : Fin 4 → ℝ) (Γ (x : Fin 4 → ℝ) u v) w +
          G (x : Fin 4 → ℝ) v (Γ (x : Fin 4 → ℝ) u w))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (Fin 4 → ℝ)) (v u : Fin 4 → ℝ) :
    christoffelMap b
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).baseSet)) x v u =
      Γ (x : Fin 4 → ℝ) v u := by
  have hEq : Γ (x : Fin 4 → ℝ) = christoffelSecondKind G (x : Fin 4 → ℝ) :=
    eq_christoffelSecondKind_of_fderiv_apply_eq
      (open4_isSymm g hg x) (open4_nondegenerate g hg x) hΓ_symm hΓ_compat
  rw [open4_christoffelMap_eq_christoffelSecondKind g hg b x₀ x v u, ← hEq]

private theorem open4_leviCivitaConnection_openVectorField_eq
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    {G : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hg : ∀ x : U, ∀ u v : Fin 4 → ℝ, g x u v = G (x : Fin 4 → ℝ) u v)
    {Γ : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)}
    {Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {x : U}
    (hΓ_symm : ∀ u v : Fin 4 → ℝ, Γ (x : Fin 4 → ℝ) u v = Γ (x : Fin 4 → ℝ) v u)
    (hΓ_compat : ∀ u v w : Fin 4 → ℝ,
      fderiv ℝ G (x : Fin 4 → ℝ) u v w =
        G (x : Fin 4 → ℝ) (Γ (x : Fin 4 → ℝ) u v) w +
          G (x : Fin 4 → ℝ) v (Γ (x : Fin 4 → ℝ) u w))
    (hY : DifferentiableAt ℝ Y (x : Fin 4 → ℝ)) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    g.leviCivitaConnection (walkerOpenVectorField U Y) x v =
      fderiv ℝ Y (x : Fin 4 → ℝ) v + Γ (x : Fin 4 → ℝ) (Y (x : Fin 4 → ℝ)) v := by
  let e := trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x
  let v' : Fin 4 → ℝ := v
  have hx : x ∈ e.baseSet := by rw [open4_trivializationAt_baseSet]; exact Set.mem_univ x
  have hY' : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun y : U ↦ Y (y : Fin 4 → ℝ)) x :=
    hY.mdifferentiableAt.comp x (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
  have hsymm_eq : (fun y : U ↦ e.symm y (Y (y : Fin 4 → ℝ))) = walkerOpenVectorField U Y :=
    funext fun y ↦ open4_trivializationAt_symm x y (Y (y : Fin 4 → ℝ))
  have hcov := covariantDerivative_symm_comp_apply_symm (I := 𝓘(ℝ, Fin 4 → ℝ))
    (Module.finBasis ℝ (Fin 4 → ℝ))
    (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) hx hY' v'
  rw [hsymm_eq, open4_trivializationAt_symm, open4_trivializationAt_symm] at hcov
  rw [hcov, mvfderiv_open4,
    open4_christoffelMap_eq g hg hΓ_symm hΓ_compat (Module.finBasis ℝ (Fin 4 → ℝ))]

/-- Levi-Civita covariant derivative of `walkerOpenVectorField U Y` for
`walkerNondegenerateMetric`. -/
theorem leviCivitaConnection_walkerNondegenerateMetric_openVectorField
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U)
    {Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {x : U} (hY : DifferentiableAt ℝ Y (x : Fin 4 → ℝ))
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (walkerNondegenerateMetric U f hf).leviCivitaConnection (walkerOpenVectorField U Y) x v =
      fderiv ℝ Y (x : Fin 4 → ℝ) v +
        ![walkerF4 f (x : Fin 4 → ℝ) * Y (x : Fin 4 → ℝ) 3 * v 3,
          walkerF3 f (x : Fin 4 → ℝ) * Y (x : Fin 4 → ℝ) 2 * v 2, 0, 0] := by
  let v' : Fin 4 → ℝ := v
  change (walkerNondegenerateMetric U f hf).leviCivitaConnection (walkerOpenVectorField U Y) x v' =
    fderiv ℝ Y (x : Fin 4 → ℝ) v' +
      ![walkerF4 f (x : Fin 4 → ℝ) * Y (x : Fin 4 → ℝ) 3 * v' 3,
        walkerF3 f (x : Fin 4 → ℝ) * Y (x : Fin 4 → ℝ) 2 * v' 2, 0, 0]
  rw [open4_leviCivitaConnection_openVectorField_eq (walkerNondegenerateMetric U f hf)
    (walkerMetric_eq_walkerBilinCLM U f hf) (walkerGamma_symm f (x : Fin 4 → ℝ))
    (walkerGamma_compat hf x.property) hY v', walkerGamma_apply]

/-- Coordinate basis covariant derivatives of `walkerNondegenerateMetric`:
`∇_{∂₂}∂₂ = f₃ ∂₁` (`∇_{∂₃}∂₃ = f₃ ∂₂` in 1-based indexing),
`∇_{∂₃}∂₃ = f₄ ∂₀` (`∇_{∂₄}∂₄ = f₄ ∂₁` in 1-based indexing), and all other combinations `0`. -/
theorem leviCivitaConnection_walkerNondegenerateMetric_coordBasis
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U) (i j : Fin 4) :
    (walkerNondegenerateMetric U f hf).leviCivitaConnection
        (walkerOpenVectorField U (fun _ ↦ Pi.single j 1)) x (Pi.single i 1) =
      if i = 2 ∧ j = 2 then walkerF3 f (x : Fin 4 → ℝ) • Pi.single 1 1
      else if i = 3 ∧ j = 3 then walkerF4 f (x : Fin 4 → ℝ) • Pi.single 0 1
      else 0 := by
  rw [leviCivitaConnection_walkerNondegenerateMetric_openVectorField U f hf
    (differentiableAt_const _) (Pi.single i 1), fderiv_const_apply]
  refine funext fun k ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private theorem deriv_coord_eq_zero_of_eventually_zero {V : Set (Fin 4 → ℝ)} (hV : IsOpen V)
    {Y : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {k : Fin 4} (hYk : ∀ y ∈ V, Y y k = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ V) (v : Fin 4 → ℝ) :
    fderiv ℝ Y x v k = 0 := by
  by_cases hY : DifferentiableAt ℝ Y x
  · have hev : (fun y ↦ Y y k) =ᶠ[𝓝 x] 0 :=
      eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ hYk y hy
    have hcomp : fderiv ℝ (fun y ↦ Y y k) x v = fderiv ℝ Y x v k := by
      have hc := (walkerProj k).hasFDerivAt.comp x hY.hasFDerivAt
      exact DFunLike.congr_fun hc.fderiv v
    rw [← hcomp, hev.fderiv_eq, fderiv_zero]
    rfl
  · rw [fderiv_zero_of_not_differentiableAt hY]
    rfl

/-- Every local Walker metric `walkerNondegenerateMetric U f hf` defines a Walker four-manifold. -/
theorem isWalkerFourManifold_walkerNondegenerateMetric
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) :
    IsWalkerFourManifold (walkerNondegenerateMetric U f hf) := by
  classical
  refine ⟨by simp, signature_walkerNondegenerateMetric U f hf,
    walkerNullPlaneDistribution U, isContMDiffDistribution_walkerNullPlaneDistribution U,
    fun x u v hu hv ↦ ?_, fun V X Y hV hY hYD x hx ↦ ?_⟩
  · rw [mem_walkerNullPlaneDistribution_iff] at hu hv
    let u' : Fin 4 → ℝ := u
    let v' : Fin 4 → ℝ := v
    rw [walkerNondegenerateMetric_apply]
    change walkerBilin f (x : Fin 4 → ℝ) u' v' = 0
    rw [walkerBilin_eq]
    have hu1 : u' 2 = 0 := hu.1
    have hu2 : u' 3 = 0 := hu.2
    have hv1 : v' 2 = 0 := hv.1
    have hv2 : v' 3 = 0 := hv.2
    rw [hu1, hu2, hv1, hv2]
    ring
  · let Y₀ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun z ↦ if hz : z ∈ U then Y ⟨z, hz⟩ else 0
    have hY_eq : walkerOpenVectorField U Y₀ = Y := by
      funext y
      simp [walkerOpenVectorField_apply, Y₀]
    let V' : Set (Fin 4 → ℝ) := (Subtype.val : U → Fin 4 → ℝ) '' V
    have hV'_open : IsOpen V' := U.isOpen.isOpenMap_subtypeVal V hV
    have hx' : (x : Fin 4 → ℝ) ∈ V' := ⟨x, hx, rfl⟩
    have hY₀_diff : DifferentiableAt ℝ Y₀ (x : Fin 4 → ℝ) := by
      let e := trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x
      have hY_at : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent 1 (T% Y) x :=
        (hY x hx).contMDiffAt (hV.mem_nhds hx)
      have htriv : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) 1
          (fun y : U ↦ (e ⟨y, Y y⟩).2) x := by
        rw [Bundle.contMDiffAt_section_iff] at hY_at
        exact hY_at
      have hsub_at : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) 1
          (fun z : Fin 4 → ℝ ↦ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z) (x : Fin 4 → ℝ) :=
        (TauCeti.ContMDiffAt.subtypeVal_comp_iff U
          (fun z : Fin 4 → ℝ ↦ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z) (x : Fin 4 → ℝ)).mp <| by
          refine contMDiffAt_id.congr_of_eventuallyEq ?_
          filter_upwards [U.isOpen.mem_nhds x.property] with z hz
          exact Opens.coe_extChartAt_symm_apply U x (by rwa [Opens.extChartAt_opens_target])
      have hcomp_md : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) 1
          (fun z : Fin 4 → ℝ ↦ (e ⟨(extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z,
            Y ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z)⟩).2) (x : Fin 4 → ℝ) := by
        have hsub0 : (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm (x : Fin 4 → ℝ) = x :=
          Subtype.ext (Opens.coe_extChartAt_symm_apply U x
            (by rw [Opens.extChartAt_opens_target]; exact x.property))
        exact htriv.comp_of_eq hsub_at hsub0
      have hcomp : ContDiffAt ℝ 1
          (fun z : Fin 4 → ℝ ↦ (e ⟨(extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z,
            Y ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z)⟩).2) (x : Fin 4 → ℝ) :=
        contMDiffAt_iff_contDiffAt.mp hcomp_md
      refine (hcomp.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
      filter_upwards [U.isOpen.mem_nhds x.property] with z hz
      have hsymm_eq : (extChartAt 𝓘(ℝ, Fin 4 → ℝ) x).symm z = ⟨z, hz⟩ :=
        Subtype.ext (Opens.coe_extChartAt_symm_apply U x (by rwa [Opens.extChartAt_opens_target]))
      have hy_base : (⟨z, hz⟩ : U) ∈ e.baseSet := by
        simp [e, TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
          OpenPartialHomeomorph.subtypeRestr_source]
      rw [hsymm_eq, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy_base,
        open4_trivializationAt_continuousLinearMapAt]
      have hzU : z ∈ U := hz
      exact (by simp [Y₀, hzU]; rfl : Y₀ z = Y ⟨z, hz⟩)
    have hY₀_null : ∀ z ∈ V', Y₀ z 2 = 0 ∧ Y₀ z 3 = 0 := by
      rintro z ⟨y, hy, rfl⟩
      have hyD := (mem_walkerNullPlaneDistribution_iff U y (Y y)).mp (hYD y hy)
      simpa [Y₀, y.property] using hyD
    rw [← hY_eq, leviCivitaConnection_walkerNondegenerateMetric_openVectorField U f hf hY₀_diff]
    let w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
      fderiv ℝ Y₀ (x : Fin 4 → ℝ) (X x) +
        ![walkerF4 f (x : Fin 4 → ℝ) * Y₀ (x : Fin 4 → ℝ) 3 * (X x : Fin 4 → ℝ) 3,
          walkerF3 f (x : Fin 4 → ℝ) * Y₀ (x : Fin 4 → ℝ) 2 * (X x : Fin 4 → ℝ) 2, 0, 0]
    change w ∈ walkerNullPlaneDistribution U x
    rw [mem_walkerNullPlaneDistribution_iff]
    refine ⟨?_, ?_⟩
    · change (fderiv ℝ Y₀ (x : Fin 4 → ℝ) (X x) 2 + 0) = 0
      rw [add_zero]
      exact deriv_coord_eq_zero_of_eventually_zero hV'_open (fun z hz ↦ (hY₀_null z hz).1) hx' _
    · change (fderiv ℝ Y₀ (x : Fin 4 → ℝ) (X x) 3 + 0) = 0
      rw [add_zero]
      exact deriv_coord_eq_zero_of_eventually_zero hV'_open (fun z hz ↦ (hY₀_null z hz).2) hx' _

/-- Coordinate expression for the covariant derivative along a curve `γ : ℝ → U` with respect to
the Levi-Civita connection of `walkerNondegenerateMetric U f hf`. -/
theorem alongCurve_walkerNondegenerateMetric
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U)
    (γ : ℝ → U) (V : Π r : ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (γ r)) (t : ℝ) :
    (walkerNondegenerateMetric U f hf).leviCivitaConnection.alongCurve γ V t =
      deriv (fun r ↦ (V r : Fin 4 → ℝ)) t +
        ![walkerF4 f (γ t : Fin 4 → ℝ) * (V t : Fin 4 → ℝ) 3 *
            deriv (fun r ↦ (γ r : Fin 4 → ℝ)) t 3,
          walkerF3 f (γ t : Fin 4 → ℝ) * (V t : Fin 4 → ℝ) 2 *
            deriv (fun r ↦ (γ r : Fin 4 → ℝ)) t 2, 0, 0] := by
  let V' : ℝ → Fin 4 → ℝ := fun r ↦ (V r : Fin 4 → ℝ)
  have hcoord : sectionCoord ℝ (F := Fin 4 → ℝ) γ V (γ t) = V' := by
    funext r
    rw [sectionCoord_apply]
    exact open4_trivializationAt_continuousLinearMapAt (γ t) (γ r) (V r)
  have hext : extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ t) ∘ γ = fun r ↦ (γ r : Fin 4 → ℝ) := rfl
  rw [CovariantDerivative.alongCurve_apply, CovariantDerivative.alongCurveInChartWithin_apply,
    hcoord, hext, derivWithin_univ, derivWithin_univ]
  have hΓ := open4_christoffelMap_eq (walkerNondegenerateMetric U f hf)
    (walkerMetric_eq_walkerBilinCLM U f hf) (walkerGamma_symm f (γ t : Fin 4 → ℝ))
    (walkerGamma_compat hf (γ t).property) (x₀ := γ t) (x := γ t)
    (Module.finBasis ℝ (Fin 4 → ℝ)) (V' t) (deriv (fun r ↦ (γ r : Fin 4 → ℝ)) t)
  change (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ t)).symmL ℝ (γ t)
      (deriv V' t +
        christoffelMap (Module.finBasis ℝ (Fin 4 → ℝ))
          ((walkerNondegenerateMetric U f hf).leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ t)).baseSet))
          (γ t) (V' t) (deriv (fun r ↦ (γ r : Fin 4 → ℝ)) t)) = _
  rw [open4_trivializationAt_symmL, hΓ, walkerGamma_apply]

end WalkerLeviCivita

/-! ### 5. Quadrics, Light Cones, and Ternary Cross Product -/

section WalkerQuadricsAndCross

/-- De Sitter quadric `{v : Fin 4 → ℝ | walkerBilin f x v v = r ^ 2}` of radius `r` at `x`. -/
def walkerDeSitterQuadric (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (r : ℝ) : Set (Fin 4 → ℝ) :=
  {v | walkerBilin f x v v = r ^ 2}

/-- Hyperbolic quadric `{v : Fin 4 → ℝ | walkerBilin f x v v = -(r ^ 2)}` of radius `r` at `x`. -/
def walkerHyperbolicQuadric (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (r : ℝ) : Set (Fin 4 → ℝ) :=
  {v | walkerBilin f x v v = -(r ^ 2)}

/-- Light cone `{v : Fin 4 → ℝ | walkerBilin f x v v = 0}` at `x`. -/
def walkerLightCone (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {v | walkerBilin f x v v = 0}

@[simp, grind =]
theorem mem_walkerDeSitterQuadric_iff (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (r : ℝ) (v : Fin 4 → ℝ) :
    v ∈ walkerDeSitterQuadric f x r ↔ walkerBilin f x v v = r ^ 2 := Iff.rfl

@[simp, grind =]
theorem mem_walkerHyperbolicQuadric_iff (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (r : ℝ) (v : Fin 4 → ℝ) :
    v ∈ walkerHyperbolicQuadric f x r ↔ walkerBilin f x v v = -(r ^ 2) := Iff.rfl

@[simp, grind =]
theorem mem_walkerLightCone_iff (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    v ∈ walkerLightCone f x ↔ walkerBilin f x v v = 0 := Iff.rfl

/-- Tangent-space de Sitter quadric at `x : U` for `walkerNondegenerateMetric U f hf`. -/
def walkerTangentDeSitterQuadric (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U) (r : ℝ) :
    Set (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  {v | walkerNondegenerateMetric U f hf x v v = r ^ 2}

/-- Tangent-space hyperbolic quadric at `x : U` for `walkerNondegenerateMetric U f hf`. -/
def walkerTangentHyperbolicQuadric (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U) (r : ℝ) :
    Set (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  {v | walkerNondegenerateMetric U f hf x v v = -(r ^ 2)}

/-- Tangent-space light cone at `x : U` for `walkerNondegenerateMetric U f hf`. -/
def walkerTangentLightCone (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U) :
    Set (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  {v | walkerNondegenerateMetric U f hf x v v = 0}

@[simp, grind =]
theorem mem_walkerTangentDeSitterQuadric_iff (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U)
    (r : ℝ) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v ∈ walkerTangentDeSitterQuadric U f hf x r ↔
      (v : Fin 4 → ℝ) ∈ walkerDeSitterQuadric f (x : Fin 4 → ℝ) r := by
  change walkerNondegenerateMetric U f hf x v v = r ^ 2 ↔
    walkerBilin f (x : Fin 4 → ℝ) v v = r ^ 2
  rw [walkerNondegenerateMetric_apply]

@[simp, grind =]
theorem mem_walkerTangentHyperbolicQuadric_iff (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U)
    (r : ℝ) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v ∈ walkerTangentHyperbolicQuadric U f hf x r ↔
      (v : Fin 4 → ℝ) ∈ walkerHyperbolicQuadric f (x : Fin 4 → ℝ) r := by
  change walkerNondegenerateMetric U f hf x v v = -(r ^ 2) ↔
    walkerBilin f (x : Fin 4 → ℝ) v v = -(r ^ 2)
  rw [walkerNondegenerateMetric_apply]

@[simp, grind =]
theorem mem_walkerTangentLightCone_iff (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (f : ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    v ∈ walkerTangentLightCone U f hf x ↔
      (v : Fin 4 → ℝ) ∈ walkerLightCone f (x : Fin 4 → ℝ) := by
  change walkerNondegenerateMetric U f hf x v v = 0 ↔ walkerBilin f (x : Fin 4 → ℝ) v v = 0
  rw [walkerNondegenerateMetric_apply]

/-- Signed `3 × 3` cofactor vector `c_k(u, v, w) = (-1)^k det(submatrix ![u, v, w] id k.succAbove)`
on `Fin 4 → ℝ`. -/
def walkerCrossCofactor (u v w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k ↦ (-1 : ℝ) ^ (k : ℕ) * Matrix.det (Matrix.submatrix ![u, v, w] id (Fin.succAbove k))

/-- Unfolding lemma for `PseudoRiemannian.walkerCrossCofactor`. -/
theorem walkerCrossCofactor_def (u v w : Fin 4 → ℝ) :
    walkerCrossCofactor u v w = fun k : Fin 4 ↦
      (-1 : ℝ) ^ (k : ℕ) * Matrix.det (Matrix.submatrix ![u, v, w] id (Fin.succAbove k)) := by
  rfl

/-- Ternary cross product `u ×_x v ×_x w = G(x)⁻¹ c(u, v, w)` induced by the Walker metric at
`x : Fin 4 → ℝ`. -/
def walkerCross (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  walkerInvMetricMatrix f x *ᵥ walkerCrossCofactor u v w

/-- Unfolding lemma for `PseudoRiemannian.walkerCross`. -/
theorem walkerCross_def (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) :
    walkerCross f x u v w = walkerInvMetricMatrix f x *ᵥ walkerCrossCofactor u v w := by
  rfl

/-- Coordinate expansion of `walkerCross f x u v w`. -/
theorem walkerCross_apply (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) (i : Fin 4) :
    walkerCross f x u v w i =
      match i with
      | 0 => walkerCrossCofactor u v w 2 - f (x 2) (x 3) * walkerCrossCofactor u v w 1
      | 1 => walkerCrossCofactor u v w 3 - f (x 2) (x 3) * walkerCrossCofactor u v w 0
      | 2 => walkerCrossCofactor u v w 0
      | 3 => walkerCrossCofactor u v w 1 := by
  fin_cases i <;>
    simp [walkerCross, Matrix.mulVec, dotProduct, Fin.sum_univ_four, walkerInvMetricMatrix]
  all_goals ring

/-- Determinant pairing identity:
`walkerBilin f x (walkerCross f x u v w) z = det ![z, u, v, w]`. -/
theorem walkerBilin_walkerCross (f : ℝ → ℝ → ℝ) (x u v w z : Fin 4 → ℝ) :
    walkerBilin f x (walkerCross f x u v w) z = Matrix.det ![z, u, v, w] := by
  rw [walkerBilin, walkerCross, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    isSymm_walkerMetricMatrix, Matrix.mulVec_mulVec,
    walkerMetricMatrix_mul_walkerInvMetricMatrix, Matrix.one_mulVec, dotProduct_comm]
  have hdet : Matrix.det ![z, u, v, w] =
      ∑ k : Fin 4, (-1 : ℝ) ^ (k : ℕ) * ![z, u, v, w] 0 k *
        Matrix.det (Matrix.submatrix ![z, u, v, w] Fin.succ (Fin.succAbove k)) :=
    Matrix.det_succ_row_zero (A := ![z, u, v, w])
  rw [hdet]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : Matrix.submatrix ![z, u, v, w] Fin.succ (Fin.succAbove k) =
      Matrix.submatrix ![u, v, w] id (Fin.succAbove k) := by
    ext i j; fin_cases i <;> rfl
  rw [walkerCrossCofactor, hsub]
  change z k * ((-1 : ℝ) ^ (k : ℕ) * Matrix.det (Matrix.submatrix ![u, v,
    w] id (Fin.succAbove k))) =
    (-1 : ℝ) ^ (k : ℕ) * z k * Matrix.det (Matrix.submatrix ![u, v, w] id (Fin.succAbove k))
  ring

/-- Orthogonality of `walkerCross f x u v w` to its first argument `u`. -/
theorem walkerBilin_left_walkerCross (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) :
    walkerBilin f x (walkerCross f x u v w) u = 0 := by
  rw [walkerBilin_walkerCross]
  exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl

/-- Orthogonality of `walkerCross f x u v w` to its second argument `v`. -/
theorem walkerBilin_mid_walkerCross (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) :
    walkerBilin f x (walkerCross f x u v w) v = 0 := by
  rw [walkerBilin_walkerCross]
  exact Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl

/-- Orthogonality of `walkerCross f x u v w` to its third argument `w`. -/
theorem walkerBilin_right_walkerCross (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) :
    walkerBilin f x (walkerCross f x u v w) w = 0 := by
  rw [walkerBilin_walkerCross]
  exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl

private theorem walkerCrossCofactor_expand (u v w : Fin 4 → ℝ) (k : Fin 4) :
    walkerCrossCofactor u v w k = (-1 : ℝ) ^ (k : ℕ) * (
      u (k.succAbove 0) * v (k.succAbove 1) * w (k.succAbove 2) -
      u (k.succAbove 0) * v (k.succAbove 2) * w (k.succAbove 1) -
      u (k.succAbove 1) * v (k.succAbove 0) * w (k.succAbove 2) +
      u (k.succAbove 1) * v (k.succAbove 2) * w (k.succAbove 0) +
      u (k.succAbove 2) * v (k.succAbove 0) * w (k.succAbove 1) -
      u (k.succAbove 2) * v (k.succAbove 1) * w (k.succAbove 0)) := by
  rw [walkerCrossCofactor, Matrix.det_fin_three]; rfl

private theorem walkerCrossCofactor_zero (u v w : Fin 4 → ℝ) :
    walkerCrossCofactor u v w 0 =
      u 1 * v 2 * w 3 - u 1 * v 3 * w 2 - u 2 * v 1 * w 3 +
        u 2 * v 3 * w 1 + u 3 * v 1 * w 2 - u 3 * v 2 * w 1 := by
  rw [walkerCrossCofactor_expand]; dsimp only [Fin.succAbove]; norm_num

private theorem walkerCrossCofactor_one (u v w : Fin 4 → ℝ) :
    walkerCrossCofactor u v w 1 =
      -(u 0 * v 2 * w 3 - u 0 * v 3 * w 2 - u 2 * v 0 * w 3 +
        u 2 * v 3 * w 0 + u 3 * v 0 * w 2 - u 3 * v 2 * w 0) := by
  rw [walkerCrossCofactor_expand]; dsimp only [Fin.succAbove]; norm_num

private theorem walkerCrossCofactor_two (u v w : Fin 4 → ℝ) :
    walkerCrossCofactor u v w 2 =
      u 0 * v 1 * w 3 - u 0 * v 3 * w 1 - u 1 * v 0 * w 3 +
        u 1 * v 3 * w 0 + u 3 * v 0 * w 1 - u 3 * v 1 * w 0 := by
  rw [walkerCrossCofactor_expand]; dsimp only [Fin.succAbove]; norm_num

private theorem walkerCrossCofactor_three (u v w : Fin 4 → ℝ) :
    walkerCrossCofactor u v w 3 =
      -(u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 +
        u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0) := by
  rw [walkerCrossCofactor_expand]; dsimp only [Fin.succAbove]; norm_num

/-- Self-pairing identity for `walkerCross f x u v w`. -/
theorem walkerBilin_walkerCross_self (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) :
    let G := walkerCross f x u v w
    walkerBilin f x G G =
      2 * (G 0 * G 2 + G 1 * G 3 + f (x 2) (x 3) * G 2 * G 3) :=
  walkerBilin_self f x (walkerCross f x u v w)

/-- Lagrange–Gram norm identity: the squared Walker norm of `walkerCross f x u v w` equals the
determinant of the `3 × 3` Gram matrix `(walkerBilin f x (![u, v, w] i) (![u, v, w] j))`. -/
theorem walkerBilin_walkerCross_self_eq_gramDet (f : ℝ → ℝ → ℝ) (x u v w : Fin 4 → ℝ) :
    walkerBilin f x (walkerCross f x u v w) (walkerCross f x u v w) =
      (Matrix.of fun i j : Fin 3 ↦ walkerBilin f x (![u, v, w] i) (![u, v, w] j)).det := by
  have hc0 : walkerCross f x u v w 0 =
      walkerCrossCofactor u v w 2 - f (x 2) (x 3) * walkerCrossCofactor u v w 1 :=
    walkerCross_apply f x u v w 0
  have hc1 : walkerCross f x u v w 1 =
      walkerCrossCofactor u v w 3 - f (x 2) (x 3) * walkerCrossCofactor u v w 0 :=
    walkerCross_apply f x u v w 1
  have hc2 : walkerCross f x u v w 2 = walkerCrossCofactor u v w 0 :=
    walkerCross_apply f x u v w 2
  have hc3 : walkerCross f x u v w 3 = walkerCrossCofactor u v w 1 :=
    walkerCross_apply f x u v w 3
  rw [walkerBilin_walkerCross_self, hc0, hc1, hc2, hc3, walkerCrossCofactor_zero,
    walkerCrossCofactor_one, walkerCrossCofactor_two, walkerCrossCofactor_three,
    Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, walkerBilin_eq]
  ring

end WalkerQuadricsAndCross

end PseudoRiemannian

end
