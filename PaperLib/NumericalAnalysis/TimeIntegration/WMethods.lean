/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RosenbrockWanner

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Transformed Rosenbrock–W Methods, Order Conditions, and Stability Equivalence

Extends `PaperLib.NumericalAnalysis.TimeIntegration.RosenbrockWanner`,
`PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`, and
`PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability` with the Jacobian-free
transformed formulation of linearly implicit Rosenbrock–W methods (`Hairer–Wanner, Sec. IV.7`),
reduction to explicit Runge–Kutta schemes when `J = 0`, classical $W$-method order conditions up to
order three, and the Butcher stability-function equivalence:

1. **Row sums and lower-triangular $\Gamma$-invertibility**: `alphaRowSum`, `gammaRowSum`,
   `IsLowerGammaWithDiag.isLowerTriangular`, `IsLowerGammaWithDiag.det_gamma`,
   `IsLowerGammaWithDiag.isUnit_gamma`, `IsLowerGammaWithDiag.isLowerTriangular_gamma_inv`,
   `IsLowerGammaWithDiag.gamma_inv_diag`.
2. **Jacobian-free transformed coefficients and stage equivalence**: `transformedAlpha`,
   `transformedC`, `transformedWeights`, `IsTransformedStageSol`, `transformedUpdate`,
   `gammaMulStages`, `gammaInvMulStages`, exact equivalence
   `isTransformedStageSol_iff_isMatrixStageSol` with `IsMatrixStageSol`,
   `transformedUpdate_gammaMulStages`, and direct linear-invariant preservation
   `IsTransformedStageSol.dotProduct_update`.
3. **Explicit Runge–Kutta reduction at `J = 0` and $W$-method order conditions**:
   `explicitButcher`, `transformedUpdate_zero_jacobian`, `IsWOrderTwo`, `IsWOrderThree`.
4. **Butcher stability-function bridge**: `stabilityButcher` with matrix `α + Γ` and scalar
   linear test-problem equivalence `transformedUpdate_scalar_linear_eq_stabilityFunction`.
5. **Non-vacuity and sharpness witnesses**: exact transformed coefficients, $L$-stability via
   `backwardEulerTableau`, and order-2 failure for `rosenbrockEulerTableau`.

## Main declarations

- `NumericalAnalysis.RosenbrockWannerTableau.alphaRowSum`,
  `NumericalAnalysis.RosenbrockWannerTableau.gammaRowSum`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsLowerGammaWithDiag.isUnit_gamma`,
  `NumericalAnalysis.RosenbrockWannerTableau.transformedAlpha`,
  `NumericalAnalysis.RosenbrockWannerTableau.transformedC`,
  `NumericalAnalysis.RosenbrockWannerTableau.transformedWeights`.
- `NumericalAnalysis.RosenbrockWannerTableau.IsTransformedStageSol`,
  `NumericalAnalysis.RosenbrockWannerTableau.transformedUpdate`,
  `NumericalAnalysis.RosenbrockWannerTableau.gammaMulStages`,
  `NumericalAnalysis.RosenbrockWannerTableau.gammaInvMulStages`,
  `NumericalAnalysis.RosenbrockWannerTableau.isTransformedStageSol_iff_isMatrixStageSol`,
  `NumericalAnalysis.RosenbrockWannerTableau.transformedUpdate_gammaMulStages`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsTransformedStageSol.dotProduct_update`.
- `NumericalAnalysis.RosenbrockWannerTableau.explicitButcher`,
  `NumericalAnalysis.RosenbrockWannerTableau.transformedUpdate_zero_jacobian`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsWOrderTwo`,
  `NumericalAnalysis.RosenbrockWannerTableau.IsWOrderThree`,
  `NumericalAnalysis.RosenbrockWannerTableau.stabilityButcher`,
  `NumericalAnalysis.RosenbrockWannerTableau.transformedUpdate_scalar_linear_eq_stabilityFunction`.
- `NumericalAnalysis.RosenbrockWannerTableau.rosenbrockEulerTableau_stabilityButcher_isLStable`,
  `NumericalAnalysis.RosenbrockWannerTableau.not_rosenbrockEulerTableau_isWOrderTwo`.

## References

* Marco Artiano, Andrés Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, Gregor Gassner,
  *GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
  Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*,
  arXiv:2610.15775 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace NumericalAnalysis.RosenbrockWannerTableau

/-! ### 1. Row Sums and Lower-Triangular `Γ` Invertibility -/

section RowSumsAndTriangular
variable {s : ℕ}

/-- Stage abscissa `α_i = ∑ j, T.alpha i j` of a Rosenbrock–Wanner tableau. -/
def alphaRowSum (T : RosenbrockWannerTableau s) (i : Fin s) : ℝ :=
  ∑ j : Fin s, T.alpha i j

/-- Definitional unfolding of `alphaRowSum`. -/
lemma alphaRowSum_def (T : RosenbrockWannerTableau s) (i : Fin s) :
    T.alphaRowSum i = ∑ j : Fin s, T.alpha i j := rfl

@[simp, grind =] lemma alphaRowSum_apply (T : RosenbrockWannerTableau s) (i : Fin s) :
    T.alphaRowSum i = ∑ j : Fin s, T.alpha i j := rfl

/-- Stage linearization row sum `γ_i = ∑ j, T.gamma i j` of a Rosenbrock–Wanner tableau. -/
def gammaRowSum (T : RosenbrockWannerTableau s) (i : Fin s) : ℝ :=
  ∑ j : Fin s, T.gamma i j

/-- Definitional unfolding of `gammaRowSum`. -/
lemma gammaRowSum_def (T : RosenbrockWannerTableau s) (i : Fin s) :
    T.gammaRowSum i = ∑ j : Fin s, T.gamma i j := rfl

@[simp, grind =] lemma gammaRowSum_apply (T : RosenbrockWannerTableau s) (i : Fin s) :
    T.gammaRowSum i = ∑ j : Fin s, T.gamma i j := rfl

/-- For `T.IsStrictlyLowerAlpha`, `T.alpha i j = 0` whenever `i ≤ j` (so `T.alpha` is strictly
lower triangular). -/
lemma IsStrictlyLowerAlpha.apply_eq_zero_of_le {T : RosenbrockWannerTableau s}
    (hα : T.IsStrictlyLowerAlpha) {i j : Fin s} (hij : i ≤ j) : T.alpha i j = 0 :=
  ((isStrictlyLowerAlpha_iff).mp hα) i j hij

/-- If `T.IsLowerGammaWithDiag γ₀`, then `T.gamma` is lower triangular in Mathlib's sense. -/
theorem IsLowerGammaWithDiag.isLowerTriangular {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) : T.gamma.IsLowerTriangular := fun _ _ hij ↦
  hγ.1 _ _ (OrderDual.toDual_lt_toDual.mp hij)

/-- If `T.IsLowerGammaWithDiag γ₀`, then `det T.gamma = γ₀ ^ s`. -/
theorem IsLowerGammaWithDiag.det_gamma {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) : T.gamma.det = γ₀ ^ s := by
  rw [Matrix.det_of_isLowerTriangular T.gamma hγ.isLowerTriangular]
  simp [hγ.2]

/-- If `T.IsLowerGammaWithDiag γ₀` with `γ₀ ≠ 0`, then `T.gamma` is invertible
(`IsUnit T.gamma`). -/
theorem IsLowerGammaWithDiag.isUnit_gamma {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) : IsUnit T.gamma := by
  rw [Matrix.isUnit_iff_isUnit_det, hγ.det_gamma]
  exact (pow_ne_zero s hγ₀).isUnit

/-- If `T.IsLowerGammaWithDiag γ₀` with `γ₀ ≠ 0`, then `T.gamma⁻¹` is lower triangular. -/
theorem IsLowerGammaWithDiag.isLowerTriangular_gamma_inv {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) : T.gamma⁻¹.IsLowerTriangular := by
  have hu := (hγ.isUnit_gamma hγ₀).nonempty_invertible
  rcases hu with ⟨inst⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hγ.isLowerTriangular

/-- If `T.IsLowerGammaWithDiag γ₀` with `γ₀ ≠ 0`, then `T.gamma⁻¹ i j = 0` for `i < j`. -/
theorem IsLowerGammaWithDiag.gamma_inv_of_lt {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) {i j : Fin s} (hij : i < j) :
    T.gamma⁻¹ i j = 0 :=
  hγ.isLowerTriangular_gamma_inv hγ₀ (OrderDual.toDual_lt_toDual.mpr hij)

/-- If `T.IsLowerGammaWithDiag γ₀` with `γ₀ ≠ 0`, then the diagonal entries of `T.gamma⁻¹` equal
`γ₀⁻¹`. -/
theorem IsLowerGammaWithDiag.gamma_inv_diag {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) (i : Fin s) :
    T.gamma⁻¹ i i = γ₀⁻¹ := by
  have hmul : (T.gamma * T.gamma⁻¹) i i = 1 := by
    rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hγ.isUnit_gamma hγ₀))]
    simp
  rw [Matrix.mul_apply] at hmul
  have hsum : ∑ k : Fin s, T.gamma i k * T.gamma⁻¹ k i = T.gamma i i * T.gamma⁻¹ i i := by
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hγ.isLowerTriangular_gamma_inv hγ₀ (OrderDual.toDual_lt_toDual.mpr hlt), mul_zero]
    · rw [hγ.1 i k hgt, zero_mul]
  rw [hsum, hγ.2 i] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

end RowSumsAndTriangular

/-! ### 2. Jacobian-Free Transformed Rosenbrock–W Coefficients and Stage Equivalence -/

section TransformedCoeffs
variable {s : ℕ}

/-- Transformed stage evaluation matrix `ã = α * Γ⁻¹` eliminating Jacobian–vector products. -/
noncomputable def transformedAlpha (T : RosenbrockWannerTableau s) : Matrix (Fin s) (Fin s) ℝ :=
  T.alpha * T.gamma⁻¹

/-- Definitional unfolding of `transformedAlpha`. -/
lemma transformedAlpha_def (T : RosenbrockWannerTableau s) :
    T.transformedAlpha = T.alpha * T.gamma⁻¹ := rfl

@[simp, grind =] lemma transformedAlpha_apply (T : RosenbrockWannerTableau s) (i j : Fin s) :
    T.transformedAlpha i j = (T.alpha * T.gamma⁻¹) i j := rfl

/-- Transformed stage combination matrix `C = γ₀⁻¹ • I - Γ⁻¹`. -/
noncomputable def transformedC (T : RosenbrockWannerTableau s) (γ₀ : ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  γ₀⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ) - T.gamma⁻¹

/-- Definitional unfolding of `transformedC`. -/
lemma transformedC_def (T : RosenbrockWannerTableau s) (γ₀ : ℝ) :
    T.transformedC γ₀ = γ₀⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ) - T.gamma⁻¹ := rfl

@[simp, grind =] lemma transformedC_apply (T : RosenbrockWannerTableau s) (γ₀ : ℝ) (i j : Fin s) :
    T.transformedC γ₀ i j = (γ₀⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ) - T.gamma⁻¹) i j := rfl

/-- Transformed step update weights `m = (Γ⁻¹)ᵀ *ᵥ b`, i.e., `mᵀ = bᵀ Γ⁻¹`. -/
noncomputable def transformedWeights (T : RosenbrockWannerTableau s) : Fin s → ℝ :=
  T.gamma⁻¹ᵀ *ᵥ T.b

/-- Definitional unfolding of `transformedWeights`. -/
lemma transformedWeights_def (T : RosenbrockWannerTableau s) :
    T.transformedWeights = T.gamma⁻¹ᵀ *ᵥ T.b := rfl

@[simp, grind =] lemma transformedWeights_apply (T : RosenbrockWannerTableau s) (i : Fin s) :
    T.transformedWeights i = (T.gamma⁻¹ᵀ *ᵥ T.b) i := rfl

/-- Under `IsStrictlyLowerAlpha`, `IsLowerGammaWithDiag γ₀`, and `γ₀ ≠ 0`, `transformedAlpha` is
strictly lower triangular. -/
theorem transformedAlpha_eq_zero_of_le {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    {i j : Fin s} (hij : i ≤ j) : T.transformedAlpha i j = 0 := by
  rw [transformedAlpha_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : i ≤ k
  · rw [hα.apply_eq_zero_of_le hik, zero_mul]
  · have hkj : k < j := lt_of_lt_of_le (not_le.mp hik) hij
    rw [hγ.gamma_inv_of_lt hγ₀ hkj, mul_zero]

/-- Under `IsLowerGammaWithDiag γ₀` with `γ₀ ≠ 0`, `transformedC γ₀` is strictly lower triangular
(diagonal entries vanish because `γ₀⁻¹ - γ₀⁻¹ = 0`). -/
theorem transformedC_eq_zero_of_le {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) {i j : Fin s} (hij : i ≤ j) :
    T.transformedC γ₀ i j = 0 := by
  rw [transformedC_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [hγ.gamma_inv_diag hγ₀]
  · simp [Matrix.one_apply_ne hlt.ne, hγ.gamma_inv_of_lt hγ₀ hlt]

/-- Algebraic cancellation `transformedAlpha * T.gamma = T.alpha` when `γ₀ ≠ 0`. -/
theorem transformedAlpha_mul_gamma {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) :
    T.transformedAlpha * T.gamma = T.alpha := by
  rw [transformedAlpha_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hγ.isUnit_gamma hγ₀)),
    Matrix.mul_one]

/-- Algebraic cancellation `transformedC γ₀ * T.gamma = γ₀⁻¹ • T.gamma - 1` when `γ₀ ≠ 0`. -/
theorem transformedC_mul_gamma {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) :
    T.transformedC γ₀ * T.gamma = γ₀⁻¹ • T.gamma - 1 := by
  rw [transformedC_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hγ.isUnit_gamma hγ₀))]

end TransformedCoeffs

section TransformedStageDefs
variable {s : ℕ} {n : Type*}

/-- Transformed stage state `y₀ + ∑ j < i, T.transformedAlpha i j • K j` at stage `i`. -/
noncomputable def transformedStageState (T : RosenbrockWannerTableau s) (y₀ : n → ℝ)
    (K : Fin s → n → ℝ) (i : Fin s) : n → ℝ :=
  y₀ + ∑ j ∈ Finset.univ.filter (· < i), T.transformedAlpha i j • K j

/-- Definitional unfolding of `transformedStageState`. -/
lemma transformedStageState_def (T : RosenbrockWannerTableau s) (y₀ : n → ℝ)
    (K : Fin s → n → ℝ) (i : Fin s) :
    T.transformedStageState y₀ K i =
      y₀ + ∑ j ∈ Finset.univ.filter (· < i), T.transformedAlpha i j • K j := rfl

/-- Transformed Rosenbrock–W step update `y₀ + ∑ i, m_i • K_i`. -/
noncomputable def transformedUpdate (T : RosenbrockWannerTableau s) (y₀ : n → ℝ)
    (K : Fin s → n → ℝ) : n → ℝ :=
  y₀ + ∑ i : Fin s, T.transformedWeights i • K i

/-- Definitional unfolding of `transformedUpdate`. -/
lemma transformedUpdate_def (T : RosenbrockWannerTableau s) (y₀ : n → ℝ) (K : Fin s → n → ℝ) :
    T.transformedUpdate y₀ K = y₀ + ∑ i : Fin s, T.transformedWeights i • K i := rfl

/-- Stage transformation `K_i = ∑ j, T.gamma i j • Ktilde j` mapping standard stage increments
`Ktilde` to Jacobian-free stage vectors `K`. -/
def gammaMulStages (T : RosenbrockWannerTableau s) (Ktilde : Fin s → n → ℝ) (i : Fin s) :
    n → ℝ :=
  ∑ j : Fin s, T.gamma i j • Ktilde j

/-- Definitional unfolding of `gammaMulStages`. -/
lemma gammaMulStages_def (T : RosenbrockWannerTableau s) (Ktilde : Fin s → n → ℝ) (i : Fin s) :
    T.gammaMulStages Ktilde i = ∑ j : Fin s, T.gamma i j • Ktilde j := rfl

@[simp, grind =] lemma gammaMulStages_apply (T : RosenbrockWannerTableau s)
    (Ktilde : Fin s → n → ℝ) (i : Fin s) :
    T.gammaMulStages Ktilde i = ∑ j : Fin s, T.gamma i j • Ktilde j := rfl

/-- Inverse stage transformation `Ktilde_i = ∑ j, T.gamma⁻¹ i j • K j`. -/
noncomputable def gammaInvMulStages (T : RosenbrockWannerTableau s) (K : Fin s → n → ℝ)
    (i : Fin s) : n → ℝ :=
  ∑ j : Fin s, T.gamma⁻¹ i j • K j

/-- Definitional unfolding of `gammaInvMulStages`. -/
lemma gammaInvMulStages_def (T : RosenbrockWannerTableau s) (K : Fin s → n → ℝ) (i : Fin s) :
    T.gammaInvMulStages K i = ∑ j : Fin s, T.gamma⁻¹ i j • K j := rfl

@[simp, grind =] lemma gammaInvMulStages_apply (T : RosenbrockWannerTableau s)
    (K : Fin s → n → ℝ) (i : Fin s) :
    T.gammaInvMulStages K i = ∑ j : Fin s, T.gamma⁻¹ i j • K j := rfl

/-- `gammaMulStages` and `gammaInvMulStages` are mutual inverses when `T.IsLowerGammaWithDiag γ₀`
and `γ₀ ≠ 0`. -/
theorem gammaInvMulStages_gammaMulStages {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) (Ktilde : Fin s → n → ℝ) :
    T.gammaInvMulStages (T.gammaMulStages Ktilde) = Ktilde := by
  have hdet := Matrix.isUnit_iff_isUnit_det _ |>.mp (hγ.isUnit_gamma hγ₀)
  ext i c
  simp only [gammaInvMulStages_apply, gammaMulStages_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hid : ∀ k : Fin s, (∑ j : Fin s, T.gamma⁻¹ i j * (T.gamma j k * Ktilde k c)) =
      (T.gamma⁻¹ * T.gamma) i k * Ktilde k c := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hid, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
  simp

/-- `gammaMulStages (gammaInvMulStages K) = K` when `T.IsLowerGammaWithDiag γ₀` and `γ₀ ≠ 0`. -/
theorem gammaMulStages_gammaInvMulStages {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0) (K : Fin s → n → ℝ) :
    T.gammaMulStages (T.gammaInvMulStages K) = K := by
  have hdet := Matrix.isUnit_iff_isUnit_det _ |>.mp (hγ.isUnit_gamma hγ₀)
  ext i c
  simp only [gammaMulStages_apply, gammaInvMulStages_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hid : ∀ k : Fin s, (∑ j : Fin s, T.gamma i j * (T.gamma⁻¹ j k * K k c)) =
      (T.gamma * T.gamma⁻¹) i k * K k c := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hid, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
  simp

private lemma sum_filter_lt_eq_full {M : Type*} [AddCommMonoid M] (f : Fin s → M) (i : Fin s)
    (h0 : ∀ j : Fin s, i ≤ j → f j = 0) :
    ∑ j ∈ Finset.univ.filter (· < i), f j = ∑ j : Fin s, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i) f]
  have hz : ∑ j ∈ Finset.univ.filter (fun x : Fin s ↦ ¬ x < i), f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ h0 j (not_lt.mp (Finset.mem_filter.mp hj).2)
  rw [hz, add_zero]

private lemma sum_matrix_mul_gammaMulStages (T : RosenbrockWannerTableau s)
    (M : Matrix (Fin s) (Fin s) ℝ) (Ktilde : Fin s → n → ℝ) (i : Fin s) :
    ∑ j : Fin s, M i j • T.gammaMulStages Ktilde j =
      ∑ k : Fin s, (M * T.gamma) i k • Ktilde k := by
  ext c
  simp only [gammaMulStages_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under `IsStrictlyLowerAlpha`, `IsLowerGammaWithDiag γ₀`, and `γ₀ ≠ 0`, the transformed stage
state at `gammaMulStages Ktilde` agrees with the standard `stageState` at `Ktilde`. -/
theorem transformedStageState_gammaMulStages {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (y₀ : n → ℝ) (Ktilde : Fin s → n → ℝ) (i : Fin s) :
    T.transformedStageState y₀ (T.gammaMulStages Ktilde) i = T.stageState y₀ Ktilde i := by
  rw [transformedStageState_def, stageState_def]
  congr 1
  have h1 : ∑ j ∈ Finset.univ.filter (· < i), T.transformedAlpha i j • T.gammaMulStages Ktilde j =
      ∑ j : Fin s, T.transformedAlpha i j • T.gammaMulStages Ktilde j :=
    sum_filter_lt_eq_full _ i fun j hij ↦ by
      rw [transformedAlpha_eq_zero_of_le hα hγ hγ₀ hij, zero_smul]
  have h2 : ∑ j ∈ Finset.univ.filter (· < i), T.alpha i j • Ktilde j =
      ∑ j : Fin s, T.alpha i j • Ktilde j :=
    sum_filter_lt_eq_full _ i fun j hij ↦ by
      rw [hα.apply_eq_zero_of_le hij, zero_smul]
  rw [h1, h2, sum_matrix_mul_gammaMulStages, transformedAlpha_mul_gamma hγ hγ₀]

/-- The transformed update at `gammaMulStages Ktilde` equals the standard `update` at `Ktilde`. -/
theorem transformedUpdate_gammaMulStages {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (y₀ : n → ℝ) (Ktilde : Fin s → n → ℝ) :
    T.transformedUpdate y₀ (T.gammaMulStages Ktilde) = T.update y₀ Ktilde := by
  rw [transformedUpdate_def, update_def]
  congr 1
  ext c
  have hdet := Matrix.isUnit_iff_isUnit_det _ |>.mp (hγ.isUnit_gamma hγ₀)
  simp only [transformedWeights_apply, gammaMulStages_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap : (∑ i : Fin s, (∑ x : Fin s, T.gamma⁻¹ x i * T.b x) *
      (T.gamma i k * Ktilde k c)) =
      ∑ x : Fin s, T.b x * (∑ i : Fin s, T.gamma⁻¹ x i * T.gamma i k) * Ktilde k c := by
    calc
      ∑ i : Fin s, (∑ x : Fin s, T.gamma⁻¹ x i * T.b x) * (T.gamma i k * Ktilde k c)
          = ∑ i : Fin s, ∑ x : Fin s, T.gamma⁻¹ x i * T.b x * (T.gamma i k * Ktilde k c) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
      _ = ∑ x : Fin s, ∑ i : Fin s, T.gamma⁻¹ x i * T.b x * (T.gamma i k * Ktilde k c) :=
            Finset.sum_comm
      _ = ∑ x : Fin s, T.b x * (∑ i : Fin s, T.gamma⁻¹ x i * T.gamma i k) * Ktilde k c := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hid : ∀ x : Fin s, (∑ i : Fin s, T.gamma⁻¹ x i * T.gamma i k) =
      (if x = k then (1 : ℝ) else 0) := fun x ↦ by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
  rw [hswap]
  simp_rw [hid, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq']
  simp

end TransformedStageDefs

section TransformedStages
variable {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Jacobian-free transformed Rosenbrock–W stage equations for an autonomous system `u' = R(u)`:
`((γ₀ * dt)⁻¹ • 1 - J) *ᵥ K i = R (y₀ + ∑_{j < i} ã_{ij} K_j) + dt⁻¹ • ∑_{j < i} c_{ij} K_j`. -/
def IsTransformedStageSol (T : RosenbrockWannerTableau s) (γ₀ : ℝ) (R : (n → ℝ) → n → ℝ)
    (J : Matrix n n ℝ) (dt : ℝ) (y₀ : n → ℝ) (K : Fin s → n → ℝ) : Prop :=
  ∀ i : Fin s,
    ((γ₀ * dt)⁻¹ • (1 : Matrix n n ℝ) - J) *ᵥ K i =
      R (T.transformedStageState y₀ K i) +
        dt⁻¹ • ∑ j ∈ Finset.univ.filter (· < i), T.transformedC γ₀ i j • K j

/-- Definitional unfolding of `IsTransformedStageSol`. -/
lemma isTransformedStageSol_def (T : RosenbrockWannerTableau s) (γ₀ : ℝ) (R : (n → ℝ) → n → ℝ)
    (J : Matrix n n ℝ) (dt : ℝ) (y₀ : n → ℝ) (K : Fin s → n → ℝ) :
    T.IsTransformedStageSol γ₀ R J dt y₀ K =
      ∀ i : Fin s,
        ((γ₀ * dt)⁻¹ • (1 : Matrix n n ℝ) - J) *ᵥ K i =
          R (T.transformedStageState y₀ K i) +
            dt⁻¹ • ∑ j ∈ Finset.univ.filter (· < i), T.transformedC γ₀ i j • K j := rfl

@[simp, grind =] lemma isTransformedStageSol_iff {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    {R : (n → ℝ) → n → ℝ} {J : Matrix n n ℝ} {dt : ℝ} {y₀ : n → ℝ} {K : Fin s → n → ℝ} :
    T.IsTransformedStageSol γ₀ R J dt y₀ K ↔
      ∀ i : Fin s,
        ((γ₀ * dt)⁻¹ • (1 : Matrix n n ℝ) - J) *ᵥ K i =
          R (T.transformedStageState y₀ K i) +
            dt⁻¹ • ∑ j ∈ Finset.univ.filter (· < i), T.transformedC γ₀ i j • K j := Iff.rfl

/-- **Equivalence between Jacobian-free transformed stage equations and standard Rosenbrock–W stage
equations**: for `T` with `IsStrictlyLowerAlpha`, `IsLowerGammaWithDiag γ₀`, `γ₀ ≠ 0`, and
`dt ≠ 0`, `K = T.gammaMulStages Ktilde` solves `IsTransformedStageSol γ₀ R J dt y₀ K` if and
only if `Ktilde` solves `IsMatrixStageSol 1 (fun u _ ↦ R u) J 0 y₀ 0 dt Ktilde`. -/
theorem isTransformedStageSol_iff_isMatrixStageSol {T : RosenbrockWannerTableau s} {γ₀ dt : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (hdt : dt ≠ 0) (R : (n → ℝ) → n → ℝ) (J : Matrix n n ℝ) (y₀ : n → ℝ)
    (Ktilde : Fin s → n → ℝ) :
    T.IsTransformedStageSol γ₀ R J dt y₀ (T.gammaMulStages Ktilde) ↔
      T.IsMatrixStageSol 1 (fun u _ ↦ R u) J 0 y₀ 0 dt Ktilde := by
  have hdt_inv : dt * dt⁻¹ = 1 := mul_inv_cancel₀ hdt
  have hCsum : ∀ i : Fin s,
      dt⁻¹ • ∑ j ∈ Finset.univ.filter (· < i), T.transformedC γ₀ i j • T.gammaMulStages Ktilde j =
        dt⁻¹ • (γ₀⁻¹ • T.gammaMulStages Ktilde i - Ktilde i) := fun i ↦ by
    congr 1
    have hf := sum_filter_lt_eq_full (fun j ↦ T.transformedC γ₀ i j • T.gammaMulStages Ktilde j) i
      fun j hij ↦ by rw [transformedC_eq_zero_of_le hγ hγ₀ hij, zero_smul]
    rw [hf, sum_matrix_mul_gammaMulStages, transformedC_mul_gamma hγ hγ₀]
    ext c
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      gammaMulStages_apply]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hgam_split : ∀ i : Fin s,
      T.gammaMulStages Ktilde i =
        γ₀ • Ktilde i + ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • Ktilde j := fun i ↦ by
    ext c
    rw [gammaMulStages_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Finset.sum_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)
      (fun j ↦ (T.gamma i j • Ktilde j) c)]
    have hge : ∑ j ∈ Finset.univ.filter (fun x : Fin s ↦ ¬ x < i),
        (T.gamma i j • Ktilde j) c = γ₀ * Ktilde i c := by
      rw [Finset.sum_eq_single i]
      · simp [hγ.2 i]
      · intro j hj hji
        have hij : i < j := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hji.symm
        simp [hγ.1 i j hij]
      · intro hi
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi
    rw [hge, add_comm]
  rw [isTransformedStageSol_iff, isMatrixStageSol_iff]
  refine forall_congr' fun i ↦ ?_
  rw [transformedStageState_gammaMulStages hα hγ hγ₀, hCsum i]
  have hLHS :
      dt • (((γ₀ * dt)⁻¹ • (1 : Matrix n n ℝ) - J) *ᵥ T.gammaMulStages Ktilde i) =
        γ₀⁻¹ • T.gammaMulStages Ktilde i - dt • (J *ᵥ T.gammaMulStages Ktilde i) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub, smul_smul,
      show dt * (γ₀ * dt)⁻¹ = γ₀⁻¹ by field_simp [hγ₀, hdt]]
  have hRHS_scale :
      dt • (R (T.stageState y₀ Ktilde i) +
          dt⁻¹ • (γ₀⁻¹ • T.gammaMulStages Ktilde i - Ktilde i)) =
        dt • R (T.stageState y₀ Ktilde i) + (γ₀⁻¹ • T.gammaMulStages Ktilde i - Ktilde i) := by
    rw [smul_add, smul_smul, hdt_inv, one_smul]
  have hMatrixLHS :
      ((1 : Matrix n n ℝ) - (T.gamma i i * dt) • J) *ᵥ Ktilde i =
        Ktilde i - dt • (γ₀ • (J *ᵥ Ktilde i)) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hγ.2 i, mul_comm γ₀ dt,
      smul_smul]
  have hJsum :
      dt • (J *ᵥ ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j • Ktilde j) =
        dt • (J *ᵥ T.gammaMulStages Ktilde i) - dt • (γ₀ • (J *ᵥ Ktilde i)) := by
    rw [hgam_split i, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, add_sub_cancel_left]
  constructor
  · intro h
    have hdt_eq := congrArg (dt • ·) h
    rw [hLHS, hRHS_scale] at hdt_eq
    rw [hMatrixLHS, hJsum]
    simp only [smul_zero, add_zero]
    ext c
    have hc := congrFun hdt_eq c
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
    linarith
  · intro h
    simp only [smul_zero, add_zero] at h
    rw [hMatrixLHS, hJsum] at h
    have hdt_eq :
        dt • (((γ₀ * dt)⁻¹ • (1 : Matrix n n ℝ) - J) *ᵥ T.gammaMulStages Ktilde i) =
          dt • (R (T.stageState y₀ Ktilde i) +
            dt⁻¹ • (γ₀⁻¹ • T.gammaMulStages Ktilde i - Ktilde i)) := by
      rw [hLHS, hRHS_scale]
      ext c
      have hc := congrFun h c
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
      linarith
    exact smul_right_injective (n → ℝ) hdt hdt_eq

/-- **Direct linear invariant preservation for the transformed Rosenbrock–W scheme**: if `W`
annihilates `R u` for all `u` and `Wᵀ J = 0`, then any solution `K` of `IsTransformedStageSol`
satisfies `W ⬝ᵥ T.transformedUpdate y₀ K = W ⬝ᵥ y₀`. -/
theorem IsTransformedStageSol.dotProduct_update {T : RosenbrockWannerTableau s} {γ₀ dt : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (hdt : dt ≠ 0) {R : (n → ℝ) → n → ℝ} {J : Matrix n n ℝ} {y₀ : n → ℝ} {K : Fin s → n → ℝ}
    (hK : T.IsTransformedStageSol γ₀ R J dt y₀ K) (W : n → ℝ)
    (hR : ∀ u : n → ℝ, W ⬝ᵥ R u = 0) (hJ : ∀ v : n → ℝ, W ⬝ᵥ (J *ᵥ v) = 0) :
    W ⬝ᵥ T.transformedUpdate y₀ K = W ⬝ᵥ y₀ := by
  let Ktilde := T.gammaInvMulStages K
  have hKeq : K = T.gammaMulStages Ktilde := (T.gammaMulStages_gammaInvMulStages hγ hγ₀ K).symm
  have hK' : T.IsTransformedStageSol γ₀ R J dt y₀ (T.gammaMulStages Ktilde) := hKeq ▸ hK
  have hMat := (isTransformedStageSol_iff_isMatrixStageSol
    hα hγ hγ₀ hdt R J y₀ Ktilde).mp hK'
  rw [hKeq, T.transformedUpdate_gammaMulStages hγ hγ₀]
  simpa [Matrix.one_mulVec] using
    hMat.dotProduct_mulVec_update_of_orthog W (fun _ ↦ hR _) hJ (by simp)

end TransformedStages

/-! ### 3. Explicit RK Reduction at `J = 0` and W-Method Order Conditions -/

section ExplicitReductionAndOrder
variable {s : ℕ}

/-- Explicit Butcher tableau `(T.alpha, T.b, T.alphaRowSum)` obtained from `T` in the purely
explicit limit `J = 0`. -/
def explicitButcher (T : RosenbrockWannerTableau s) : ButcherTableau s where
  matrix := T.alpha
  weights := T.b
  nodes := T.alphaRowSum

/-- Definitional unfolding of `explicitButcher`. -/
lemma explicitButcher_def (T : RosenbrockWannerTableau s) :
    T.explicitButcher = ⟨T.alpha, T.b, T.alphaRowSum⟩ := rfl

@[simp, grind =] lemma explicitButcher_matrix (T : RosenbrockWannerTableau s) :
    T.explicitButcher.matrix = T.alpha := rfl

@[simp, grind =] lemma explicitButcher_weights (T : RosenbrockWannerTableau s) :
    T.explicitButcher.weights = T.b := rfl

@[simp, grind =] lemma explicitButcher_nodes (T : RosenbrockWannerTableau s) :
    T.explicitButcher.nodes = T.alphaRowSum := rfl

/-- When `T.IsStrictlyLowerAlpha`, `T.explicitButcher` is explicit (`IsExplicit`). -/
theorem IsStrictlyLowerAlpha.isExplicit_explicitButcher {T : RosenbrockWannerTableau s}
    (hα : T.IsStrictlyLowerAlpha) : T.explicitButcher.IsExplicit :=
  hα

/-- **Reduction to explicit Runge–Kutta when `J = 0`**: regardless of `Γ` (for any `γ₀ ≠ 0` and
`dt ≠ 0`), when `J = 0`, any solution `K` of `IsTransformedStageSol γ₀ R 0 dt y₀ K` produces the
exact explicit Runge–Kutta update `T.explicitButcher.explicitStep R dt y₀`. -/
theorem transformedUpdate_zero_jacobian {n : Type*} [Fintype n] [DecidableEq n]
    {T : RosenbrockWannerTableau s} {γ₀ dt : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀) (hγ₀ : γ₀ ≠ 0)
    (hdt : dt ≠ 0) {R : (n → ℝ) → n → ℝ} {y₀ : n → ℝ} {K : Fin s → n → ℝ}
    (hK : T.IsTransformedStageSol γ₀ R 0 dt y₀ K) :
    T.transformedUpdate y₀ K = T.explicitButcher.explicitStep R dt y₀ := by
  let Ktilde := T.gammaInvMulStages K
  have hKeq : K = T.gammaMulStages Ktilde := (T.gammaMulStages_gammaInvMulStages hγ hγ₀ K).symm
  have hK' : T.IsTransformedStageSol γ₀ R 0 dt y₀ (T.gammaMulStages Ktilde) := hKeq ▸ hK
  have hMat := (isTransformedStageSol_iff_isMatrixStageSol
    hα hγ hγ₀ hdt R 0 y₀ Ktilde).mp hK'
  have hKtilde_eq : ∀ i : Fin s, Ktilde i = dt • R (T.stageState y₀ Ktilde i) := fun i ↦ by
    have hi := (isMatrixStageSol_iff.mp hMat) i
    simpa only [smul_zero, sub_zero, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] using hi
  have hY : T.explicitButcher.IsStageSolution R dt y₀
      (fun i ↦ T.stageState y₀ Ktilde i) := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    rw [stageState_def, explicitButcher_matrix]
    have hf := sum_filter_lt_eq_full (fun j ↦ T.alpha i j • Ktilde j) i fun j hij ↦ by
      rw [hα.apply_eq_zero_of_le hij, zero_smul]
    rw [hf]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hKtilde_eq j, smul_smul, mul_comm dt (T.alpha i j), ← smul_smul]
  have hY_eq :=
    T.explicitButcher.eq_explicitStages_of_isStageSolution hα.isExplicit_explicitButcher hY
  have hK_stage : ∀ i : Fin s,
      Ktilde i = dt • R (T.explicitButcher.explicitStages R dt y₀ i) := fun i ↦ by
    rw [hKtilde_eq i, congrFun hY_eq i]
  rw [hKeq, T.transformedUpdate_gammaMulStages hγ hγ₀, update_def,
    T.explicitButcher.explicitStep_eq_add_smul R dt y₀, explicitButcher_weights]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hK_stage i, smul_smul, mul_comm (T.b i) dt, ← smul_smul]

/-- Order-2 $W$-method conditions (`Hairer–Wanner, IV.7`): the underlying explicit RK tableau has
order 2 and `∑ i, b_i * γ_i = 0` where `γ_i = ∑ j, Γ_{ij}`. -/
def IsWOrderTwo (T : RosenbrockWannerTableau s) : Prop :=
  T.explicitButcher.IsOrderTwo ∧ (∑ i : Fin s, T.b i * T.gammaRowSum i) = 0

/-- Definitional unfolding of `IsWOrderTwo`. -/
lemma isWOrderTwo_def (T : RosenbrockWannerTableau s) :
    T.IsWOrderTwo =
      (T.explicitButcher.IsOrderTwo ∧ (∑ i : Fin s, T.b i * T.gammaRowSum i) = 0) := rfl

@[simp, grind =] lemma isWOrderTwo_iff {T : RosenbrockWannerTableau s} :
    T.IsWOrderTwo ↔
      T.explicitButcher.IsOrderTwo ∧ (∑ i : Fin s, T.b i * T.gammaRowSum i) = 0 := Iff.rfl

/-- Order-3 $W$-method conditions (`Hairer–Wanner, IV.7`): `IsWOrderTwo`, the underlying explicit
RK tableau has order 3, and the three Jacobian order-3 conditions vanish:
`∑ b_i a_{ij} γ_j = 0`, `∑ b_i γ_{ij} a_j = 0`, and `∑ b_i γ_{ij} γ_j = 0`. -/
def IsWOrderThree (T : RosenbrockWannerTableau s) : Prop :=
  T.IsWOrderTwo ∧
    T.explicitButcher.IsOrderThree ∧
    (∑ i : Fin s, ∑ j : Fin s, T.b i * T.alpha i j * T.gammaRowSum j) = 0 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.b i * T.gamma i j * T.alphaRowSum j) = 0 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.b i * T.gamma i j * T.gammaRowSum j) = 0

/-- Definitional unfolding of `IsWOrderThree`. -/
lemma isWOrderThree_def (T : RosenbrockWannerTableau s) :
    T.IsWOrderThree =
      (T.IsWOrderTwo ∧
        T.explicitButcher.IsOrderThree ∧
        (∑ i : Fin s, ∑ j : Fin s, T.b i * T.alpha i j * T.gammaRowSum j) = 0 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.b i * T.gamma i j * T.alphaRowSum j) = 0 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.b i * T.gamma i j * T.gammaRowSum j) = 0) := rfl

@[simp, grind =] lemma isWOrderThree_iff {T : RosenbrockWannerTableau s} :
    T.IsWOrderThree ↔
      T.IsWOrderTwo ∧
        T.explicitButcher.IsOrderThree ∧
        (∑ i : Fin s, ∑ j : Fin s, T.b i * T.alpha i j * T.gammaRowSum j) = 0 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.b i * T.gamma i j * T.alphaRowSum j) = 0 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.b i * T.gamma i j * T.gammaRowSum j) = 0 := Iff.rfl

/-- Every order-3 $W$-method satisfies the order-2 $W$-method conditions. -/
theorem IsWOrderThree.isWOrderTwo {T : RosenbrockWannerTableau s} (h : T.IsWOrderThree) :
    T.IsWOrderTwo := h.1

end ExplicitReductionAndOrder

/-! ### 4. Stability Function Equivalence via Butcher Tableaus -/

section StabilityBridge
variable {s : ℕ}

/-- Equivalent Runge–Kutta Butcher tableau `(α + Γ, b, c)` governing the linear stability
function `R(z) = 1 + z bᵀ (I - z (α + Γ))⁻¹ 1` of a Rosenbrock–W method. -/
def stabilityButcher (T : RosenbrockWannerTableau s) : ButcherTableau s where
  matrix := T.alpha + T.gamma
  weights := T.b
  nodes := fun i ↦ T.alphaRowSum i + T.gammaRowSum i

/-- Definitional unfolding of `stabilityButcher`. -/
lemma stabilityButcher_def (T : RosenbrockWannerTableau s) :
    T.stabilityButcher =
      ⟨T.alpha + T.gamma, T.b, fun i ↦ T.alphaRowSum i + T.gammaRowSum i⟩ := rfl

@[simp, grind =] lemma stabilityButcher_matrix (T : RosenbrockWannerTableau s) :
    T.stabilityButcher.matrix = T.alpha + T.gamma := rfl

@[simp, grind =] lemma stabilityButcher_weights (T : RosenbrockWannerTableau s) :
    T.stabilityButcher.weights = T.b := rfl

/-- `T.stabilityButcher` is always node-consistent. -/
theorem isNodeConsistent_stabilityButcher (T : RosenbrockWannerTableau s) :
    T.stabilityButcher.IsNodeConsistent := fun i ↦ by
  simp [stabilityButcher, alphaRowSum, gammaRowSum, Finset.sum_add_distrib]

/-- For `T.IsStrictlyLowerAlpha` and `T.IsLowerGammaWithDiag γ₀`, the stability pencil
`T.stabilityButcher.stabilityPencil z` is lower triangular with constant diagonal `1 - γ₀ * z`,
hence its determinant equals `(1 - γ₀ * z) ^ s`. -/
theorem det_stabilityButcher_stabilityPencil {T : RosenbrockWannerTableau s} {γ₀ : ℝ}
    (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀) (z : ℂ) :
    (T.stabilityButcher.stabilityPencil z).det = (1 - (γ₀ : ℂ) * z) ^ s := by
  have hlt : (T.stabilityButcher.stabilityPencil z).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    rw [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_ne hij'.ne, stabilityButcher_matrix,
      Matrix.add_apply, hα.apply_eq_zero_of_le hij'.le, hγ.1 i j hij', add_zero,
      Complex.ofReal_zero, mul_zero, sub_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  have hdiag : ∀ i : Fin s, T.stabilityButcher.stabilityPencil z i i = 1 - (γ₀ : ℂ) * z :=
    fun i ↦ by
      rw [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_eq, stabilityButcher_matrix,
        Matrix.add_apply, hα.apply_eq_zero_of_le le_rfl, hγ.2 i, zero_add, mul_comm]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Scalar linear stability-function equivalence**: on the scalar linear test equation
`R(u) = λ • u` (`J = λ • 1`, `z = λ * dt`), whenever `1 - γ₀ * (λ * dt) ≠ 0`, any solution `K`
of `IsTransformedStageSol γ₀ (fun u ↦ λ • u) (λ • 1) dt y₀ K` produces the exact amplification
`T.transformedUpdate y₀ K = R(z).re • y₀`. -/
theorem transformedUpdate_scalar_linear_eq_stabilityFunction {T : RosenbrockWannerTableau s}
    {γ₀ lam dt : ℝ} (hα : T.IsStrictlyLowerAlpha) (hγ : T.IsLowerGammaWithDiag γ₀)
    (hγ₀ : γ₀ ≠ 0) (hdt : dt ≠ 0) (hz : 1 - γ₀ * (lam * dt) ≠ 0)
    {y₀ : Fin 1 → ℝ} {K : Fin s → Fin 1 → ℝ}
    (hK : T.IsTransformedStageSol γ₀ (fun u ↦ lam • u) (lam • 1) dt y₀ K) :
    T.transformedUpdate y₀ K =
      (T.stabilityButcher.stabilityFunction ((lam * dt : ℝ) : ℂ)).re • y₀ := by
  let Ktilde := T.gammaInvMulStages K
  have hKeq : K = T.gammaMulStages Ktilde := (T.gammaMulStages_gammaInvMulStages hγ hγ₀ K).symm
  have hK' : T.IsTransformedStageSol γ₀ (fun u ↦ lam • u) (lam • 1) dt y₀
      (T.gammaMulStages Ktilde) := hKeq ▸ hK
  have hMat := (isTransformedStageSol_iff_isMatrixStageSol
    hα hγ hγ₀ hdt (fun u ↦ lam • u) (lam • 1) y₀ Ktilde).mp hK'
  let zR : ℝ := lam * dt
  let M : Matrix (Fin s) (Fin s) ℝ := 1 - zR • (T.alpha + T.gamma)
  have hM_lt : M.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [M, Matrix.one_apply_ne hij'.ne, hα.apply_eq_zero_of_le hij'.le, hγ.1 i j hij']
  have hM_det : M.det = (1 - γ₀ * zR) ^ s := by
    rw [Matrix.det_of_isLowerTriangular M hM_lt]
    have hdiag : ∀ i : Fin s, M i i = 1 - γ₀ * zR := fun i ↦ by
      simp [M, hα.apply_eq_zero_of_le le_rfl, hγ.2 i, mul_comm zR γ₀]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hM_unit : IsUnit M.det := by rw [hM_det]; exact (pow_ne_zero s hz).isUnit
  let u : Fin s → ℝ := fun i ↦ Ktilde i 0
  have hMu : M *ᵥ u = (zR * y₀ 0) • (1 : Fin s → ℝ) := by
    ext i
    have hi := congrFun ((isMatrixStageSol_iff.mp hMat) i) 0
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, smul_zero, add_zero] at hi
    rw [stageState_def] at hi
    have hα_full : ∑ j ∈ Finset.univ.filter (· < i), T.alpha i j * Ktilde j 0 =
        ∑ j : Fin s, T.alpha i j * Ktilde j 0 :=
      sum_filter_lt_eq_full (fun j ↦ T.alpha i j * Ktilde j 0) i fun j hij ↦ by
        rw [hα.apply_eq_zero_of_le hij, zero_mul]
    have hγ_full : ∑ j ∈ Finset.univ.filter (· < i), T.gamma i j * Ktilde j 0 =
        ∑ j : Fin s, T.gamma i j * Ktilde j 0 - γ₀ * Ktilde i 0 := by
      have hf := Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)
        (fun j ↦ T.gamma i j * Ktilde j 0)
      have hge : ∑ j ∈ Finset.univ.filter (fun x : Fin s ↦ ¬ x < i), T.gamma i j * Ktilde j 0 =
          γ₀ * Ktilde i 0 := by
        rw [Finset.sum_eq_single i]
        · rw [hγ.2 i]
        · intro j hj hji
          have hij : i < j := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hji.symm
          rw [hγ.1 i j hij, zero_mul]
        · intro hi_mem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi_mem
      linarith
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hγ.2 i, hα_full, hγ_full] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, Pi.smul_apply, Pi.one_apply, mul_one, M, u, zR]
    have hsum_id : ∑ x : Fin s, ((if i = x then (1 : ℝ) else 0) -
        (lam * dt) * (T.alpha i x + T.gamma i x)) * Ktilde x 0 =
        Ktilde i 0 - (lam * dt) * (∑ x : Fin s, T.alpha i x * Ktilde x 0 +
          ∑ x : Fin s, T.gamma i x * Ktilde x 0) := by
      calc
        ∑ x : Fin s, ((if i = x then (1 : ℝ) else 0) -
            (lam * dt) * (T.alpha i x + T.gamma i x)) * Ktilde x 0
            = ∑ x : Fin s, ((if i = x then Ktilde x 0 else 0) -
                ((lam * dt) * (T.alpha i x * Ktilde x 0) +
                  (lam * dt) * (T.gamma i x * Ktilde x 0))) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                split_ifs <;> ring
        _ = Ktilde i 0 - (lam * dt) * (∑ x : Fin s, T.alpha i x * Ktilde x 0 +
              ∑ x : Fin s, T.gamma i x * Ktilde x 0) := by
              rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
                Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    rw [hsum_id]
    linarith
  have hu_eq : u = (zR * y₀ 0) • (M⁻¹ *ᵥ (1 : Fin s → ℝ)) := by
    calc
      u = M⁻¹ *ᵥ (M *ᵥ u) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM_unit, Matrix.one_mulVec]
      _ = (zR * y₀ 0) • (M⁻¹ *ᵥ (1 : Fin s → ℝ)) := by rw [hMu, Matrix.mulVec_smul]
  have hpen_eq : T.stabilityButcher.stabilityPencil (zR : ℂ) = M.map Complex.ofReal := by
    ext i j
    simp only [ButcherTableau.stabilityPencil_apply, stabilityButcher_matrix, Matrix.add_apply,
      Matrix.map_apply, M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp
  have hpen_det : (T.stabilityButcher.stabilityPencil (zR : ℂ)).det ≠ 0 := by
    rw [det_stabilityButcher_stabilityPencil hα hγ]
    exact pow_ne_zero s (by exact_mod_cast hz)
  have hstab_re : (T.stabilityButcher.stabilityFunction (zR : ℂ)).re =
      1 + zR * dotProduct T.b (M⁻¹ *ᵥ (1 : Fin s → ℝ)) := by
    rw [T.stabilityButcher.stabilityFunction_of_det_ne_zero hpen_det, hpen_eq]
    have hmap : (M.map Complex.ofReal)⁻¹ = M⁻¹.map Complex.ofReal := by
      refine Matrix.inv_eq_left_inv ?_
      change M⁻¹.map Complex.ofRealHom * M.map Complex.ofRealHom = 1
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM_unit]
      ext i j
      simp [Matrix.one_apply]
    rw [hmap]
    simp only [ButcherTableau.complexWeights_apply, stabilityButcher_weights, dotProduct,
      Matrix.mulVec, Pi.one_apply, mul_one, Matrix.map_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    simp [Complex.add_re, Complex.ofReal_re]
  rw [hKeq, T.transformedUpdate_gammaMulStages hγ hγ₀, update_def, hstab_re]
  ext c
  rw [Subsingleton.elim c 0]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hbu : ∑ i : Fin s, T.b i * Ktilde i 0 =
      zR * y₀ 0 * dotProduct T.b (M⁻¹ *ᵥ (1 : Fin s → ℝ)) := by
    have hcomp : ∀ i : Fin s, Ktilde i 0 = (zR * y₀ 0) * (M⁻¹ *ᵥ (1 : Fin s → ℝ)) i :=
      fun i ↦ congrFun hu_eq i
    simp_rw [hcomp, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hbu]
  ring

end StabilityBridge

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Transformed matrix `ã` of `rosenbrockEulerTableau` is `0`. -/
theorem rosenbrockEulerTableau_transformedAlpha :
    rosenbrockEulerTableau.transformedAlpha = 0 := by
  ext i j; simp [transformedAlpha]

/-- Transformed matrix `C` of `rosenbrockEulerTableau` at `γ₀ = 1` is `0`. -/
theorem rosenbrockEulerTableau_transformedC :
    rosenbrockEulerTableau.transformedC 1 = 0 := by
  ext i j
  fin_cases i; fin_cases j
  have h1 : rosenbrockEulerTableau.gamma = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  simp [transformedC, h1]

/-- Transformed weights `m` of `rosenbrockEulerTableau` equal `1`. -/
theorem rosenbrockEulerTableau_transformedWeights :
    rosenbrockEulerTableau.transformedWeights = fun _ ↦ 1 := by
  ext i
  fin_cases i
  have h1 : rosenbrockEulerTableau.gamma = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  simp [transformedWeights, h1, Matrix.mulVec, dotProduct]

/-- The Butcher stability tableau of `rosenbrockEulerTableau` equals `backwardEulerTableau`, hence
is $L$-stable (`IsLStable`). -/
theorem rosenbrockEulerTableau_stabilityButcher_eq :
    rosenbrockEulerTableau.stabilityButcher = backwardEulerTableau := by
  ext i j
  · fin_cases i; fin_cases j
    simp [stabilityButcher_matrix, backwardEulerTableau_matrix_apply,
      rosenbrockEulerTableau_alpha, rosenbrockEulerTableau_gamma]
  · fin_cases i
    simp [stabilityButcher_weights, backwardEulerTableau_weights_apply, rosenbrockEulerTableau_b]
  · fin_cases i
    simp [stabilityButcher, backwardEulerTableau_nodes_apply, alphaRowSum, gammaRowSum,
      rosenbrockEulerTableau_alpha, rosenbrockEulerTableau_gamma]

/-- Positive stability witness: `rosenbrockEulerTableau.stabilityButcher.IsLStable`. -/
theorem rosenbrockEulerTableau_stabilityButcher_isLStable :
    rosenbrockEulerTableau.stabilityButcher.IsLStable :=
  rosenbrockEulerTableau_stabilityButcher_eq ▸ backwardEulerTableau_isLStable

/-- Negative sharpness witness: `rosenbrockEulerTableau` fails `IsWOrderTwo`
(`∑ b_i γ_i = 1 ≠ 0`). -/
theorem not_rosenbrockEulerTableau_isWOrderTwo :
    ¬ rosenbrockEulerTableau.IsWOrderTwo := fun h ↦ by
  have hsum := h.2
  simp [gammaRowSum, rosenbrockEulerTableau_gamma, rosenbrockEulerTableau_b] at hsum

end Witnesses

end NumericalAnalysis.RosenbrockWannerTableau
