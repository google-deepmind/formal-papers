module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Multi-Dimensional Cartesian Finite-Difference Operators, Conservation Fluxes, and Upwind Schemes

Reusable multi-dimensional Cartesian finite-difference operators on `EuclideanSpace ℝ (Fin d)`,
quantitative second-order central-difference consistency and Neumann-series matrix-inverse
perturbation bounds, Lax–Friedrichs conservation-law schemes, and first-order upwind advection
with SSP-RK3 (TVDRK3) convex-invariant stability.

## Main declarations

* `NumericalAnalysis.gridShift`, `NumericalAnalysis.gridPoint`,
  `NumericalAnalysis.centralDiffGrad`, `NumericalAnalysis.centralDiffHessian`,
  `NumericalAnalysis.centralDiffHessian_isSymm`, `NumericalAnalysis.centralDiffGrad_affine`,
  `NumericalAnalysis.centralDiffGrad_quadratic`, `NumericalAnalysis.centralDiffHessian_affine`,
  `NumericalAnalysis.centralDiffHessian_quadratic`.
* `NumericalAnalysis.abs_centralDiffGrad_sub_gradient_le`,
  `NumericalAnalysis.norm_centralDiffGrad_sub_gradient_le`,
  `NumericalAnalysis.norm_centralDiffHessian_sub_le`,
  `NumericalAnalysis.matrix_isUnit_and_inv_sub_inv_le`.
* `NumericalAnalysis.laxFriedrichsNumFlux`, `NumericalAnalysis.laxFriedrichsDivOp`,
  `NumericalAnalysis.laxFriedrichsEulerStep`, `NumericalAnalysis.laxFriedrichsNumFlux_diag`,
  `NumericalAnalysis.sum_laxFriedrichsFluxDiff_range`,
  `NumericalAnalysis.sum_laxFriedrichsDivOp_eq_boundary_flux`,
  `NumericalAnalysis.sum_laxFriedrichsDivOp_eq_zero_of_periodic`,
  `NumericalAnalysis.sum_laxFriedrichsEulerStep_eq_sum`,
  `NumericalAnalysis.laxFriedrichsEulerStep_mono`,
  `NumericalAnalysis.laxFriedrichsEulerStep_mem_Icc_of_div_zero`,
  `NumericalAnalysis.laxFriedrichsEulerStep_mem_Icc`.
* `NumericalAnalysis.upwindDeriv1D`, `NumericalAnalysis.upwindAdvectionOp`,
  `NumericalAnalysis.upwindAdvectionStep`, `NumericalAnalysis.upwindAdvectionStep_eq_convex_comb`,
  `NumericalAnalysis.upwindAdvectionStep_mono`, `NumericalAnalysis.upwindAdvectionStep_mem_Icc`,
  `NumericalAnalysis.abs_upwindAdvectionOp_sub_inner_gradient_le`,
  `NumericalAnalysis.shuOsherRK3_preserves_convex`,
  `NumericalAnalysis.shuOsherRK3_upwindAdvection_const`,
  `NumericalAnalysis.shuOsherRK3_upwindAdvection_mem_Icc`,
  `NumericalAnalysis.shuOsherRK3_laxFriedrichs_mem_Icc`.
* `NumericalAnalysis.upwindAdvectionStep_1D_cfl_one_mem_Icc`,
  `NumericalAnalysis.upwindAdvectionStep_1D_cfl_two_not_mem_Icc`,
  `NumericalAnalysis.upwindAdvectionStep_2D_cfl_one_mem_Icc`,
  `NumericalAnalysis.upwindAdvectionStep_2D_cfl_two_not_mem_Icc`.

## References

* Ashkan Javaherian, Ben Cox, *Ray-based inversion accounting for scattering for biomedical
  ultrasound computed tomography*, arXiv:2105.14098 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix RealInnerProductSpace

namespace NumericalAnalysis

/-! ### 1. Cartesian Grid Shifts and Coordinate Central Differences -/

section GridShiftAndCentralDiff
variable {d : ℕ}

/-- Coordinate shift `x + (m * dx) • e_k` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gridShift (dx : ℝ) (k : Fin d) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + ((m : ℝ) * dx) • EuclideanSpace.single k 1

lemma gridShift_def (dx : ℝ) (k : Fin d) (m : ℤ) :
    gridShift dx k m = fun x ↦ x + ((m : ℝ) * dx) • EuclideanSpace.single k 1 := rfl

@[simp, grind =] lemma gridShift_apply (dx : ℝ) (k : Fin d) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gridShift dx k m x = x + ((m : ℝ) * dx) • EuclideanSpace.single k 1 := rfl

lemma gridShift_zero (dx : ℝ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gridShift dx k 0 x = x := by simp [gridShift_apply]

lemma gridShift_zero_dx (k : Fin d) (m : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    gridShift 0 k m x = x := by simp [gridShift_apply]

lemma gridShift_add (dx : ℝ) (k : Fin d) (m₁ m₂ : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    gridShift dx k m₁ (gridShift dx k m₂ x) = gridShift dx k (m₁ + m₂) x := by
  simp only [gridShift_apply, add_assoc, ← add_smul]; congr 2; push_cast; ring

lemma gridShift_comm (dx : ℝ) (i j : Fin d) (m₁ m₂ : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    gridShift dx i m₁ (gridShift dx j m₂ x) = gridShift dx j m₂ (gridShift dx i m₁ x) := by
  simp only [gridShift_apply, add_right_comm]

lemma gridShift_neg_cancel (dx : ℝ) (k : Fin d) (m : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    gridShift dx k (-m) (gridShift dx k m x) = x := by
  rw [gridShift_add, neg_add_cancel, gridShift_zero]

lemma gridShift_coord_same (dx : ℝ) (k : Fin d) (m : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    gridShift dx k m x k = x k + (m : ℝ) * dx := by simp [gridShift_apply]

lemma gridShift_coord_ne (dx : ℝ) {i k : Fin d} (hik : i ≠ k) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : gridShift dx k m x i = x i := by
  simp [gridShift_apply, hik]

/-- Cartesian lattice point `x₀ + ∑_k (idx k * dx) • e_k` indexed by `idx : Fin d → ℤ`. -/
noncomputable def gridPoint (dx : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  x₀ + WithLp.toLp 2 fun k : Fin d ↦ (idx k : ℝ) * dx

lemma gridPoint_def (dx : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gridPoint dx x₀ = fun idx ↦ x₀ + WithLp.toLp 2 fun k : Fin d ↦ (idx k : ℝ) * dx := rfl

@[simp, grind =] lemma gridPoint_apply (dx : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (idx : Fin d → ℤ) (k : Fin d) : gridPoint dx x₀ idx k = x₀ k + (idx k : ℝ) * dx := rfl

@[simp] lemma gridPoint_zero (dx : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gridPoint dx x₀ 0 = x₀ := by ext k; simp [gridPoint_apply]

lemma gridShift_gridPoint (dx : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (idx : Fin d → ℤ)
    (k : Fin d) (m : ℤ) :
    gridShift dx k m (gridPoint dx x₀ idx) =
      gridPoint dx x₀ (Function.update idx k (idx k + m)) := by
  ext i; by_cases hik : i = k
  · subst hik
    simp only [gridShift_coord_same, gridPoint_apply, Function.update_self, Int.cast_add]; ring
  · simp [hik]

private lemma quadForm_gridShift {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (dx : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (k : Fin d) (m : ℤ) :
    (∑ p : Fin d, ∑ q : Fin d, Q p q * gridShift dx k m y p * gridShift dx k m y q) =
      (∑ p : Fin d, ∑ q : Fin d, Q p q * y p * y q) +
        2 * ((m : ℝ) * dx) * (∑ q : Fin d, Q k q * y q) + ((m : ℝ) * dx) ^ 2 * Q k k := by
  have hcoord : ∀ p : Fin d,
      gridShift dx k m y p = y p + (if p = k then (m : ℝ) * dx else 0) := fun p ↦ by
    by_cases hpk : p = k
    · subst hpk; simp
    · simp [hpk]
  simp_rw [hcoord]
  have hexp : ∀ p q : Fin d,
      Q p q * (y p + if p = k then (m : ℝ) * dx else 0) *
          (y q + if q = k then (m : ℝ) * dx else 0) =
        Q p q * y p * y q + (if q = k then ((m : ℝ) * dx) * (Q p k * y p) else 0) +
          (if p = k then ((m : ℝ) * dx) * (Q k q * y q) else 0) +
          (if p = k then (if q = k then ((m : ℝ) * dx) ^ 2 * Q k k else 0) else 0) :=
    fun p q ↦ by split_ifs <;> subst_vars <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : (∑ p : Fin d, ∑ q : Fin d, if q = k then ((m : ℝ) * dx) * (Q p k * y p) else 0) =
      ((m : ℝ) * dx) * ∑ p : Fin d, Q k p * y p := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hQ.apply p k]
  have h2 : (∑ p : Fin d, ∑ q : Fin d, if p = k then ((m : ℝ) * dx) * (Q k q * y q) else 0) =
      ((m : ℝ) * dx) * ∑ q : Fin d, Q k q * y q := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  have h3 : (∑ p : Fin d, ∑ q : Fin d,
      if p = k then (if q = k then ((m : ℝ) * dx) ^ 2 * Q k k else 0) else 0) =
      ((m : ℝ) * dx) ^ 2 * Q k k := by
    calc (∑ p : Fin d, ∑ q : Fin d,
          if p = k then (if q = k then ((m : ℝ) * dx) ^ 2 * Q k k else 0) else 0)
        = ∑ p : Fin d, if p = k then ((m : ℝ) * dx) ^ 2 * Q k k else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      _ = ((m : ℝ) * dx) ^ 2 * Q k k := by simp
  rw [h1, h2, h3]; ring

/-- Second-order coordinate central-difference gradient of `f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
noncomputable def centralDiffGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ (f (gridShift dx k 1 x) - f (gridShift dx k (-1) x)) / (2 * dx)

lemma centralDiffGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ) :
    centralDiffGrad f dx = fun x ↦ WithLp.toLp 2 fun k : Fin d ↦
      (f (gridShift dx k 1 x) - f (gridShift dx k (-1) x)) / (2 * dx) := rfl

@[simp, grind =] lemma centralDiffGrad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    centralDiffGrad f dx x k = (f (gridShift dx k 1 x) - f (gridShift dx k (-1) x)) / (2 * dx) :=
  rfl

@[simp] lemma centralDiffGrad_const (c dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffGrad (fun _ ↦ c) dx x = 0 := by ext k; simp

lemma centralDiffGrad_add (f g : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffGrad (fun y ↦ f y + g y) dx x = centralDiffGrad f dx x + centralDiffGrad g dx x := by
  ext k; simp only [centralDiffGrad_apply, PiLp.add_apply]; ring

lemma centralDiffGrad_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffGrad (fun y ↦ c * f y) dx x = c • centralDiffGrad f dx x := by
  ext k; simp only [centralDiffGrad_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `centralDiffGrad` is exact on affine functions `y ↦ c + ⟪a, y⟫` whenever `dx ≠ 0`. -/
theorem centralDiffGrad_affine (c : ℝ) (a : EuclideanSpace ℝ (Fin d)) {dx : ℝ} (hdx : dx ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffGrad (fun y ↦ c + ⟪a, y⟫) dx x = a := by
  ext k
  simp only [centralDiffGrad_apply, gridShift_apply, inner_add_right, inner_smul_right,
    EuclideanSpace.inner_single_right, one_mul, Int.cast_one, Int.cast_neg, starRingEnd_apply,
    star_trivial]
  field_simp [hdx]; ring

/-- `centralDiffGrad` is exact on symmetric quadratic forms whenever `dx ≠ 0`. -/
theorem centralDiffGrad_quadratic (c : ℝ) (a : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) {dx : ℝ} (hdx : dx ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    centralDiffGrad
        (fun y ↦ c + ⟪a, y⟫ + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, Q i j * y i * y j)
        dx x k = a k + ∑ j : Fin d, Q k j * x j := by
  rw [centralDiffGrad_add, PiLp.add_apply, centralDiffGrad_affine c a hdx x, centralDiffGrad_smul,
    PiLp.smul_apply, smul_eq_mul, centralDiffGrad_apply, quadForm_gridShift hQ dx x k 1,
    quadForm_gridShift hQ dx x k (-1)]
  push_cast; field_simp [hdx]; ring

/-- Second-order coordinate central-difference Hessian matrix of
`f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
noncomputable def centralDiffHessian (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (f (gridShift dx i 1 x) - 2 * f x + f (gridShift dx i (-1) x)) / dx ^ 2
    else
      (f (gridShift dx j 1 (gridShift dx i 1 x)) - f (gridShift dx j (-1) (gridShift dx i 1 x)) -
        f (gridShift dx j 1 (gridShift dx i (-1) x)) +
        f (gridShift dx j (-1) (gridShift dx i (-1) x))) / (4 * dx ^ 2)

lemma centralDiffHessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ) :
    centralDiffHessian f dx = fun x ↦ Matrix.of fun i j ↦
      if i = j then
        (f (gridShift dx i 1 x) - 2 * f x + f (gridShift dx i (-1) x)) / dx ^ 2
      else
        (f (gridShift dx j 1 (gridShift dx i 1 x)) - f (gridShift dx j (-1) (gridShift dx i 1 x)) -
          f (gridShift dx j 1 (gridShift dx i (-1) x)) +
          f (gridShift dx j (-1) (gridShift dx i (-1) x))) / (4 * dx ^ 2) := rfl

@[simp, grind =] lemma centralDiffHessian_apply_diag (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    centralDiffHessian f dx x i i =
      (f (gridShift dx i 1 x) - 2 * f x + f (gridShift dx i (-1) x)) / dx ^ 2 := by
  simp [centralDiffHessian]

lemma centralDiffHessian_apply_of_ne (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {i j : Fin d} (hij : i ≠ j) :
    centralDiffHessian f dx x i j =
      (f (gridShift dx j 1 (gridShift dx i 1 x)) - f (gridShift dx j (-1) (gridShift dx i 1 x)) -
        f (gridShift dx j 1 (gridShift dx i (-1) x)) +
        f (gridShift dx j (-1) (gridShift dx i (-1) x))) / (4 * dx ^ 2) := by
  simp [centralDiffHessian, hij]

/-- The central-difference Hessian matrix is unconditionally symmetric for every scalar field. -/
theorem centralDiffHessian_isSymm (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (centralDiffHessian f dx x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [centralDiffHessian_apply_of_ne f dx x (Ne.symm hij),
      centralDiffHessian_apply_of_ne f dx x hij, gridShift_comm dx i j 1 1 x,
      gridShift_comm dx i j (-1) 1 x, gridShift_comm dx i j 1 (-1) x,
      gridShift_comm dx i j (-1) (-1) x]; ring

@[simp] lemma centralDiffHessian_const (c dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffHessian (fun _ ↦ c) dx x = 0 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [centralDiffHessian_apply_diag, Matrix.zero_apply]; ring
  · simp [centralDiffHessian_apply_of_ne _ _ _ hij]

lemma centralDiffHessian_add (f g : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffHessian (fun y ↦ f y + g y) dx x =
      centralDiffHessian f dx x + centralDiffHessian g dx x := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [centralDiffHessian_apply_diag, Matrix.add_apply]; ring
  · simp only [centralDiffHessian_apply_of_ne _ _ _ hij, Matrix.add_apply]; ring

lemma centralDiffHessian_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffHessian (fun y ↦ c * f y) dx x = c • centralDiffHessian f dx x := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [centralDiffHessian_apply_diag, Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [centralDiffHessian_apply_of_ne _ _ _ hij, Matrix.smul_apply, smul_eq_mul]; ring

/-- `centralDiffHessian` vanishes identically on affine functions `y ↦ c + ⟪a, y⟫`. -/
theorem centralDiffHessian_affine (c : ℝ) (a : EuclideanSpace ℝ (Fin d)) (dx : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : centralDiffHessian (fun y ↦ c + ⟪a, y⟫) dx x = 0 := by
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [centralDiffHessian_apply_diag, gridShift_apply, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_right, one_mul, Int.cast_one, Int.cast_neg, Matrix.zero_apply]
    ring
  · simp only [centralDiffHessian_apply_of_ne _ _ _ hij, gridShift_apply, inner_add_right,
      inner_smul_right, EuclideanSpace.inner_single_right, one_mul, Int.cast_one, Int.cast_neg,
      Matrix.zero_apply]
    ring

/-- `centralDiffHessian` recovers the exact symmetric Hessian `Q` on quadratic forms whenever
`dx ≠ 0`. -/
theorem centralDiffHessian_quadratic (c : ℝ) (a : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) {dx : ℝ} (hdx : dx ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffHessian
        (fun y ↦ c + ⟪a, y⟫ + (1 / 2 : ℝ) * ∑ p : Fin d, ∑ q : Fin d, Q p q * y p * y q)
        dx x = Q := by
  rw [centralDiffHessian_add, centralDiffHessian_affine, zero_add, centralDiffHessian_smul]
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [centralDiffHessian_apply_diag, quadForm_gridShift hQ dx x i 1,
      quadForm_gridShift hQ dx x i (-1)]
    push_cast; field_simp [hdx]; ring
  · rw [centralDiffHessian_apply_of_ne _ _ _ hij,
      quadForm_gridShift hQ dx (gridShift dx i 1 x) j 1,
      quadForm_gridShift hQ dx (gridShift dx i 1 x) j (-1),
      quadForm_gridShift hQ dx (gridShift dx i (-1) x) j 1,
      quadForm_gridShift hQ dx (gridShift dx i (-1) x) j (-1)]
    have hlin : (∑ q : Fin d, Q j q * gridShift dx i 1 x q) -
        (∑ q : Fin d, Q j q * gridShift dx i (-1) x q) = 2 * dx * Q i j := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ q : Fin d,
          Q j q * gridShift dx i 1 x q - Q j q * gridShift dx i (-1) x q =
            if q = i then 2 * dx * Q i j else 0 := fun q ↦ by
        by_cases hqi : q = i
        · subst hqi
          simp only [gridShift_coord_same, Int.cast_one, Int.cast_neg, ↓reduceIte, hQ.apply q j]
          ring
        · simp [hqi]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsimp :
        (1 / 2 : ℝ) *
          (((∑ p, ∑ q, Q p q * gridShift dx i 1 x p * gridShift dx i 1 x q) +
              2 * ((1 : ℤ) * dx) * ∑ q, Q j q * gridShift dx i 1 x q + ((1 : ℤ) * dx) ^ 2 * Q j j -
            ((∑ p, ∑ q, Q p q * gridShift dx i 1 x p * gridShift dx i 1 x q) +
              2 * ((-1 : ℤ) * dx) * ∑ q, Q j q * gridShift dx i 1 x q +
                ((-1 : ℤ) * dx) ^ 2 * Q j j) -
            ((∑ p, ∑ q, Q p q * gridShift dx i (-1) x p * gridShift dx i (-1) x q) +
              2 * ((1 : ℤ) * dx) * ∑ q, Q j q * gridShift dx i (-1) x q +
                ((1 : ℤ) * dx) ^ 2 * Q j j) +
            ((∑ p, ∑ q, Q p q * gridShift dx i (-1) x p * gridShift dx i (-1) x q) +
              2 * ((-1 : ℤ) * dx) * ∑ q, Q j q * gridShift dx i (-1) x q +
                ((-1 : ℤ) * dx) ^ 2 * Q j j)) / (4 * dx ^ 2)) =
          ((∑ q, Q j q * gridShift dx i 1 x q) - (∑ q, Q j q * gridShift dx i (-1) x q)) /
            (2 * dx) := by push_cast; field_simp [hdx]; ring
    rw [hsimp, hlin]; field_simp [hdx]

end GridShiftAndCentralDiff

/-! ### 2. Second-Order Central-Difference Consistency and Matrix-Inverse Perturbation -/

section ConsistencyAndMatrixPerturbation

private lemma abs_sub_le_of_hasDerivAt {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Icc a b, HasDerivAt g (g' r) r) (hbd : ∀ r ∈ Icc a b, |g' r| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc a b) (x := a) (y := b)
    (C := C) (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hbd r hr)
    (convex_Icc a b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hm

private lemma abs_centralDiff1_le_real {g g₁ : ℝ → ℝ} {s δ B : ℝ} (hδ : δ ≠ 0)
    (hdg : ∀ r, HasDerivAt g (g₁ r) r) (hbg₁ : ∀ r, |g₁ r| ≤ B) :
    |(g (s + δ) - g (s - δ)) / (2 * δ)| ≤ B := by
  have hm := abs_sub_le_of_hasDerivAt (a := s - |δ|) (b := s + |δ|) (C := B)
    (by linarith [abs_nonneg δ]) (fun r _ ↦ hdg r) (fun r _ ↦ hbg₁ r)
  have hdiff : |g (s + δ) - g (s - δ)| ≤ B * (2 * |δ|) := by
    have heq : |g (s + δ) - g (s - δ)| = |g (s + |δ|) - g (s - |δ|)| := by
      rcases lt_or_gt_of_ne hδ with h | h
      · rw [abs_of_neg h, abs_sub_comm]; congr 1; ring_nf
      · rw [abs_of_pos h]
    rw [heq]; exact hm.trans_eq (by ring)
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    div_le_iff₀ (mul_pos two_pos (abs_pos.mpr hδ))]
  exact hdiff

private lemma abs_stencil2_le_real {g g₁ g₂ : ℝ → ℝ} {s δ B : ℝ} (hB : 0 ≤ B)
    (hdg : ∀ r, HasDerivAt g (g₁ r) r) (hdg₁ : ∀ r, HasDerivAt g₁ (g₂ r) r)
    (hbg₂ : ∀ r, |g₂ r| ≤ B) : |g (s + δ) - 2 * g s + g (s - δ)| ≤ 2 * B * δ ^ 2 := by
  let G : ℝ → ℝ := fun r ↦ g (s + r) + g (s - r) - 2 * g s
  have hGd : ∀ r, HasDerivAt G (g₁ (s + r) - g₁ (s - r)) r := fun r ↦
    (((hdg (s + r)).comp_const_add s r).add ((hdg (s - r)).comp_const_sub s r) |>.sub_const
      (2 * g s)).congr_deriv (by ring)
  have hGb : ∀ r ∈ Icc 0 |δ|, |g₁ (s + r) - g₁ (s - r)| ≤ 2 * B * |δ| := fun r hr ↦ by
    have h1 := abs_sub_le_of_hasDerivAt (a := s - r) (b := s + r) (C := B)
      (by linarith [hr.1]) (fun t _ ↦ hdg₁ t) (fun t _ ↦ hbg₂ t)
    calc |g₁ (s + r) - g₁ (s - r)| ≤ B * (s + r - (s - r)) := h1
      _ = 2 * B * r := by ring
      _ ≤ 2 * B * |δ| := mul_le_mul_of_nonneg_left hr.2 (by positivity)
  have hm := abs_sub_le_of_hasDerivAt (abs_nonneg δ) (fun r _ ↦ hGd r) hGb
  have hG0 : G 0 = 0 := by simp only [G, add_zero, sub_zero]; ring
  have hGd_eq : G (|δ|) = g (s + δ) - 2 * g s + g (s - δ) := by
    dsimp only [G]; rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_nonpos h]; ring_nf
  rw [hG0, hGd_eq, sub_zero, sub_zero] at hm
  exact hm.trans_eq (by nlinarith [sq_abs δ])

private lemma abs_centralDiff1_sub_le_real {g g₁ g₂ g₃ : ℝ → ℝ} {s δ B : ℝ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hdg : ∀ r, HasDerivAt g (g₁ r) r)
    (hdg₁ : ∀ r, HasDerivAt g₁ (g₂ r) r) (hdg₂ : ∀ r, HasDerivAt g₂ (g₃ r) r)
    (hbg₃ : ∀ r, |g₃ r| ≤ B) : |(g (s + δ) - g (s - δ)) / (2 * δ) - g₁ s| ≤ B * δ ^ 2 := by
  let G : ℝ → ℝ := fun r ↦ g (s + r) - g (s - r) - 2 * r * g₁ s
  have hGd : ∀ r, HasDerivAt G (g₁ (s + r) - 2 * g₁ s + g₁ (s - r)) r := fun r ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u * g₁ s) (2 * g₁ s) r := by
      simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (2 : ℝ)).mul_const (g₁ s)
    exact ((((hdg (s + r)).comp_const_add s r).sub ((hdg (s - r)).comp_const_sub s r)).sub
      hlin).congr_deriv (by ring)
  have hGb : ∀ r ∈ Icc 0 |δ|, |g₁ (s + r) - 2 * g₁ s + g₁ (s - r)| ≤ 2 * B * |δ| ^ 2 :=
    fun r hr ↦ (abs_stencil2_le_real hB hdg₁ hdg₂ hbg₃).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) (by positivity))
  have hm := abs_sub_le_of_hasDerivAt (abs_nonneg δ) (fun r _ ↦ hGd r) hGb
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero, sub_zero] at hm
  have hq : |(g (s + δ) - g (s - δ)) / (2 * δ) - g₁ s| = |G (|δ|)| / (2 * |δ|) := by
    rw [div_sub' (mul_ne_zero two_ne_zero hδ), abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2)]
    congr 1; dsimp only [G]
    rcases lt_or_gt_of_ne hδ with h | h
    · rw [abs_of_neg h, ← abs_neg]; congr 1; ring_nf
    · rw [abs_of_pos h]
  rw [hq, div_le_iff₀ (mul_pos two_pos (abs_pos.mpr hδ))]
  exact hm.trans_eq (by rw [sq_abs]; ring)

private lemma abs_centralDiff2_sub_le_real {g g₁ g₂ g₃ g₄ : ℝ → ℝ} {s δ B : ℝ}
    (hδ : δ ≠ 0) (hB : 0 ≤ B) (hdg : ∀ r, HasDerivAt g (g₁ r) r)
    (hdg₁ : ∀ r, HasDerivAt g₁ (g₂ r) r) (hdg₂ : ∀ r, HasDerivAt g₂ (g₃ r) r)
    (hdg₃ : ∀ r, HasDerivAt g₃ (g₄ r) r) (hbg₄ : ∀ r, |g₄ r| ≤ B) :
    |(g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - g₂ s| ≤ 2 * B * δ ^ 2 := by
  let G : ℝ → ℝ := fun r ↦ g (s + r) - 2 * g s + g (s - r) - r ^ 2 * g₂ s
  have hGd : ∀ r, HasDerivAt G (g₁ (s + r) - g₁ (s - r) - 2 * r * g₂ s) r := fun r ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 * g₂ s) (2 * r * g₂ s) r :=
      ((hasDerivAt_pow 2 r).mul_const (g₂ s)).congr_deriv (by ring)
    exact (((((hdg (s + r)).comp_const_add s r).sub_const (2 * g s)).add
      ((hdg (s - r)).comp_const_sub s r)).sub hsq).congr_deriv (by ring)
  have hGb : ∀ r ∈ Icc 0 |δ|, |g₁ (s + r) - g₁ (s - r) - 2 * r * g₂ s| ≤ 2 * B * |δ| ^ 3 :=
    fun r hr ↦ by
      rcases hr.1.eq_or_lt with rfl | hrpos
      · simp only [add_zero, sub_zero, sub_self, mul_zero, zero_mul, abs_zero]; positivity
      · have h1 := abs_centralDiff1_sub_le_real (s := s) hrpos.ne' hB hdg₁ hdg₂ hdg₃ hbg₄
        have heq : g₁ (s + r) - g₁ (s - r) - 2 * r * g₂ s =
            (2 * r) * ((g₁ (s + r) - g₁ (s - r)) / (2 * r) - g₂ s) := by field_simp [hrpos.ne']
        rw [heq, abs_mul, abs_of_pos (mul_pos two_pos hrpos)]
        calc 2 * r * |(g₁ (s + r) - g₁ (s - r)) / (2 * r) - g₂ s|
            ≤ 2 * r * (B * r ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * B * r ^ 3 := by ring
          _ ≤ 2 * B * |δ| ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrpos.le hr.2 3) (by positivity)
  have hm := abs_sub_le_of_hasDerivAt (abs_nonneg δ) (fun r _ ↦ hGd r) hGb
  have hG0 : G 0 = 0 := by simp only [G, add_zero, sub_zero]; ring
  rw [hG0, sub_zero, sub_zero] at hm
  have hq : |(g (s + δ) - 2 * g s + g (s - δ)) / δ ^ 2 - g₂ s| = |G (|δ|)| / δ ^ 2 := by
    rw [div_sub' (pow_ne_zero 2 hδ), abs_div, abs_of_pos (sq_pos_of_ne_zero hδ)]
    congr 1; dsimp only [G]
    rcases lt_or_gt_of_ne hδ with h | h
    · rw [abs_of_neg h]; ring_nf
    · rw [abs_of_pos h]
  rw [hq, div_le_iff₀ (sq_pos_of_ne_zero hδ)]
  refine hm.trans_eq ?_
  calc 2 * B * |δ| ^ 3 * |δ| = 2 * B * (|δ| ^ 2) ^ 2 := by ring
    _ = 2 * B * δ ^ 2 * δ ^ 2 := by rw [sq_abs]; ring

private lemma hasDerivAt_iteratedFDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f) (x w : E) (v : Fin m → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ m f (x + s • w) v)
      (iteratedFDeriv ℝ (m + 1) f (x + t • w) (Fin.cons w v)) t := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (x + t • w) :=
    (hf.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast Nat.lt_succ_self m)) _
  have heval : HasFDerivAt (fun y : E ↦ iteratedFDeriv ℝ m f y v)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ v).comp
        (fderiv ℝ (iteratedFDeriv ℝ m f) (x + t • w))) (x + t • w) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) ℝ v).hasFDerivAt.comp
      (x + t • w) hdiff.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
  refine (heval.comp_hasDerivAt t hline).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [iteratedFDeriv_succ_apply_left]; rfl

private lemma abs_iteratedFDeriv_apply_le {d m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : ‖iteratedFDeriv ℝ m f y‖ ≤ B)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) :
    |iteratedFDeriv ℝ m f y v| ≤ B := by
  have h := (iteratedFDeriv ℝ m f y).le_opNorm v
  rw [Real.norm_eq_abs, Finset.prod_eq_one (fun i _ ↦ hv i), mul_one] at h
  exact h.trans hB

private lemma gradient_coord_eq_fderiv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    gradient f x k = fderiv ℝ f x (EuclideanSpace.single k 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial]

private lemma iteratedFDeriv_two_eq_fderiv_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    iteratedFDeriv ℝ 2 f x (Fin.cons (EuclideanSpace.single j 1)
        (Fin.cons (EuclideanSpace.single i 1) Fin.elim0)) =
      fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.single j 1) := by
  have h1 : (fun y ↦ gradient f y i) =
      fun y ↦ iteratedFDeriv ℝ 1 f y (Fin.cons (EuclideanSpace.single i 1) Fin.elim0) := by
    ext y; rw [gradient_coord_eq_fderiv, iteratedFDeriv_one_apply]; rfl
  rw [h1]
  have hd := hasDerivAt_iteratedFDeriv_line (m := 1) (hf.of_le (by norm_num))
    x (EuclideanSpace.single j 1) (Fin.cons (EuclideanSpace.single i 1) Fin.elim0) 0
  have h1d : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) x :=
    (hf.differentiable_iteratedFDeriv (m := 1) (by norm_num)) x
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ iteratedFDeriv ℝ 1 f y (Fin.cons (EuclideanSpace.single i 1) Fin.elim0)) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ
      (Fin.cons (EuclideanSpace.single i 1) Fin.elim0)).differentiableAt.comp x h1d
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add x
  have hdiff0 : HasFDerivAt
      (fun y ↦ iteratedFDeriv ℝ 1 f y (Fin.cons (EuclideanSpace.single i 1) Fin.elim0))
      (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 1 f y
        (Fin.cons (EuclideanSpace.single i 1) Fin.elim0)) x)
      (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hd2 := hdiff0.comp_hasDerivAt 0 hline
  simp only [zero_smul, add_zero] at hd hd2
  exact hd.unique hd2

/-- Coordinate-wise second-order consistency bound
`|centralDiffGrad f dx x k - gradient f x k| ≤ B * dx ^ 2` for a `C³` scalar field `f`. -/
theorem abs_centralDiffGrad_sub_gradient_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {dx B : ℝ} (hdx : dx ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 3 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |centralDiffGrad f dx x k - gradient f x k| ≤ B * dx ^ 2 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  have h := abs_centralDiff1_sub_le_real (s := 0) (δ := dx) (B := B) hdx hB
    (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 0) (hf.of_le (by norm_num)) x e Fin.elim0 r)
    (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 1) (hf.of_le (by norm_num)) x e _ r)
    (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 2) (hf.of_le (by norm_num)) x e _ r)
    (fun r ↦ abs_iteratedFDeriv_apply_le (hbd _) _ (fun i ↦ by fin_cases i <;> exact he))
  have h1 : iteratedFDeriv ℝ 1 f (x + (0 : ℝ) • e) (Fin.cons e Fin.elim0) = gradient f x k := by
    rw [zero_smul, add_zero, iteratedFDeriv_one_apply, gradient_coord_eq_fderiv]; rfl
  simp only [iteratedFDeriv_zero_apply, Nat.reduceAdd, h1] at h
  simpa only [centralDiffGrad_apply, gridShift_apply, zero_add, zero_sub, Int.cast_one,
    Int.cast_neg, one_mul, neg_mul, e] using h

/-- Euclidean norm second-order consistency bound
`‖centralDiffGrad f dx x - gradient f x‖ ≤ √d * B * dx ^ 2` for a `C³` scalar field `f`. -/
theorem norm_centralDiffGrad_sub_gradient_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {dx B : ℝ} (hdx : dx ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 3 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖centralDiffGrad f dx x - gradient f x‖ ≤ Real.sqrt d * B * dx ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ k : Fin d, ‖(centralDiffGrad f dx x - gradient f x) k‖ ^ 2) ≤
      (d : ℝ) * (B * dx ^ 2) ^ 2 := by
    calc (∑ k : Fin d, ‖(centralDiffGrad f dx x - gradient f x) k‖ ^ 2)
        ≤ ∑ _k : Fin d, (B * dx ^ 2) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_centralDiffGrad_sub_gradient_le hdx hB hf hbd x k) 2
      _ = (d : ℝ) * (B * dx ^ 2) ^ 2 := by simp
  calc √(∑ k : Fin d, ‖(centralDiffGrad f dx x - gradient f x) k‖ ^ 2)
      ≤ √((d : ℝ) * (B * dx ^ 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * B * dx ^ 2 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; ring

private lemma norm_fin_cons_eq_one {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    {w : E} {v : Fin n → E} (hw : ‖w‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    ∀ i : Fin (n + 1), ‖(Fin.cons w v : Fin (n + 1) → E) i‖ = 1 :=
  Fin.cases hw hv

/-- Entrywise second-order consistency bound
`|centralDiffHessian f dx x i j - fderiv ℝ (fun y ↦ gradient f y i) x (single j 1)|`
`≤ 2 * B * dx ^ 2` for a `C⁴` scalar field `f`. -/
theorem norm_centralDiffHessian_sub_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {dx B : ℝ} (hdx : dx ≠ 0) (hB : 0 ≤ B) (hf : ContDiff ℝ 4 f)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 4 f y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |centralDiffHessian f dx x i j -
        fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.single j 1)| ≤ 2 * B * dx ^ 2 := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hej : ‖ej‖ = 1 := by simp [ej]
  have helim : ∀ q : Fin 0, ‖(Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin d)) q‖ = 1 :=
    fun q ↦ Fin.elim0 q
  by_cases hij : i = j
  · subst hij
    have h2eq := iteratedFDeriv_two_eq_fderiv_gradient (hf.of_le (by norm_num)) x i i
    have h := abs_centralDiff2_sub_le_real (s := 0) (δ := dx) (B := B) hdx hB
      (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 0) (hf.of_le (by norm_num)) x ei Fin.elim0 r)
      (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 1) (hf.of_le (by norm_num)) x ei _ r)
      (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 2) (hf.of_le (by norm_num)) x ei _ r)
      (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 3) (hf.of_le (by norm_num)) x ei _ r)
      (fun r ↦ abs_iteratedFDeriv_apply_le (hbd _) _
        (norm_fin_cons_eq_one hei (norm_fin_cons_eq_one hei
          (norm_fin_cons_eq_one hei (norm_fin_cons_eq_one hei helim)))))
    simp only [iteratedFDeriv_zero_apply, zero_smul, add_zero, Nat.reduceAdd] at h
    rw [show iteratedFDeriv ℝ 2 f x (Fin.cons ei (Fin.cons ei Fin.elim0)) =
        fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.single i 1) from h2eq] at h
    simpa only [centralDiffHessian_apply_diag, gridShift_apply, zero_add, zero_sub, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, ei] using h
  · have h2eq := iteratedFDeriv_two_eq_fderiv_gradient (hf.of_le (by norm_num)) x i j
    let Dj : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun h y ↦ (h (y + dx • ej) - h (y - dx • ej)) / (2 * dx)
    let p0 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ iteratedFDeriv ℝ 0 f y Fin.elim0
    let p1 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ iteratedFDeriv ℝ 1 f y (Fin.cons ei Fin.elim0)
    let p3 : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ iteratedFDeriv ℝ 3 f y (Fin.cons ei (Fin.cons ei (Fin.cons ei Fin.elim0)))
    have hDj_deriv : ∀ {m : ℕ} (hm : ContDiff ℝ (m + 1 : ℕ) f)
        (v : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ),
        HasDerivAt (fun t : ℝ ↦ Dj (fun y ↦ iteratedFDeriv ℝ m f y v) (x + t • ei))
          (Dj (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.cons ei v)) (x + r • ei)) r :=
      fun hm v r ↦ by
        have hEq : (fun t : ℝ ↦ Dj (fun y ↦ iteratedFDeriv ℝ _ f y v) (x + t • ei)) =
            fun t : ℝ ↦ (iteratedFDeriv ℝ _ f (x + dx • ej + t • ei) v -
              iteratedFDeriv ℝ _ f (x - dx • ej + t • ei) v) / (2 * dx) := by
          ext t; simp only [Dj, add_right_comm, sub_add_eq_add_sub]
        rw [hEq]
        have hsub := (hasDerivAt_iteratedFDeriv_line hm (x + dx • ej) ei v r).fun_sub
          (hasDerivAt_iteratedFDeriv_line hm (x - dx • ej) ei v r)
        simpa only [Dj, add_right_comm, sub_add_eq_add_sub] using hsub.div_const (2 * dx)
    have hDj_p3_bd : ∀ r : ℝ, |Dj p3 (x + r • ei)| ≤ B := fun r ↦ by
      have h := abs_centralDiff1_le_real (s := 0) (δ := dx) (B := B) hdx
        (fun t ↦ hasDerivAt_iteratedFDeriv_line (m := 3) (hf.of_le (by norm_num))
          (x + r • ei) ej _ t)
        (fun t ↦ abs_iteratedFDeriv_apply_le (hbd _) _
          (norm_fin_cons_eq_one hej (norm_fin_cons_eq_one hei
            (norm_fin_cons_eq_one hei (norm_fin_cons_eq_one hei helim)))))
      simpa only [Dj, p3, zero_add, zero_sub, neg_smul, ← sub_eq_add_neg] using h
    have hterm1 : |(Dj p0 (x + dx • ei) - Dj p0 (x - dx • ei)) / (2 * dx) - Dj p1 x| ≤
        B * dx ^ 2 := by
      have h := abs_centralDiff1_sub_le_real (s := 0) (δ := dx) (B := B) hdx hB
        (fun r ↦ hDj_deriv (m := 0) (hf.of_le (by norm_num)) Fin.elim0 r)
        (fun r ↦ hDj_deriv (m := 1) (hf.of_le (by norm_num)) _ r)
        (fun r ↦ hDj_deriv (m := 2) (hf.of_le (by norm_num)) _ r) hDj_p3_bd
      simpa only [zero_add, zero_sub, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] using h
    have hterm2 : |Dj p1 x - iteratedFDeriv ℝ 2 f x (Fin.cons ej (Fin.cons ei Fin.elim0))| ≤
        B * dx ^ 2 := by
      have h := abs_centralDiff1_sub_le_real (s := 0) (δ := dx) (B := B) hdx hB
        (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 1) (hf.of_le (by norm_num)) x ej _ r)
        (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 2) (hf.of_le (by norm_num)) x ej _ r)
        (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 3) (hf.of_le (by norm_num)) x ej _ r)
        (fun r ↦ abs_iteratedFDeriv_apply_le (hbd _) _
          (norm_fin_cons_eq_one hej (norm_fin_cons_eq_one hej
            (norm_fin_cons_eq_one hej (norm_fin_cons_eq_one hei helim)))))
      simpa only [Dj, p1, zero_add, zero_sub, zero_smul, add_zero, neg_smul,
        ← sub_eq_add_neg, Nat.reduceAdd] using h
    have hhess_eq : centralDiffHessian f dx x i j =
        (Dj p0 (x + dx • ei) - Dj p0 (x - dx • ei)) / (2 * dx) := by
      rw [centralDiffHessian_apply_of_ne f dx x hij]
      simp only [Dj, p0, iteratedFDeriv_zero_apply, gridShift_apply, Int.cast_one, Int.cast_neg,
        one_mul, neg_mul, neg_smul, ← sub_eq_add_neg, ei, ej]; ring
    rw [hhess_eq, ← h2eq]
    calc |(Dj p0 (x + dx • ei) - Dj p0 (x - dx • ei)) / (2 * dx) -
            iteratedFDeriv ℝ 2 f x (Fin.cons ej (Fin.cons ei Fin.elim0))|
        = |((Dj p0 (x + dx • ei) - Dj p0 (x - dx • ei)) / (2 * dx) - Dj p1 x) +
            (Dj p1 x - iteratedFDeriv ℝ 2 f x (Fin.cons ej (Fin.cons ei Fin.elim0)))| := by
          ring_nf
      _ ≤ |(Dj p0 (x + dx • ei) - Dj p0 (x - dx • ei)) / (2 * dx) - Dj p1 x| +
            |Dj p1 x - iteratedFDeriv ℝ 2 f x (Fin.cons ej (Fin.cons ei Fin.elim0))| :=
          abs_add_le _ _
      _ ≤ B * dx ^ 2 + B * dx ^ 2 := add_le_add hterm1 hterm2
      _ = 2 * B * dx ^ 2 := by ring

section MatrixPerturbation
open scoped Matrix.Norms.Operator

/-- Quantitative Neumann-series matrix-inverse perturbation bound under `Matrix.Norms.Operator`:
if `A` is invertible with `‖A⁻¹‖ ≤ M` and `M * ‖B - A‖ ≤ 1 / 2`, then `B` is invertible,
`‖B⁻¹‖ ≤ 2 * M`, and `‖B⁻¹ - A⁻¹‖ ≤ 2 * M ^ 2 * ‖B - A‖`. -/
theorem matrix_isUnit_and_inv_sub_inv_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} {M : ℝ}
    (hA : IsUnit A) (hA_inv : ‖A⁻¹‖ ≤ M) (hpert : M * ‖B - A‖ ≤ 1 / 2) :
    IsUnit B ∧ ‖B⁻¹‖ ≤ 2 * M ∧ ‖B⁻¹ - A⁻¹‖ ≤ 2 * M ^ 2 * ‖B - A‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA_inv
  have hlt : ‖-(A⁻¹ * (B - A))‖ < 1 := by
    calc ‖-(A⁻¹ * (B - A))‖ = ‖A⁻¹ * (B - A)‖ := norm_neg _
      _ ≤ ‖A⁻¹‖ * ‖B - A‖ := norm_mul_le _ _
      _ ≤ M * ‖B - A‖ := mul_le_mul_of_nonneg_right hA_inv (norm_nonneg _)
      _ ≤ 1 / 2 := hpert
      _ < 1 := by norm_num
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  let u : (Matrix (Fin d) (Fin d) ℝ)ˣ := Units.oneSub (-(A⁻¹ * (B - A))) hlt
  have hB_eq : (hA.unit * u : Matrix (Fin d) (Fin d) ℝ) = B := by
    simp only [IsUnit.unit_spec, u, Units.val_oneSub, sub_neg_eq_add, mul_add, mul_one,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul, add_sub_cancel]
  have hB : IsUnit B := hB_eq ▸ (hA.unit * u).isUnit
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hdiff_id : B⁻¹ - A⁻¹ = A⁻¹ * (A - B) * B⁻¹ := by
    calc B⁻¹ - A⁻¹ = (A⁻¹ * A) * B⁻¹ - A⁻¹ * (B * B⁻¹) := by
          rw [Matrix.nonsing_inv_mul A hAdet, Matrix.mul_nonsing_inv B hBdet,
            Matrix.one_mul, Matrix.mul_one]
      _ = A⁻¹ * (A - B) * B⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hdiff_le : ‖B⁻¹ - A⁻¹‖ ≤ M * ‖B - A‖ * ‖B⁻¹‖ := by
    calc ‖B⁻¹ - A⁻¹‖ = ‖A⁻¹ * (A - B) * B⁻¹‖ := by rw [hdiff_id]
      _ ≤ ‖A⁻¹ * (A - B)‖ * ‖B⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖A⁻¹‖ * ‖A - B‖) * ‖B⁻¹‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖A⁻¹‖ * ‖B - A‖ * ‖B⁻¹‖ := by rw [norm_sub_rev]
      _ ≤ M * ‖B - A‖ * ‖B⁻¹‖ := by gcongr
  have hBinv_le : ‖B⁻¹‖ ≤ 2 * M := by
    have htri : ‖B⁻¹‖ ≤ ‖A⁻¹‖ + ‖B⁻¹ - A⁻¹‖ := by
      simpa only [add_sub_cancel] using norm_add_le A⁻¹ (B⁻¹ - A⁻¹)
    have hhalf : ‖B⁻¹ - A⁻¹‖ ≤ (1 / 2) * ‖B⁻¹‖ :=
      hdiff_le.trans (mul_le_mul_of_nonneg_right hpert (norm_nonneg _))
    linarith
  exact ⟨hB, hBinv_le, hdiff_le.trans <|
    (mul_le_mul_of_nonneg_left hBinv_le (mul_nonneg hM (norm_nonneg _))).trans_eq (by ring)⟩

end MatrixPerturbation
end ConsistencyAndMatrixPerturbation

/-! ### 3. Multi-Dimensional Lax–Friedrichs Flux Splitting and Forward-Euler Scheme -/

section LaxFriedrichs
variable {d : ℕ}

/-- Multi-dimensional Lax–Friedrichs numerical interface flux along axis `k` with viscosity `α`. -/
noncomputable def laxFriedrichsNumFlux
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (k : Fin d) (xL xR : EuclideanSpace ℝ (Fin d)) (uL uR : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (F xL uL k + F xR uR k - α * (uR - uL))

lemma laxFriedrichsNumFlux_def
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : Fin d) :
    laxFriedrichsNumFlux F α k = fun xL xR uL uR ↦
      (1 / 2 : ℝ) * (F xL uL k + F xR uR k - α * (uR - uL)) := rfl

@[simp, grind =] lemma laxFriedrichsNumFlux_apply
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (k : Fin d) (xL xR : EuclideanSpace ℝ (Fin d)) (uL uR : ℝ) :
    laxFriedrichsNumFlux F α k xL xR uL uR =
      (1 / 2 : ℝ) * (F xL uL k + F xR uR k - α * (uR - uL)) := rfl

/-- Consistency of `laxFriedrichsNumFlux` on identical states and positions. -/
theorem laxFriedrichsNumFlux_diag
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    laxFriedrichsNumFlux F α k x x c c = F x c k := by
  simp only [laxFriedrichsNumFlux_apply]; ring

/-- Monotonicity of `laxFriedrichsNumFlux` in the left state `uL` when `L ≤ α`. -/
theorem laxFriedrichsNumFlux_mono_left
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {L α : ℝ} {k : Fin d} {xL xR : EuclideanSpace ℝ (Fin d)} {uL₁ uL₂ uR : ℝ}
    (hLip : |F xL uL₂ k - F xL uL₁ k| ≤ L * |uL₂ - uL₁|) (hLα : L ≤ α) (hu : uL₁ ≤ uL₂) :
    laxFriedrichsNumFlux F α k xL xR uL₁ uR ≤ laxFriedrichsNumFlux F α k xL xR uL₂ uR := by
  simp only [laxFriedrichsNumFlux_apply]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hLip
  nlinarith [(abs_le.mp hLip).1]

/-- Antitonicity of `laxFriedrichsNumFlux` in the right state `uR` when `L ≤ α`. -/
theorem laxFriedrichsNumFlux_anti_right
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {L α : ℝ} {k : Fin d} {xL xR : EuclideanSpace ℝ (Fin d)} {uL uR₁ uR₂ : ℝ}
    (hLip : |F xR uR₂ k - F xR uR₁ k| ≤ L * |uR₂ - uR₁|) (hLα : L ≤ α) (hu : uR₁ ≤ uR₂) :
    laxFriedrichsNumFlux F α k xL xR uL uR₂ ≤ laxFriedrichsNumFlux F α k xL xR uL uR₁ := by
  simp only [laxFriedrichsNumFlux_apply]
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hLip
  nlinarith [(abs_le.mp hLip).2]

/-- Multi-dimensional conservative Lax–Friedrichs discrete divergence operator. -/
noncomputable def laxFriedrichsDivOp
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α dx : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d,
    (laxFriedrichsNumFlux F α k x (gridShift dx k 1 x) (u x) (u (gridShift dx k 1 x)) -
      laxFriedrichsNumFlux F α k (gridShift dx k (-1) x) x (u (gridShift dx k (-1) x)) (u x)) / dx

lemma laxFriedrichsDivOp_def
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (α dx : ℝ) :
    laxFriedrichsDivOp F α dx = fun u x ↦ ∑ k : Fin d,
      (laxFriedrichsNumFlux F α k x (gridShift dx k 1 x) (u x) (u (gridShift dx k 1 x)) -
        laxFriedrichsNumFlux F α k (gridShift dx k (-1) x) x
          (u (gridShift dx k (-1) x)) (u x)) / dx := rfl

@[simp, grind =] lemma laxFriedrichsDivOp_apply
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α dx : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsDivOp F α dx u x = ∑ k : Fin d,
      (laxFriedrichsNumFlux F α k x (gridShift dx k 1 x) (u x) (u (gridShift dx k 1 x)) -
        laxFriedrichsNumFlux F α k (gridShift dx k (-1) x) x
          (u (gridShift dx k (-1) x)) (u x)) / dx := rfl

/-- If `F` is spatially constant at `c`, `laxFriedrichsDivOp` vanishes on `fun _ ↦ c`. -/
theorem laxFriedrichsDivOp_const_of_flux_const
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : ∀ x y, F x c = F y c) (α dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsDivOp F α dx (fun _ ↦ c) x = 0 := by
  simp only [laxFriedrichsDivOp_apply, laxFriedrichsNumFlux_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hF (gridShift dx k 1 x) x, hF (gridShift dx k (-1) x) x]; ring

/-- Single explicit forward-Euler time step for the multi-dimensional Lax–Friedrichs scheme. -/
noncomputable def laxFriedrichsEulerStep
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α dx dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x - dt * laxFriedrichsDivOp F α dx u x

lemma laxFriedrichsEulerStep_def
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (α dx dt : ℝ) :
    laxFriedrichsEulerStep F α dx dt = fun u x ↦ u x - dt * laxFriedrichsDivOp F α dx u x := rfl

@[simp, grind =] lemma laxFriedrichsEulerStep_apply
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α dx dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsEulerStep F α dx dt u x = u x - dt * laxFriedrichsDivOp F α dx u x := rfl

/-- Identification of `laxFriedrichsEulerStep` with `forwardEulerStep`. -/
theorem laxFriedrichsEulerStep_eq_forwardEulerStep
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α dx dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    laxFriedrichsEulerStep F α dx dt u =
      forwardEulerStep (fun w ↦ -laxFriedrichsDivOp F α dx w) dt u := by
  ext x; simp [laxFriedrichsEulerStep_apply, forwardEulerStep_apply, sub_eq_add_neg]

/-- Geometry-compatible constant preservation for `laxFriedrichsEulerStep`. -/
theorem laxFriedrichsEulerStep_const_of_div_zero
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {α dx dt c : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdiv : laxFriedrichsDivOp F α dx (fun _ ↦ c) x = 0) :
    laxFriedrichsEulerStep F α dx dt (fun _ ↦ c) x = c := by
  simp only [laxFriedrichsEulerStep_apply, hdiv, mul_zero, sub_zero]

/-- Constant states are fixed by `laxFriedrichsEulerStep` when `F` is spatially constant at `c`. -/
theorem laxFriedrichsEulerStep_const
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hF : ∀ x y, F x c = F y c) (α dx dt : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsEulerStep F α dx dt (fun _ ↦ c) x = c :=
  laxFriedrichsEulerStep_const_of_div_zero (laxFriedrichsDivOp_const_of_flux_const hF α dx x)

/-- Exact 1D telescoping of Lax–Friedrichs interface flux differences along axis `k`. -/
theorem sum_laxFriedrichsFluxDiff_range
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α dx : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (n : ℕ) :
    (∑ m ∈ Finset.range n,
        (laxFriedrichsNumFlux F α k (gridShift dx k (m : ℤ) x)
            (gridShift dx k ((m : ℤ) + 1) x)
            (u (gridShift dx k (m : ℤ) x)) (u (gridShift dx k ((m : ℤ) + 1) x)) -
          laxFriedrichsNumFlux F α k (gridShift dx k ((m : ℤ) - 1) x)
            (gridShift dx k (m : ℤ) x)
            (u (gridShift dx k ((m : ℤ) - 1) x)) (u (gridShift dx k (m : ℤ) x)))) =
      laxFriedrichsNumFlux F α k (gridShift dx k ((n : ℤ) - 1) x) (gridShift dx k (n : ℤ) x)
          (u (gridShift dx k ((n : ℤ) - 1) x)) (u (gridShift dx k (n : ℤ) x)) -
        laxFriedrichsNumFlux F α k (gridShift dx k (-1) x) x
          (u (gridShift dx k (-1) x)) (u x) := by
  let g : ℕ → ℝ := fun m ↦
    laxFriedrichsNumFlux F α k (gridShift dx k ((m : ℤ) - 1) x) (gridShift dx k (m : ℤ) x)
      (u (gridShift dx k ((m : ℤ) - 1) x)) (u (gridShift dx k (m : ℤ) x))
  have hstep : ∀ m : ℕ,
      laxFriedrichsNumFlux F α k (gridShift dx k (m : ℤ) x) (gridShift dx k ((m : ℤ) + 1) x)
          (u (gridShift dx k (m : ℤ) x)) (u (gridShift dx k ((m : ℤ) + 1) x)) -
        laxFriedrichsNumFlux F α k (gridShift dx k ((m : ℤ) - 1) x) (gridShift dx k (m : ℤ) x)
          (u (gridShift dx k ((m : ℤ) - 1) x)) (u (gridShift dx k (m : ℤ) x)) =
        g (m + 1) - g m := fun m ↦ by
    simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simp_rw [hstep]; rw [Finset.sum_range_sub g n]; simp [g]

/-- Multi-dimensional Cartesian box conservation identity: summing `laxFriedrichsDivOp` over
`∀ k : Fin d, Fin (N k)` cancels all interior interface fluxes and leaves only boundary fluxes. -/
theorem sum_laxFriedrichsDivOp_eq_boundary_flux
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (α dx : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (N : Fin d → ℕ) :
    (∑ idx : ∀ k : Fin d, Fin (N k),
        laxFriedrichsDivOp F α dx u (gridPoint dx x₀ (fun k ↦ (idx k : ℤ)))) =
      ∑ k : Fin d,
        (∑ idx : ∀ j : {j : Fin d // j ≠ k}, Fin (N j.val),
          let base : EuclideanSpace ℝ (Fin d) :=
            gridPoint dx x₀ (fun j ↦ if h : j = k then 0 else (idx ⟨j, h⟩ : ℤ))
          (laxFriedrichsNumFlux F α k (gridShift dx k ((N k : ℤ) - 1) base)
              (gridShift dx k (N k : ℤ) base)
              (u (gridShift dx k ((N k : ℤ) - 1) base)) (u (gridShift dx k (N k : ℤ) base)) -
            laxFriedrichsNumFlux F α k (gridShift dx k (-1) base) base
              (u (gridShift dx k (-1) base)) (u base)) / dx) := by
  simp_rw [laxFriedrichsDivOp_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let e : (∀ j : Fin d, Fin (N j)) ≃ (∀ j : {j : Fin d // j ≠ k}, Fin (N j.val)) × Fin (N k) :=
    { toFun := fun idx ↦ (fun j ↦ idx j.val, idx k)
      invFun := fun p j ↦ if h : j = k then h ▸ p.2 else p.1 ⟨j, h⟩
      left_inv := fun idx ↦ funext fun j ↦ by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp [j.property]) (by simp) }
  rw [Fintype.sum_equiv e _ (fun p ↦
      let base := gridPoint dx x₀ (fun j ↦ if h : j = k then 0 else (p.1 ⟨j, h⟩ : ℤ))
      (laxFriedrichsNumFlux F α k (gridShift dx k (p.2 : ℤ) base)
          (gridShift dx k ((p.2 : ℤ) + 1) base)
          (u (gridShift dx k (p.2 : ℤ) base)) (u (gridShift dx k ((p.2 : ℤ) + 1) base)) -
        laxFriedrichsNumFlux F α k (gridShift dx k ((p.2 : ℤ) - 1) base)
          (gridShift dx k (p.2 : ℤ) base)
          (u (gridShift dx k ((p.2 : ℤ) - 1) base)) (u (gridShift dx k (p.2 : ℤ) base))) / dx)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    let base := gridPoint dx x₀ (fun j ↦ if h : j = k then 0 else (idx ⟨j, h⟩ : ℤ))
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun m ↦
      laxFriedrichsNumFlux F α k (gridShift dx k (m : ℤ) base) (gridShift dx k ((m : ℤ) + 1) base)
          (u (gridShift dx k (m : ℤ) base)) (u (gridShift dx k ((m : ℤ) + 1) base)) -
        laxFriedrichsNumFlux F α k (gridShift dx k ((m : ℤ) - 1) base) (gridShift dx k (m : ℤ) base)
          (u (gridShift dx k ((m : ℤ) - 1) base)) (u (gridShift dx k (m : ℤ) base))) (N k),
      sum_laxFriedrichsFluxDiff_range]
  · intro idx
    let base := gridPoint dx x₀ (fun j ↦ if h : j = k then 0 else (idx j : ℤ))
    have hpt : gridPoint dx x₀ (fun j ↦ (idx j : ℤ)) = gridShift dx k (idx k : ℤ) base := by
      ext j; by_cases hjk : j = k
      · subst hjk; simp [base]
      · simp [base, hjk]
    have hpt_p : gridShift dx k 1 (gridPoint dx x₀ (fun j ↦ (idx j : ℤ))) =
        gridShift dx k ((idx k : ℤ) + 1) base := by rw [hpt, gridShift_add, add_comm]
    have hpt_m : gridShift dx k (-1) (gridPoint dx x₀ (fun j ↦ (idx j : ℤ))) =
        gridShift dx k ((idx k : ℤ) - 1) base := by
      rw [hpt, gridShift_add, sub_eq_add_neg, add_comm]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hpt_p, hpt_m, hpt]

/-- On a periodic Cartesian box, the box sum of `laxFriedrichsDivOp` vanishes identically. -/
theorem sum_laxFriedrichsDivOp_eq_zero_of_periodic
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {α dx : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {N : Fin d → ℕ}
    (hu : ∀ k y, u (gridShift dx k (N k : ℤ) y) = u y)
    (hF : ∀ k y w, F (gridShift dx k (N k : ℤ) y) w = F y w) :
    (∑ idx : ∀ k : Fin d, Fin (N k),
        laxFriedrichsDivOp F α dx u (gridPoint dx x₀ (fun k ↦ (idx k : ℤ)))) = 0 := by
  rw [sum_laxFriedrichsDivOp_eq_boundary_flux]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun idx _ ↦ ?_
  dsimp only
  let base := gridPoint dx x₀ (fun j ↦ if h : j = k then 0 else (idx ⟨j, h⟩ : ℤ))
  have hshift : gridShift dx k ((N k : ℤ) - 1) base =
      gridShift dx k (N k : ℤ) (gridShift dx k (-1) base) := by
    rw [gridShift_add, sub_eq_add_neg]
  have hflux :
      laxFriedrichsNumFlux F α k (gridShift dx k ((N k : ℤ) - 1) base)
          (gridShift dx k (N k : ℤ) base)
          (u (gridShift dx k ((N k : ℤ) - 1) base)) (u (gridShift dx k (N k : ℤ) base)) =
        laxFriedrichsNumFlux F α k (gridShift dx k (-1) base) base
          (u (gridShift dx k (-1) base)) (u base) := by
    simp only [laxFriedrichsNumFlux_apply, hshift, hu, hF]
  change (laxFriedrichsNumFlux F α k (gridShift dx k ((N k : ℤ) - 1) base)
      (gridShift dx k (N k : ℤ) base)
      (u (gridShift dx k ((N k : ℤ) - 1) base)) (u (gridShift dx k (N k : ℤ) base)) -
    laxFriedrichsNumFlux F α k (gridShift dx k (-1) base) base
      (u (gridShift dx k (-1) base)) (u base)) / dx = 0
  rw [hflux, sub_self, zero_div]

/-- Discrete conservation of total mass for `laxFriedrichsEulerStep` on a periodic box. -/
theorem sum_laxFriedrichsEulerStep_eq_sum
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {α dx dt : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {N : Fin d → ℕ}
    (hu : ∀ k y, u (gridShift dx k (N k : ℤ) y) = u y)
    (hF : ∀ k y w, F (gridShift dx k (N k : ℤ) y) w = F y w) :
    (∑ idx : ∀ k : Fin d, Fin (N k),
        laxFriedrichsEulerStep F α dx dt u (gridPoint dx x₀ (fun k ↦ (idx k : ℤ)))) =
      ∑ idx : ∀ k : Fin d, Fin (N k), u (gridPoint dx x₀ (fun k ↦ (idx k : ℤ))) := by
  simp_rw [laxFriedrichsEulerStep_apply]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_laxFriedrichsDivOp_eq_zero_of_periodic hu hF, mul_zero, sub_zero]

/-- Discrete monotonicity of `laxFriedrichsEulerStep` under `0 ≤ dt`, `0 < dx`, `L ≤ α`, and
`d * α * dt / dx ≤ 1`, valid for arbitrary (possibly spatially varying) `L`-Lipschitz flux `F`. -/
theorem laxFriedrichsEulerStep_mono
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {L α dx dt : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hLα : L ≤ α)
    (hLip : ∀ y k w₁ w₂, |F y w₂ k - F y w₁ k| ≤ L * |w₂ - w₁|)
    (hcfl : (d : ℝ) * α * dt / dx ≤ 1)
    (hu : ∀ y, u₁ y ≤ u₂ y) (x : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsEulerStep F α dx dt u₁ x ≤ laxFriedrichsEulerStep F α dx dt u₂ x := by
  have hexpand : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      laxFriedrichsEulerStep F α dx dt u x =
        (1 - (d : ℝ) * α * dt / dx) * u x +
          ∑ k : Fin d, (dt / (2 * dx)) *
            ((α * u (gridShift dx k 1 x) - F (gridShift dx k 1 x) (u (gridShift dx k 1 x)) k) +
              (α * u (gridShift dx k (-1) x) +
                F (gridShift dx k (-1) x) (u (gridShift dx k (-1) x)) k)) := fun u ↦ by
    have hdx_ne : dx ≠ 0 := hdx.ne'
    simp only [laxFriedrichsEulerStep_apply, laxFriedrichsDivOp_apply, laxFriedrichsNumFlux_apply]
    have hterm : ∀ k : Fin d,
        dt * (((1 / 2 : ℝ) *
            (F x (u x) k + F (gridShift dx k 1 x) (u (gridShift dx k 1 x)) k -
              α * (u (gridShift dx k 1 x) - u x)) -
            (1 / 2 : ℝ) * (F (gridShift dx k (-1) x) (u (gridShift dx k (-1) x)) k + F x (u x) k -
              α * (u x - u (gridShift dx k (-1) x)))) / dx) =
          (α * dt / dx) * u x - (dt / (2 * dx)) *
            ((α * u (gridShift dx k 1 x) - F (gridShift dx k 1 x) (u (gridShift dx k 1 x)) k) +
              (α * u (gridShift dx k (-1) x) +
                F (gridShift dx k (-1) x) (u (gridShift dx k (-1) x)) k)) := fun k ↦ by
      field_simp [hdx_ne]; ring
    rw [Finset.mul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hdx_ne]; ring
  rw [hexpand u₁, hexpand u₂]
  refine add_le_add (mul_le_mul_of_nonneg_left (hu x) (sub_nonneg.mpr hcfl)) ?_
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · have hle := hu (gridShift dx k 1 x)
    have h1 := hLip (gridShift dx k 1 x) k (u₁ (gridShift dx k 1 x)) (u₂ (gridShift dx k 1 x))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h1
    nlinarith [(abs_le.mp h1).2]
  · have hle := hu (gridShift dx k (-1) x)
    have h2 := hLip (gridShift dx k (-1) x) k
      (u₁ (gridShift dx k (-1) x)) (u₂ (gridShift dx k (-1) x))
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
    nlinarith [(abs_le.mp h2).1]

/-- Discrete maximum principle (`Set.Icc` invariance) for `laxFriedrichsEulerStep` with arbitrary
flux whose discrete divergence vanishes on the bounds `m` and `M`. -/
theorem laxFriedrichsEulerStep_mem_Icc_of_div_zero
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {L α dx dt m M : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hLα : L ≤ α)
    (hLip : ∀ y k w₁ w₂, |F y w₂ k - F y w₁ k| ≤ L * |w₂ - w₁|)
    (hcfl : (d : ℝ) * α * dt / dx ≤ 1)
    (hdiv_m : laxFriedrichsDivOp F α dx (fun _ ↦ m) x = 0)
    (hdiv_M : laxFriedrichsDivOp F α dx (fun _ ↦ M) x = 0)
    (hu : ∀ y, u y ∈ Icc m M) :
    laxFriedrichsEulerStep F α dx dt u x ∈ Icc m M :=
  ⟨by rw [← laxFriedrichsEulerStep_const_of_div_zero (dt := dt) hdiv_m]
      exact laxFriedrichsEulerStep_mono hdt hdx hLα hLip hcfl (fun y ↦ (hu y).1) x,
   by rw [← laxFriedrichsEulerStep_const_of_div_zero (dt := dt) hdiv_M]
      exact laxFriedrichsEulerStep_mono hdt hdx hLα hLip hcfl (fun y ↦ (hu y).2) x⟩

/-- Discrete maximum principle (`Set.Icc` invariance) for `laxFriedrichsEulerStep` with spatially
constant `L`-Lipschitz flux under `L ≤ α` and `d * α * dt / dx ≤ 1`. -/
theorem laxFriedrichsEulerStep_mem_Icc
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {L α dx dt m M : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hLα : L ≤ α)
    (hconst : ∀ x y w, F x w = F y w)
    (hLip : ∀ y k w₁ w₂, |F y w₂ k - F y w₁ k| ≤ L * |w₂ - w₁|)
    (hcfl : (d : ℝ) * α * dt / dx ≤ 1)
    (hu : ∀ y, u y ∈ Icc m M) (x : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsEulerStep F α dx dt u x ∈ Icc m M :=
  laxFriedrichsEulerStep_mem_Icc_of_div_zero hdt hdx hLα hLip hcfl
    (laxFriedrichsDivOp_const_of_flux_const (fun y z ↦ hconst y z m) α dx x)
    (laxFriedrichsDivOp_const_of_flux_const (fun y z ↦ hconst y z M) α dx x) hu

end LaxFriedrichs

/-! ### 4. Multi-Dimensional First-Order Upwind Advection and SSP-RK3 Bridge -/

section UpwindAdvection
variable {d : ℕ}

/-- One-dimensional first-order upwind derivative approximation. -/
noncomputable def upwindDeriv1D (v uL uC uR dx : ℝ) : ℝ :=
  max v 0 * ((uC - uL) / dx) + min v 0 * ((uR - uC) / dx)

lemma upwindDeriv1D_def : upwindDeriv1D = fun v uL uC uR dx ↦
    max v 0 * ((uC - uL) / dx) + min v 0 * ((uR - uC) / dx) := rfl

@[simp, grind =] lemma upwindDeriv1D_apply (v uL uC uR dx : ℝ) :
    upwindDeriv1D v uL uC uR dx = max v 0 * ((uC - uL) / dx) + min v 0 * ((uR - uC) / dx) := rfl

lemma upwindDeriv1D_of_nonneg {v : ℝ} (hv : 0 ≤ v) (uL uC uR dx : ℝ) :
    upwindDeriv1D v uL uC uR dx = v * ((uC - uL) / dx) := by
  simp [upwindDeriv1D_apply, max_eq_left hv, min_eq_right hv]

lemma upwindDeriv1D_of_nonpos {v : ℝ} (hv : v ≤ 0) (uL uC uR dx : ℝ) :
    upwindDeriv1D v uL uC uR dx = v * ((uR - uC) / dx) := by
  simp [upwindDeriv1D_apply, max_eq_right hv, min_eq_left hv]

lemma upwindDeriv1D_const (v c dx : ℝ) : upwindDeriv1D v c c c dx = 0 := by
  simp [upwindDeriv1D_apply]

/-- Multi-dimensional first-order upwind advection operator. -/
noncomputable def upwindAdvectionOp
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d,
    upwindDeriv1D (v x k) (u (gridShift dx k (-1) x)) (u x) (u (gridShift dx k 1 x)) dx

lemma upwindAdvectionOp_def (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (dx : ℝ) :
    upwindAdvectionOp v dx = fun u x ↦ ∑ k : Fin d,
      upwindDeriv1D (v x k) (u (gridShift dx k (-1) x)) (u x) (u (gridShift dx k 1 x)) dx := rfl

@[simp, grind =] lemma upwindAdvectionOp_apply
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upwindAdvectionOp v dx u x = ∑ k : Fin d,
      upwindDeriv1D (v x k) (u (gridShift dx k (-1) x)) (u x) (u (gridShift dx k 1 x)) dx := rfl

theorem upwindAdvectionOp_const
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upwindAdvectionOp v dx (fun _ ↦ c) x = 0 := by simp [upwindAdvectionOp_apply]

lemma upwindAdvectionOp_add (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upwindAdvectionOp v dx (fun y ↦ u₁ y + u₂ y) x =
      upwindAdvectionOp v dx u₁ x + upwindAdvectionOp v dx u₂ x := by
  simp only [upwindAdvectionOp_apply, upwindDeriv1D_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma upwindAdvectionOp_smul (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upwindAdvectionOp v dx (fun y ↦ c * u y) x = c * upwindAdvectionOp v dx u x := by
  simp only [upwindAdvectionOp_apply, upwindDeriv1D_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Single explicit forward-Euler time step for multi-dimensional first-order upwind advection. -/
noncomputable def upwindAdvectionStep
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x - dt * upwindAdvectionOp v dx u x

lemma upwindAdvectionStep_def
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (dx dt : ℝ) :
    upwindAdvectionStep v dx dt = fun u x ↦ u x - dt * upwindAdvectionOp v dx u x := rfl

@[simp, grind =] lemma upwindAdvectionStep_apply
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upwindAdvectionStep v dx dt u x = u x - dt * upwindAdvectionOp v dx u x := rfl

/-- Identification of `upwindAdvectionStep` with `forwardEulerStep`. -/
theorem upwindAdvectionStep_eq_forwardEulerStep
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    upwindAdvectionStep v dx dt u = forwardEulerStep (fun w ↦ -upwindAdvectionOp v dx w) dt u := by
  ext x; simp [upwindAdvectionStep_apply, forwardEulerStep_apply, sub_eq_add_neg]

theorem upwindAdvectionStep_const
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx dt c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upwindAdvectionStep v dx dt (fun _ ↦ c) x = c := by simp [upwindAdvectionStep_apply]

private lemma max_zero_sub_min_zero (a : ℝ) : max a 0 - min a 0 = |a| := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, min_eq_right ha, sub_zero, abs_of_nonneg ha]
  · rw [max_eq_right ha, min_eq_left ha, zero_sub, abs_of_nonpos ha]

/-- Exact convex-combination representation of `upwindAdvectionStep`. -/
theorem upwindAdvectionStep_eq_convex_comb
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dx dt : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upwindAdvectionStep v dx dt u x =
      (1 - (dt / dx) * ∑ k : Fin d, |v x k|) * u x +
        (∑ k : Fin d, ((dt / dx) * max (v x k) 0) * u (gridShift dx k (-1) x)) +
        (∑ k : Fin d, ((dt / dx) * (-min (v x k) 0)) * u (gridShift dx k 1 x)) := by
  simp only [upwindAdvectionStep_apply, upwindAdvectionOp_apply, upwindDeriv1D_apply]
  have hsum :
      dt * ∑ k : Fin d,
        (max (v x k) 0 * ((u x - u (gridShift dx k (-1) x)) / dx) +
          min (v x k) 0 * ((u (gridShift dx k 1 x) - u x) / dx)) =
      ((dt / dx) * ∑ k : Fin d, |v x k|) * u x -
        (∑ k : Fin d, ((dt / dx) * max (v x k) 0) * u (gridShift dx k (-1) x)) -
        (∑ k : Fin d, ((dt / dx) * (-min (v x k) 0)) * u (gridShift dx k 1 x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← max_zero_sub_min_zero (v x k)]; ring
  rw [hsum]; ring

/-- Discrete monotonicity of `upwindAdvectionStep` under `0 ≤ dt`, `0 < dx`, and
`dt * ∑ k, |v x k| ≤ dx`. -/
theorem upwindAdvectionStep_mono
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dx dt : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : dt * (∑ k : Fin d, |v x k|) ≤ dx)
    (hu : ∀ y, u₁ y ≤ u₂ y) :
    upwindAdvectionStep v dx dt u₁ x ≤ upwindAdvectionStep v dx dt u₂ x := by
  rw [upwindAdvectionStep_eq_convex_comb, upwindAdvectionStep_eq_convex_comb]
  have hratio : (dt / dx) * (∑ k : Fin d, |v x k|) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hdx]; exact hcfl
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hu x) (sub_nonneg.mpr hratio)) ?_) ?_
  · exact Finset.sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_left (hu _) (mul_nonneg (div_nonneg hdt hdx.le) (le_max_right _ _))
  · exact Finset.sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_left (hu _)
        (mul_nonneg (div_nonneg hdt hdx.le) (neg_nonneg.mpr (min_le_right _ _)))

/-- Discrete maximum principle (`Set.Icc` invariance) for `upwindAdvectionStep` under
`0 ≤ dt`, `0 < dx`, and `dt * ∑ k, |v x k| ≤ dx`. -/
theorem upwindAdvectionStep_mem_Icc
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dx dt m M : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : dt * (∑ k : Fin d, |v x k|) ≤ dx)
    (hu : ∀ y, u y ∈ Icc m M) :
    upwindAdvectionStep v dx dt u x ∈ Icc m M :=
  ⟨by rw [← upwindAdvectionStep_const v dx dt m x]
      exact upwindAdvectionStep_mono hdt hdx hcfl (fun y ↦ (hu y).1),
   by rw [← upwindAdvectionStep_const v dx dt M x]
      exact upwindAdvectionStep_mono hdt hdx hcfl (fun y ↦ (hu y).2)⟩

private lemma abs_oneSidedDiff_sub_le {g g₁ g₂ : ℝ → ℝ} {h B : ℝ}
    (hh : 0 < h) (hB : 0 ≤ B) (hdg : ∀ r, HasDerivAt g (g₁ r) r)
    (hdg₁ : ∀ r, HasDerivAt g₁ (g₂ r) r) (hbg₂ : ∀ r, |g₂ r| ≤ B) :
    |(g h - g 0) / h - g₁ 0| ≤ B * h := by
  let G : ℝ → ℝ := fun r ↦ g r - g 0 - r * g₁ 0
  have hGd : ∀ r, HasDerivAt G (g₁ r - g₁ 0) r := fun r ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * g₁ 0) (g₁ 0) r := by
      simpa only [one_mul] using (hasDerivAt_id' r).mul_const (g₁ 0)
    exact ((hdg r).sub_const (g 0)).sub hlin
  have hGb : ∀ r ∈ Icc (0 : ℝ) h, |g₁ r - g₁ 0| ≤ B * h := fun r hr ↦ by
    have h1 := abs_sub_le_of_hasDerivAt hr.1 (fun s _ ↦ hdg₁ s) (fun s _ ↦ hbg₂ s)
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hr.2 hB)
  have hm := abs_sub_le_of_hasDerivAt hh.le (fun r _ ↦ hGd r) hGb
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero, sub_zero] at hm
  have hq : (g h - g 0) / h - g₁ 0 = G h / h := by dsimp only [G]; field_simp [hh.ne']
  rw [hq, abs_div, abs_of_pos hh, div_le_iff₀ hh]; exact hm

/-- First-order consistency bound
`|upwindAdvectionOp v dx u x - ⟪v x, gradient u x⟫| ≤ (∑ k, |v x k|) * B * dx`
for any `C²` scalar field `u` whose second Fréchet derivative is bounded by `B`. -/
theorem abs_upwindAdvectionOp_sub_inner_gradient_le
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {dx B : ℝ}
    (hdx : 0 < dx) (hB : 0 ≤ B) (hu : ContDiff ℝ 2 u)
    (hbd : ∀ y, ‖iteratedFDeriv ℝ 2 u y‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |upwindAdvectionOp v dx u x - ⟪v x, gradient u x⟫| ≤ (∑ k : Fin d, |v x k|) * B * dx := by
  have hinner : ⟪v x, gradient u x⟫ = ∑ k : Fin d, v x k * gradient u x k := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [upwindAdvectionOp_apply, hinner, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin d,
      |upwindDeriv1D (v x k) (u (gridShift dx k (-1) x)) (u x) (u (gridShift dx k 1 x)) dx -
          v x k * gradient u x k| ≤ |v x k| * (B * dx) := fun k ↦ by
    let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
    have hek : ‖ek‖ = 1 := by simp [ek]
    rcases le_total 0 (v x k) with hvk | hvk
    · rw [upwindDeriv1D_of_nonneg hvk, ← mul_sub, abs_mul, abs_of_nonneg hvk]
      refine mul_le_mul_of_nonneg_left ?_ hvk
      have hneg := abs_oneSidedDiff_sub_le (h := dx) (B := B) hdx hB
        (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 0) (hu.of_le (by norm_num)) x (-ek)
          Fin.elim0 r)
        (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 1) (hu.of_le (by norm_num)) x (-ek) _ r)
        (fun r ↦ abs_iteratedFDeriv_apply_le (hbd _) _ (fun q ↦ by fin_cases q <;> simp [hek]))
      have h1 : iteratedFDeriv ℝ 1 u x (Fin.cons (-ek) Fin.elim0) = -gradient u x k := by
        rw [iteratedFDeriv_one_apply, gradient_coord_eq_fderiv]; exact map_neg (fderiv ℝ u x) ek
      simp only [iteratedFDeriv_zero_apply, zero_smul, add_zero, Nat.reduceAdd, h1] at hneg
      have hrew : (u x - u (gridShift dx k (-1) x)) / dx - gradient u x k =
          -((u (x + dx • (-ek)) - u x) / dx - -gradient u x k) := by
        simp only [gridShift_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_smul,
          smul_neg, ek]; ring
      rw [hrew, abs_neg]; exact hneg
    · rw [upwindDeriv1D_of_nonpos hvk, ← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hpos := abs_oneSidedDiff_sub_le (h := dx) (B := B) hdx hB
        (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 0) (hu.of_le (by norm_num)) x ek
          Fin.elim0 r)
        (fun r ↦ hasDerivAt_iteratedFDeriv_line (m := 1) (hu.of_le (by norm_num)) x ek _ r)
        (fun r ↦ abs_iteratedFDeriv_apply_le (hbd _) _ (fun q ↦ by fin_cases q <;> exact hek))
      have h1 : iteratedFDeriv ℝ 1 u x (Fin.cons ek Fin.elim0) = gradient u x k := by
        rw [iteratedFDeriv_one_apply, gradient_coord_eq_fderiv]; rfl
      simp only [iteratedFDeriv_zero_apply, zero_smul, add_zero, Nat.reduceAdd, h1] at hpos
      simpa only [gridShift_apply, Int.cast_one, one_mul, ek] using hpos
  calc |∑ k : Fin d,
          (upwindDeriv1D (v x k) (u (gridShift dx k (-1) x)) (u x) (u (gridShift dx k 1 x)) dx -
            v x k * gradient u x k)|
      ≤ ∑ k : Fin d,
          |upwindDeriv1D (v x k) (u (gridShift dx k (-1) x)) (u x) (u (gridShift dx k 1 x)) dx -
            v x k * gradient u x k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin d, |v x k| * (B * dx) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin d, |v x k|) * B * dx := by rw [← Finset.sum_mul]; ring

/-- Convex-set invariance for the 3-stage, 3rd-order SSP-RK3 (TVDRK3) Shu–Osher scheme: if a
convex set `S ⊆ V` is preserved by forward Euler on `[0, τ_FE]`, then every stage `i ≤ 3`
preserves `S` for `Δt ∈ [0, τ_FE]`. -/
theorem shuOsherRK3_preserves_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {L : V → V} {τ_FE Δt : ℝ} {u₀ : V}
    (hS : Convex ℝ S) (hu₀ : u₀ ∈ S)
    (hFE : ∀ τ ∈ Icc 0 τ_FE, ∀ u ∈ S, forwardEulerStep L τ u ∈ S)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i ∈ S := by
  have hst := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L Δt u₀)
  have h1_eq : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 =
      forwardEulerStep L Δt u₀ := by
    have h := hst 1; rw [Fin.sum_univ_three] at h
    simpa [shuOsherStages_zero, forwardEulerStep_apply] using h.symm
  have h2_raw : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 =
      u₀ + (Δt * (1 / 4 : ℝ)) • L u₀ +
        (Δt * (1 / 4 : ℝ)) • L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) := by
    have h := hst 2; rw [Fin.sum_univ_three] at h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero] at h
    rw [← h]; module
  have h2_eq : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) := by
    rw [h2_raw, h1_eq, forwardEulerStep_apply, forwardEulerStep_apply]; module
  have h3_eq : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 =
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2) := by
    have h := shuOsherStages_three_eq_stageOut L Δt u₀
    rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three] at h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
      shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two] at h
    rw [h, h2_raw, forwardEulerStep_apply]; module
  have hmem1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 ∈ S :=
    h1_eq ▸ hFE Δt ⟨hΔt_nonneg, hΔt_le⟩ u₀ hu₀
  have hmem2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 ∈ S :=
    h2_eq ▸ hS hu₀ (hFE Δt ⟨hΔt_nonneg, hΔt_le⟩ _ hmem1) (by norm_num) (by norm_num) (by norm_num)
  have hmem3 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 ∈ S :=
    h3_eq ▸ hS hu₀ (hFE Δt ⟨hΔt_nonneg, hΔt_le⟩ _ hmem2) (by norm_num) (by norm_num) (by norm_num)
  intro i hi; interval_cases i
  · simpa only [shuOsherStages_zero] using hu₀
  · exact hmem1
  · exact hmem2
  · exact hmem3

/-- The 3-stage SSP-RK3 scheme applied to `-upwindAdvectionOp v dx` preserves constant fields. -/
theorem shuOsherRK3_upwindAdvection_const
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (dx dt c : ℝ) (hdt : 0 ≤ dt) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (fun u ↦ -upwindAdvectionOp v dx u) dt (fun _ ↦ c) 3 = fun _ ↦ c :=
  Set.mem_singleton_iff.mp <| shuOsherRK3_preserves_convex (S := {fun _ ↦ c})
    (convex_singleton _) rfl (fun τ _ u hu ↦ by
      rcases Set.mem_singleton_iff.mp hu with rfl
      rw [Set.mem_singleton_iff, ← upwindAdvectionStep_eq_forwardEulerStep]
      exact funext fun x ↦ upwindAdvectionStep_const v dx τ c x) hdt le_rfl 3 le_rfl

/-- The 3-stage SSP-RK3 scheme applied to `-upwindAdvectionOp v dx` preserves `Set.Icc m M` under
the uniform multi-dimensional CFL condition `∀ x, dt * ∑ k, |v x k| ≤ dx`. -/
theorem shuOsherRK3_upwindAdvection_mem_Icc
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {dx dt m M : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : ∀ x, dt * (∑ k : Fin d, |v x k|) ≤ dx)
    (hu₀ : ∀ x, u₀ x ∈ Icc m M) :
    ∀ x, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (fun u ↦ -upwindAdvectionOp v dx u) dt u₀ 3 x ∈ Icc m M := by
  let S : Set (EuclideanSpace ℝ (Fin d) → ℝ) := {u | ∀ x, u x ∈ Icc m M}
  have hS : Convex ℝ S := fun u₁ hu₁ u₂ hu₂ a b ha hb hab x ↦
    convex_Icc m M (hu₁ x) (hu₂ x) ha hb hab
  have hFE : ∀ τ ∈ Icc 0 dt, ∀ u ∈ S,
      forwardEulerStep (fun w ↦ -upwindAdvectionOp v dx w) τ u ∈ S := fun τ hτ u hu x ↦ by
    rw [← upwindAdvectionStep_eq_forwardEulerStep]
    exact upwindAdvectionStep_mem_Icc hτ.1 hdx
      ((mul_le_mul_of_nonneg_right hτ.2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
        (hcfl x)) hu
  exact shuOsherRK3_preserves_convex hS hu₀ hFE hdt le_rfl 3 le_rfl

/-- The 3-stage SSP-RK3 scheme applied to `-laxFriedrichsDivOp F α dx` preserves `Set.Icc m M`
for spatially constant `L`-Lipschitz flux under `L ≤ α` and `d * α * dt / dx ≤ 1`. -/
theorem shuOsherRK3_laxFriedrichs_mem_Icc
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {L α dx dt m M : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (hLα : L ≤ α)
    (hconst : ∀ x y w, F x w = F y w)
    (hLip : ∀ y k w₁ w₂, |F y w₂ k - F y w₁ k| ≤ L * |w₂ - w₁|)
    (hcfl : (d : ℝ) * α * dt / dx ≤ 1)
    (hu₀ : ∀ x, u₀ x ∈ Icc m M) :
    ∀ x, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (fun u ↦ -laxFriedrichsDivOp F α dx u) dt u₀ 3 x ∈ Icc m M := by
  let S : Set (EuclideanSpace ℝ (Fin d) → ℝ) := {u | ∀ x, u x ∈ Icc m M}
  have hS : Convex ℝ S := fun u₁ hu₁ u₂ hu₂ a b ha hb hab x ↦
    convex_Icc m M (hu₁ x) (hu₂ x) ha hb hab
  by_cases hd : d = 0
  · subst hd
    have h0 : ∀ w : EuclideanSpace ℝ (Fin 0) → ℝ, laxFriedrichsDivOp F α dx w = 0 := fun w ↦ by
      ext y; simp [laxFriedrichsDivOp_apply]
    exact shuOsherRK3_preserves_convex hS hu₀
      (fun τ _ u hu y ↦ by simp [forwardEulerStep_apply, h0, hu y]) hdt le_rfl 3 le_rfl
  · have hFE : ∀ τ ∈ Icc 0 dt, ∀ u ∈ S,
        forwardEulerStep (fun w ↦ -laxFriedrichsDivOp F α dx w) τ u ∈ S := fun τ hτ u hu x ↦ by
      rw [← laxFriedrichsEulerStep_eq_forwardEulerStep]
      have hα : 0 ≤ α := by
        have h0 : 0 ≤ L * |1 - (0 : ℝ)| := (abs_nonneg _).trans (hLip x ⟨0, by omega⟩ 0 1)
        exact (by simpa using h0 : (0 : ℝ) ≤ L).trans hLα
      have hcfl_τ : (d : ℝ) * α * τ / dx ≤ 1 :=
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg (Nat.cast_nonneg d) hα)) hdx.le).trans hcfl
      exact laxFriedrichsEulerStep_mem_Icc hτ.1 hdx hLα hconst hLip hcfl_τ hu x
    exact shuOsherRK3_preserves_convex hS hu₀ hFE hdt le_rfl 3 le_rfl

end UpwindAdvection

/-! ### 5. Positive and Negative CFL Witnesses -/

section Witnesses

/-- Positive 1D CFL witness: with `v ≡ e_0`, `dx = 1`, `dt = 1` ($\mathrm{CFL} = 1$),
`upwindAdvectionStep` preserves `[0, 1]` on the unit step profile and transports it by one cell. -/
theorem upwindAdvectionStep_1D_cfl_one_mem_Icc :
    let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 ≤ 0 then 1 else 0
    (∀ x, u₀ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, upwindAdvectionStep v 1 1 u₀ x ∈ Icc (0 : ℝ) 1) ∧
      upwindAdvectionStep v 1 1 u₀ (EuclideanSpace.single 0 1) = 1 := by
  intro v u₀
  have hu₀ : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by dsimp only [u₀]; split_ifs <;> norm_num
  refine ⟨hu₀, fun x ↦ upwindAdvectionStep_mem_Icc (by norm_num) (by norm_num) (by simp [v]) hu₀,
    ?_⟩
  simp only [upwindAdvectionStep_apply, upwindAdvectionOp_apply, Fin.sum_univ_one,
    upwindDeriv1D_apply, gridShift_coord_same, v, u₀]
  norm_num

/-- Negative 1D CFL witness: with `v ≡ e_0`, `dx = 1`, `dt = 2` ($\mathrm{CFL} = 2$), the unit step
profile in `[0, 1]` overshoots to `2 ∉ [0, 1]`. -/
theorem upwindAdvectionStep_1D_cfl_two_not_mem_Icc :
    let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 ≤ 0 then 1 else 0
    (∀ x, u₀ x ∈ Icc (0 : ℝ) 1) ∧
      upwindAdvectionStep v 1 2 u₀ (EuclideanSpace.single 0 1) = 2 ∧
      upwindAdvectionStep v 1 2 u₀ (EuclideanSpace.single 0 1) ∉ Icc (0 : ℝ) 1 := by
  intro v u₀
  have hu₀ : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by dsimp only [u₀]; split_ifs <;> norm_num
  have hval : upwindAdvectionStep v 1 2 u₀ (EuclideanSpace.single 0 1) = 2 := by
    simp only [upwindAdvectionStep_apply, upwindAdvectionOp_apply, Fin.sum_univ_one,
      upwindDeriv1D_apply, gridShift_coord_same, v, u₀]
    norm_num
  exact ⟨hu₀, hval, by rw [hval]; norm_num⟩

/-- Positive 2D CFL witness: with `v ≡ (1/2, 1/2)`, `dx = 1`, `dt = 1` ($\mathrm{CFL} = 1$),
`upwindAdvectionStep` preserves `[0, 1]` on the 2D indicator profile. -/
theorem upwindAdvectionStep_2D_cfl_one_mem_Icc :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 2]
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x 0 < 0 ∨ x 1 < 0 then 1 else 0
    (∀ x, u₀ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, upwindAdvectionStep v 1 1 u₀ x ∈ Icc (0 : ℝ) 1) := by
  intro v u₀
  have hu₀ : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by dsimp only [u₀]; split_ifs <;> norm_num
  refine ⟨hu₀, fun x ↦ upwindAdvectionStep_mem_Icc (by norm_num) (by norm_num) ?_ hu₀⟩
  simp only [Fin.sum_univ_two, v]; norm_num

/-- Negative 2D CFL sharpness witness: with `v ≡ (1, 1)`, `dx = 1`, `dt = 1`, each 1D CFL equals
`1` while the 2D sum equals `2 > 1`, and `upwindAdvectionStep` overshoots `[0, 1]` to `2`. -/
theorem upwindAdvectionStep_2D_cfl_two_not_mem_Icc :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x 0 < 0 ∨ x 1 < 0 then 1 else 0
    (∀ x, u₀ x ∈ Icc (0 : ℝ) 1) ∧
      upwindAdvectionStep v 1 1 u₀ 0 = 2 ∧
      upwindAdvectionStep v 1 1 u₀ 0 ∉ Icc (0 : ℝ) 1 := by
  intro v u₀
  have hu₀ : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by dsimp only [u₀]; split_ifs <;> norm_num
  have hval : upwindAdvectionStep v 1 1 u₀ 0 = 2 := by
    simp only [upwindAdvectionStep_apply, upwindAdvectionOp_apply, Fin.sum_univ_two,
      upwindDeriv1D_apply, v, u₀]
    have h0m : gridShift 1 (0 : Fin 2) (-1) 0 0 = -1 := by simp
    have h0p : gridShift 1 (0 : Fin 2) 1 0 0 = 1 := by simp
    have h0p1 : gridShift 1 (0 : Fin 2) 1 0 1 = 0 := by
      rw [gridShift_coord_ne 1 (by decide : (1 : Fin 2) ≠ 0)]; simp
    have h1m : gridShift 1 (1 : Fin 2) (-1) 0 1 = -1 := by simp
    have h1p0 : gridShift 1 (1 : Fin 2) 1 0 0 = 0 := by
      rw [gridShift_coord_ne 1 (by decide : (0 : Fin 2) ≠ 1)]; simp
    have h1p1 : gridShift 1 (1 : Fin 2) 1 0 1 = 1 := by simp
    simp only [h0m, h0p, h0p1, h1m, h1p0, h1p1, PiLp.zero_apply]; norm_num
  exact ⟨hu₀, hval, by rw [hval]; norm_num⟩

end Witnesses

end NumericalAnalysis
