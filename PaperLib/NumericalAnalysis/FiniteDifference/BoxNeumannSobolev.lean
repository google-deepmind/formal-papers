module

public import PaperLib.NumericalAnalysis.FiniteDifference.BoxNeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Sobolev.DiscreteLattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Three-Dimensional Box Discrete Neumann Sobolev and Inverse Inequalities

Discrete inner products, $\ell^2$/$\ell^4$/$\ell^\infty$/$H_h^1$ norms, discrete integration by
parts, inverse inequalities, and the discrete $\ell^4$ Sobolev inequality on three-dimensional
cell-centered uniform Cartesian grids `Fin N × Fin N × Fin N` with homogeneous Neumann boundary
conditions.

## Main declarations

* `NumericalAnalysis.boxCellInner3D`, `NumericalAnalysis.boxCellNormSq3D`,
  `NumericalAnalysis.boxCellL2Norm3D`, `NumericalAnalysis.boxCellL4Pow3D`,
  `NumericalAnalysis.boxCellL4Norm3D`, `NumericalAnalysis.boxFwdDiffX3D`,
  `NumericalAnalysis.boxFwdDiffY3D`, `NumericalAnalysis.boxFwdDiffZ3D`,
  `NumericalAnalysis.boxGradNormSq3D`, `NumericalAnalysis.boxGradL2Norm3D`,
  `NumericalAnalysis.boxH1NormSq3D`, `NumericalAnalysis.boxH1Norm3D`: 3D discrete inner product,
  $\ell^2$, $\ell^4$, forward-difference gradient, and $H_h^1$ norms with `boxFwdDiff` vanishing on
  the outflow face.
* `NumericalAnalysis.boxCellInner3D_neumannLaplacian3D_self`,
  `NumericalAnalysis.boxCellInner3D_neumannLaplacian3D_comm`,
  `NumericalAnalysis.boxGradNormSq3D_eq_sum_diff`: exact 3D summation-by-parts identity and
  forward-difference factorization of `boxGradNormSq3D`.
* `NumericalAnalysis.gridLinftyNorm_le_inv_boxCellL2Norm3D`,
  `NumericalAnalysis.boxCellL4Norm3D_le_inv_boxCellL2Norm3D`: trivial 3D discrete inverse estimates
  $\|u\|_\infty \le h^{-3/2} \|u\|_2$ and $\|u\|_4 \le h^{-3/4} \|u\|_2$.
* `NumericalAnalysis.gridLinftyNorm_le_box_h1_inverse`,
  `NumericalAnalysis.boxCellL4Norm3D_le_sobolev`: 3D discrete Neumann $\ell^\infty$ inverse-Sobolev
  inequality $\|u\|_\infty \le 18 h^{-1/2} (L_\Omega^{-1}\|u\|_2 + \|\nabla_h u\|_2)$ and 3D
  discrete $\ell^4$ Sobolev inequality via even-reflected tent extension to $\mathbb{Z}^3$.
* `NumericalAnalysis.boxNeumannSobolev_two_const_witness`,
  `NumericalAnalysis.boxNeumannSobolev_two_alt_witness`,
  `NumericalAnalysis.boxNeumannSobolev_two_zero_h_witness`: non-vacuity and sharpness witnesses on
  `Fin 2 × Fin 2 × Fin 2`.

## References

* Yongyong Cai, Jingrun Chen, Cheng Wang, Changjian Xie, *Convergence Analysis of A Second-order
  Accurate, Linear Numerical Scheme for The Landau-Lifshitz Equation with Large Damping
  Parameters*, arXiv:2111.07537 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace NumericalAnalysis

/-! ### 1. Three-Dimensional Box Discrete Norms and Integration by Parts -/

section BoxNormsAndIBP

/-- Discrete 3D cell-centered $L^2_h$ inner product `h^3 * ∑ p, u p * v p` on
`Fin N × Fin N × Fin N`. -/
def boxCellInner3D (N : ℕ) (h : ℝ) (u v : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p * v p

theorem boxCellInner3D_def (N : ℕ) (h : ℝ) (u v : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h u v = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p * v p := by rfl

theorem boxCellInner3D_apply (N : ℕ) (h : ℝ) (u v : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h u v = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p * v p := by rfl

theorem boxCellInner3D_comm (N : ℕ) (h : ℝ) (u v : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h u v = boxCellInner3D N h v u := by
  simp only [boxCellInner3D_apply, mul_comm]

theorem boxCellInner3D_add_left (N : ℕ) (h : ℝ) (u v w : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h (u + v) w = boxCellInner3D N h u w + boxCellInner3D N h v w := by
  simp only [boxCellInner3D_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem boxCellInner3D_add_right (N : ℕ) (h : ℝ) (u v w : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h u (v + w) = boxCellInner3D N h u v + boxCellInner3D N h u w := by
  simp only [boxCellInner3D_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem boxCellInner3D_sub_left (N : ℕ) (h : ℝ) (u v w : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h (u - v) w = boxCellInner3D N h u w - boxCellInner3D N h v w := by
  simp only [boxCellInner3D_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem boxCellInner3D_sub_right (N : ℕ) (h : ℝ) (u v w : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h u (v - w) = boxCellInner3D N h u v - boxCellInner3D N h u w := by
  simp only [boxCellInner3D_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem boxCellInner3D_smul_left (N : ℕ) (h c : ℝ) (u v : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h (c • u) v = c * boxCellInner3D N h u v := by
  simp only [boxCellInner3D_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem boxCellInner3D_smul_right (N : ℕ) (h c : ℝ) (u v : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h u (c • v) = c * boxCellInner3D N h u v := by
  rw [boxCellInner3D_comm, boxCellInner3D_smul_left, boxCellInner3D_comm]

theorem boxCellInner3D_zero_left (N : ℕ) (h : ℝ) (v : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h 0 v = 0 := by
  simp [boxCellInner3D_apply]

theorem boxCellInner3D_zero_right (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h u 0 = 0 := by
  simp [boxCellInner3D_apply]

/-- Squared discrete $L^2_h$ norm `boxCellInner3D N h u u` on `Fin N × Fin N × Fin N`. -/
def boxCellNormSq3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  boxCellInner3D N h u u

theorem boxCellNormSq3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellNormSq3D N h u = boxCellInner3D N h u u := by rfl

theorem boxCellNormSq3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellNormSq3D N h u = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p ^ 2 := by
  rw [boxCellNormSq3D_def, boxCellInner3D_apply]; simp only [sq]

theorem boxCellNormSq3D_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxCellNormSq3D N h u := by
  rw [boxCellNormSq3D_apply]
  exact mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem boxCellNormSq3D_smul (N : ℕ) (h c : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellNormSq3D N h (c • u) = c ^ 2 * boxCellNormSq3D N h u := by
  rw [boxCellNormSq3D_def, boxCellInner3D_smul_left, boxCellInner3D_smul_right,
    ← boxCellNormSq3D_def]
  ring

/-- Discrete 3D $L^2_h$ norm `Real.sqrt (boxCellNormSq3D N h u)`. -/
noncomputable def boxCellL2Norm3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  Real.sqrt (boxCellNormSq3D N h u)

theorem boxCellL2Norm3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL2Norm3D N h u = Real.sqrt (boxCellNormSq3D N h u) := by rfl

theorem boxCellL2Norm3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL2Norm3D N h u = Real.sqrt (boxCellNormSq3D N h u) := by rfl

theorem boxCellL2Norm3D_nonneg (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxCellL2Norm3D N h u := Real.sqrt_nonneg _

theorem boxCellL2Norm3D_sq (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL2Norm3D N h u ^ 2 = boxCellNormSq3D N h u :=
  Real.sq_sqrt (boxCellNormSq3D_nonneg N hh u)

/-- Fourth-power discrete 3D $\ell^4_h$ sum `h^3 * ∑ p, u p ^ 4`. -/
def boxCellL4Pow3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p ^ 4

theorem boxCellL4Pow3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL4Pow3D N h u = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p ^ 4 := by rfl

theorem boxCellL4Pow3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL4Pow3D N h u = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p ^ 4 := by rfl

theorem boxCellL4Pow3D_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxCellL4Pow3D N h u := by
  rw [boxCellL4Pow3D_apply]
  exact mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Discrete 3D $\ell^4_h$ norm `(boxCellL4Pow3D N h u) ^ (1 / 4)`. -/
noncomputable def boxCellL4Norm3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  (boxCellL4Pow3D N h u) ^ (1 / 4 : ℝ)

theorem boxCellL4Norm3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL4Norm3D N h u = (boxCellL4Pow3D N h u) ^ (1 / 4 : ℝ) := by rfl

theorem boxCellL4Norm3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL4Norm3D N h u = (boxCellL4Pow3D N h u) ^ (1 / 4 : ℝ) := by rfl

theorem boxCellL4Norm3D_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxCellL4Norm3D N h u :=
  Real.rpow_nonneg (boxCellL4Pow3D_nonneg N hh u) _

theorem boxCellL4Norm3D_pow_four (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL4Norm3D N h u ^ 4 = boxCellL4Pow3D N h u := by
  rw [boxCellL4Norm3D_apply, ← Real.rpow_natCast,
    ← Real.rpow_mul (boxCellL4Pow3D_nonneg N hh u)]
  norm_num

/-- Forward $x$-difference on `Fin N × Fin N × Fin N` with homogeneous Neumann boundary flux
(`0` at the right boundary `i = N - 1`). -/
noncomputable def boxFwdDiffX3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    Fin N × Fin N × Fin N → ℝ :=
  fun p ↦ if hi : p.1.val + 1 < N then (u (⟨p.1.val + 1, hi⟩, p.2.1, p.2.2) - u p) / h else 0

theorem boxFwdDiffX3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxFwdDiffX3D N h u =
      fun p ↦ if hi : p.1.val + 1 < N then (u (⟨p.1.val + 1, hi⟩, p.2.1, p.2.2) - u p) / h else 0 :=
  by rfl

@[simp, grind =] theorem boxFwdDiffX3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ)
    (p : Fin N × Fin N × Fin N) :
    boxFwdDiffX3D N h u p =
      if hi : p.1.val + 1 < N then (u (⟨p.1.val + 1, hi⟩, p.2.1, p.2.2) - u p) / h else 0 := by rfl

/-- Forward $y$-difference on `Fin N × Fin N × Fin N` with homogeneous Neumann boundary flux
(`0` at the top boundary `j = N - 1`). -/
noncomputable def boxFwdDiffY3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    Fin N × Fin N × Fin N → ℝ :=
  fun p ↦ if hj : p.2.1.val + 1 < N then (u (p.1, ⟨p.2.1.val + 1, hj⟩, p.2.2) - u p) / h else 0

theorem boxFwdDiffY3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxFwdDiffY3D N h u =
      fun p ↦ if hj : p.2.1.val + 1 < N then (u (p.1, ⟨p.2.1.val +
          1, hj⟩, p.2.2) - u p) / h else 0 :=
  by rfl

@[simp, grind =] theorem boxFwdDiffY3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ)
    (p : Fin N × Fin N × Fin N) :
    boxFwdDiffY3D N h u p =
      if hj : p.2.1.val + 1 < N then (u (p.1, ⟨p.2.1.val + 1, hj⟩, p.2.2) - u p) / h else 0 := by
          rfl

/-- Forward $z$-difference on `Fin N × Fin N × Fin N` with homogeneous Neumann boundary flux
(`0` at the back boundary `k = N - 1`). -/
noncomputable def boxFwdDiffZ3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    Fin N × Fin N × Fin N → ℝ :=
  fun p ↦ if hk : p.2.2.val + 1 < N then (u (p.1, p.2.1, ⟨p.2.2.val + 1, hk⟩) - u p) / h else 0

theorem boxFwdDiffZ3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxFwdDiffZ3D N h u =
      fun p ↦ if hk : p.2.2.val + 1 < N then (u (p.1, p.2.1, ⟨p.2.2.val +
          1, hk⟩) - u p) / h else 0 :=
  by rfl

@[simp, grind =] theorem boxFwdDiffZ3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ)
    (p : Fin N × Fin N × Fin N) :
    boxFwdDiffZ3D N h u p =
      if hk : p.2.2.val + 1 < N then (u (p.1, p.2.1, ⟨p.2.2.val + 1, hk⟩) - u p) / h else 0 := by
          rfl

/-- Squared discrete 3D gradient seminorm `h^3 * (u ⬝ᵥ (L_{3D} *ᵥ u))`. -/
noncomputable def boxGradNormSq3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  h ^ 3 * dotProduct u (Matrix.neumannLaplacian3D N N N h h h *ᵥ u)

theorem boxGradNormSq3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxGradNormSq3D N h u =
      h ^ 3 * dotProduct u (Matrix.neumannLaplacian3D N N N h h h *ᵥ u) := by rfl

theorem boxGradNormSq3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxGradNormSq3D N h u =
      h ^ 3 * dotProduct u (Matrix.neumannLaplacian3D N N N h h h *ᵥ u) := by rfl

theorem boxGradNormSq3D_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxGradNormSq3D N h u := by
  rw [boxGradNormSq3D_apply]
  have hnn : 0 ≤ dotProduct u (Matrix.neumannLaplacian3D N N N h h h *ᵥ u) := by
    simpa only [star_trivial] using
      (Matrix.posSemidef_neumannLaplacian3D N N N h h h).dotProduct_mulVec_nonneg u
  exact mul_nonneg (pow_nonneg hh 3) hnn

/-- **Discrete 3D integration by parts (self-inner product)**:
`boxCellInner3D N h (L_{3D} *ᵥ u) u = boxGradNormSq3D N h u`. -/
theorem boxCellInner3D_neumannLaplacian3D_self (N : ℕ) (h : ℝ)
    (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h (Matrix.neumannLaplacian3D N N N h h h *ᵥ u) u =
      boxGradNormSq3D N h u := by
  rw [boxCellInner3D_apply, boxGradNormSq3D_apply]
  congr 1
  exact dotProduct_comm _ u

/-- **Symmetry of `Matrix.neumannLaplacian3D` under `boxCellInner3D`**. -/
theorem boxCellInner3D_neumannLaplacian3D_comm (N : ℕ) (h : ℝ)
    (u v : Fin N × Fin N × Fin N → ℝ) :
    boxCellInner3D N h (Matrix.neumannLaplacian3D N N N h h h *ᵥ u) v =
      boxCellInner3D N h u (Matrix.neumannLaplacian3D N N N h h h *ᵥ v) := by
  simp only [boxCellInner3D_apply]
  congr 1
  change dotProduct (Matrix.neumannLaplacian3D N N N h h h *ᵥ u) v =
    dotProduct u (Matrix.neumannLaplacian3D N N N h h h *ᵥ v)
  rw [dotProduct_comm, (Matrix.isSymm_neumannLaplacian3D N N N h h h).dotProduct_mulVec_comm]

private lemma sum_fin_sq_split {N : ℕ} (f : Fin N → ℝ) (g : Fin (N - 1) → ℝ)
    (hfg : ∀ i : Fin N, f i = if hi : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0) :
    (∑ i : Fin N, f i ^ 2) = ∑ r : Fin (N - 1), g r ^ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    have hlast : f (Fin.last n) = 0 := by rw [hfg (Fin.last n)]; simp
    rw [hlast, zero_pow two_ne_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfg i.castSucc, dite_eq_left (by simp [i.isLt])]
    rfl

/-- Forward-difference squared decomposition of `boxGradNormSq3D`:
`boxGradNormSq3D N h u = ‖D_x u‖_2^2 + ‖D_y u‖_2^2 + ‖D_z u‖_2^2`. -/
theorem boxGradNormSq3D_eq_sum_diff (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxGradNormSq3D N h u =
      boxCellNormSq3D N h (boxFwdDiffX3D N h u) +
        boxCellNormSq3D N h (boxFwdDiffY3D N h u) +
        boxCellNormSq3D N h (boxFwdDiffZ3D N h u) := by
  rw [boxGradNormSq3D_apply, Matrix.dotProduct_neumannLaplacian3D_mulVec]
  rcases eq_or_ne h 0 with rfl | hh
  · simp [boxCellNormSq3D_apply]
  · have hx : h ^ 3 * ((1 / h ^ 2) *
        ∑ p : Fin (N - 1) × Fin N × Fin N, (Matrix.neumannDiffX3D N N N *ᵥ u) p ^ 2) =
        boxCellNormSq3D N h (boxFwdDiffX3D N h u) := by
      rw [boxCellNormSq3D_apply]
      congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hinner : (∑ x : Fin N, boxFwdDiffX3D N h u (x, p) ^ 2) =
          ∑ x : Fin (N - 1),
            ((Matrix.neumannDiffX3D N N N *ᵥ u) (x, p) / h) ^ 2 := by
        refine sum_fin_sq_split (fun x ↦ boxFwdDiffX3D N h u (x, p))
          (fun x ↦ (Matrix.neumannDiffX3D N N N *ᵥ u) (x, p) / h) fun x ↦ ?_
        rw [boxFwdDiffX3D_apply]
        split_ifs with hx'
        · rw [Matrix.neumannDiffX3D_mulVec]
        · rfl
      rw [hinner]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [div_pow]; ring
    have hy : h ^ 3 * ((1 / h ^ 2) *
        ∑ p : Fin N × Fin (N - 1) × Fin N, (Matrix.neumannDiffY3D N N N *ᵥ u) p ^ 2) =
        boxCellNormSq3D N h (boxFwdDiffY3D N h u) := by
      rw [boxCellNormSq3D_apply]
      congr 1
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinner : (∑ j : Fin N, boxFwdDiffY3D N h u (i, j, k) ^ 2) =
          ∑ j : Fin (N - 1),
            ((Matrix.neumannDiffY3D N N N *ᵥ u) (i, j, k) / h) ^ 2 := by
        refine sum_fin_sq_split (fun j ↦ boxFwdDiffY3D N h u (i, j, k))
          (fun j ↦ (Matrix.neumannDiffY3D N N N *ᵥ u) (i, j, k) / h) fun j ↦ ?_
        rw [boxFwdDiffY3D_apply]
        split_ifs with hj'
        · rw [Matrix.neumannDiffY3D_mulVec]
        · rfl
      rw [hinner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow]; ring
    have hz : h ^ 3 * ((1 / h ^ 2) *
        ∑ p : Fin N × Fin N × Fin (N - 1), (Matrix.neumannDiffZ3D N N N *ᵥ u) p ^ 2) =
        boxCellNormSq3D N h (boxFwdDiffZ3D N h u) := by
      rw [boxCellNormSq3D_apply]
      congr 1
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : (∑ k : Fin N, boxFwdDiffZ3D N h u (i, j, k) ^ 2) =
          ∑ k : Fin (N - 1),
            ((Matrix.neumannDiffZ3D N N N *ᵥ u) (i, j, k) / h) ^ 2 := by
        refine sum_fin_sq_split (fun k ↦ boxFwdDiffZ3D N h u (i, j, k))
          (fun k ↦ (Matrix.neumannDiffZ3D N N N *ᵥ u) (i, j, k) / h) fun k ↦ ?_
        rw [boxFwdDiffZ3D_apply]
        split_ifs with hk'
        · rw [Matrix.neumannDiffZ3D_mulVec]
        · rfl
      rw [hinner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_pow]; ring
    rw [mul_add, mul_add, hx, hy, hz]

/-- Discrete 3D gradient $L^2_h$ seminorm `Real.sqrt (boxGradNormSq3D N h u)`. -/
noncomputable def boxGradL2Norm3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  Real.sqrt (boxGradNormSq3D N h u)

theorem boxGradL2Norm3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxGradL2Norm3D N h u = Real.sqrt (boxGradNormSq3D N h u) := by rfl

theorem boxGradL2Norm3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxGradL2Norm3D N h u = Real.sqrt (boxGradNormSq3D N h u) := by rfl

theorem boxGradL2Norm3D_nonneg (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxGradL2Norm3D N h u := Real.sqrt_nonneg _

/-- Squared discrete 3D $H^1_h$ norm `boxCellNormSq3D N h u + boxGradNormSq3D N h u`. -/
noncomputable def boxH1NormSq3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  boxCellNormSq3D N h u + boxGradNormSq3D N h u

theorem boxH1NormSq3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxH1NormSq3D N h u = boxCellNormSq3D N h u + boxGradNormSq3D N h u := by rfl

theorem boxH1NormSq3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxH1NormSq3D N h u = boxCellNormSq3D N h u + boxGradNormSq3D N h u := by rfl

theorem boxH1NormSq3D_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxH1NormSq3D N h u :=
  add_nonneg (boxCellNormSq3D_nonneg N hh u) (boxGradNormSq3D_nonneg N hh u)

/-- Discrete 3D $H^1_h$ norm `Real.sqrt (boxH1NormSq3D N h u)`. -/
noncomputable def boxH1Norm3D (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) : ℝ :=
  Real.sqrt (boxH1NormSq3D N h u)

theorem boxH1Norm3D_def (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxH1Norm3D N h u = Real.sqrt (boxH1NormSq3D N h u) := by rfl

theorem boxH1Norm3D_apply (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    boxH1Norm3D N h u = Real.sqrt (boxH1NormSq3D N h u) := by rfl

theorem boxH1Norm3D_nonneg (N : ℕ) (h : ℝ) (u : Fin N × Fin N × Fin N → ℝ) :
    0 ≤ boxH1Norm3D N h u := Real.sqrt_nonneg _

end BoxNormsAndIBP

/-! ### 2. Three-Dimensional Inverse and Discrete Sobolev Inequalities -/

section BoxSobolevAndInverse

/-- **Trivial 3D $\ell^\infty$ inverse inequality**: `‖u‖_∞ ≤ h^{-3/2} ‖u‖_2` for `0 < h`. -/
theorem gridLinftyNorm_le_inv_boxCellL2Norm3D (N : ℕ) {h : ℝ} (hh : 0 < h)
    (u : Fin N × Fin N × Fin N → ℝ) :
    gridLinftyNorm u ≤ h ^ (-3 / 2 : ℝ) * boxCellL2Norm3D N h u := by
  have hL2_nn := boxCellL2Norm3D_nonneg N h u
  have hinv_nn : 0 ≤ h ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hh.le _
  rw [gridLinftyNorm_le_iff (mul_nonneg hinv_nn hL2_nn)]
  intro p
  have hsingle : u p ^ 2 ≤ ∑ q : Fin N × Fin N × Fin N, u q ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
  have hmul : h ^ 3 * u p ^ 2 ≤ boxCellNormSq3D N h u := by
    rw [boxCellNormSq3D_apply]
    exact mul_le_mul_of_nonneg_left hsingle (pow_nonneg hh.le 3)
  have hdiv : u p ^ 2 ≤ h ^ (-3 : ℝ) * boxCellNormSq3D N h u := by
    have hpow : h ^ (-3 : ℝ) * (h ^ 3 * u p ^ 2) = u p ^ 2 := by
      rw [← Real.rpow_natCast h 3, ← mul_assoc, ← Real.rpow_add hh]
      simp
    calc u p ^ 2 = h ^ (-3 : ℝ) * (h ^ 3 * u p ^ 2) := hpow.symm
      _ ≤ h ^ (-3 : ℝ) * boxCellNormSq3D N h u :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hh.le _)
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Real.rpow_nonneg hh.le _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le,
    show (-3 : ℝ) * (1 / 2 : ℝ) = -3 / 2 by norm_num] at hsqrt
  exact hsqrt

/-- **Trivial 3D $\ell^4$ inverse inequality**: `‖u‖_4 ≤ h^{-3/4} ‖u‖_2` for `0 < h`. -/
theorem boxCellL4Norm3D_le_inv_boxCellL2Norm3D (N : ℕ) {h : ℝ} (hh : 0 < h)
    (u : Fin N × Fin N × Fin N → ℝ) :
    boxCellL4Norm3D N h u ≤ h ^ (-3 / 4 : ℝ) * boxCellL2Norm3D N h u := by
  have hpow : (∑ p : Fin N × Fin N × Fin N, u p ^ 4) ≤
      (∑ p : Fin N × Fin N × Fin N, u p ^ 2) ^ 2 := by
    have hnonneg : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)), 0 ≤ u p ^ 2 :=
      fun p _ ↦ sq_nonneg _
    simpa only [show ∀ p, (u p ^ 2) ^ 2 = u p ^ 4 by intro p; ring] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) hnonneg
  have hl4 : boxCellL4Pow3D N h u ≤ h ^ (-3 : ℝ) * boxCellNormSq3D N h u ^ 2 := by
    rw [boxCellL4Pow3D_apply, boxCellNormSq3D_apply]
    have hfac : h ^ (-3 : ℝ) * (h ^ 3 * (∑ p, u p ^ 2)) ^ 2 =
        h ^ 3 * (∑ p, u p ^ 2) ^ 2 := by
      have hpowh : h ^ (-3 : ℝ) * (h ^ 3) ^ 2 = h ^ 3 := by
        rw [← pow_mul, ← Real.rpow_natCast h (3 * 2), ← Real.rpow_natCast h 3,
          ← Real.rpow_add hh]
        norm_num
      rw [mul_pow, ← mul_assoc, hpowh]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hh.le 3)
  have hrpow := Real.rpow_le_rpow (boxCellL4Pow3D_nonneg N hh.le u) hl4
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← boxCellL4Norm3D_apply, Real.mul_rpow (Real.rpow_nonneg hh.le _) (sq_nonneg _),
    ← Real.rpow_mul hh.le, show (-3 : ℝ) * (1 / 4 : ℝ) = -3 / 4 by norm_num,
    ← Real.rpow_natCast (boxCellNormSq3D N h u) 2,
    ← Real.rpow_mul (boxCellNormSq3D_nonneg N hh.le u),
    show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at hrpow
  exact hrpow

private def foldIdx1D (N : ℕ) (hN : 0 < N) (z : ℤ) : Fin N :=
  if h1 : 0 ≤ z ∧ z < (N : ℤ) then ⟨z.toNat, by omega⟩
  else if h2 : -(N : ℤ) ≤ z ∧ z < 0 then ⟨(-1 - z).toNat, by omega⟩
  else if h3 : (N : ℤ) ≤ z ∧ z < 2 * (N : ℤ) then ⟨(2 * (N : ℤ) - 1 - z).toNat, by omega⟩
  else ⟨0, hN⟩

private lemma foldIdx1D_mid {N : ℕ} (hN : 0 < N) {z : ℤ} (h1 : 0 ≤ z) (h2 : z < N) :
    foldIdx1D N hN z = ⟨z.toNat, by omega⟩ := by
  dsimp [foldIdx1D]; rw [dite_eq_left ⟨h1, h2⟩]

private lemma foldIdx1D_neg {N : ℕ} (hN : 0 < N) {z : ℤ} (h1 : -(N : ℤ) ≤ z) (h2 : z < 0) :
    foldIdx1D N hN z = ⟨(-1 - z).toNat, by omega⟩ := by
  dsimp [foldIdx1D]; rw [dite_eq_right (by omega), dite_eq_left ⟨h1, h2⟩]

private lemma foldIdx1D_right {N : ℕ} (hN : 0 < N) {z : ℤ} (h1 : (N : ℤ) ≤ z)
    (h2 : z < 2 * N) : foldIdx1D N hN z = ⟨(2 * (N : ℤ) - 1 - z).toNat, by omega⟩ := by
  dsimp [foldIdx1D]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨h1, h2⟩]

private noncomputable def tentWeight1D (N : ℕ) (z : ℤ) : ℝ :=
  if 0 ≤ z ∧ z < (N : ℤ) then 1
  else if -(N : ℤ) ≤ z ∧ z < 0 then ((N : ℝ) + (z : ℝ)) / (N : ℝ)
  else if (N : ℤ) ≤ z ∧ z < 2 * (N : ℤ) then (2 * (N : ℝ) - (z : ℝ)) / (N : ℝ)
  else 0

private lemma tentWeight1D_nonneg {N : ℕ} (hN : 0 < N) (z : ℤ) : 0 ≤ tentWeight1D N z := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp [tentWeight1D]
  split_ifs with h1 h2 h3
  · exact zero_le_one
  · exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ (N : ℤ) + z)) hN_pos.le
  · exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ 2 * (N : ℤ) - z)) hN_pos.le
  · exact le_rfl

private lemma tentWeight1D_le_one {N : ℕ} (hN : 0 < N) (z : ℤ) : tentWeight1D N z ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp [tentWeight1D]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · rw [div_le_one hN_pos]
    exact_mod_cast (by omega : (N : ℤ) + z ≤ (N : ℤ))
  · rw [div_le_one hN_pos]
    exact_mod_cast (by omega : 2 * (N : ℤ) - z ≤ (N : ℤ))
  · exact zero_le_one

private lemma tentWeight1D_eq_one_of_mem {N : ℕ} {z : ℤ} (h0 : 0 ≤ z) (hN : z < N) :
    tentWeight1D N z = 1 := by
  dsimp [tentWeight1D]
  rw [ite_eq_left ⟨h0, hN⟩]

private lemma tentWeight1D_eq_zero_of_not_mem {N : ℕ} (hN : 0 < N) {z : ℤ}
    (hz : z ∉ Finset.Ico (-(N : ℤ)) (2 * (N : ℤ))) : tentWeight1D N z = 0 := by
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hz
  dsimp [tentWeight1D]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

private lemma tentWeight1D_eq_zero_at_two_mul {N : ℕ} : tentWeight1D N (2 * N) = 0 := by
  dsimp [tentWeight1D]
  split_ifs <;> first | rfl | omega

private lemma tentWeight1D_eq_zero_at_neg {N : ℕ} : tentWeight1D N (-N) = 0 := by
  dsimp [tentWeight1D]
  split_ifs with h1 h2 h3
  · omega
  · simp
  · omega
  · rfl

private lemma tentWeight1D_eq_zero_le {N : ℕ} (hN : 0 < N) {z : ℤ} (hz : z ≤ -(N : ℤ)) :
    tentWeight1D N z = 0 := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · exact tentWeight1D_eq_zero_at_neg
  · exact tentWeight1D_eq_zero_of_not_mem hN (by rw [Finset.mem_Ico]; omega)

private lemma tentWeight1D_eq_neg_seg {N : ℕ} (hN : 0 < N) {z : ℤ} (h1 : -(N : ℤ) ≤ z)
    (h2 : z ≤ 0) : tentWeight1D N z = ((N : ℝ) + (z : ℝ)) / (N : ℝ) := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [tentWeight1D_eq_one_of_mem le_rfl (by exact_mod_cast hN)]
    simp [div_self hN_ne]
  · dsimp [tentWeight1D]
    rw [ite_eq_right (by omega), ite_eq_left ⟨h1, hlt⟩]

private lemma tentWeight1D_eq_one_le {N : ℕ} (hN : 0 < N) {z : ℤ} (h0 : 0 ≤ z)
    (hN_le : z ≤ N) : tentWeight1D N z = 1 := by
  rcases eq_or_lt_of_le hN_le with rfl | hlt
  · have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    dsimp [tentWeight1D]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨le_rfl, by omega⟩]
    push_cast; field_simp; ring
  · exact tentWeight1D_eq_one_of_mem h0 hlt

private lemma tentWeight1D_eq_pos_seg {N : ℕ} (_hN : 0 < N) {z : ℤ} (h1 : (N : ℤ) ≤ z)
    (h2 : z ≤ 2 * N) : tentWeight1D N z = (2 * (N : ℝ) - (z : ℝ)) / (N : ℝ) := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · rw [tentWeight1D_eq_zero_at_two_mul]; push_cast; simp
  · dsimp [tentWeight1D]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, hlt⟩]

private lemma tentWeight1D_eq_zero_ge {N : ℕ} (hN : 0 < N) {z : ℤ} (hz : 2 * (N : ℤ) ≤ z) :
    tentWeight1D N z = 0 := by
  rcases eq_or_lt_of_le hz with rfl | hlt
  · exact tentWeight1D_eq_zero_at_two_mul
  · exact tentWeight1D_eq_zero_of_not_mem hN (by rw [Finset.mem_Ico]; omega)

private lemma abs_tentWeight1D_diff_le {N : ℕ} (hN : 0 < N) (z : ℤ) :
    |tentWeight1D N (z + 1) - tentWeight1D N z| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases le_or_gt (z + 1) (-(N : ℤ)) with hA | hA
  · rw [tentWeight1D_eq_zero_le hN hA, tentWeight1D_eq_zero_le hN (by omega), sub_zero, abs_zero]
    positivity
  · rcases le_or_gt (z + 1) 0 with hB | hB
    · rw [tentWeight1D_eq_neg_seg hN (by omega) hB,
        tentWeight1D_eq_neg_seg hN (by omega) (by omega),
        show ((N : ℝ) + ((z + 1 : ℤ) : ℝ)) / (N : ℝ) -
          ((N : ℝ) + (z : ℝ)) / (N : ℝ) = 1 / (N : ℝ) by push_cast; field_simp; ring]
      exact le_of_eq (abs_of_pos (one_div_pos.mpr hN_pos))
    · rcases le_or_gt (z + 1) (N : ℤ) with hC | hC
      · rw [tentWeight1D_eq_one_le hN (by omega) hC,
          tentWeight1D_eq_one_le hN (by omega) (by omega), sub_self, abs_zero]
        positivity
      · rcases le_or_gt (z + 1) (2 * (N : ℤ)) with hD | hD
        · rw [tentWeight1D_eq_pos_seg hN (by omega) hD,
            tentWeight1D_eq_pos_seg hN (by omega) (by omega),
            show (2 * (N : ℝ) - ((z + 1 : ℤ) : ℝ)) / (N : ℝ) -
              (2 * (N : ℝ) - (z : ℝ)) / (N : ℝ) = -(1 / (N : ℝ)) by
              push_cast; field_simp; ring,
            abs_neg]
          exact le_of_eq (abs_of_pos (one_div_pos.mpr hN_pos))
        · rw [tentWeight1D_eq_zero_ge hN (by omega), tentWeight1D_eq_zero_ge hN (by omega),
            sub_zero, abs_zero]
          positivity

private lemma sum_Ico_neg_to_two_mul_foldIdx1D {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    ∑ z ∈ Finset.Ico (-(N : ℤ)) (2 * (N : ℤ)), f (foldIdx1D N hN z) =
      3 * ∑ i : Fin N, f i := by
  have hs1 : Finset.Ico (-(N : ℤ)) (2 * (N : ℤ)) =
      Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) ∪ Finset.Ico (N : ℤ) (2 * (N : ℤ)) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hd12 : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hd12_3 : Disjoint (Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ))
      (Finset.Ico (N : ℤ) (2 * (N : ℤ))) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hs1, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hneg : ∑ z ∈ Finset.Ico (-(N : ℤ)) 0, f (foldIdx1D N hN z) = ∑ i : Fin N, f i := by
    refine Finset.sum_bij (fun z _ ↦ foldIdx1D N hN z) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      rw [foldIdx1D_neg hN ha.1 ha.2, foldIdx1D_neg hN hb.1 hb.2, Fin.mk.injEq] at hab
      omega
    · intro i _
      refine ⟨-1 - (i.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [foldIdx1D_neg hN (by omega) (by omega), Fin.mk.injEq]
      omega
  have hmid : ∑ z ∈ Finset.Ico 0 (N : ℤ), f (foldIdx1D N hN z) = ∑ i : Fin N, f i := by
    refine Finset.sum_bij (fun z _ ↦ foldIdx1D N hN z) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      rw [foldIdx1D_mid hN ha.1 ha.2, foldIdx1D_mid hN hb.1 hb.2, Fin.mk.injEq] at hab
      omega
    · intro i _
      refine ⟨(i.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [foldIdx1D_mid hN (by omega) (by omega), Fin.mk.injEq]
      omega
  have hpos : ∑ z ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)), f (foldIdx1D N hN z) =
      ∑ i : Fin N, f i := by
    refine Finset.sum_bij (fun z _ ↦ foldIdx1D N hN z) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      rw [foldIdx1D_right hN ha.1 ha.2, foldIdx1D_right hN hb.1 hb.2, Fin.mk.injEq] at hab
      omega
    · intro i _
      refine ⟨2 * (N : ℤ) - 1 - (i.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [foldIdx1D_right hN (by omega) (by omega), Fin.mk.injEq]
      omega
  rw [hneg, hmid, hpos]; ring

private lemma sum_Ico_neg_to_two_mul_foldIdx1D_diff_sq {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) :
    ∑ z ∈ Finset.Ico (-(N : ℤ)) (2 * (N : ℤ)),
        (if z + 1 < 2 * (N : ℤ) then
          (g (foldIdx1D N hN (z + 1)) - g (foldIdx1D N hN z)) ^ 2 else 0) =
      3 * ∑ r : Fin (N - 1), (g ⟨r.val + 1, by omega⟩ - g ⟨r.val, by omega⟩) ^ 2 := by
  have hs1 : Finset.Ico (-(N : ℤ)) (2 * (N : ℤ)) =
      Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) ∪ Finset.Ico (N : ℤ) (2 * (N : ℤ)) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hd12 : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hd12_3 : Disjoint (Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ))
      (Finset.Ico (N : ℤ) (2 * (N : ℤ))) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hs1, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hneg : ∑ z ∈ Finset.Ico (-(N : ℤ)) 0,
      (if z + 1 < 2 * (N : ℤ) then
        (g (foldIdx1D N hN (z + 1)) - g (foldIdx1D N hN z)) ^ 2 else 0) =
      ∑ r : Fin (N - 1), (g ⟨r.val + 1, by omega⟩ - g ⟨r.val, by omega⟩) ^ 2 := by
    have hsplit : Finset.Ico (-(N : ℤ)) 0 = insert (-1 : ℤ) (Finset.Ico (-(N : ℤ)) (-1)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hm1 : (-1 : ℤ) ∉ Finset.Ico (-(N : ℤ)) (-1) := by simp
    rw [hsplit, Finset.sum_insert hm1]
    have hseam : foldIdx1D N hN (-1 + 1) = foldIdx1D N hN (-1) := by
      rw [neg_add_cancel, foldIdx1D_mid hN le_rfl (by omega),
        foldIdx1D_neg hN (by omega) (by omega), Fin.mk.injEq]; omega
    rw [ite_eq_left (by omega), hseam, sub_self, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_bij (fun z hz ↦ ⟨(-2 - z).toNat, by rw [Finset.mem_Ico] at hz; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb; rw [Fin.mk.injEq] at hab; omega
    · intro r _
      refine ⟨-2 - (r.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Fin.mk.injEq]; omega
    · intro z hz
      rw [Finset.mem_Ico] at hz; rw [ite_eq_left (by omega)]
      have hf1 : foldIdx1D N hN (z + 1) = ⟨(-2 - z).toNat, by omega⟩ := by
        rw [foldIdx1D_neg hN (by omega) (by omega), Fin.mk.injEq]; omega
      have hf0 : foldIdx1D N hN z = ⟨(-2 - z).toNat + 1, by omega⟩ := by
        rw [foldIdx1D_neg hN (by omega) (by omega), Fin.mk.injEq]; omega
      rw [hf1, hf0]; ring
  have hmid : ∑ z ∈ Finset.Ico 0 (N : ℤ),
      (if z + 1 < 2 * (N : ℤ) then
        (g (foldIdx1D N hN (z + 1)) - g (foldIdx1D N hN z)) ^ 2 else 0) =
      ∑ r : Fin (N - 1), (g ⟨r.val + 1, by omega⟩ - g ⟨r.val, by omega⟩) ^ 2 := by
    have hsplit : Finset.Ico 0 (N : ℤ) =
        insert ((N : ℤ) - 1) (Finset.Ico 0 ((N : ℤ) - 1)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hm1 : ((N : ℤ) - 1) ∉ Finset.Ico 0 ((N : ℤ) - 1) := by simp
    rw [hsplit, Finset.sum_insert hm1]
    have hseam : foldIdx1D N hN (((N : ℤ) - 1) + 1) = foldIdx1D N hN ((N : ℤ) - 1) := by
      rw [sub_add_cancel, foldIdx1D_right hN le_rfl (by omega),
        foldIdx1D_mid hN (by omega) (by omega), Fin.mk.injEq]; omega
    rw [ite_eq_left (by omega), hseam, sub_self, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_bij (fun z hz ↦ ⟨z.toNat, by rw [Finset.mem_Ico] at hz; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb; rw [Fin.mk.injEq] at hab; omega
    · intro r _
      refine ⟨(r.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Fin.mk.injEq]; omega
    · intro z hz
      rw [Finset.mem_Ico] at hz; rw [ite_eq_left (by omega)]
      have hf1 : foldIdx1D N hN (z + 1) = ⟨z.toNat + 1, by omega⟩ := by
        rw [foldIdx1D_mid hN (by omega) (by omega), Fin.mk.injEq]; omega
      have hf0 : foldIdx1D N hN z = ⟨z.toNat, by omega⟩ := by
        rw [foldIdx1D_mid hN (by omega) (by omega), Fin.mk.injEq]
      rw [hf1, hf0]
  have hpos : ∑ z ∈ Finset.Ico (N : ℤ) (2 * (N : ℤ)),
      (if z + 1 < 2 * (N : ℤ) then
        (g (foldIdx1D N hN (z + 1)) - g (foldIdx1D N hN z)) ^ 2 else 0) =
      ∑ r : Fin (N - 1), (g ⟨r.val + 1, by omega⟩ - g ⟨r.val, by omega⟩) ^ 2 := by
    have hsplit : Finset.Ico (N : ℤ) (2 * (N : ℤ)) =
        insert (2 * (N : ℤ) - 1) (Finset.Ico (N : ℤ) (2 * (N : ℤ) - 1)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hm1 : (2 * (N : ℤ) - 1) ∉ Finset.Ico (N : ℤ) (2 * (N : ℤ) - 1) := by simp
    rw [hsplit, Finset.sum_insert hm1, ite_eq_right (by omega), zero_add]
    refine Finset.sum_bij
      (fun z hz ↦ ⟨(2 * (N : ℤ) - 2 - z).toNat, by rw [Finset.mem_Ico] at hz; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb; rw [Fin.mk.injEq] at hab; omega
    · intro r _
      refine ⟨2 * (N : ℤ) - 2 - (r.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Fin.mk.injEq]; omega
    · intro z hz
      rw [Finset.mem_Ico] at hz; rw [ite_eq_left (by omega)]
      have hf1 : foldIdx1D N hN (z + 1) = ⟨(2 * (N : ℤ) - 2 - z).toNat, by omega⟩ := by
        rw [foldIdx1D_right hN (by omega) (by omega), Fin.mk.injEq]; omega
      have hf0 : foldIdx1D N hN z = ⟨(2 * (N : ℤ) - 2 - z).toNat + 1, by omega⟩ := by
        rw [foldIdx1D_right hN (by omega) (by omega), Fin.mk.injEq]; omega
      rw [hf1, hf0]; ring
  rw [hneg, hmid, hpos]; ring

private noncomputable def neumannTentExt {N : ℕ} (hN : 0 < N)
    (u : Fin N × Fin N × Fin N → ℝ) (x : Fin 3 → ℤ) : ℝ :=
  tentWeight1D N (x 0) * tentWeight1D N (x 1) * tentWeight1D N (x 2) *
    u (foldIdx1D N hN (x 0), foldIdx1D N hN (x 1), foldIdx1D N hN (x 2))

private lemma neumannTentExt_embed {N : ℕ} (hN : 0 < N) (u : Fin N × Fin N × Fin N → ℝ)
    (p : Fin N × Fin N × Fin N) :
    neumannTentExt hN u ![(p.1.val : ℤ), (p.2.1.val : ℤ), (p.2.2.val : ℤ)] = u p := by
  dsimp [neumannTentExt]
  rw [tentWeight1D_eq_one_of_mem (by omega) (by exact_mod_cast p.1.isLt),
    tentWeight1D_eq_one_of_mem (by omega) (by exact_mod_cast p.2.1.isLt),
    tentWeight1D_eq_one_of_mem (by omega) (by exact_mod_cast p.2.2.isLt),
    one_mul, one_mul, one_mul]
  have h0 : foldIdx1D N hN (p.1.val : ℤ) = p.1 := by
    rw [foldIdx1D_mid hN (by omega) (by exact_mod_cast p.1.isLt)]; ext; simp
  have h1 : foldIdx1D N hN (p.2.1.val : ℤ) = p.2.1 := by
    rw [foldIdx1D_mid hN (by omega) (by exact_mod_cast p.2.1.isLt)]; ext; simp
  have h2 : foldIdx1D N hN (p.2.2.val : ℤ) = p.2.2 := by
    rw [foldIdx1D_mid hN (by omega) (by exact_mod_cast p.2.2.isLt)]; ext; simp
  change u (foldIdx1D N hN (p.1.val : ℤ), foldIdx1D N hN (p.2.1.val : ℤ),
    foldIdx1D N hN (p.2.2.val : ℤ)) = u p
  rw [h0, h1, h2]

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

private lemma neumannTentExt_support {N : ℕ} (hN : 0 < N) (u : Fin N × Fin N × Fin N → ℝ)
    {x : Fin 3 → ℤ}
    (hx : x ∉ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Ico (-(N : ℤ)) (2 * (N : ℤ)))) :
    neumannTentExt hN u x = 0 := by
  simp only [Fintype.mem_piFinset, not_forall] at hx
  obtain ⟨α, hα⟩ := hx
  dsimp [neumannTentExt]
  fin_cases α
  · have h0 : tentWeight1D N (x 0) = 0 := tentWeight1D_eq_zero_of_not_mem hN (by simpa using hα)
    rw [h0]; ring
  · have h1 : tentWeight1D N (x 1) = 0 := tentWeight1D_eq_zero_of_not_mem hN (by simpa using hα)
    rw [h1]; ring
  · have h2 : tentWeight1D N (x 2) = 0 := tentWeight1D_eq_zero_of_not_mem hN (by simpa using hα)
    rw [h2]; ring

private lemma neumannTentExt_bounds {N : ℕ} (hN : 0 < N) (u : Fin N × Fin N × Fin N → ℝ) :
    (Summable fun x : Fin 3 → ℤ ↦ neumannTentExt hN u x ^ 2) ∧
    (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2 ≤
      27 * ∑ p : Fin N × Fin N × Fin N, u p ^ 2) ∧
    (∑ α : Fin 3, Combinatorics.Grid.latticeAxisDiffL2Sq (neumannTentExt hN u) α ≤
      162 * ((∑ p : Fin (N - 1) × Fin N × Fin N, (Matrix.neumannDiffX3D N N N *ᵥ u) p ^ 2 +
        ∑ p : Fin N × Fin (N - 1) × Fin N, (Matrix.neumannDiffY3D N N N *ᵥ u) p ^ 2 +
        ∑ p : Fin N × Fin N × Fin (N - 1), (Matrix.neumannDiffZ3D N N N *ᵥ u) p ^ 2) +
        (1 / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N × Fin N, u p ^ 2)) := by
  let B : Finset ℤ := Finset.Ico (-(N : ℤ)) (2 * (N : ℤ))
  let S3 : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 ↦ B
  let e3 : (ℤ × ℤ × ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  have he3_eval : ∀ a b c : ℤ, e3.toEmbedding (a, b, c) = ![a, b, c] := fun _ _ _ ↦ rfl
  have hS3_img : S3 = (B ×ˢ (B ×ˢ B)).map e3.toEmbedding := by
    ext x
    simp only [S3, Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨(x 0, x 1, x 2), ⟨hx 0, hx 1, hx 2⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩ i
      fin_cases i <;> assumption
  have hsum2 : Summable fun x : Fin 3 → ℤ ↦ neumannTentExt hN u x ^ 2 := by
    refine summable_of_ne_finset_zero (s := S3) fun x hx ↦ ?_
    rw [neumannTentExt_support hN u hx, zero_pow two_ne_zero]
  have htsum2_eq : ∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2 =
      ∑ x ∈ S3, neumannTentExt hN u x ^ 2 :=
    tsum_eq_sum fun x hx ↦ by rw [neumannTentExt_support hN u hx, zero_pow two_ne_zero]
  have hsum_fold_sq : (∑ x ∈ S3,
      u (foldIdx1D N hN (x 0), foldIdx1D N hN (x 1), foldIdx1D N hN (x 2)) ^ 2) =
      27 * ∑ p : Fin N × Fin N × Fin N, u p ^ 2 := by
    rw [hS3_img, Finset.sum_map, Finset.sum_product]
    simp_rw [Finset.sum_product, he3_eval]
    have h1 : ∀ a b : ℤ, ∑ c ∈ B,
        u (foldIdx1D N hN a, foldIdx1D N hN b, foldIdx1D N hN c) ^ 2 =
        3 * ∑ k : Fin N, u (foldIdx1D N hN a, foldIdx1D N hN b, k) ^ 2 := fun a b ↦
      sum_Ico_neg_to_two_mul_foldIdx1D hN (fun k ↦ u (foldIdx1D N hN a, foldIdx1D N hN b, k) ^ 2)
    simp_rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, ← Finset.mul_sum]
    have h2 : ∀ a : ℤ, ∑ b ∈ B, ∑ k : Fin N, u (foldIdx1D N hN a, foldIdx1D N hN b, k) ^ 2 =
        3 * ∑ j : Fin N, ∑ k : Fin N, u (foldIdx1D N hN a, j, k) ^ 2 := fun a ↦
      sum_Ico_neg_to_two_mul_foldIdx1D hN (fun j ↦ ∑ k : Fin N, u (foldIdx1D N hN a, j, k) ^ 2)
    simp_rw [h2, ← Finset.mul_sum]
    rw [sum_Ico_neg_to_two_mul_foldIdx1D hN
      (fun i ↦ ∑ j : Fin N, ∑ k : Fin N, u (i, j, k) ^ 2)]
    simp only [Fintype.sum_prod_type]
    ring
  have hl2_le : ∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2 ≤
      27 * ∑ p : Fin N × Fin N × Fin N, u p ^ 2 := by
    rw [htsum2_eq, ← hsum_fold_sq]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    dsimp [neumannTentExt]
    have hwt0 : 0 ≤ tentWeight1D N (x 0) := tentWeight1D_nonneg hN _
    have hwt1 : 0 ≤ tentWeight1D N (x 1) := tentWeight1D_nonneg hN _
    have hwt2 : 0 ≤ tentWeight1D N (x 2) := tentWeight1D_nonneg hN _
    have hwt_prod_le : (tentWeight1D N (x 0) * tentWeight1D N (x 1) * tentWeight1D N (x 2)) ^ 2 ≤
        1 := by
      have hle1 : tentWeight1D N (x 0) * tentWeight1D N (x 1) * tentWeight1D N (x 2) ≤ 1 :=
        mul_le_one_of_nonneg
          (mul_nonneg hwt0 hwt1)
          (mul_le_one_of_nonneg hwt0 (tentWeight1D_le_one hN _) hwt1 (tentWeight1D_le_one hN _))
          hwt2 (tentWeight1D_le_one hN _)
      nlinarith [mul_nonneg (mul_nonneg hwt0 hwt1) hwt2]
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hwt_prod_le
  let targetAxis : Fin 3 → ℝ := fun α ↦
    if α = 0 then ∑ p : Fin (N - 1) × Fin N × Fin N, (Matrix.neumannDiffX3D N N N *ᵥ u) p ^ 2
    else if α = 1 then ∑ p : Fin N × Fin (N - 1) × Fin N, (Matrix.neumannDiffY3D N N N *ᵥ u) p ^ 2
    else ∑ p : Fin N × Fin N × Fin (N - 1), (Matrix.neumannDiffZ3D N N N *ᵥ u) p ^ 2
  have haxis_le : ∀ α : Fin 3,
      Combinatorics.Grid.latticeAxisDiffL2Sq (neumannTentExt hN u) α ≤
        54 * (targetAxis α + (1 / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N × Fin N, u p ^ 2) := by
    intro α
    rw [Combinatorics.Grid.latticeAxisDiffL2Sq_def]
    have hsupp : ∀ x : Fin 3 → ℤ, x ∉ S3 →
        (neumannTentExt hN u (x + Combinatorics.Grid.intAxisPoint 3 α 1) -
          neumannTentExt hN u x) ^ 2 = 0 := by
      intro x hx
      have hx0 : neumannTentExt hN u x = 0 := neumannTentExt_support hN u hx
      have hx1 : neumannTentExt hN u (x + Combinatorics.Grid.intAxisPoint 3 α 1) = 0 := by
        by_cases hmem : x + Combinatorics.Grid.intAxisPoint 3 α 1 ∈ S3
        · have hxa : x α ∉ B := by
            intro hxa_in
            apply hx
            simp only [S3, Fintype.mem_piFinset] at hmem ⊢
            intro β
            by_cases hβα : β = α
            · exact hβα ▸ hxa_in
            · have hb := hmem β
              rw [Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply_of_ne 3 _ hβα, add_zero] at hb
              exact hb
          have hxm : (x + Combinatorics.Grid.intAxisPoint 3 α 1) α ∈ B := by
            simp only [S3, Fintype.mem_piFinset] at hmem
            exact hmem α
          rw [Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply_self] at hxm
          have hxa_eq : x α = -(N : ℤ) - 1 := by
            simp only [B, Finset.mem_Ico] at hxa hxm; omega
          have hwt_zero : tentWeight1D N ((x + Combinatorics.Grid.intAxisPoint 3 α 1) α) = 0 := by
            rw [Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply_self, hxa_eq,
              show -(N : ℤ) - 1 + 1 = -(N : ℤ) by ring]
            exact tentWeight1D_eq_zero_at_neg
          dsimp only [Pi.add_apply] at hwt_zero
          dsimp [neumannTentExt]
          rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl <;>
            · rw [hwt_zero]; ring
        · exact neumannTentExt_support hN u hmem
      rw [hx0, hx1, sub_zero, zero_pow two_ne_zero]
    rw [tsum_eq_sum hsupp]
    have hpt : ∀ x ∈ S3,
        (neumannTentExt hN u (x + Combinatorics.Grid.intAxisPoint 3 α 1) -
          neumannTentExt hN u x) ^ 2 ≤
        2 * (if (x α) + 1 < 2 * (N : ℤ) then
          (u (foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 0),
              foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 1),
              foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 2)) -
           u (foldIdx1D N hN (x 0), foldIdx1D N hN (x 1), foldIdx1D N hN (x 2))) ^ 2 else 0) +
        2 * (1 / (N : ℝ) ^ 2) *
          u (foldIdx1D N hN (x 0), foldIdx1D N hN (x 1), foldIdx1D N hN (x 2)) ^ 2 := by
      intro x hx
      let f1 : Fin N × Fin N × Fin N :=
        (foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 0),
         foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 1),
         foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 2))
      let f0 : Fin N × Fin N × Fin N :=
        (foldIdx1D N hN (x 0), foldIdx1D N hN (x 1), foldIdx1D N hN (x 2))
      let χ0 := tentWeight1D N (x 0) * tentWeight1D N (x 1) * tentWeight1D N (x 2)
      let χ1 := tentWeight1D N ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 0) *
        tentWeight1D N ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 1) *
        tentWeight1D N ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 2)
      have hχ1_nonneg : 0 ≤ χ1 :=
        mul_nonneg (mul_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_nonneg hN _))
          (tentWeight1D_nonneg hN _)
      have hχ1_le : χ1 ≤ 1 :=
        mul_le_one_of_nonneg
          (mul_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_nonneg hN _))
          (mul_le_one_of_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
            (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _))
          (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
      have hχ_diff : |χ1 - χ0| ≤ 1 / (N : ℝ) := by
        fin_cases α
        · have heq : χ1 - χ0 = (tentWeight1D N (x 0 + 1) - tentWeight1D N (x 0)) *
              (tentWeight1D N (x 1) * tentWeight1D N (x 2)) := by
            simp [χ1, χ0, Combinatorics.Grid.intAxisPoint_apply]; ring
          rw [heq, abs_mul]
          have h12 : |tentWeight1D N (x 1) * tentWeight1D N (x 2)| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_nonneg hN _))]
            exact mul_le_one_of_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
              (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
          exact (mul_le_mul_of_nonneg_right (abs_tentWeight1D_diff_le hN (x 0))
            (abs_nonneg _)).trans (mul_le_of_le_one_right (by positivity) h12)
        · have heq : χ1 - χ0 = (tentWeight1D N (x 1 + 1) - tentWeight1D N (x 1)) *
              (tentWeight1D N (x 0) * tentWeight1D N (x 2)) := by
            simp [χ1, χ0, Combinatorics.Grid.intAxisPoint_apply]; ring
          rw [heq, abs_mul]
          have h02 : |tentWeight1D N (x 0) * tentWeight1D N (x 2)| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_nonneg hN _))]
            exact mul_le_one_of_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
              (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
          exact (mul_le_mul_of_nonneg_right (abs_tentWeight1D_diff_le hN (x 1))
            (abs_nonneg _)).trans (mul_le_of_le_one_right (by positivity) h02)
        · have heq : χ1 - χ0 = (tentWeight1D N (x 2 + 1) - tentWeight1D N (x 2)) *
              (tentWeight1D N (x 0) * tentWeight1D N (x 1)) := by
            simp [χ1, χ0, Combinatorics.Grid.intAxisPoint_apply]; ring
          rw [heq, abs_mul]
          have h01 : |tentWeight1D N (x 0) * tentWeight1D N (x 1)| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_nonneg hN _))]
            exact mul_le_one_of_nonneg (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
              (tentWeight1D_nonneg hN _) (tentWeight1D_le_one hN _)
          exact (mul_le_mul_of_nonneg_right (abs_tentWeight1D_diff_le hN (x 2))
            (abs_nonneg _)).trans (mul_le_of_le_one_right (by positivity) h01)
      have hterm1 : (χ1 * (u f1 - u f0)) ^ 2 ≤
          if (x α) + 1 < 2 * (N : ℤ) then (u f1 - u f0) ^ 2 else 0 := by
        by_cases hlt : (x α) + 1 < 2 * (N : ℤ)
        · rw [ite_eq_left hlt, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
        · have hxα : x α = 2 * (N : ℤ) - 1 := by
            simp only [S3, Fintype.mem_piFinset, B, Finset.mem_Ico] at hx
            have := hx α; omega
          have hwt_zero : tentWeight1D N ((x + Combinatorics.Grid.intAxisPoint 3 α 1) α) = 0 := by
            rw [Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply_self, hxα,
              show 2 * (N : ℤ) - 1 + 1 = 2 * (N : ℤ) by ring]
            exact tentWeight1D_eq_zero_at_two_mul
          dsimp only [Pi.add_apply] at hwt_zero
          have hχ1_zero : χ1 = 0 := by
            dsimp [χ1]
            rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl <;>
              · rw [hwt_zero]; ring
          rw [ite_eq_right hlt, hχ1_zero, zero_mul, zero_pow two_ne_zero]
      have hterm2 : ((χ1 - χ0) * u f0) ^ 2 ≤ (1 / (N : ℝ) ^ 2) * u f0 ^ 2 := by
        rw [mul_pow, ← sq_abs (χ1 - χ0)]
        have hsq : |χ1 - χ0| ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
          simpa [one_div, inv_pow] using
            pow_le_pow_left₀ (abs_nonneg _) hχ_diff 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hdiff_id : neumannTentExt hN u (x + Combinatorics.Grid.intAxisPoint 3 α 1) -
          neumannTentExt hN u x = χ1 * (u f1 - u f0) + (χ1 - χ0) * u f0 := by
        dsimp [neumannTentExt, χ1, χ0, f1, f0]; ring
      rw [hdiff_id]
      calc (χ1 * (u f1 - u f0) + (χ1 - χ0) * u f0) ^ 2
          ≤ 2 * (χ1 * (u f1 - u f0)) ^ 2 + 2 * ((χ1 - χ0) * u f0) ^ 2 := by
            nlinarith [sq_nonneg (χ1 * (u f1 - u f0) - (χ1 - χ0) * u f0)]
        _ ≤ 2 * (if (x α) + 1 < 2 * (N : ℤ) then (u f1 - u f0) ^ 2 else 0) +
              2 * (1 / (N : ℝ) ^ 2) * u f0 ^ 2 := by
            linarith
    have hsum_bd := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_fold_sq] at hsum_bd
    have hdiff_sum : (∑ x ∈ S3, if (x α) + 1 < 2 * (N : ℤ) then
        (u (foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 0),
            foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 1),
            foldIdx1D N hN ((x + Combinatorics.Grid.intAxisPoint 3 α 1) 2)) -
         u (foldIdx1D N hN (x 0), foldIdx1D N hN (x 1), foldIdx1D N hN (x 2))) ^ 2 else 0) =
        27 * targetAxis α := by
      rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1 ∨ α = 2) with rfl | rfl | rfl
      · dsimp only [targetAxis]; rw [ite_eq_left rfl]
        rw [hS3_img, Finset.sum_map, Finset.sum_product]
        simp_rw [Finset.sum_product, he3_eval]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
          Combinatorics.Grid.intAxisPoint_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero]
        rw [Finset.sum_comm]
        have hsum_a : ∀ b c : ℤ, ∑ a ∈ B, (if a + 1 < 2 * (N : ℤ) then
            (u (foldIdx1D N hN (a + 1), foldIdx1D N hN b, foldIdx1D N hN c) -
             u (foldIdx1D N hN a, foldIdx1D N hN b, foldIdx1D N hN c)) ^ 2 else 0) =
            3 * ∑ r : Fin (N - 1),
              (u (⟨r.val + 1, by omega⟩, foldIdx1D N hN b, foldIdx1D N hN c) -
               u (⟨r.val, by omega⟩, foldIdx1D N hN b, foldIdx1D N hN c)) ^ 2 := fun b c ↦
          sum_Ico_neg_to_two_mul_foldIdx1D_diff_sq hN
            (fun i ↦ u (i, foldIdx1D N hN b, foldIdx1D N hN c))
        have hswap1 : (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, if x + 1 < 2 * (N : ℤ) then
            (u (foldIdx1D N hN (x + 1), foldIdx1D N hN y, foldIdx1D N hN z) -
             u (foldIdx1D N hN x, foldIdx1D N hN y, foldIdx1D N hN z)) ^ 2 else 0) =
            ∑ y ∈ B, ∑ z ∈ B, ∑ x ∈ B, if x + 1 < 2 * (N : ℤ) then
              (u (foldIdx1D N hN (x + 1), foldIdx1D N hN y, foldIdx1D N hN z) -
               u (foldIdx1D N hN x, foldIdx1D N hN y, foldIdx1D N hN z)) ^ 2 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
        rw [← Finset.sum_comm, hswap1]
        simp_rw [hsum_a, ← Finset.mul_sum]
        have hsum_c : ∀ b : ℤ, ∑ c ∈ B, ∑ r : Fin (N - 1),
            (u (⟨r.val + 1, by omega⟩, foldIdx1D N hN b, foldIdx1D N hN c) -
             u (⟨r.val, by omega⟩, foldIdx1D N hN b, foldIdx1D N hN c)) ^ 2 =
            3 * ∑ k : Fin N, ∑ r : Fin (N - 1),
              (u (⟨r.val + 1, by omega⟩, foldIdx1D N hN b, k) -
               u (⟨r.val, by omega⟩, foldIdx1D N hN b, k)) ^ 2 := fun b ↦
          sum_Ico_neg_to_two_mul_foldIdx1D hN
            (fun k ↦ ∑ r : Fin (N - 1), (u (⟨r.val + 1, by omega⟩, foldIdx1D N hN b, k) -
              u (⟨r.val, by omega⟩, foldIdx1D N hN b, k)) ^ 2)
        simp_rw [hsum_c, ← Finset.mul_sum]
        rw [sum_Ico_neg_to_two_mul_foldIdx1D hN
          (fun j ↦ ∑ k : Fin N, ∑ r : Fin (N - 1),
            (u (⟨r.val + 1, by omega⟩, j, k) - u (⟨r.val, by omega⟩, j, k)) ^ 2)]
        simp only [Fintype.sum_prod_type]
        have hfin_eq : (∑ j : Fin N, ∑ k : Fin N, ∑ r : Fin (N - 1),
            (u (⟨r.val + 1, by omega⟩, j, k) - u (⟨r.val, by omega⟩, j, k)) ^ 2) =
            ∑ r : Fin (N - 1), ∑ j : Fin N, ∑ k : Fin N,
              (Matrix.neumannDiffX3D N N N *ᵥ u) (r, j, k) ^ 2 := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))
            (t := (Finset.univ : Finset (Fin (N - 1))))]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.neumannDiffX3D_mulVec]
        rw [hfin_eq]; ring
      · dsimp only [targetAxis]; rw [ite_eq_right (by decide), ite_eq_left rfl]
        rw [hS3_img, Finset.sum_map, Finset.sum_product]
        simp_rw [Finset.sum_product, he3_eval]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
          Combinatorics.Grid.intAxisPoint_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
        have hsum_b : ∀ a c : ℤ, ∑ b ∈ B, (if b + 1 < 2 * (N : ℤ) then
            (u (foldIdx1D N hN a, foldIdx1D N hN (b + 1), foldIdx1D N hN c) -
             u (foldIdx1D N hN a, foldIdx1D N hN b, foldIdx1D N hN c)) ^ 2 else 0) =
            3 * ∑ r : Fin (N - 1),
              (u (foldIdx1D N hN a, ⟨r.val + 1, by omega⟩, foldIdx1D N hN c) -
               u (foldIdx1D N hN a, ⟨r.val, by omega⟩, foldIdx1D N hN c)) ^ 2 := fun a c ↦
          sum_Ico_neg_to_two_mul_foldIdx1D_diff_sq hN
            (fun j ↦ u (foldIdx1D N hN a, j, foldIdx1D N hN c))
        have hswap : ∀ a : ℤ, (∑ b ∈ B, ∑ c ∈ B, if b + 1 < 2 * (N : ℤ) then
            (u (foldIdx1D N hN a, foldIdx1D N hN (b + 1), foldIdx1D N hN c) -
             u (foldIdx1D N hN a, foldIdx1D N hN b, foldIdx1D N hN c)) ^ 2 else 0) =
            ∑ c ∈ B, ∑ b ∈ B, if b + 1 < 2 * (N : ℤ) then
              (u (foldIdx1D N hN a, foldIdx1D N hN (b + 1), foldIdx1D N hN c) -
               u (foldIdx1D N hN a, foldIdx1D N hN b, foldIdx1D N hN c)) ^ 2 else 0 :=
          fun _ ↦ Finset.sum_comm
        simp_rw [hswap, hsum_b, ← Finset.mul_sum]
        have hsum_c : ∀ a : ℤ, ∑ c ∈ B, ∑ r : Fin (N - 1),
            (u (foldIdx1D N hN a, ⟨r.val + 1, by omega⟩, foldIdx1D N hN c) -
             u (foldIdx1D N hN a, ⟨r.val, by omega⟩, foldIdx1D N hN c)) ^ 2 =
            3 * ∑ k : Fin N, ∑ r : Fin (N - 1),
              (u (foldIdx1D N hN a, ⟨r.val + 1, by omega⟩, k) -
               u (foldIdx1D N hN a, ⟨r.val, by omega⟩, k)) ^ 2 := fun a ↦
          sum_Ico_neg_to_two_mul_foldIdx1D hN
            (fun k ↦ ∑ r : Fin (N - 1), (u (foldIdx1D N hN a, ⟨r.val + 1, by omega⟩, k) -
              u (foldIdx1D N hN a, ⟨r.val, by omega⟩, k)) ^ 2)
        simp_rw [hsum_c, ← Finset.mul_sum]
        rw [sum_Ico_neg_to_two_mul_foldIdx1D hN
          (fun i ↦ ∑ k : Fin N, ∑ r : Fin (N - 1),
            (u (i, ⟨r.val + 1, by omega⟩, k) - u (i, ⟨r.val, by omega⟩, k)) ^ 2)]
        simp only [Fintype.sum_prod_type]
        have hfin_eq : (∑ i : Fin N, ∑ k : Fin N, ∑ r : Fin (N - 1),
            (u (i, ⟨r.val + 1, by omega⟩, k) - u (i, ⟨r.val, by omega⟩, k)) ^ 2) =
            ∑ i : Fin N, ∑ r : Fin (N - 1), ∑ k : Fin N,
              (Matrix.neumannDiffY3D N N N *ᵥ u) (i, r, k) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.neumannDiffY3D_mulVec]
        rw [hfin_eq]; ring
      · dsimp only [targetAxis]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
        rw [hS3_img, Finset.sum_map, Finset.sum_product]
        simp_rw [Finset.sum_product, he3_eval]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply,
          Combinatorics.Grid.intAxisPoint_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
        have hsum_c : ∀ a b : ℤ, ∑ c ∈ B, (if c + 1 < 2 * (N : ℤ) then
            (u (foldIdx1D N hN a, foldIdx1D N hN b, foldIdx1D N hN (c + 1)) -
             u (foldIdx1D N hN a, foldIdx1D N hN b, foldIdx1D N hN c)) ^ 2 else 0) =
            3 * ∑ r : Fin (N - 1),
              (u (foldIdx1D N hN a, foldIdx1D N hN b, ⟨r.val + 1, by omega⟩) -
               u (foldIdx1D N hN a, foldIdx1D N hN b, ⟨r.val, by omega⟩)) ^ 2 := fun a b ↦
          sum_Ico_neg_to_two_mul_foldIdx1D_diff_sq hN
            (fun k ↦ u (foldIdx1D N hN a, foldIdx1D N hN b, k))
        simp_rw [hsum_c, ← Finset.mul_sum]
        have hsum_b : ∀ a : ℤ, ∑ b ∈ B, ∑ r : Fin (N - 1),
            (u (foldIdx1D N hN a, foldIdx1D N hN b, ⟨r.val + 1, by omega⟩) -
             u (foldIdx1D N hN a, foldIdx1D N hN b, ⟨r.val, by omega⟩)) ^ 2 =
            3 * ∑ j : Fin N, ∑ r : Fin (N - 1),
              (u (foldIdx1D N hN a, j, ⟨r.val + 1, by omega⟩) -
               u (foldIdx1D N hN a, j, ⟨r.val, by omega⟩)) ^ 2 := fun a ↦
          sum_Ico_neg_to_two_mul_foldIdx1D hN
            (fun j ↦ ∑ r : Fin (N - 1), (u (foldIdx1D N hN a, j, ⟨r.val + 1, by omega⟩) -
              u (foldIdx1D N hN a, j, ⟨r.val, by omega⟩)) ^ 2)
        simp_rw [hsum_b, ← Finset.mul_sum]
        rw [sum_Ico_neg_to_two_mul_foldIdx1D hN
          (fun i ↦ ∑ j : Fin N, ∑ r : Fin (N - 1),
            (u (i, j, ⟨r.val + 1, by omega⟩) - u (i, j, ⟨r.val, by omega⟩)) ^ 2)]
        simp only [Fintype.sum_prod_type]
        have hfin_eq : (∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin (N - 1),
            (u (i, j, ⟨r.val + 1, by omega⟩) - u (i, j, ⟨r.val, by omega⟩)) ^ 2) =
            ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin (N - 1),
              (Matrix.neumannDiffZ3D N N N *ᵥ u) (i, j, r) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.neumannDiffZ3D_mulVec]
        rw [hfin_eq]; ring
    rw [hdiff_sum] at hsum_bd
    linarith
  refine ⟨hsum2, hl2_le, ?_⟩
  rw [Fin.sum_univ_three]
  have ha0 := haxis_le 0; have ha1 := haxis_le 1; have ha2 := haxis_le 2
  have hx0 : 0 ≤ ∑ p : Fin (N - 1) × Fin N × Fin N,
      (Matrix.neumannDiffX3D N N N *ᵥ u) p ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy0 : 0 ≤ ∑ p : Fin N × Fin (N - 1) × Fin N,
      (Matrix.neumannDiffY3D N N N *ᵥ u) p ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz0 : 0 ≤ ∑ p : Fin N × Fin N × Fin (N - 1),
      (Matrix.neumannDiffZ3D N N N *ᵥ u) p ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  dsimp only [targetAxis] at ha0 ha1 ha2; simp at ha0 ha1 ha2; rw [one_div]; linarith

/-- **3D discrete Neumann $\ell^\infty$ inverse-Sobolev inequality**:
for `0 < N` and `0 < LΩ`, with `h = LΩ / N`,
`‖u‖_∞ ≤ 18 * h^{-1/2} * (LΩ^{-1} ‖u‖_2 + ‖∇_h u‖_2)`. -/
theorem gridLinftyNorm_le_box_h1_inverse (N : ℕ) (hN : 0 < N) {LΩ : ℝ} (hLΩ : 0 < LΩ)
    (u : Fin N × Fin N × Fin N → ℝ) :
    let h : ℝ := LΩ / (N : ℝ)
    gridLinftyNorm u ≤
      18 * h ^ (-1 / 2 : ℝ) * ((1 / LΩ) * boxCellL2Norm3D N h u + boxGradL2Norm3D N h u) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos hLΩ hN_pos
  have hh_nz : h ≠ 0 := hh_pos.ne'
  obtain ⟨hsum2, _, hdir_le⟩ := neumannTentExt_bounds hN u
  have hsob := Combinatorics.Grid.tsum_pow_six_le_dirichlet_cube_isotropic hsum2
  set E_sum :=
    (∑ p : Fin (N - 1) × Fin N × Fin N, (Matrix.neumannDiffX3D N N N *ᵥ u) p ^ 2 +
      ∑ p : Fin N × Fin (N - 1) × Fin N, (Matrix.neumannDiffY3D N N N *ᵥ u) p ^ 2 +
      ∑ p : Fin N × Fin N × Fin (N - 1), (Matrix.neumannDiffZ3D N N N *ᵥ u) p ^ 2) +
    (1 / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N × Fin N, u p ^ 2
  have hE_eq : E_sum =
      (1 / h) * (boxGradNormSq3D N h u + (1 / LΩ ^ 2) * boxCellNormSq3D N h u) := by
    rw [boxGradNormSq3D_apply, Matrix.dotProduct_neumannLaplacian3D_mulVec, boxCellNormSq3D_apply]
    have hN_h : (1 / (N : ℝ) ^ 2) = h ^ 2 / LΩ ^ 2 := by dsimp [h]; field_simp
    dsimp only [E_sum]
    rw [hN_h]
    field_simp [hh_nz, hLΩ.ne']
  have hE_nn : 0 ≤ E_sum := by
    rw [hE_eq]
    exact mul_nonneg (one_div_nonneg.mpr hh_pos.le)
      (add_nonneg (boxGradNormSq3D_nonneg N hh_pos.le u)
        (mul_nonneg (by positivity) (boxCellNormSq3D_nonneg N hh_pos.le u)))
  have h6_sum : Summable fun x : Fin 3 → ℤ ↦ neumannTentExt hN u x ^ 6 :=
    Combinatorics.Grid.summable_pow_six_of_summable_sq hsum2
  have hRHS_nn : 0 ≤ 18 * h ^ (-1 / 2 : ℝ) *
      ((1 / LΩ) * boxCellL2Norm3D N h u + boxGradL2Norm3D N h u) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hh_pos.le _))
      (add_nonneg (mul_nonneg (by positivity) (boxCellL2Norm3D_nonneg N h u))
        (boxGradL2Norm3D_nonneg N h u))
  rw [gridLinftyNorm_le_iff hRHS_nn]
  intro p
  have hsingle : u p ^ 6 ≤ ∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 6 := by
    rw [← neumannTentExt_embed hN u p]
    exact h6_sum.le_tsum ![(p.1.val : ℤ), (p.2.1.val : ℤ), (p.2.2.val : ℤ)] fun _ _ ↦ by positivity
  have hpow6 : u p ^ 6 ≤ (18 * Real.sqrt E_sum) ^ 6 := by
    calc u p ^ 6 ≤ (64 / 27 : ℝ) * (∑ i : Fin 3,
          Combinatorics.Grid.latticeAxisDiffL2Sq (neumannTentExt hN u) i) ^ 3 :=
          hsingle.trans hsob
      _ ≤ (64 / 27 : ℝ) * (162 * E_sum) ^ 3 := by
          have hsum_nn : 0 ≤ ∑ i : Fin 3,
              Combinatorics.Grid.latticeAxisDiffL2Sq (neumannTentExt hN u) i :=
            Finset.sum_nonneg fun i _ ↦ Combinatorics.Grid.latticeAxisDiffL2Sq_nonneg _ i
          gcongr
      _ = (64 / 27 * 162 ^ 3 : ℝ) * E_sum ^ 3 := by ring
      _ ≤ (18 ^ 6 : ℝ) * (Real.sqrt E_sum ^ 2) ^ 3 := by
          rw [Real.sq_sqrt hE_nn]
          exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hE_nn 3)
      _ = (18 * Real.sqrt E_sum) ^ 6 := by ring
  have habs : |u p| ≤ 18 * Real.sqrt E_sum := by
    have h6abs : |u p| ^ 6 ≤ (18 * Real.sqrt E_sum) ^ 6 := by
      simpa only [show |u p| ^ 6 = ((|u p| ^ 2) ^ 3) by ring, sq_abs] using
        show ((u p ^ 2) ^ 3) ≤ (18 * Real.sqrt E_sum) ^ 6 by
          linarith [show (u p ^ 2) ^ 3 = u p ^ 6 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) h6abs
  have hsqrt_E : Real.sqrt E_sum ≤
      h ^ (-1 / 2 : ℝ) * ((1 / LΩ) * boxCellL2Norm3D N h u + boxGradL2Norm3D N h u) := by
    rw [hE_eq, Real.sqrt_mul (one_div_nonneg.mpr hh_pos.le)]
    have h1h : Real.sqrt (1 / h) = h ^ (-1 / 2 : ℝ) := by
      rw [one_div, Real.sqrt_eq_rpow, Real.inv_rpow hh_pos.le,
        ← Real.rpow_neg hh_pos.le, show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
    have hsub : Real.sqrt (boxGradNormSq3D N h u + (1 / LΩ ^ 2) * boxCellNormSq3D N h u) ≤
        (1 / LΩ) * boxCellL2Norm3D N h u + boxGradL2Norm3D N h u := by
      have hsq_rhs : 0 ≤ (1 / LΩ) * boxCellL2Norm3D N h u + boxGradL2Norm3D N h u :=
        add_nonneg (mul_nonneg (by positivity) (boxCellL2Norm3D_nonneg N h u))
          (boxGradL2Norm3D_nonneg N h u)
      refine Real.sqrt_le_iff.mpr ⟨hsq_rhs, ?_⟩
      rw [add_sq, mul_pow, div_pow, one_pow, boxCellL2Norm3D_sq N hh_pos.le,
        boxGradL2Norm3D_apply, Real.sq_sqrt (boxGradNormSq3D_nonneg N hh_pos.le u)]
      have hcross : 0 ≤ 2 * ((1 / LΩ) * boxCellL2Norm3D N h u) *
          Real.sqrt (boxGradNormSq3D N h u) :=
        mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (by positivity) (boxCellL2Norm3D_nonneg N h u))) (Real.sqrt_nonneg _)
      linarith
    rw [h1h]
    exact mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hh_pos.le _)
  exact habs.trans (by linarith [mul_le_mul_of_nonneg_left hsqrt_E (by norm_num : (0 : ℝ) ≤ 18)])

/-- **3D discrete Neumann $\ell^4$ Sobolev inequality**:
for `0 < N` and `0 < LΩ`, with `h = LΩ / N`,
`‖u‖_4 ≤ 16 * ‖u‖_2^{1/4} * (LΩ^{-2} ‖u‖_2^2 + ‖∇_h u‖_2^2)^{3/8}`. -/
theorem boxCellL4Norm3D_le_sobolev (N : ℕ) (hN : 0 < N) {LΩ : ℝ} (hLΩ : 0 < LΩ)
    (u : Fin N × Fin N × Fin N → ℝ) :
    let h : ℝ := LΩ / (N : ℝ)
    boxCellL4Norm3D N h u ≤
      16 * boxCellL2Norm3D N h u ^ (1 / 4 : ℝ) *
        ((1 / LΩ ^ 2) * boxCellNormSq3D N h u + boxGradNormSq3D N h u) ^ (3 / 8 : ℝ) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos hLΩ hN_pos
  have hh_nz : h ≠ 0 := hh_pos.ne'
  obtain ⟨hsum2, hl2_le, hdir_le⟩ := neumannTentExt_bounds hN u
  have hint := Combinatorics.Grid.tsum_abs_rpow_le_interpolation hsum2 (p := 4)
    (by norm_num) (by norm_num)
  have hsob := Combinatorics.Grid.tsum_pow_six_le_dirichlet_cube_isotropic hsum2
  set E_sum :=
    (∑ p : Fin (N - 1) × Fin N × Fin N, (Matrix.neumannDiffX3D N N N *ᵥ u) p ^ 2 +
      ∑ p : Fin N × Fin (N - 1) × Fin N, (Matrix.neumannDiffY3D N N N *ᵥ u) p ^ 2 +
      ∑ p : Fin N × Fin N × Fin (N - 1), (Matrix.neumannDiffZ3D N N N *ᵥ u) p ^ 2) +
    (1 / (N : ℝ) ^ 2) * ∑ p : Fin N × Fin N × Fin N, u p ^ 2
  have hE_eq : E_sum =
      (1 / h) * ((1 / LΩ ^ 2) * boxCellNormSq3D N h u + boxGradNormSq3D N h u) := by
    rw [boxGradNormSq3D_apply, Matrix.dotProduct_neumannLaplacian3D_mulVec, boxCellNormSq3D_apply]
    have hN_h : (1 / (N : ℝ) ^ 2) = h ^ 2 / LΩ ^ 2 := by dsimp [h]; field_simp
    dsimp only [E_sum]
    rw [hN_h]
    field_simp [hh_nz, hLΩ.ne']
    ring
  have hE_nn : 0 ≤ E_sum := by
    rw [hE_eq]
    exact mul_nonneg (one_div_nonneg.mpr hh_pos.le)
      (add_nonneg (mul_nonneg (by positivity) (boxCellNormSq3D_nonneg N hh_pos.le u))
        (boxGradNormSq3D_nonneg N hh_pos.le u))
  have hsum4 : Summable fun x : Fin 3 → ℤ ↦ |neumannTentExt hN u x| ^ (4 : ℝ) :=
    Combinatorics.Grid.summable_abs_rpow_of_summable_sq hsum2 (by norm_num) (by norm_num)
  have hfin_le_tsum : (∑ p : Fin N × Fin N × Fin N, u p ^ 4) ≤
      ∑' x : Fin 3 → ℤ, |neumannTentExt hN u x| ^ (4 : ℝ) := by
    let emb : (Fin N × Fin N × Fin N) ↪ (Fin 3 → ℤ) :=
      { toFun := fun p ↦ ![(p.1.val : ℤ), (p.2.1.val : ℤ), (p.2.2.val : ℤ)]
        inj' := fun a b hab ↦ by
          have h0 : a.1.val = b.1.val := by
            have := congrFun hab 0
            change (a.1.val : ℤ) = (b.1.val : ℤ) at this; omega
          have h1 : a.2.1.val = b.2.1.val := by
            have := congrFun hab 1
            change (a.2.1.val : ℤ) = (b.2.1.val : ℤ) at this; omega
          have h2 : a.2.2.val = b.2.2.val := by
            have := congrFun hab 2
            change (a.2.2.val : ℤ) = (b.2.2.val : ℤ) at this; omega
          ext <;> assumption }
    have hsum_emb : (∑ p : Fin N × Fin N × Fin N, u p ^ 4) =
        ∑ p : Fin N × Fin N × Fin N, |neumannTentExt hN u (emb p)| ^ (4 : ℝ) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change u p ^ 4 = |neumannTentExt hN u ![(p.1.val : ℤ), (p.2.1.val : ℤ), (p.2.2.val : ℤ)]| ^
          (4 : ℝ)
      rw [neumannTentExt_embed, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show |u p| ^ 4 = (|u p| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hmap : (∑ p : Fin N × Fin N × Fin N, |neumannTentExt hN u (emb p)| ^ (4 : ℝ)) =
        ∑ x ∈ Finset.univ.map emb, |neumannTentExt hN u x| ^ (4 : ℝ) :=
      (Finset.sum_map Finset.univ emb
        (fun x : Fin 3 → ℤ ↦ |neumannTentExt hN u x| ^ (4 : ℝ))).symm
    rw [hsum_emb, hmap]
    exact hsum4.sum_le_tsum _ fun _ _ ↦ by positivity
  have h6_bd : ∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 6 ≤
      (64 / 27 * 162 ^ 3 : ℝ) * E_sum ^ 3 := by
    have hsum_nn : 0 ≤ ∑ i : Fin 3,
        Combinatorics.Grid.latticeAxisDiffL2Sq (neumannTentExt hN u) i :=
      Finset.sum_nonneg fun i _ ↦ Combinatorics.Grid.latticeAxisDiffL2Sq_nonneg _ i
    calc ∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 6
        ≤ (64 / 27 : ℝ) * (∑ i : Fin 3,
            Combinatorics.Grid.latticeAxisDiffL2Sq (neumannTentExt hN u) i) ^ 3 := hsob
      _ ≤ (64 / 27 : ℝ) * (162 * E_sum) ^ 3 := by gcongr
      _ = (64 / 27 * 162 ^ 3 : ℝ) * E_sum ^ 3 := by ring
  have h2_nn : 0 ≤ ∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have h6_nn : 0 ≤ ∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 6 := tsum_nonneg fun _ ↦ by positivity
  have hL2_sqrt : (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2) ^ ((6 - (4 : ℝ)) / 4) ≤
      Real.sqrt 27 * (∑ p : Fin N × Fin N × Fin N, u p ^ 2) ^ (1 / 2 : ℝ) := by
    rw [show (6 - (4 : ℝ)) / 4 = 1 / 2 by norm_num]
    calc (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2) ^ (1 / 2 : ℝ)
        ≤ (27 * ∑ p : Fin N × Fin N × Fin N, u p ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow h2_nn hl2_le (by norm_num)
      _ = Real.sqrt 27 * (∑ p : Fin N × Fin N × Fin N, u p ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
  have hL2_part : (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2) ^ ((6 - (4 : ℝ)) / 4) ≤
      Real.sqrt 27 * h ^ (-3 / 2 : ℝ) * boxCellL2Norm3D N h u := by
    have hL2_sum :
        (∑ p : Fin N × Fin N × Fin N, u p ^ 2) = h ^ (-3 : ℝ) * boxCellNormSq3D N h u := by
      rw [boxCellNormSq3D_apply, ← Real.rpow_natCast h 3, ← mul_assoc, ← Real.rpow_add hh_pos]
      simp
    have hrhs : (∑ p : Fin N × Fin N × Fin N, u p ^ 2) ^ (1 / 2 : ℝ) =
        h ^ (-3 / 2 : ℝ) * boxCellL2Norm3D N h u := by
      rw [hL2_sum, Real.mul_rpow (Real.rpow_nonneg hh_pos.le _)
          (boxCellNormSq3D_nonneg N hh_pos.le u),
        ← Real.rpow_mul hh_pos.le, show (-3 : ℝ) * (1 / 2 : ℝ) = -3 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, ← boxCellL2Norm3D_apply]
    calc (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2) ^ ((6 - (4 : ℝ)) / 4)
        ≤ Real.sqrt 27 * (∑ p : Fin N × Fin N × Fin N, u p ^ 2) ^ (1 / 2 : ℝ) := hL2_sqrt
      _ = Real.sqrt 27 * h ^ (-3 / 2 : ℝ) * boxCellL2Norm3D N h u := by rw [hrhs]; ring
  have hL6_part : (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 6) ^ (((4 : ℝ) - 2) / 4) ≤
      Real.sqrt (64 / 27 * 162 ^ 3 : ℝ) * E_sum ^ (3 / 2 : ℝ) := by
    rw [show ((4 : ℝ) - 2) / 4 = 1 / 2 by norm_num]
    calc (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 6) ^ (1 / 2 : ℝ)
        ≤ ((64 / 27 * 162 ^ 3 : ℝ) * E_sum ^ 3) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow h6_nn h6_bd (by norm_num)
      _ = Real.sqrt (64 / 27 * 162 ^ 3 : ℝ) * E_sum ^ (3 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (pow_nonneg hE_nn 3), ← Real.sqrt_eq_rpow,
            ← Real.rpow_natCast E_sum 3, ← Real.rpow_mul hE_nn,
            show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num]
  have hconst_le : Real.sqrt 27 * Real.sqrt (64 / 27 * 162 ^ 3 : ℝ) ≤ 16 ^ 4 := by
    rw [← Real.sqrt_mul (by norm_num),
      show (27 : ℝ) * (64 / 27 * 162 ^ 3) = 64 * 162 ^ 3 by norm_num]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  set K := (1 / LΩ ^ 2) * boxCellNormSq3D N h u + boxGradNormSq3D N h u
  have hK_nn : 0 ≤ K :=
    add_nonneg (mul_nonneg (by positivity) (boxCellNormSq3D_nonneg N hh_pos.le u))
      (boxGradNormSq3D_nonneg N hh_pos.le u)
  have hE_rpow : E_sum ^ (3 / 2 : ℝ) = h ^ (-3 / 2 : ℝ) * K ^ (3 / 2 : ℝ) := by
    rw [hE_eq, one_div, Real.mul_rpow (inv_nonneg.mpr hh_pos.le) hK_nn,
      Real.inv_rpow hh_pos.le, ← Real.rpow_neg hh_pos.le,
      show -(3 / 2 : ℝ) = -3 / 2 by norm_num]
  have hpow4 : boxCellL4Pow3D N h u ≤ 16 ^ 4 * boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ) := by
    have hmul_sum := mul_le_mul hL2_part hL6_part
      (Real.rpow_nonneg h6_nn _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh_pos.le _))
        (boxCellL2Norm3D_nonneg N h u))
    have h4_le : (∑ p : Fin N × Fin N × Fin N, u p ^ 4) ≤
        (Real.sqrt 27 * Real.sqrt (64 / 27 * 162 ^ 3 : ℝ)) *
          h ^ (-3 : ℝ) * boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ) := by
      have hh_comb : h ^ (-3 / 2 : ℝ) * h ^ (-3 / 2 : ℝ) = h ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hh_pos]; norm_num
      calc (∑ p : Fin N × Fin N × Fin N, u p ^ 4)
          ≤ ∑' x : Fin 3 → ℤ, |neumannTentExt hN u x| ^ (4 : ℝ) := hfin_le_tsum
        _ ≤ (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 2) ^ ((6 - (4 : ℝ)) / 4) *
              (∑' x : Fin 3 → ℤ, neumannTentExt hN u x ^ 6) ^ (((4 : ℝ) - 2) / 4) := hint
        _ ≤ (Real.sqrt 27 * h ^ (-3 / 2 : ℝ) * boxCellL2Norm3D N h u) *
              (Real.sqrt (64 / 27 * 162 ^ 3 : ℝ) * E_sum ^ (3 / 2 : ℝ)) := hmul_sum
        _ = (Real.sqrt 27 * Real.sqrt (64 / 27 * 162 ^ 3 : ℝ)) *
              (h ^ (-3 / 2 : ℝ) * h ^ (-3 / 2 : ℝ)) *
              boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ) := by rw [hE_rpow]; ring
        _ = (Real.sqrt 27 * Real.sqrt (64 / 27 * 162 ^ 3 : ℝ)) *
              h ^ (-3 : ℝ) * boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ) := by rw [hh_comb]
    rw [boxCellL4Pow3D_apply]
    have h3_cancel : h ^ 3 * h ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_natCast h 3, ← Real.rpow_add hh_pos]; simp
    calc h ^ 3 * ∑ p : Fin N × Fin N × Fin N, u p ^ 4
        ≤ h ^ 3 * ((Real.sqrt 27 * Real.sqrt (64 / 27 * 162 ^ 3 : ℝ)) *
            h ^ (-3 : ℝ) * boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4_le (pow_nonneg hh_pos.le 3)
      _ = (Real.sqrt 27 * Real.sqrt (64 / 27 * 162 ^ 3 : ℝ)) * (h ^ 3 * h ^ (-3 : ℝ)) *
            boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ) := by ring
      _ = (Real.sqrt 27 * Real.sqrt (64 / 27 * 162 ^ 3 : ℝ)) *
            boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ) := by rw [h3_cancel, mul_one]
      _ ≤ 16 ^ 4 * boxCellL2Norm3D N h u * K ^ (3 / 2 : ℝ) := by
          have := boxCellL2Norm3D_nonneg N h u
          have := Real.rpow_nonneg hK_nn (3 / 2 : ℝ)
          gcongr
  have hrpow := Real.rpow_le_rpow (boxCellL4Pow3D_nonneg N hh_pos.le u) hpow4
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← boxCellL4Norm3D_apply,
    Real.mul_rpow (mul_nonneg (by norm_num) (boxCellL2Norm3D_nonneg N h u))
      (Real.rpow_nonneg hK_nn _),
    Real.mul_rpow (by norm_num) (boxCellL2Norm3D_nonneg N h u),
    ← Real.rpow_mul hK_nn, show (3 / 2 : ℝ) * (1 / 4 : ℝ) = 3 / 8 by norm_num,
    show ((16 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 16 by
      rw [← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num] at hrpow
  exact hrpow

end BoxSobolevAndInverse

/-! ### 3. Non-Vacuity and Sharpness Witnesses on `Fin 2 × Fin 2 × Fin 2` -/

section BoxSobolevWitnesses

/-- Non-vacuity witness on `Fin 2 × Fin 2 × Fin 2` (`LΩ = 1`, `h = 1/2`): the constant unit field
`1` attains `‖1‖_2 = 1`, `‖1‖_4 = 1`, `‖1‖_∞ = 1`, and `‖∇_h 1‖_2 = 0`, satisfying the
inverse-Sobolev and $\ell^4$ Sobolev bounds. -/
theorem boxNeumannSobolev_two_const_witness :
    let u : Fin 2 × Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    boxCellNormSq3D 2 (1 / 2) u = 1 ∧
      boxCellL4Pow3D 2 (1 / 2) u = 1 ∧
      gridLinftyNorm u = 1 ∧
      boxGradNormSq3D 2 (1 / 2) u = 0 := by
  intro u
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [boxCellNormSq3D_apply, u]; norm_num
  · simp [boxCellL4Pow3D_apply, u]; norm_num
  · refine le_antisymm ?_ ?_
    · rw [gridLinftyNorm_le_iff zero_le_one]; intro _; norm_num [u]
    · simpa [u] using abs_apply_le_gridLinftyNorm u (0, 0, 0)
  · rw [boxGradNormSq3D_apply, show u = Function.const _ 1 from rfl,
      Matrix.neumannLaplacian3D_mulVec_const_eq_zero, dotProduct_zero, mul_zero]

/-- Spectral and IBP witness on `Fin 2 × Fin 2 × Fin 2` (`h = 1/2`): the alternating `x`-mode
`v p = if p.1 = 0 then 1 else -1` satisfies `‖v‖_2^2 = 1`, `‖∇_h v‖_2^2 = 8`, and the exact
3D integration-by-parts identity `boxCellInner3D 2 (1/2) (L_{3D} *ᵥ v) v = 8`. -/
theorem boxNeumannSobolev_two_alt_witness :
    let v : Fin 2 × Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    boxCellNormSq3D 2 (1 / 2) v = 1 ∧
      boxGradNormSq3D 2 (1 / 2) v = 8 ∧
      boxCellInner3D 2 (1 / 2) (Matrix.neumannLaplacian3D 2 2 2 (1 / 2) (1 / 2) (1 / 2) *ᵥ v) v =
        8 := by
  intro v
  have hsq : boxCellNormSq3D 2 (1 / 2) v = 1 := by
    simp [boxCellNormSq3D_apply, v]; norm_num
  have hgrad : boxGradNormSq3D 2 (1 / 2) v = 8 := by
    rw [boxGradNormSq3D_eq_sum_diff]
    have hx : boxCellNormSq3D 2 (1 / 2) (boxFwdDiffX3D 2 (1 / 2) v) = 8 := by
      simp [boxCellNormSq3D_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        boxFwdDiffX3D_apply, v]; norm_num
    have hy : boxCellNormSq3D 2 (1 / 2) (boxFwdDiffY3D 2 (1 / 2) v) = 0 := by
      simp [boxCellNormSq3D_apply, boxFwdDiffY3D_apply, v]
    have hz : boxCellNormSq3D 2 (1 / 2) (boxFwdDiffZ3D 2 (1 / 2) v) = 0 := by
      simp [boxCellNormSq3D_apply, boxFwdDiffZ3D_apply, v]
    rw [hx, hy, hz, add_zero, add_zero]
  have hibp :
      boxCellInner3D 2 (1 / 2) (Matrix.neumannLaplacian3D 2 2 2 (1 / 2) (1 / 2) (1 / 2) *ᵥ v) v =
        8 := by
    rw [boxCellInner3D_neumannLaplacian3D_self, hgrad]
  exact ⟨hsq, hgrad, hibp⟩

/-- Sharpness witness on `Fin 2 × Fin 2 × Fin 2` at `h = 0`: totalized mesh division collapses
`boxCellNormSq3D 2 0 u = 0`, `boxCellL4Pow3D 2 0 u = 0`, and `boxGradNormSq3D 2 0 u = 0` while
`gridLinftyNorm u = 1`, explaining the positivity requirement `0 < h` / `0 < LΩ` in the inverse and
Sobolev estimates. -/
theorem boxNeumannSobolev_two_zero_h_witness :
    let u : Fin 2 × Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    gridLinftyNorm u = 1 ∧
      boxCellNormSq3D 2 0 u = 0 ∧
      boxCellL4Pow3D 2 0 u = 0 ∧
      boxGradNormSq3D 2 0 u = 0 := by
  intro u
  refine ⟨boxNeumannSobolev_two_const_witness.2.2.1, ?_, ?_, ?_⟩ <;>
    simp [boxCellNormSq3D_apply, boxCellL4Pow3D_apply, boxGradNormSq3D_apply]

end BoxSobolevWitnesses

end NumericalAnalysis
