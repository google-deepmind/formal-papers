module

public import PaperLib.Analysis.Complex.FaberSeries
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.NumericalAnalysis.Approximation.VectorBernsteinEllipse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Topology.MetricSpace.EBall

/-!
# Faber Polynomials and Exponential Error Bounds on Ellipses

Reusable theory of centered axis-symmetric ellipses in $\mathbb{C}$, general ellipse
Faber polynomials `Polynomial.faberEllipsePoly`, contour Faber coefficients on ellipses, uniform
Faber series convergence on closed ellipses (covering horizontal $a > b$, circular $a = b$, and
vertical $b > a$ regimes), and Euclidean operator-norm exponential approximation bounds for
diagonalizable and normal matrices.

## Main declarations

* **Ellipse geometry and exterior conformal map**: `Complex.faberCapacity`, `Complex.faberC0`,
  `Complex.faberC1`, `Complex.closedFaberEllipse`, `Complex.openFaberEllipse`,
  `Complex.isCompact_closedFaberEllipse`, `Complex.closedFaberEllipse_subset_closedBall`,
  `Complex.trig_mem_closedFaberEllipse`, `Complex.ellipseExteriorMap`,
  `Complex.ellipseExteriorMap_exp_ofReal_mul_I`, `Complex.ellipseExteriorMap_div`,
  `Complex.exists_ellipseExteriorMap_eq_of_mem_closedFaberEllipse`.
* **General ellipse Faber polynomials**: `Polynomial.faberEllipsePoly`,
  `Polynomial.natDegree_faberEllipsePoly_le`, `Polynomial.natDegree_faberEllipsePoly`,
  `Polynomial.aeval_faberEllipsePoly_recurrence`, `Polynomial.aeval_faberEllipsePoly_exterior`,
  `Polynomial.aeval_faberEllipsePoly_eq_chebyshevT`,
  `Polynomial.aeval_faberEllipsePoly_root_eq_zero`, `Polynomial.norm_aeval_faberEllipsePoly_le`,
  `Polynomial.norm_aeval_faberEllipsePoly_vertex_horiz`,
  `Polynomial.norm_aeval_faberEllipsePoly_vertex_vert`.
* **Contour Faber coefficients and uniform convergence**:
  `Complex.faberCoeff_ellipseExteriorMap_eq_integral`,
  `Complex.summable_norm_faberCoeff_ellipseExteriorMap_of_differentiableOn_ball`,
  `Complex.hasUniformFaberSeries_faberEllipsePoly_of_differentiableOn_ball`,
  `Complex.norm_sub_eval_faberPartialSum_closedFaberEllipse_le`,
  `Complex.norm_sub_eval_faberPartialSum_closedFaberEllipse_le_finset_add`,
  `Complex.summable_norm_faberCoeff_exp_closedFaberEllipse`,
  `Complex.hasUniformFaberSeries_exp_closedFaberEllipse`.
* **Matrix exponential polynomial & Faber bounds**:
  `Matrix.l2_opNorm_sub_aeval_le_of_diagonalizable`,
  `Matrix.l2_opNorm_exp_sub_aeval_le_of_diagonalizable`,
  `Matrix.l2_opNorm_exp_sub_aeval_le_of_isStarNormal`,
  `Matrix.l2_opNorm_exp_sub_aeval_le_of_isStarNormal_closedFaberEllipse`,
  `Matrix.l2_opNorm_exp_sub_faberPartialSum_le_of_isStarNormal`,
  `Matrix.l2_opNorm_exp_sub_faberPartialSum_le_finset_add_of_isStarNormal`,
  `Matrix.l2_opNorm_pow_sub_pow_le`, `Matrix.l2_opNorm_exp_sub_pow_le_of_scaling`.
* **Non-vacuity and sharpness witnesses**: `Complex.faberC1_one_two`,
  `Complex.exists_vertical_ellipse_witness`, `Matrix.exists_isStarNormal_faber_witness`,
  `Matrix.exists_not_isStarNormal_fin_two`.

## References

* Fernando V. Ravelo, Pedro S. Peixoto, Martin Schreiber, *An explicit exponential time
  integrator based on Faber polynomials and its application to seismic wave modelling*,
  arXiv:2211.00084 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Polynomial Set Topology
open scoped Real

/-! ### 1. Centered Faber Ellipses & Exterior Conformal Parameterization -/

namespace Complex

section EllipseParameters

/-- Logarithmic capacity $\gamma = (a + b) / 2$ of an axis-symmetric ellipse. -/
noncomputable def faberCapacity (a b : ℝ) : ℝ := (a + b) / 2

/-- Definitional formula for `Complex.faberCapacity`. -/
theorem faberCapacity_def (a b : ℝ) : faberCapacity a b = (a + b) / 2 := rfl

/-- On a circle $a = b = r$, the logarithmic capacity equals $r$. -/
@[simp, grind =]
theorem faberCapacity_self (r : ℝ) : faberCapacity r r = r := by rw [faberCapacity_def]; ring

/-- Symmetry `faberCapacity a b = faberCapacity b a`. -/
theorem faberCapacity_comm (a b : ℝ) : faberCapacity a b = faberCapacity b a := by
  rw [faberCapacity_def, faberCapacity_def, add_comm]

/-- For positive semi-axes $a, b > 0$, `Complex.faberCapacity a b > 0`. -/
theorem faberCapacity_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < faberCapacity a b := by
  rw [faberCapacity_def]; linarith

/-- Normalized center shift $c_0 = d / \gamma$ of a centered ellipse. -/
noncomputable def faberC0 (d a b : ℝ) : ℝ := d / faberCapacity a b

/-- Definitional formula for `Complex.faberC0`. -/
theorem faberC0_def (d a b : ℝ) : faberC0 d a b = d / faberCapacity a b := rfl

/-- At center $d = 0$, `Complex.faberC0 0 a b = 0`. -/
@[simp, grind =]
theorem faberC0_zero (a b : ℝ) : faberC0 0 a b = 0 := by simp [faberC0]

/-- Scaling relation `faberC0 d a b * faberCapacity a b = d` when `a + b ≠ 0`. -/
theorem faberC0_mul_faberCapacity {d a b : ℝ} (hab : a + b ≠ 0) :
    faberC0 d a b * faberCapacity a b = d := by
  rw [faberC0_def, faberCapacity_def]
  exact div_mul_cancel₀ d (div_ne_zero hab two_ne_zero)

/-- Signed Faber eccentricity parameter $c_1 = (a^2 - b^2) / (4 \gamma^2)$. -/
noncomputable def faberC1 (a b : ℝ) : ℝ := (a ^ 2 - b ^ 2) / (4 * faberCapacity a b ^ 2)

/-- Definitional formula for `Complex.faberC1`. -/
theorem faberC1_def (a b : ℝ) : faberC1 a b = (a ^ 2 - b ^ 2) / (4 * faberCapacity a b ^ 2) := rfl

/-- On a circle $a = b = r$, `Complex.faberC1 r r = 0`. -/
@[simp, grind =]
theorem faberC1_self (r : ℝ) : faberC1 r r = 0 := by simp [faberC1]

/-- Rational simplification $c_1 = (a - b) / (a + b)$ whenever $a + b \neq 0$. -/
theorem faberC1_eq_div {a b : ℝ} (hab : a + b ≠ 0) : faberC1 a b = (a - b) / (a + b) := by
  rw [faberC1_def, faberCapacity_def]; field_simp [hab]; ring

/-- For positive semi-axes $a, b > 0$, $|c_1| < 1$. -/
theorem abs_faberC1_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |faberC1 a b| < 1 := by
  have hab : 0 < a + b := add_pos ha hb
  rw [faberC1_eq_div hab.ne', abs_div, abs_of_pos hab, div_lt_one hab, abs_lt]
  constructor <;> linarith

/-- When $0 < b \le a$, $0 \le c_1$. -/
theorem faberC1_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) : 0 ≤ faberC1 a b := by
  have hab : 0 < a + b := add_pos ha hb
  rw [faberC1_eq_div hab.ne']; exact div_nonneg (sub_nonneg.mpr hba) hab.le

/-- When $0 < a \le b$, $c_1 \le 0$. -/
theorem faberC1_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) : faberC1 a b ≤ 0 := by
  have hsum : 0 < a + b := add_pos ha hb
  rw [faberC1_eq_div hsum.ne']; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hsum.le

/-- When $0 < a$, $0 < b$, and $a \neq b$, `Complex.faberC1 a b ≠ 0`. -/
theorem faberC1_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    faberC1 a b ≠ 0 := by
  rw [faberC1_eq_div (add_pos ha hb).ne']
  exact div_ne_zero (sub_ne_zero.mpr hne) (add_pos ha hb).ne'

/-- Identity $\gamma + c_1 \gamma = a$ whenever $a + b \neq 0$. -/
theorem faberCapacity_add_faberC1_mul {a b : ℝ} (hab : a + b ≠ 0) :
    faberCapacity a b + faberC1 a b * faberCapacity a b = a := by
  rw [faberC1_eq_div hab, faberCapacity_def]; field_simp [hab]; ring

/-- Identity $\gamma - c_1 \gamma = b$ whenever $a + b \neq 0$. -/
theorem faberCapacity_sub_faberC1_mul {a b : ℝ} (hab : a + b ≠ 0) :
    faberCapacity a b - faberC1 a b * faberCapacity a b = b := by
  rw [faberC1_eq_div hab, faberCapacity_def]; field_simp [hab]; ring

/-- For positive semi-axes $a, b > 0$, $\gamma (1 + |c_1|) = \max a b$. -/
theorem faberCapacity_mul_one_add_abs_faberC1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    faberCapacity a b * (1 + |faberC1 a b|) = max a b := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  rcases le_total b a with hba | hab_le
  · rw [abs_of_nonneg (faberC1_nonneg ha hb hba), max_eq_left hba, mul_one_add,
      mul_comm (faberCapacity a b), faberCapacity_add_faberC1_mul hab]
  · rw [abs_of_nonpos (faberC1_nonpos ha hb hab_le), max_eq_right hab_le, mul_add, mul_one,
      mul_neg, ← sub_eq_add_neg, mul_comm (faberCapacity a b), faberCapacity_sub_faberC1_mul hab]

end EllipseParameters

section EllipseSets

/-- Closed axis-symmetric ellipse centered at $d \in \mathbb{C}$ with semi-axes $(a, b)$. -/
def closedFaberEllipse (d : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | ((z - d).re / a) ^ 2 + ((z - d).im / b) ^ 2 ≤ 1}

/-- Definitional formula for `Complex.closedFaberEllipse`. -/
theorem closedFaberEllipse_def (d : ℂ) (a b : ℝ) :
    closedFaberEllipse d a b = {z : ℂ | ((z - d).re / a) ^ 2 + ((z - d).im / b) ^ 2 ≤ 1} := rfl

/-- Membership characterization for `Complex.closedFaberEllipse`. -/
@[simp, grind =]
theorem mem_closedFaberEllipse_iff {d z : ℂ} {a b : ℝ} :
    z ∈ closedFaberEllipse d a b ↔ ((z - d).re / a) ^ 2 + ((z - d).im / b) ^ 2 ≤ 1 := Iff.rfl

/-- Open axis-symmetric ellipse centered at $d \in \mathbb{C}$ with semi-axes $(a, b)$. -/
def openFaberEllipse (d : ℂ) (a b : ℝ) : Set ℂ :=
  {z : ℂ | ((z - d).re / a) ^ 2 + ((z - d).im / b) ^ 2 < 1}

/-- Definitional formula for `Complex.openFaberEllipse`. -/
theorem openFaberEllipse_def (d : ℂ) (a b : ℝ) :
    openFaberEllipse d a b = {z : ℂ | ((z - d).re / a) ^ 2 + ((z - d).im / b) ^ 2 < 1} := rfl

/-- Membership characterization for `Complex.openFaberEllipse`. -/
@[simp, grind =]
theorem mem_openFaberEllipse_iff {d z : ℂ} {a b : ℝ} :
    z ∈ openFaberEllipse d a b ↔ ((z - d).re / a) ^ 2 + ((z - d).im / b) ^ 2 < 1 := Iff.rfl

/-- The open Faber ellipse is contained in the closed Faber ellipse. -/
theorem openFaberEllipse_subset_closedFaberEllipse (d : ℂ) (a b : ℝ) :
    openFaberEllipse d a b ⊆ closedFaberEllipse d a b := fun _ hz ↦
  mem_closedFaberEllipse_iff.mpr (le_of_lt (mem_openFaberEllipse_iff.mp hz))

/-- The center $d$ belongs to `Complex.openFaberEllipse d a b`. -/
theorem center_mem_openFaberEllipse (d : ℂ) (a b : ℝ) : d ∈ openFaberEllipse d a b := by simp

/-- The center $d$ belongs to `Complex.closedFaberEllipse d a b`. -/
theorem center_mem_closedFaberEllipse (d : ℂ) (a b : ℝ) : d ∈ closedFaberEllipse d a b := by simp

/-- `Complex.closedFaberEllipse d a b` is closed in $\mathbb{C}$. -/
theorem isClosed_closedFaberEllipse (d : ℂ) (a b : ℝ) : IsClosed (closedFaberEllipse d a b) := by
  rw [closedFaberEllipse_def]; exact isClosed_le (by fun_prop) continuous_const

/-- `Complex.openFaberEllipse d a b` is open in $\mathbb{C}$. -/
theorem isOpen_openFaberEllipse (d : ℂ) (a b : ℝ) : IsOpen (openFaberEllipse d a b) := by
  rw [openFaberEllipse_def]; exact isOpen_lt (by fun_prop) continuous_const

/-- When $0 < a, b$, `Complex.closedFaberEllipse d a b ⊆ Metric.closedBall d (max a b)`. -/
theorem closedFaberEllipse_subset_closedBall {d : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    closedFaberEllipse d a b ⊆ closedBall d (max a b) := fun z hz ↦ by
  rw [mem_closedFaberEllipse_iff] at hz; rw [mem_closedBall, dist_eq_norm]
  set M : ℝ := max a b
  have hM : 0 < M := lt_of_lt_of_le ha (le_max_left a b)
  have h1 := div_le_div_of_nonneg_left (sq_nonneg (z - d).re) (sq_pos_of_pos ha)
    (pow_le_pow_left₀ ha.le (le_max_left a b) 2)
  have h2 := div_le_div_of_nonneg_left (sq_nonneg (z - d).im) (sq_pos_of_pos hb)
    (pow_le_pow_left₀ hb.le (le_max_right a b) 2)
  have hdiv : ((z - d).re ^ 2 + (z - d).im ^ 2) / M ^ 2 ≤ 1 := by
    rw [add_div]; rw [div_pow, div_pow] at hz; linarith
  have hsq : ‖z - d‖ ^ 2 ≤ M ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq]
    exact (div_le_one (sq_pos_of_pos hM)).mp hdiv
  exact (sq_le_sq₀ (norm_nonneg _) hM.le).mp hsq

/-- When $0 < a$ and $0 < b$, `Complex.closedFaberEllipse d a b` is compact. -/
theorem isCompact_closedFaberEllipse {d : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCompact (closedFaberEllipse d a b) :=
  (isCompact_closedBall d (max a b)).of_isClosed_subset
    (isClosed_closedFaberEllipse d a b) (closedFaberEllipse_subset_closedBall ha hb)

/-- When $a = b = r > 0$, `Complex.closedFaberEllipse d r r` equals `Metric.closedBall d r`. -/
theorem closedFaberEllipse_self (d : ℂ) {r : ℝ} (hr : 0 < r) :
    closedFaberEllipse d r r = closedBall d r := by
  ext z
  rw [mem_closedFaberEllipse_iff, mem_closedBall, dist_eq_norm, div_pow, div_pow, ← add_div,
    div_le_one (sq_pos_of_pos hr), sq, sq, ← normSq_apply, normSq_eq_norm_sq,
    sq_le_sq₀ (norm_nonneg _) hr.le]

/-- Right horizontal vertex $d + a \in \mathrm{closedFaberEllipse}(d, a, b)$ for $0 < a$. -/
theorem add_ofReal_mem_closedFaberEllipse (d : ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    d + (a : ℂ) ∈ closedFaberEllipse d a b := by simp [ha.ne']

/-- Left horizontal vertex $d - a \in \mathrm{closedFaberEllipse}(d, a, b)$ for $0 < a$. -/
theorem sub_ofReal_mem_closedFaberEllipse (d : ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    d - (a : ℂ) ∈ closedFaberEllipse d a b := by simp [ha.ne']

/-- Top vertical vertex $d + i b \in \mathrm{closedFaberEllipse}(d, a, b)$ for $0 < b$. -/
theorem add_ofReal_mul_I_mem_closedFaberEllipse (d : ℂ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    d + (b : ℂ) * I ∈ closedFaberEllipse d a b := by simp [hb.ne']

/-- Bottom vertical vertex $d - i b \in \mathrm{closedFaberEllipse}(d, a, b)$ for $0 < b$. -/
theorem sub_ofReal_mul_I_mem_closedFaberEllipse (d : ℂ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    d - (b : ℂ) * I ∈ closedFaberEllipse d a b := by simp [hb.ne']

/-- Trigonometric parameterization of the ellipse boundary:
$d + a\cos\theta + i b\sin\theta \in \mathrm{closedFaberEllipse}(d, a, b)$ for $0 < a, b$. -/
theorem trig_mem_closedFaberEllipse (d : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    d + ((a * Real.cos θ : ℝ) : ℂ) + I * ((b * Real.sin θ : ℝ) : ℂ) ∈
      closedFaberEllipse d a b := by
  have hdiff : d + ((a * Real.cos θ : ℝ) : ℂ) + I * ((b * Real.sin θ : ℝ) : ℂ) - d =
      ((a * Real.cos θ : ℝ) : ℂ) + I * ((b * Real.sin θ : ℝ) : ℂ) := by ring
  have hre : (d + ((a * Real.cos θ : ℝ) : ℂ) + I * ((b * Real.sin θ : ℝ) : ℂ) - d).re =
      a * Real.cos θ := by
    rw [hdiff]; simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_self, add_zero]
  have him : (d + ((a * Real.cos θ : ℝ) : ℂ) + I * ((b * Real.sin θ : ℝ) : ℂ) - d).im =
      b * Real.sin θ := by
    rw [hdiff]; simp only [add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re,
      one_mul, zero_add]
  rw [mem_closedFaberEllipse_iff, hre, him, mul_div_cancel_left₀ _ ha.ne',
    mul_div_cancel_left₀ _ hb.ne', Real.cos_sq_add_sin_sq]

end EllipseSets

section EllipseExteriorMap

/-- Exterior conformal map $\psi(w) = d + \gamma w + (c_1 \gamma) w^{-1}$ of an ellipse. -/
noncomputable def ellipseExteriorMap (d a b : ℝ) (w : ℂ) : ℂ :=
  (d : ℂ) + (faberCapacity a b : ℂ) * w + ((faberC1 a b * faberCapacity a b : ℝ) : ℂ) * w⁻¹

/-- Definitional formula for `Complex.ellipseExteriorMap`. -/
theorem ellipseExteriorMap_def (d a b : ℝ) (w : ℂ) :
    ellipseExteriorMap d a b w = (d : ℂ) + (faberCapacity a b : ℂ) * w +
      ((faberC1 a b * faberCapacity a b : ℝ) : ℂ) * w⁻¹ := rfl

/-- Evaluation formula for `Complex.ellipseExteriorMap`. -/
@[simp, grind =]
theorem ellipseExteriorMap_apply (d a b : ℝ) (w : ℂ) :
    ellipseExteriorMap d a b w = (d : ℂ) + (faberCapacity a b : ℂ) * w +
      ((faberC1 a b * faberCapacity a b : ℝ) : ℂ) * w⁻¹ := rfl

/-- On a circle $a = b = r$, `Complex.ellipseExteriorMap d r r` coincides with
`Complex.diskExteriorMap (d : ℂ) r`. -/
theorem ellipseExteriorMap_self (d r : ℝ) (w : ℂ) :
    ellipseExteriorMap d r r w = diskExteriorMap (d : ℂ) r w := by
  simp [diskExteriorMap_apply]

/-- On the unit circle $w = e^{i\theta}$, when $a + b \neq 0$,
`Complex.ellipseExteriorMap d a b (exp (θ * I)) = d + a cos θ + i b sin θ`. -/
theorem ellipseExteriorMap_exp_ofReal_mul_I (d : ℝ) {a b : ℝ} (hab : a + b ≠ 0) (θ : ℝ) :
    ellipseExteriorMap d a b (Complex.exp (θ * I)) =
      (d : ℂ) + ((a * Real.cos θ : ℝ) : ℂ) + I * ((b * Real.sin θ : ℝ) : ℂ) := by
  rw [ellipseExteriorMap_apply, ← Complex.exp_neg, ← neg_mul]
  have h1 : Complex.exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I :=
    Complex.exp_ofReal_mul_I θ
  have h2 : Complex.exp ((-θ : ℝ) * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  rw [h1, show Complex.exp (-(θ : ℂ) * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I by
    simpa [Complex.ofReal_neg] using h2]
  apply Complex.ext
  · simp only [add_re, ofReal_re, mul_re, sub_re, I_re, I_im, ofReal_im, mul_zero, sub_zero,
      zero_mul, add_zero]
    linear_combination Real.cos θ * (faberCapacity_add_faberC1_mul hab)
  · simp only [add_im, ofReal_im, mul_im, sub_im, I_re, I_im, ofReal_re, mul_zero, add_zero,
      zero_mul, mul_one, one_mul]
    linear_combination Real.sin θ * (faberCapacity_sub_faberC1_mul hab)

/-- Inversion symmetry `ellipseExteriorMap d a b (c₁ / w) = ellipseExteriorMap d a b w`. -/
theorem ellipseExteriorMap_div (d a b : ℝ) {w : ℂ} (hc₁ : faberC1 a b ≠ 0) (hw : w ≠ 0) :
    ellipseExteriorMap d a b ((faberC1 a b : ℂ) / w) = ellipseExteriorMap d a b w := by
  have hc₁C : (faberC1 a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
  rw [ellipseExteriorMap_apply, ellipseExteriorMap_apply]
  push_cast; field_simp [hc₁C, hw]; ring

/-- `Complex.ellipseExteriorMap d a b` is complex differentiable at every nonzero
$w \in \mathbb{C}$. -/
theorem differentiableAt_ellipseExteriorMap (d a b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (ellipseExteriorMap d a b) w := by
  have hfun : ellipseExteriorMap d a b = fun z ↦ (d : ℂ) + (faberCapacity a b : ℂ) * z +
      ((faberC1 a b * faberCapacity a b : ℝ) : ℂ) * z⁻¹ := funext (ellipseExteriorMap_apply d a b)
  rw [hfun]
  exact ((differentiableAt_id.const_mul _).const_add _).add ((differentiableAt_inv hw).const_mul _)

/-- `Complex.ellipseExteriorMap d a b` is complex differentiable on any subset avoiding $0$. -/
theorem differentiableOn_ellipseExteriorMap (d a b : ℝ) {s : Set ℂ} (hs : (0 : ℂ) ∉ s) :
    DifferentiableOn ℂ (ellipseExteriorMap d a b) s := fun _ hz ↦
  (differentiableAt_ellipseExteriorMap d a b fun h0 ↦ hs (h0 ▸ hz)).differentiableWithinAt

private lemma exists_joukowsky_eq_of_mem_closure_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ)
    {w₀ : ℂ} (hw₀ : w₀ ∈ closure (bernsteinEllipse ρ)) :
    ∃ ζ : ℂ, 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ ρ ∧ joukowsky ζ = w₀ := by
  by_cases hseg : w₀ ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1
  · rw [← image_joukowsky_sphere_one] at hseg
    obtain ⟨ζ, hζ, rfl⟩ := hseg; rw [mem_sphere_zero_iff_norm] at hζ
    exact ⟨ζ, hζ.symm.le, hζ.le.trans hρ.le, rfl⟩
  · by_cases hint : w₀ ∈ bernsteinEllipse ρ
    · obtain ⟨ζ, ⟨hζ1, hζ2⟩, hζeq⟩ := (bijOn_joukowsky_annulus hρ).surjOn ⟨hint, hseg⟩
      exact ⟨ζ, hζ1.le, hζ2.le, hζeq⟩
    · have hfr : w₀ ∈ frontier (bernsteinEllipse ρ) := by
        rw [frontier, (isOpen_bernsteinEllipse hρ).interior_eq]; exact ⟨hw₀, hint⟩
      rw [← image_joukowsky_sphere_eq_frontier_bernsteinEllipse hρ] at hfr
      obtain ⟨ζ, hζ, rfl⟩ := hfr; rw [mem_sphere_zero_iff_norm] at hζ
      exact ⟨ζ, hρ.le.trans_eq hζ.symm, hζ.le, rfl⟩

private lemma exists_scaled_joukowsky_eq {γ s A B : ℝ} (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    (hA : γ * (1 + s ^ 2) = A) (hB : γ * (1 - s ^ 2) = B) {u : ℂ}
    (hu : (u.re / A) ^ 2 + (u.im / B) ^ 2 ≤ 1) :
    ∃ ζ : ℂ, 1 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s⁻¹ ∧ (2 * γ * s : ℂ) * joukowsky ζ = u := by
  set ρ : ℝ := s⁻¹
  have hρ : 1 < ρ := (one_lt_inv₀ hs0).mpr hs1
  set cf : ℝ := 2 * γ * s
  have hcf_pos : 0 < cf := by positivity
  have hMaj : cf * bernsteinSemiMajor ρ = A := by
    rw [bernsteinSemiMajor_def, ← hA]
    dsimp only [cf, ρ]; field_simp [hs0.ne']
  have hMin : cf * bernsteinSemiMinor ρ = B := by
    rw [bernsteinSemiMinor_def, ← hB]
    dsimp only [cf, ρ]; field_simp [hs0.ne']
  have hsq1 : s ^ 2 < 1 := by nlinarith
  have hA_pos : 0 < A := by rw [← hA]; positivity
  have hB_pos : 0 < B := by rw [← hB]; exact mul_pos hγ (sub_pos.mpr hsq1)
  have hw₀_cl : u / (cf : ℂ) ∈ closure (bernsteinEllipse ρ) := by
    rw [mem_closure_bernsteinEllipse_iff hρ]
    simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, div_div, hMaj, hMin]
    exact hu
  obtain ⟨ζ, hζ1, hζρ, hζeq⟩ := exists_joukowsky_eq_of_mem_closure_bernsteinEllipse hρ hw₀_cl
  refine ⟨ζ, hζ1, hζρ, ?_⟩
  rw [hζeq]
  dsimp only [cf] at hcf_pos ⊢
  push_cast
  exact mul_div_cancel₀ _ (by exact_mod_cast hcf_pos.ne')

/-- When $a, b > 0$ and $a \neq b$, every point $z \in \mathrm{closedFaberEllipse}(d, a, b)$
is the image `ellipseExteriorMap d a b w` of some $w \in \mathbb{C}$ with
$\sqrt{|c_1|} \le \|w\| \le 1$. -/
theorem exists_ellipseExteriorMap_eq_of_mem_closedFaberEllipse (d : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) {z : ℂ}
    (hz : z ∈ closedFaberEllipse (d : ℂ) a b) :
    ∃ w : ℂ, Real.sqrt |faberC1 a b| ≤ ‖w‖ ∧ ‖w‖ ≤ 1 ∧ ellipseExteriorMap d a b w = z := by
  set γ : ℝ := faberCapacity a b; set c₁ : ℝ := faberC1 a b; set s : ℝ := Real.sqrt |c₁|
  have hγ : 0 < γ := faberCapacity_pos ha hb
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr (faberC1_ne_zero ha hb hne)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc₁_pos
  have hs_sq : s ^ 2 = |c₁| := Real.sq_sqrt hc₁_pos.le
  have hs_lt : s < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using abs_faberC1_lt_one ha hb)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  rw [mem_closedFaberEllipse_iff] at hz
  rcases lt_or_gt_of_ne hne with hab | hba
  · have habs : |c₁| = -c₁ := abs_of_nonpos (faberC1_nonpos ha hb hab.le)
    have hA : γ * (1 + s ^ 2) = b := by
      rw [hs_sq, habs, mul_add, mul_one, mul_neg, ← sub_eq_add_neg, mul_comm γ c₁]
      exact faberCapacity_sub_faberC1_mul (add_pos ha hb).ne'
    have hB : γ * (1 - s ^ 2) = a := by
      rw [hs_sq, habs, sub_neg_eq_add, mul_add, mul_one, mul_comm γ c₁]
      exact faberCapacity_add_faberC1_mul (add_pos ha hb).ne'
    have hu : (((z - (d : ℂ)) / I).re / b) ^ 2 + (((z - (d : ℂ)) / I).im / a) ^ 2 ≤ 1 := by
      rw [div_I, neg_re, mul_I_re, neg_neg, neg_im, mul_I_im, neg_div, neg_sq, add_comm]
      exact hz
    obtain ⟨ζ, hζ1, hζρ, hζeq⟩ := exists_scaled_joukowsky_eq hγ hs_pos hs_lt hA hB hu
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hζ1).ne'
    refine ⟨(s : ℂ) * I * ζ, ?_, ?_, ?_⟩
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, norm_I, mul_one]
      exact le_mul_of_one_le_right hs_pos.le hζ1
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, norm_I, mul_one]
      exact (mul_le_mul_of_nonneg_left hζρ hs_pos.le).trans_eq (mul_inv_cancel₀ hs_pos.ne')
    · have hc₁_eq : (c₁ : ℂ) = -((s : ℂ) ^ 2) := by
        rw [← Complex.ofReal_pow, hs_sq, habs]; push_cast; ring
      rw [ellipseExteriorMap_apply]
      calc (d : ℂ) + (γ : ℂ) * ((s : ℂ) * I * ζ) +
            ((c₁ * γ : ℝ) : ℂ) * ((s : ℂ) * I * ζ)⁻¹
          = (d : ℂ) + I * ((2 * γ * s : ℂ) * joukowsky ζ) := by
            rw [joukowsky_def]; push_cast [hc₁_eq]
            field_simp [hsC, hζ_ne, Complex.I_ne_zero]; ring_nf; rw [I_sq]; ring
        _ = (d : ℂ) + I * ((z - (d : ℂ)) / I) := by rw [hζeq]
        _ = z := by rw [mul_div_cancel₀ _ Complex.I_ne_zero, add_sub_cancel]
  · have habs : |c₁| = c₁ := abs_of_nonneg (faberC1_nonneg ha hb hba.le)
    have hA : γ * (1 + s ^ 2) = a := by
      rw [hs_sq, habs, mul_one_add, mul_comm γ c₁]
      exact faberCapacity_add_faberC1_mul (add_pos ha hb).ne'
    have hB : γ * (1 - s ^ 2) = b := by
      rw [hs_sq, habs, mul_sub, mul_one, mul_comm γ c₁]
      exact faberCapacity_sub_faberC1_mul (add_pos ha hb).ne'
    obtain ⟨ζ, hζ1, hζρ, hζeq⟩ := exists_scaled_joukowsky_eq hγ hs_pos hs_lt hA hB hz
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hζ1).ne'
    refine ⟨(s : ℂ) * ζ, ?_, ?_, ?_⟩
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact le_mul_of_one_le_right hs_pos.le hζ1
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact (mul_le_mul_of_nonneg_left hζρ hs_pos.le).trans_eq (mul_inv_cancel₀ hs_pos.ne')
    · have hc₁_eq : (c₁ : ℂ) = (s : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, hs_sq, habs]
      rw [ellipseExteriorMap_apply]
      calc (d : ℂ) + (γ : ℂ) * ((s : ℂ) * ζ) + ((c₁ * γ : ℝ) : ℂ) * ((s : ℂ) * ζ)⁻¹
          = (d : ℂ) + (2 * γ * s : ℂ) * joukowsky ζ := by
            rw [joukowsky_def]; push_cast [hc₁_eq]; field_simp [hsC, hζ_ne]; ring
        _ = (d : ℂ) + (z - (d : ℂ)) := by rw [hζeq]
        _ = z := add_sub_cancel _ _

end EllipseExteriorMap

end Complex

/-! ### 2. General Ellipse Faber Polynomials -/

namespace Polynomial

/-- The $j$-th Faber polynomial $F_j(X) \in \mathbb{R}[X]$ associated with $(d, \gamma, c_1)$. -/
noncomputable def faberEllipsePoly (d γ c₁ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => (γ⁻¹ : ℝ) • (X - C d)
  | 2 => ((γ⁻¹ : ℝ) • (X - C d)) ^ 2 - (2 * c₁) • 1
  | n + 3 =>
    ((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2) -
      c₁ • faberEllipsePoly d γ c₁ (n + 1)

/-- Definitional recurrence for `Polynomial.faberEllipsePoly`. -/
theorem faberEllipsePoly_def (d γ c₁ : ℝ) (j : ℕ) :
    faberEllipsePoly d γ c₁ j = match j with
      | 0 => 1
      | 1 => (γ⁻¹ : ℝ) • (X - C d)
      | 2 => ((γ⁻¹ : ℝ) • (X - C d)) ^ 2 - (2 * c₁) • 1
      | n + 3 =>
        ((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2) -
          c₁ • faberEllipsePoly d γ c₁ (n + 1) := by
  cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl

/-- Base case $F_0 = 1$ of `Polynomial.faberEllipsePoly`. -/
@[simp, grind =] theorem faberEllipsePoly_zero (d γ c₁ : ℝ) : faberEllipsePoly d γ c₁ 0 = 1 := rfl

/-- Degree-1 case $F_1 = \gamma^{-1}(X - d)$ of `Polynomial.faberEllipsePoly`. -/
@[simp, grind =] theorem faberEllipsePoly_one (d γ c₁ : ℝ) :
    faberEllipsePoly d γ c₁ 1 = (γ⁻¹ : ℝ) • (X - C d) := rfl

/-- Degree-2 case $F_2 = F_1^2 - 2 c_1$ of `Polynomial.faberEllipsePoly`. -/
@[simp, grind =] theorem faberEllipsePoly_two (d γ c₁ : ℝ) :
    faberEllipsePoly d γ c₁ 2 = ((γ⁻¹ : ℝ) • (X - C d)) ^ 2 - (2 * c₁) • 1 := rfl

/-- Three-term recurrence $F_{n+3} = F_1 F_{n+2} - c_1 F_{n+1}$. -/
@[simp, grind =] theorem faberEllipsePoly_add_three (d γ c₁ : ℝ) (n : ℕ) :
    faberEllipsePoly d γ c₁ (n + 3) =
      ((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2) -
        c₁ • faberEllipsePoly d γ c₁ (n + 1) := rfl

/-- Degree-0 evaluation `aeval x (faberEllipsePoly d γ c₁ 0) = 1` in any `ℝ`-algebra. -/
theorem aeval_faberEllipsePoly_zero {A : Type*} [Ring A] [Algebra ℝ A]
    (d γ c₁ : ℝ) (x : A) : aeval x (faberEllipsePoly d γ c₁ 0) = 1 := by simp

/-- Degree-1 evaluation `aeval x (faberEllipsePoly d γ c₁ 1) = γ⁻¹ • (x - algebraMap ℝ A d)`. -/
theorem aeval_faberEllipsePoly_one {A : Type*} [Ring A] [Algebra ℝ A]
    (d γ c₁ : ℝ) (x : A) :
    aeval x (faberEllipsePoly d γ c₁ 1) = (γ⁻¹ : ℝ) • (x - algebraMap ℝ A d) := by
  simp [Algebra.smul_def]

/-- Degree-2 evaluation `aeval x (faberEllipsePoly d γ c₁ 2) = (aeval x F₁) ^ 2 - (2 * c₁) • 1`. -/
theorem aeval_faberEllipsePoly_two {A : Type*} [Ring A] [Algebra ℝ A]
    (d γ c₁ : ℝ) (x : A) :
    aeval x (faberEllipsePoly d γ c₁ 2) =
      (aeval x (faberEllipsePoly d γ c₁ 1)) ^ 2 - (2 * c₁) • (1 : A) := by
  simp [Algebra.smul_def]

/-- Three-term recurrence for `aeval x (faberEllipsePoly d γ c₁ (n + 3))` in any `ℝ`-algebra. -/
theorem aeval_faberEllipsePoly_recurrence {A : Type*} [Ring A] [Algebra ℝ A]
    (d γ c₁ : ℝ) (x : A) (n : ℕ) :
    aeval x (faberEllipsePoly d γ c₁ (n + 3)) =
      aeval x (faberEllipsePoly d γ c₁ 1) * aeval x (faberEllipsePoly d γ c₁ (n + 2)) -
        c₁ • aeval x (faberEllipsePoly d γ c₁ (n + 1)) := by
  simp [faberEllipsePoly_add_three]

/-- Unconditional upper degree bound `(faberEllipsePoly d γ c₁ j).natDegree ≤ j`. -/
theorem natDegree_faberEllipsePoly_le (d γ c₁ : ℝ) (j : ℕ) :
    (faberEllipsePoly d γ c₁ j).natDegree ≤ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | n
    · simp
    · rw [faberEllipsePoly_one]; exact (natDegree_smul_le _ _).trans (by simp)
    · rw [faberEllipsePoly_two]
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_pow_le).trans ?_)
        ((natDegree_smul_le _ _).trans (by simp)))
      simpa using Nat.mul_le_mul_left 2 ((natDegree_smul_le _ _).trans (by simp))
    · rw [faberEllipsePoly_add_three]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_mul_le).trans ?_
        have h1 : ((γ⁻¹ : ℝ) • (X - C d)).natDegree ≤ 1 :=
          (natDegree_smul_le _ _).trans (by simp)
        have h2 := ih (n + 2) (by omega)
        omega
      · exact (natDegree_smul_le _ _).trans ((ih (n + 1) (by omega)).trans (by omega))

private theorem natDegree_and_leadingCoeff_faberEllipsePoly (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (c₁ : ℝ) (j : ℕ) :
    (faberEllipsePoly d γ c₁ j).natDegree = j ∧
      (faberEllipsePoly d γ c₁ j).leadingCoeff = (γ⁻¹) ^ j := by
  have hγinv : γ⁻¹ ≠ 0 := inv_ne_zero hγ
  have hF1 : (faberEllipsePoly d γ c₁ 1).natDegree = 1 ∧
      (faberEllipsePoly d γ c₁ 1).leadingCoeff = γ⁻¹ := by
    rw [faberEllipsePoly_one, smul_eq_C_mul]
    exact ⟨by simp [natDegree_C_mul hγinv], by
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | n
    · simp
    · simpa using hF1
    · rw [faberEllipsePoly_two]
      have hpow_deg : (((γ⁻¹ : ℝ) • (X - C d)) ^ 2).natDegree = 2 := by
        rw [smul_eq_C_mul, natDegree_pow, natDegree_C_mul hγinv, natDegree_X_sub_C]
      have hpow_lc : (((γ⁻¹ : ℝ) • (X - C d)) ^ 2).leadingCoeff = (γ⁻¹) ^ 2 := by
        rw [leadingCoeff_pow, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
          leadingCoeff_X_sub_C, mul_one]
      have hp_ne : (((γ⁻¹ : ℝ) • (X - C d)) ^ 2) ≠ 0 := fun h0 ↦ by simp [h0] at hpow_deg
      have hlt : (((2 * c₁) • (1 : ℝ[X]))).degree < (((γ⁻¹ : ℝ) • (X - C d)) ^ 2).degree :=
        (degree_smul_le _ _).trans_lt (by
          rw [degree_one, degree_eq_natDegree hp_ne, hpow_deg]
          exact WithBot.coe_lt_coe.mpr (by omega))
      exact ⟨(natDegree_sub_eq_left_of_natDegree_lt (by
        rw [hpow_deg]; exact (natDegree_smul_le _ _).trans_lt (by simp))).trans hpow_deg,
        (leadingCoeff_sub_of_degree_lt hlt).trans hpow_lc⟩
    · rw [faberEllipsePoly_add_three]
      obtain ⟨hdeg2, hlc2⟩ := ih (n + 2) (by omega)
      have hF1_ne : faberEllipsePoly d γ c₁ 1 ≠ 0 := fun h0 ↦ by have := hF1.1; simp [h0] at this
      have hF2_ne : faberEllipsePoly d γ c₁ (n + 2) ≠ 0 := fun h0 ↦ by simp [h0] at hdeg2
      have hmul_ne : (((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2)) ≠ 0 :=
        mul_ne_zero hF1_ne hF2_ne
      have hmul_deg : (((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2)).natDegree =
          n + 3 := by
        change (faberEllipsePoly d γ c₁ 1 * faberEllipsePoly d γ c₁ (n + 2)).natDegree = n + 3
        rw [natDegree_mul hF1_ne hF2_ne, hF1.1, hdeg2]; ring
      have hmul_lc : (((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2)).leadingCoeff =
          (γ⁻¹) ^ (n + 3) := by
        change (faberEllipsePoly d γ c₁ 1 * faberEllipsePoly d γ c₁ (n + 2)).leadingCoeff = _
        rw [leadingCoeff_mul, hF1.2, hlc2, ← pow_succ']
      have h1_le := natDegree_faberEllipsePoly_le d γ c₁ (n + 1)
      have hlt_nat : (c₁ • faberEllipsePoly d γ c₁ (n + 1)).natDegree <
          (((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2)).natDegree := by
        rw [hmul_deg]
        have hs_le := natDegree_smul_le c₁ (faberEllipsePoly d γ c₁ (n + 1))
        omega
      have hlt_deg : (c₁ • faberEllipsePoly d γ c₁ (n + 1)).degree <
          (((γ⁻¹ : ℝ) • (X - C d)) * faberEllipsePoly d γ c₁ (n + 2)).degree :=
        (degree_smul_le _ _).trans_lt (lt_of_le_of_lt degree_le_natDegree (by
          rw [degree_eq_natDegree hmul_ne, hmul_deg]
          exact WithBot.coe_lt_coe.mpr (by linarith only [h1_le])))
      exact ⟨(natDegree_sub_eq_left_of_natDegree_lt hlt_nat).trans hmul_deg,
        (leadingCoeff_sub_of_degree_lt hlt_deg).trans hmul_lc⟩

/-- When $\gamma \neq 0$, `Polynomial.faberEllipsePoly d γ c₁ j` has exact degree $j$. -/
theorem natDegree_faberEllipsePoly (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (c₁ : ℝ) (j : ℕ) :
    (faberEllipsePoly d γ c₁ j).natDegree = j :=
  (natDegree_and_leadingCoeff_faberEllipsePoly d hγ c₁ j).1

/-- When $\gamma \neq 0$, `Polynomial.faberEllipsePoly d γ c₁ j` has leading coefficient
$\gamma^{-j}$. -/
theorem leadingCoeff_faberEllipsePoly (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (c₁ : ℝ) (j : ℕ) :
    (faberEllipsePoly d γ c₁ j).leadingCoeff = (γ⁻¹) ^ j :=
  (natDegree_and_leadingCoeff_faberEllipsePoly d hγ c₁ j).2

/-- When $c_1 = 0$, `Polynomial.faberEllipsePoly d r 0 j` reduces to $(\gamma^{-1}(X - d))^j$. -/
theorem faberEllipsePoly_zero_c1 (d r : ℝ) (j : ℕ) :
    faberEllipsePoly d r 0 j = ((r⁻¹ : ℝ) • (X - C d)) ^ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [faberEllipsePoly_add_three, zero_smul, sub_zero, ih (n + 2) (by omega)]
      exact (pow_succ' _ (n + 2)).symm

/-- Mapping `Polynomial.faberEllipsePoly d r 0 j` into $\mathbb{C}[X]$ gives
`Complex.diskFaberPoly (d : ℂ) r j`. -/
theorem map_faberEllipsePoly_zero_c1 (d r : ℝ) (j : ℕ) :
    (faberEllipsePoly d r 0 j).map (algebraMap ℝ ℂ) = Complex.diskFaberPoly (d : ℂ) r j := by
  rw [faberEllipsePoly_zero_c1, Complex.diskFaberPoly_def, Polynomial.map_pow, smul_eq_C_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    smul_eq_C_mul]
  simp

/-- Laurent exterior identity: for $\gamma \neq 0$, $w \neq 0$, and $j \ge 1$,
`aeval (d + γ w + (c₁ γ) w⁻¹) (faberEllipsePoly d γ c₁ j) = w ^ j + c₁ ^ j * w ^ (-j)`. -/
theorem aeval_faberEllipsePoly_exterior (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (c₁ : ℝ) {w : ℂ}
    (hw : w ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    aeval ((d : ℂ) + (γ : ℂ) * w + ((c₁ * γ : ℝ) : ℂ) * w⁻¹) (faberEllipsePoly d γ c₁ j) =
      w ^ j + (c₁ : ℂ) ^ j * w ^ (-(j : ℤ)) := by
  set z : ℂ := (d : ℂ) + (γ : ℂ) * w + ((c₁ * γ : ℝ) : ℂ) * w⁻¹
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have h1 : aeval z (faberEllipsePoly d γ c₁ 1) = w + (c₁ : ℂ) * w⁻¹ := by
    rw [aeval_faberEllipsePoly_one, Complex.real_smul,
      show (algebraMap ℝ ℂ) d = (d : ℂ) from rfl, Complex.ofReal_inv]
    push_cast [z]; field_simp [hγC, hw]; ring
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | n
    · omega
    · simpa using h1
    · rw [aeval_faberEllipsePoly_two, h1, Complex.real_smul]
      push_cast; rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
      field_simp [hw]; ring
    · rw [aeval_faberEllipsePoly_recurrence, h1, ih (n + 2) (by omega) (by omega),
        ih (n + 1) (by omega) (by omega), Complex.real_smul]
      simp only [zpow_neg, zpow_natCast]
      have hp1 : w ^ (n + 2) = w ^ (n + 1) * w := pow_succ _ (n + 1)
      have hp2 : w ^ (n + 3) = w ^ (n + 1) * w ^ 2 := by
        rw [show n + 3 = (n + 1) + 2 by omega, pow_add]
      rw [show (n + 1 + 1 + 1 : ℕ) = n + 3 by omega, show (n + 1 + 1 : ℕ) = n + 2 by omega]
      field_simp [hw]; rw [hp1, hp2]; ring

/-- Exterior evaluation for `Complex.ellipseExteriorMap` ($a + b \neq 0$, $w \neq 0$, $j \ge 1$). -/
theorem aeval_faberEllipsePoly_ellipseExteriorMap (d : ℝ) {a b : ℝ} (hab : a + b ≠ 0)
    {w : ℂ} (hw : w ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    aeval (Complex.ellipseExteriorMap d a b w)
        (faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j) =
      w ^ j + (Complex.faberC1 a b : ℂ) ^ j * w ^ (-(j : ℤ)) := by
  have hγ : Complex.faberCapacity a b ≠ 0 := by
    rw [Complex.faberCapacity_def]; exact div_ne_zero hab two_ne_zero
  simpa only [Complex.ellipseExteriorMap_apply] using
    aeval_faberEllipsePoly_exterior d hγ (Complex.faberC1 a b) hw hj

/-- Chebyshev equivalence: for $\gamma \neq 0$, $c_f \neq 0$, $c_1 = c_f^2 / (4\gamma^2)$, and
$j \ge 1$, `aeval z (faberEllipsePoly d γ c₁ j) = 2 * (c_f / (2 * γ)) ^ j * T_j((z - d) / c_f)`.
-/
theorem aeval_faberEllipsePoly_eq_chebyshevT (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {c₁ : ℝ}
    {c_f : ℂ} (hc_f : c_f ≠ 0) (hc₁ : (c₁ : ℂ) = c_f ^ 2 / (4 * (γ : ℂ) ^ 2))
    (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    aeval z (faberEllipsePoly d γ c₁ j) =
      2 * (c_f / (2 * (γ : ℂ))) ^ j * (Chebyshev.T ℂ (j : ℤ)).eval ((z - (d : ℂ)) / c_f) := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  set α : ℂ := c_f / (2 * (γ : ℂ))
  set u : ℂ := (z - (d : ℂ)) / c_f
  have hF1 : aeval z (faberEllipsePoly d γ c₁ 1) = 2 * α * u := by
    rw [aeval_faberEllipsePoly_one, Complex.real_smul,
      show (algebraMap ℝ ℂ) d = (d : ℂ) from rfl, Complex.ofReal_inv]
    dsimp only [α, u]; field_simp [hγC, hc_f]
  have hα2 : (c₁ : ℂ) = α ^ 2 := by rw [hc₁]; dsimp only [α]; ring
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | _ | n
    · omega
    · simp only [Nat.zero_add, Nat.cast_one, Chebyshev.T_one, eval_X, pow_one, hF1]
    · rw [aeval_faberEllipsePoly_two, hF1, Complex.real_smul,
        show ((0 + 1 + 1 : ℕ) : ℤ) = 2 by rfl, Chebyshev.T_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat, mul_one, hα2]
      ring
    · rw [aeval_faberEllipsePoly_recurrence, hF1, Complex.real_smul,
        ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega)]
      have hT : (Chebyshev.T ℂ ((n + 3 : ℕ) : ℤ)).eval u =
          2 * u * (Chebyshev.T ℂ ((n + 2 : ℕ) : ℤ)).eval u -
            (Chebyshev.T ℂ ((n + 1 : ℕ) : ℤ)).eval u := by
        rw [show ((n + 3 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 by omega, Chebyshev.T_add_two]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X,
          show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega]
      rw [show (n + 1 + 1 + 1 : ℕ) = n + 3 by omega, show (n + 1 + 1 : ℕ) = n + 2 by omega,
        hT, hα2, show n + 3 = (n + 1) + 2 by omega, show n + 2 = (n + 1) + 1 by omega,
        pow_add, pow_add, pow_one]
      ring

/-- Exact Chebyshev roots $r_k = d + c_f \cos\bigl(\frac{1 + 2 k}{2 j}\pi\bigr)$ of
`Polynomial.faberEllipsePoly d γ c₁ j` ($j \ge 1$). -/
theorem aeval_faberEllipsePoly_root_eq_zero (d : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {c₁ : ℝ}
    {c_f : ℂ} (hc_f : c_f ≠ 0) (hc₁ : (c₁ : ℂ) = c_f ^ 2 / (4 * (γ : ℂ) ^ 2))
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    aeval ((d : ℂ) + c_f * (Real.cos ((1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ))) : ℂ))
      (faberEllipsePoly d γ c₁ j) = 0 := by
  rw [aeval_faberEllipsePoly_eq_chebyshevT d hγ hc_f hc₁ _ hj]
  have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (((d : ℂ) + c_f *
      (Real.cos ((1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ))) : ℂ) - (d : ℂ)) / c_f) =
      (Real.cos ((1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ))) : ℂ) := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc_f]
  rw [harg, ← Chebyshev.complex_ofReal_eval_T, Chebyshev.T_real_cos, Int.cast_natCast]
  have hcos : Real.cos ((j : ℝ) * ((1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ)))) = 0 := by
    rw [show (j : ℝ) * ((1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ))) =
        (k : ℕ) * Real.pi + Real.pi / 2 by field_simp [hjR]; ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  simp [hcos]

/-- For $j \ge 1$ and $c_f \neq 0$, the $j$ Chebyshev roots $r_k$ ($k < j$) of
`Polynomial.faberEllipsePoly` are pairwise distinct. -/
theorem faberEllipsePoly_root_injOn (d : ℝ) (c_f : ℂ) (hc_f : c_f ≠ 0) (j : ℕ) :
    Set.InjOn
      (fun k : ℕ ↦ (d : ℂ) + c_f * (Real.cos ((1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ))) : ℂ))
      (Set.Iio j) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rcases eq_or_ne j 0 with rfl | hj0
  · simp at hk₁
  have hjR : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
  have hcos_eq : Real.cos ((1 + 2 * (k₁ : ℝ)) * Real.pi / (2 * (j : ℝ))) =
      Real.cos ((1 + 2 * (k₂ : ℝ)) * Real.pi / (2 * (j : ℝ))) :=
    Complex.ofReal_injective (mul_left_cancel₀ hc_f (add_left_cancel heq))
  have hmem : ∀ k ∈ Set.Iio j,
      (1 + 2 * (k : ℝ)) * Real.pi / (2 * (j : ℝ)) ∈ Set.Icc 0 Real.pi := fun k hk ↦ by
    have hk_le : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  have hlin := Real.injOn_cos (hmem k₁ hk₁) (hmem k₂ hk₂) hcos_eq
  have hmul := congrArg (· * (2 * (j : ℝ))) hlin
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hmul
  exact Nat.cast_injective (by nlinarith [Real.pi_pos] : (k₁ : ℝ) = k₂)

section EllipseSupBound

private lemma add_div_le_one_add_of_mem_Icc {α x : ℝ} (hα : 0 < α) (hx1 : α ≤ x) (hx2 : x ≤ 1) :
    x + α / x ≤ 1 + α := by
  have hx0 : 0 < x := hα.trans_le hx1
  have hgap : (1 - x) * (x - α) / x = 1 + α - (x + α / x) := by field_simp [hx0.ne']; ring
  linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hx1)) hx0.le]

/-- Uniform sup-norm bound on `Complex.closedFaberEllipse (d : ℂ) a b` for $0 < a, b$ and
$j \ge 1$: $\|F_j(z)\| \le 1 + |c_1|^j$. -/
theorem norm_aeval_faberEllipsePoly_le (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : z ∈ Complex.closedFaberEllipse (d : ℂ) a b) :
    ‖aeval z (faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j)‖ ≤
      1 + |Complex.faberC1 a b| ^ j := by
  by_cases hne : a = b
  · subst hne
    rw [Complex.faberCapacity_self, Complex.faberC1_self, abs_zero, zero_pow (by omega), add_zero,
      faberEllipsePoly_zero_c1, smul_eq_C_mul, map_pow, map_mul, map_sub, aeval_X, aeval_C,
      aeval_C, show (algebraMap ℝ ℂ) a⁻¹ = ((a⁻¹ : ℝ) : ℂ) from rfl,
      show (algebraMap ℝ ℂ) d = (d : ℂ) from rfl]
    rw [Complex.closedFaberEllipse_self (d : ℂ) ha, Metric.mem_closedBall, dist_eq_norm] at hz
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    exact pow_le_one₀ (by positivity) (by rw [← div_eq_inv_mul]; exact (div_le_one ha).mpr hz)
  · obtain ⟨w, hw1, hw2, rfl⟩ :=
      Complex.exists_ellipseExteriorMap_eq_of_mem_closedFaberEllipse d ha hb hne hz
    set c₁ : ℝ := Complex.faberC1 a b
    have hc₁_pos : 0 < |c₁| := abs_pos.mpr (Complex.faberC1_ne_zero ha hb hne)
    have hc₁_lt : |c₁| < 1 := Complex.abs_faberC1_lt_one ha hb
    have hsqrt_le : |c₁| ≤ Real.sqrt |c₁| :=
      (Real.le_sqrt (abs_nonneg c₁) hc₁_pos.le).mpr (by nlinarith)
    have hw_low : |c₁| ≤ ‖w‖ := hsqrt_le.trans hw1
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hc₁_pos.trans_le hw_low).ne'
    rw [aeval_faberEllipsePoly_ellipseExteriorMap d (add_pos ha hb).ne' hw_ne hj]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_zpow, zpow_neg,
      zpow_natCast, ← div_eq_mul_inv]
    exact add_div_le_one_add_of_mem_Icc (pow_pos hc₁_pos j)
      (pow_le_pow_left₀ hc₁_pos.le hw_low j) (pow_le_one₀ (norm_nonneg w) hw2)

/-- Uniform $2$-bound on `Complex.closedFaberEllipse (d : ℂ) a b` for all $j \in \mathbb{N}$. -/
theorem norm_aeval_faberEllipsePoly_le_two (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (j : ℕ) {z : ℂ} (hz : z ∈ Complex.closedFaberEllipse (d : ℂ) a b) :
    ‖aeval z (faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j)‖ ≤ 2 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have h1 := norm_aeval_faberEllipsePoly_le d ha hb (Nat.one_le_iff_ne_zero.mpr hj) hz
    linarith [pow_le_one₀ (abs_nonneg (Complex.faberC1 a b)) (Complex.abs_faberC1_lt_one ha hb).le
      (n := j)]

/-- Exact vertex norm attainment on the horizontal axis when $0 < b \le a$ ($j \ge 1$). -/
theorem norm_aeval_faberEllipsePoly_vertex_horiz (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a) {j : ℕ} (hj : 1 ≤ j) :
    ‖aeval ((d : ℂ) + (a : ℂ))
        (faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j)‖ =
      1 + |Complex.faberC1 a b| ^ j := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have h1 : Complex.ellipseExteriorMap d a b 1 = (d : ℂ) + (a : ℂ) := by
    simpa [Real.cos_zero, Real.sin_zero] using Complex.ellipseExteriorMap_exp_ofReal_mul_I d hab 0
  rw [← h1, aeval_faberEllipsePoly_ellipseExteriorMap d hab one_ne_zero hj]
  have hc₁ : 0 ≤ Complex.faberC1 a b := Complex.faberC1_nonneg ha hb hba
  rw [one_pow, one_zpow, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_nonneg hc₁]

/-- Exact vertex norm attainment on the vertical axis when $0 < a \le b$ ($j \ge 1$). -/
theorem norm_aeval_faberEllipsePoly_vertex_vert (d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) {j : ℕ} (hj : 1 ≤ j) :
    ‖aeval ((d : ℂ) + (b : ℂ) * Complex.I)
        (faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j)‖ =
      1 + |Complex.faberC1 a b| ^ j := by
  have hsum : a + b ≠ 0 := (add_pos ha hb).ne'
  have hI : Complex.ellipseExteriorMap d a b Complex.I = (d : ℂ) + (b : ℂ) * Complex.I := by
    have h := Complex.ellipseExteriorMap_exp_ofReal_mul_I d hsum (Real.pi / 2)
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
    simpa [mul_comm Complex.I _] using h
  rw [← hI, aeval_faberEllipsePoly_ellipseExteriorMap d hsum Complex.I_ne_zero hj]
  have hc₁ : Complex.faberC1 a b ≤ 0 := Complex.faberC1_nonpos ha hb hab
  have hpow_neg : Complex.I ^ (-(j : ℤ)) = (-1 : ℂ) ^ j * Complex.I ^ j := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_I,
      show -Complex.I = (-1 : ℂ) * Complex.I by ring, mul_pow]
  rw [hpow_neg, ← mul_assoc, ← mul_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, mul_neg_one, show Complex.I ^ j + ((-Complex.faberC1 a b : ℝ) : ℂ) ^ j *
      Complex.I ^ j = Complex.I ^ j * (1 + ((-Complex.faberC1 a b : ℝ) : ℂ) ^ j) by ring,
    norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg zero_le_one (pow_nonneg (neg_nonneg.mpr hc₁) j)),
    abs_of_nonpos hc₁]

end EllipseSupBound

end Polynomial

/-! ### 3. Contour Faber Coefficients & Uniform Faber Series on Ellipses -/

namespace Complex

section EllipseFaberSeries

/-- Contour integral formula for ellipse Faber coefficients when $a + b \neq 0$. -/
theorem faberCoeff_ellipseExteriorMap_eq_integral (d : ℝ) {a b : ℝ} (hab : a + b ≠ 0)
    (f : ℂ → ℂ) (j : ℕ) :
    faberCoeff f (ellipseExteriorMap d a b) 1 j =
      ∫ θ in (0 : ℝ)..1,
        f ((d : ℂ) + ((a * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) +
            I * ((b * Real.sin (2 * Real.pi * θ) : ℝ) : ℂ)) *
          Complex.exp (-I * (j : ℂ) * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2piC : (2 * (Real.pi : ℂ) : ℂ) ≠ 0 := by exact_mod_cast h2pi
  have h2piI : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 := mul_ne_zero h2piC I_ne_zero
  rw [faberCoeff_def, circleIntegral]
  have hrescale := intervalIntegral.integral_comp_mul_left
    (fun φ : ℝ ↦ deriv (circleMap 0 1) φ •
      (f (ellipseExteriorMap d a b (circleMap 0 1 φ)) / (circleMap 0 1 φ) ^ (j + 1)))
    h2pi (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one] at hrescale
  calc (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap 0 1) φ •
            (f (ellipseExteriorMap d a b (circleMap 0 1 φ)) / (circleMap 0 1 φ) ^ (j + 1))
      = (2 * (Real.pi : ℂ) * I)⁻¹ * ((2 * Real.pi) • ∫ θ in (0 : ℝ)..1,
          deriv (circleMap 0 1) (2 * Real.pi * θ) •
            (f (ellipseExteriorMap d a b (circleMap 0 1 (2 * Real.pi * θ))) /
              (circleMap 0 1 (2 * Real.pi * θ)) ^ (j + 1))) := by
        rw [hrescale, smul_inv_smul₀ h2pi]
    _ = ∫ θ in (0 : ℝ)..1, (2 * (Real.pi : ℂ) * I)⁻¹ * ((2 * (Real.pi : ℂ)) *
          (deriv (circleMap 0 1) (2 * Real.pi * θ) •
            (f (ellipseExteriorMap d a b (circleMap 0 1 (2 * Real.pi * θ))) /
              (circleMap 0 1 (2 * Real.pi * θ)) ^ (j + 1)))) := by
        rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [Complex.real_smul]; push_cast; simp only [mul_assoc]
    _ = ∫ θ in (0 : ℝ)..1,
          f ((d : ℂ) + ((a * Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) +
              I * ((b * Real.sin (2 * Real.pi * θ) : ℝ) : ℂ)) *
            Complex.exp (-I * (j : ℂ) * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hcm : circleMap 0 1 (2 * Real.pi * θ) = Complex.exp ((2 * Real.pi * θ : ℝ) * I) := by
          simp [circleMap]
        have hdcm : deriv (circleMap 0 1) (2 * Real.pi * θ) =
            Complex.exp ((2 * Real.pi * θ : ℝ) * I) * I := by rw [deriv_circleMap, hcm]
        have hexp_neg : Complex.exp (-I * (j : ℂ) * ((2 * Real.pi * θ : ℝ) : ℂ)) =
            (Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * I) ^ j)⁻¹ := by
          rw [← exp_natCast_mul, ← Complex.exp_neg]; congr 1; ring
        rw [hcm, ellipseExteriorMap_exp_ofReal_mul_I d hab, hdcm, smul_eq_mul, hexp_neg, pow_succ]
        field_simp [h2piI, Complex.exp_ne_zero _]

private theorem faberCoeff_eq_circleLaurentCoeff (f ψ : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    faberCoeff f ψ r j = TauCeti.circleLaurentCoeff (f ∘ ψ) 0 r (j : ℤ) := by
  rw [faberCoeff_def, TauCeti.circleLaurentCoeff_def]
  simp only [smul_eq_mul, Function.comp_apply, sub_zero]; congr 1
  refine circleIntegral.integral_congr hr fun w _ ↦ ?_
  rw [show -((j : ℤ)) - 1 = -((j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv,
    mul_comm]

private theorem hasLaurentSeriesOnAnnulus_ellipseExteriorMap (d : ℝ) {a b R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hR : max a b < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (d : ℂ) R)) :
    let c₁ := faberC1 a b
    let γ := faberCapacity a b
    let r₀ := 1 + (R - max a b) / (2 * γ)
    let r_ := |c₁| / r₀
    0 < r_ ∧ r_ < |c₁| ∧ 1 < r₀ ∧
      TauCeti.HasLaurentSeriesOnAnnulus (f ∘ ellipseExteriorMap d a b)
        (TauCeti.circleLaurentCoeff (f ∘ ellipseExteriorMap d a b) 0 1) 0 r_
        (ENNReal.ofReal r₀) ∧
      ∀ n : ℤ, TauCeti.circleLaurentCoeff (f ∘ ellipseExteriorMap d a b) 0 1 (-n) =
        (c₁ : ℂ) ^ n * TauCeti.circleLaurentCoeff (f ∘ ellipseExteriorMap d a b) 0 1 n := by
  set c₁ : ℝ := faberC1 a b; set γ : ℝ := faberCapacity a b; set M : ℝ := max a b
  have hγ : 0 < γ := faberCapacity_pos ha hb
  have hc₁_ne : c₁ ≠ 0 := faberC1_ne_zero ha hb hne
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁_ne
  set r₀ : ℝ := 1 + (R - M) / (2 * γ)
  have hr₀ : 1 < r₀ := by dsimp [r₀]; linarith [div_pos (sub_pos.mpr hR) (mul_pos two_pos hγ)]
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  set r_ : ℝ := |c₁| / r₀
  have hr_pos : 0 < r_ := div_pos hc₁_pos hr₀_pos
  have hr_lt_c₁ : r_ < |c₁| := div_lt_self hc₁_pos hr₀
  have hr_lt_one : r_ < 1 := hr_lt_c₁.trans (abs_faberC1_lt_one ha hb)
  let A : Set ℂ := eball (0 : ℂ) (ENNReal.ofReal r₀) \ closedBall (0 : ℂ) r_
  have hA_bounds : ∀ w ∈ A, r_ < ‖w‖ ∧ ‖w‖ < r₀ := fun w hw ↦ by
    refine ⟨lt_of_not_ge (by simpa [mem_closedBall] using hw.2), ?_⟩
    have hed : edist w 0 < ENNReal.ofReal r₀ := hw.1
    rw [edist_zero_right, eNorm_eq_nnNorm] at hed; exact ENNReal.coe_lt_ofReal.mp hed
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_bounds 0 h0).1; simp only [norm_zero] at this; linarith
  have hmaps : MapsTo (ellipseExteriorMap d a b) A (ball (d : ℂ) R) := by
    intro w hw; obtain ⟨hw1, hw2⟩ := hA_bounds w hw
    have hw_pos : 0 < ‖w‖ := hr_pos.trans hw1
    have hψ : ‖ellipseExteriorMap d a b w - (d : ℂ)‖ ≤ γ * ‖w‖ + |c₁| * γ * ‖w‖⁻¹ := by
      rw [ellipseExteriorMap_apply, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hγ.le, Real.norm_eq_abs, abs_mul, abs_of_pos hγ]
    have hrw_c₁ : |c₁| < r₀ * ‖w‖ := by
      have := mul_lt_mul_of_pos_left hw1 hr₀_pos; rwa [mul_div_cancel₀ _ hr₀_pos.ne'] at this
    have hpos_gap : 0 < γ * ((r₀ - ‖w‖) * (r₀ * ‖w‖ - |c₁|)) / (r₀ * ‖w‖) :=
      div_pos (mul_pos hγ (mul_pos (sub_pos.mpr hw2) (sub_pos.mpr hrw_c₁)))
        (mul_pos hr₀_pos hw_pos)
    have hgap : γ * (r₀ + |c₁| / r₀) - (γ * ‖w‖ + |c₁| * γ * ‖w‖⁻¹) =
        γ * ((r₀ - ‖w‖) * (r₀ * ‖w‖ - |c₁|)) / (r₀ * ‖w‖) := by
      field_simp [hr₀_pos.ne', hw_pos.ne']; ring
    have hM_eq : γ * (1 + |c₁|) = M := faberCapacity_mul_one_add_abs_faberC1 ha hb
    have hdiff_upper : γ * (r₀ + |c₁| / r₀) - M = γ * (r₀ - 1) * (1 - |c₁| / r₀) := by
      rw [← hM_eq]; field_simp [hr₀_pos.ne']; ring
    have hmul_le : γ * (r₀ - 1) * (1 - |c₁| / r₀) ≤ γ * (r₀ - 1) * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg hc₁_pos.le hr₀_pos.le))
        (mul_nonneg hγ.le (sub_nonneg.mpr hr₀.le))
    have hγr : γ * (r₀ - 1) = (R - M) / 2 := by dsimp [r₀]; field_simp [hγ.ne']; ring
    rw [mem_ball, dist_eq_norm]; linarith
  have hdiff : DifferentiableOn ℂ (f ∘ ellipseExteriorMap d a b) A :=
    hf.comp (differentiableOn_ellipseExteriorMap d a b h0_notMem) hmaps
  have hser := hdiff.hasLaurentSeriesOnAnnulus hr_pos.le hr_lt_one
    ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hr₀)
  set α := TauCeti.circleLaurentCoeff (f ∘ ellipseExteriorMap d a b) 0 1
  have hser_symm : TauCeti.HasLaurentSeriesOnAnnulus (f ∘ ellipseExteriorMap d a b)
      (fun n : ℤ ↦ (c₁ : ℂ) ^ (-n) * α (-n)) 0 r_ (ENNReal.ofReal r₀) := by
    rw [TauCeti.hasLaurentSeriesOnAnnulus_iff]
    refine ⟨hr_pos.le, hser.r_lt, fun w hw ↦ ?_⟩
    obtain ⟨hw1, hw2⟩ := hA_bounds w hw
    have hw_pos : 0 < ‖w‖ := hr_pos.trans hw1
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
    let u : ℂ := (c₁ : ℂ) / w
    have hu_norm : ‖u‖ = |c₁| / ‖w‖ := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have huA : u ∈ A := ⟨by
      rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      refine ENNReal.coe_lt_ofReal.mpr ?_
      rw [coe_nnNorm, hu_norm, div_lt_iff₀ hw_pos]
      have := (div_lt_iff₀ hr₀_pos).mp hw1; linarith,
      by rw [mem_closedBall, dist_zero_right, hu_norm, not_le]
         dsimp only [r_]; rw [div_lt_div_iff₀ hr₀_pos hw_pos]
         exact mul_lt_mul_of_pos_left hw2 hc₁_pos⟩
    have hsum_u := hser.hasSum huA
    rw [show (f ∘ ellipseExteriorMap d a b) u = (f ∘ ellipseExteriorMap d a b) w from
      congrArg f (ellipseExteriorMap_div d a b hc₁_ne hw_ne)] at hsum_u
    rw [← (Equiv.neg ℤ).hasSum_iff]
    refine hsum_u.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, sub_zero, smul_eq_mul, u, zpow_neg,
      neg_neg, inv_inv, div_eq_mul_inv]
    rw [mul_zpow, inv_zpow, mul_left_comm (w ^ n)⁻¹, mul_assoc]
  have hcoeff_eq : α = fun n : ℤ ↦ (c₁ : ℂ) ^ (-n) * α (-n) := hser.coeff_unique hser_symm
  refine ⟨hr_pos, hr_lt_c₁, hr₀, hser, fun n ↦ ?_⟩
  have hn := congrFun hcoeff_eq n; have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁_ne
  calc α (-n) = (c₁ : ℂ) ^ n * ((c₁ : ℂ) ^ (-n) * α (-n)) := by
        rw [← mul_assoc, ← zpow_add₀ hc₁C, add_neg_cancel, zpow_zero, one_mul]
    _ = (c₁ : ℂ) ^ n * α n := by rw [← hn]

/-- **Absolute summability of ellipse Faber coefficients** for `DifferentiableOn ℂ f (ball d R)`
when `0 < a`, `0 < b`, and `max a b < R`. -/
theorem summable_norm_faberCoeff_ellipseExteriorMap_of_differentiableOn_ball {f : ℂ → ℂ}
    {d a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : max a b < R)
    (hf : DifferentiableOn ℂ f (ball (d : ℂ) R)) :
    Summable (fun j : ℕ ↦ ‖faberCoeff f (ellipseExteriorMap d a b) 1 j‖) := by
  by_cases hne : a = b
  · subst hne
    have hcoeff : faberCoeff f (ellipseExteriorMap d a a) 1 =
        faberCoeff f (diskExteriorMap (d : ℂ) a) 1 := by
      ext1 j; rw [faberCoeff_def, faberCoeff_def]; simp_rw [ellipseExteriorMap_self]
    rw [hcoeff]
    exact summable_norm_faberCoeff_diskExteriorMap ha (by simpa using hR) hf
  · obtain ⟨-, hr_lt_c₁, hr₀, hser, -⟩ :=
      hasLaurentSeriesOnAnnulus_ellipseExteriorMap d ha hb hne hR hf
    have hnorm := hser.summable_norm_mul_zpow (hr_lt_c₁.trans (abs_faberC1_lt_one ha hb))
      ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr₀)).mpr hr₀)
    refine (hnorm.comp_injective Int.ofNat_injective).congr fun j ↦ ?_
    simp [faberCoeff_eq_circleLaurentCoeff _ _ zero_le_one]

/-- **Unconditional uniform Faber series on ellipses** for `DifferentiableOn ℂ f (ball d R)`
when `0 < a`, `0 < b`, and `max a b < R`. -/
theorem hasUniformFaberSeries_faberEllipsePoly_of_differentiableOn_ball {f : ℂ → ℂ}
    {d a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : max a b < R)
    (hf : DifferentiableOn ℂ f (ball (d : ℂ) R)) :
    HasUniformFaberSeries (closedFaberEllipse (d : ℂ) a b) f
      (fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ))
      (faberCoeff f (ellipseExteriorMap d a b) 1) := by
  by_cases hne : a = b
  · subst hne
    have hdisk := hasUniformFaberSeries_diskFaberPoly ha (by simpa using hR) hf
    have hF : (fun j ↦ (faberEllipsePoly d (faberCapacity a a) (faberC1 a a) j).map
        (algebraMap ℝ ℂ)) = diskFaberPoly (d : ℂ) a := by
      ext1 j; rw [faberCapacity_self, faberC1_self, map_faberEllipsePoly_zero_c1]
    have hcoeff : faberCoeff f (ellipseExteriorMap d a a) 1 =
        faberCoeff f (diskExteriorMap (d : ℂ) a) 1 := by
      ext1 j; rw [faberCoeff_def, faberCoeff_def]; simp_rw [ellipseExteriorMap_self]
    rwa [closedFaberEllipse_self (d : ℂ) ha, hF, hcoeff]
  · rw [hasUniformFaberSeries_iff]
    refine ⟨fun j ↦ (natDegree_map_le).trans (natDegree_faberEllipsePoly_le _ _ _ j), ?_⟩
    obtain ⟨hr_pos, hr_lt_c₁, hr₀, hser, hsymm⟩ :=
      hasLaurentSeriesOnAnnulus_ellipseExteriorMap d ha hb hne hR hf
    set γ : ℝ := faberCapacity a b; set c₁ : ℝ := faberC1 a b
    set r_ := |c₁| / (1 + (R - max a b) / (2 * γ)); set r₀ := 1 + (R - max a b) / (2 * γ)
    set α := TauCeti.circleLaurentCoeff (f ∘ ellipseExteriorMap d a b) 0 1
    have hsum_pt : ∀ z ∈ closedFaberEllipse (d : ℂ) a b,
        (∑' j : ℕ, faberCoeff f (ellipseExteriorMap d a b) 1 j *
          ((faberEllipsePoly d γ c₁ j).map (algebraMap ℝ ℂ)).eval z) = f z := fun z hz ↦ by
      obtain ⟨w, hw1, hw2, hwz⟩ :=
        exists_ellipseExteriorMap_eq_of_mem_closedFaberEllipse d ha hb hne hz
      have hsqrt_le : |c₁| ≤ Real.sqrt |c₁| := (Real.le_sqrt (abs_nonneg c₁)
        (abs_nonneg c₁)).mpr (by nlinarith [(abs_faberC1_lt_one ha hb).le])
      have hw_gt : r_ < ‖w‖ := hr_lt_c₁.trans_le (hsqrt_le.trans hw1)
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hr_pos.trans hw_gt).ne'
      have hw_ann : w ∈ eball (0 : ℂ) (ENNReal.ofReal r₀) \ closedBall (0 : ℂ) r_ :=
        ⟨by rw [mem_eball, edist_zero_right, eNorm_eq_nnNorm]
            exact ENNReal.coe_lt_ofReal.mpr (hw2.trans_lt hr₀),
          by rw [mem_closedBall, dist_zero_right, not_le]; exact hw_gt⟩
      have hneg' : HasSum (fun j : ℕ ↦ if j = 0 then (0 : ℂ) else w ^ (-(j : ℤ)) * α (-j))
          (TauCeti.laurentNegPart α 0 w) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          sub_zero]
        exact (hser.hasSum_laurentNegPart hw_ann.2).congr_fun fun n ↦ by
          simp only [sub_zero, smul_eq_mul, Nat.cast_succ]
      have hcomb := (hser.hasSum_laurentPosPart hw_ann.1).add hneg'
      rw [← hser.eq_laurentPosPart_add_laurentNegPart hw_ann, Function.comp_apply, hwz] at hcomb
      refine (hcomb.congr_fun fun j ↦ ?_).tsum_eq
      rw [faberCoeff_eq_circleLaurentCoeff _ _ zero_le_one]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [α]
      · simp only [hj0, ↓reduceIte, sub_zero, smul_eq_mul, hsymm (j : ℤ)]
        rw [← hwz, Polynomial.eval_map, ← Polynomial.aeval_def,
          aeval_faberEllipsePoly_ellipseExteriorMap d (add_pos ha hb).ne' hw_ne
            (Nat.one_le_iff_ne_zero.mpr hj0), zpow_neg, zpow_natCast, ← inv_pow, zpow_natCast]
        dsimp only [α, c₁]; ring
    have hsumm : Summable (fun j : ℕ ↦ 2 * ‖faberCoeff f (ellipseExteriorMap d a b) 1 j‖) :=
      (summable_norm_faberCoeff_ellipseExteriorMap_of_differentiableOn_ball ha hb hR hf).mul_left 2
    exact (tendstoUniformlyOn_tsum_nat hsumm fun j z hz ↦ by
      rw [norm_mul, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact (mul_le_mul_of_nonneg_left (norm_aeval_faberEllipsePoly_le_two d ha hb j hz)
        (norm_nonneg _)).trans_eq (mul_comm _ 2)).congr_right hsum_pt

/-- Sharp Kövari–Pommerenke tail bound on `Complex.closedFaberEllipse (d : ℂ) a b` using
$\|F_j\|_{\mathcal{E}} \le 1 + |c_1|^j$. -/
theorem norm_sub_eval_faberPartialSum_closedFaberEllipse_le {f : ℂ → ℂ} {coeff : ℕ → ℂ}
    {d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : HasUniformFaberSeries (closedFaberEllipse (d : ℂ) a b) f
      (fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ))
      coeff)
    (hsum : Summable (fun j ↦ ‖coeff j‖)) (m : ℕ) {z : ℂ}
    (hz : z ∈ closedFaberEllipse (d : ℂ) a b) :
    ‖f z - (faberPartialSum
        (fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ))
        coeff m).eval z‖ ≤
      ∑' j : ℕ, ‖coeff (m + 1 + j)‖ * (1 + |faberC1 a b| ^ (m + 1 + j)) := by
  let F : ℕ → ℂ[X] :=
    fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ)
  have hterm_le : ∀ j, ‖coeff j * (F j).eval z‖ ≤ 2 * ‖coeff j‖ := fun j ↦ by
    rw [norm_mul, mul_comm 2, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact mul_le_mul_of_nonneg_left
      (norm_aeval_faberEllipsePoly_le_two d ha hb j hz) (norm_nonneg _)
  have hsumm_norm : Summable (fun j ↦ ‖coeff j * (F j).eval z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hsum.mul_left 2)
  have hsumm : Summable (fun j ↦ coeff j * (F j).eval z) := hsumm_norm.of_norm
  have hfz : f z = ∑' j, coeff j * (F j).eval z :=
    tendsto_nhds_unique (hF.tendsto_at hz) hsumm.hasSum.tendsto_sum_nat
  have hsplit : ∑ j ∈ Finset.range (m + 1), coeff j * (F j).eval z +
      ∑' j, coeff (m + 1 + j) * (F (m + 1 + j)).eval z = ∑' j, coeff j * (F j).eval z := by
    simpa only [add_comm (m + 1)] using hsumm.sum_add_tsum_nat_add (m + 1)
  rw [hfz, ← hsplit, eval_faberPartialSum, add_sub_cancel_left]
  have hshift_norm : Summable (fun j ↦ ‖coeff (m + 1 + j) * (F (m + 1 + j)).eval z‖) := by
    simpa only [add_comm (m + 1)] using (summable_nat_add_iff (m + 1)).2 hsumm_norm
  have hshift_c : Summable (fun j ↦ 2 * ‖coeff (m + 1 + j)‖) := by
    simpa only [add_comm (m + 1)] using ((summable_nat_add_iff (m + 1)).2 hsum).mul_left 2
  have hbound_j : ∀ j : ℕ, ‖coeff (m + 1 + j) * (F (m + 1 + j)).eval z‖ ≤
      ‖coeff (m + 1 + j)‖ * (1 + |faberC1 a b| ^ (m + 1 + j)) := fun j ↦ by
    rw [norm_mul, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact mul_le_mul_of_nonneg_left (norm_aeval_faberEllipsePoly_le d ha hb (by omega) hz)
      (norm_nonneg _)
  have hdom : Summable (fun j ↦ ‖coeff (m + 1 + j)‖ * (1 + |faberC1 a b| ^ (m + 1 + j))) := by
    refine hshift_c.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    have h1 : 1 + |faberC1 a b| ^ (m + 1 + j) ≤ 2 := by
      linarith [pow_le_one₀ (abs_nonneg (faberC1 a b)) (abs_faberC1_lt_one ha hb).le
        (n := m + 1 + j)]
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_comm _ 2)
  exact (norm_tsum_le_tsum_norm hshift_norm).trans (hshift_norm.tsum_le_tsum hbound_j hdom)

/-- Finite-truncation Faber error bound on closed ellipses for $m \le M$. -/
theorem norm_sub_eval_faberPartialSum_closedFaberEllipse_le_finset_add (f : ℂ → ℂ)
    (coeff : ℕ → ℂ) {d a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) {m M : ℕ} (hmM : m ≤ M)
    (hrem : ∀ z ∈ closedFaberEllipse (d : ℂ) a b,
      ‖f z - (faberPartialSum
        (fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ))
        coeff M).eval z‖ ≤ ε)
    {z : ℂ} (hz : z ∈ closedFaberEllipse (d : ℂ) a b) :
    ‖f z - (faberPartialSum
        (fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ))
        coeff m).eval z‖ ≤
      (∑ j ∈ Finset.Ico (m + 1) (M + 1), ‖coeff j‖ * (1 + |faberC1 a b| ^ j)) + ε := by
  let F : ℕ → ℂ[X] :=
    fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ)
  have hsplit : (faberPartialSum F coeff M).eval z - (faberPartialSum F coeff m).eval z =
      ∑ j ∈ Finset.Ico (m + 1) (M + 1), coeff j * (F j).eval z := by
    rw [eval_faberPartialSum, eval_faberPartialSum,
      ← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ M + 1), add_sub_cancel_left]
  have htri : ‖f z - (faberPartialSum F coeff m).eval z‖ ≤
      ‖(faberPartialSum F coeff M).eval z - (faberPartialSum F coeff m).eval z‖ +
        ‖f z - (faberPartialSum F coeff M).eval z‖ := by
    rw [show f z - (faberPartialSum F coeff m).eval z =
      ((faberPartialSum F coeff M).eval z - (faberPartialSum F coeff m).eval z) +
        (f z - (faberPartialSum F coeff M).eval z) by ring]
    exact norm_add_le _ _
  have hsum_le : ‖(faberPartialSum F coeff M).eval z - (faberPartialSum F coeff m).eval z‖ ≤
      ∑ j ∈ Finset.Ico (m + 1) (M + 1), ‖coeff j‖ * (1 + |faberC1 a b| ^ j) := by
    rw [hsplit]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [norm_mul, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact mul_le_mul_of_nonneg_left
      (norm_aeval_faberEllipsePoly_le d ha hb (by rw [Finset.mem_Ico] at hj; omega) hz)
      (norm_nonneg _)
  exact htri.trans (add_le_add hsum_le (hrem z hz))

/-- Absolute summability of Faber coefficients of `Complex.exp` on any ellipse ($a, b > 0$). -/
theorem summable_norm_faberCoeff_exp_closedFaberEllipse (d : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    Summable (fun j : ℕ ↦ ‖faberCoeff Complex.exp (ellipseExteriorMap d a b) 1 j‖) :=
  summable_norm_faberCoeff_ellipseExteriorMap_of_differentiableOn_ball ha hb
    (lt_add_one (max a b)) Complex.differentiable_exp.differentiableOn

/-- Unconditional uniform Faber series expansion of `Complex.exp` on any closed ellipse
`Complex.closedFaberEllipse (d : ℂ) a b` ($a, b > 0$). -/
theorem hasUniformFaberSeries_exp_closedFaberEllipse (d : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    HasUniformFaberSeries (closedFaberEllipse (d : ℂ) a b) Complex.exp
      (fun j ↦ (faberEllipsePoly d (faberCapacity a b) (faberC1 a b) j).map (algebraMap ℝ ℂ))
      (faberCoeff Complex.exp (ellipseExteriorMap d a b) 1) :=
  hasUniformFaberSeries_faberEllipsePoly_of_differentiableOn_ball ha hb
    (lt_add_one (max a b)) Complex.differentiable_exp.differentiableOn
end EllipseFaberSeries
end Complex
/-! ### 4. Matrix Exponential Polynomial & Faber Error Bounds -/
namespace Matrix
section MatrixBounds
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma aeval_conj_eq {H P : Matrix n n ℂ} (hP : IsUnit P) (D : Matrix n n ℂ)
    (hH : H = P * D * P⁻¹) (q : ℂ[X]) :
    Polynomial.aeval H q = P * Polynomial.aeval D q * P⁻¹ := by
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  let φ : Matrix n n ℂ →ₐ[ℂ] Matrix n n ℂ :=
    { toFun := fun X ↦ P * X * P⁻¹
      map_one' := by simp [hPP]
      map_mul' := fun X Y ↦ by
        calc P * (X * Y) * P⁻¹ = P * X * 1 * Y * P⁻¹ := by
              simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = P * X * (P⁻¹ * P) * Y * P⁻¹ := by rw [hP'P]
          _ = (P * X * P⁻¹) * (P * Y * P⁻¹) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPP] }
  have hφ : φ D = H := hH.symm
  rw [← hφ]
  exact Polynomial.aeval_algHom_apply φ D q

private lemma aeval_diagonal_eq (μ : n → ℂ) (q : ℂ[X]) :
    Polynomial.aeval (diagonal μ) q = diagonal (fun i ↦ q.eval (μ i)) := by
  have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℂ) μ q
  change Polynomial.aeval (diagonal μ) q = diagonal (Polynomial.aeval μ q) at h
  rw [h]; congr 1; ext i; exact Polynomial.aeval_pi_apply₂ μ q i

private lemma diag_conj_eq {H P : Matrix n n ℂ} (hP : IsUnit P) {μ : n → ℂ}
    (hdiag : P⁻¹ * H * P = diagonal μ) : H = P * diagonal μ * P⁻¹ := by
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  calc H = (P * P⁻¹) * H * (P * P⁻¹) := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
    _ = P * (P⁻¹ * H * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = P * diagonal μ * P⁻¹ := by rw [hdiag]

/-- **Diagonalizable spectral error bound**: if $P^{-1} H P = \mathrm{diag}(\mu)$ and
$\|f(\mu_i) - q(\mu_i)\| \le M$, then
$\|P\,\mathrm{diag}(f(\mu))\,P^{-1} - q(H)\|_2 \le \|P\|_2 \|P^{-1}\|_2 M$. -/
theorem l2_opNorm_sub_aeval_le_of_diagonalizable (f : ℂ → ℂ) {H P : Matrix n n ℂ}
    (hP : IsUnit P) {μ : n → ℂ} (hdiag : P⁻¹ * H * P = diagonal μ) (q : ℂ[X])
    {M : ℝ} (hM : ∀ i, ‖f (μ i) - q.eval (μ i)‖ ≤ M) :
    ‖P * diagonal (fun i ↦ f (μ i)) * P⁻¹ - Polynomial.aeval H q‖ ≤ ‖P‖ * ‖P⁻¹‖ * M := by
  by_cases hn : IsEmpty n
  · have hzero : P * diagonal (fun i ↦ f (μ i)) * P⁻¹ - Polynomial.aeval H q = 0 :=
      Subsingleton.elim _ _
    have hP0 : P = 0 := Subsingleton.elim _ _
    rw [hzero, hP0, norm_zero, zero_mul, zero_mul]
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i₀)
    have hH : H = P * diagonal μ * P⁻¹ := diag_conj_eq hP hdiag
    have hsub : P * diagonal (fun i ↦ f (μ i)) * P⁻¹ - Polynomial.aeval H q =
        P * diagonal (fun i ↦ f (μ i) - q.eval (μ i)) * P⁻¹ := by
      rw [aeval_conj_eq hP (diagonal μ) hH q, aeval_diagonal_eq,
        ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    rw [hsub]
    have hdiag_norm : ‖diagonal (fun i ↦ f (μ i) - q.eval (μ i))‖ ≤ M := by
      rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hM0).mpr hM
    calc ‖P * diagonal (fun i ↦ f (μ i) - q.eval (μ i)) * P⁻¹‖
        ≤ ‖P * diagonal (fun i ↦ f (μ i) - q.eval (μ i))‖ * ‖P⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖P‖ * ‖diagonal (fun i ↦ f (μ i) - q.eval (μ i))‖) * ‖P⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖P‖ * M) * ‖P⁻¹‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag_norm (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖P‖ * ‖P⁻¹‖ * M := by ring

/-- **Diagonalizable matrix exponential error bound**: if $P^{-1} H P = \mathrm{diag}(\mu)$ and
$\|\exp(\mu_i) - q(\mu_i)\| \le M$, then $\|\exp(H) - q(H)\|_2 \le \|P\|_2 \|P^{-1}\|_2 M$. -/
theorem l2_opNorm_exp_sub_aeval_le_of_diagonalizable {H P : Matrix n n ℂ}
    (hP : IsUnit P) {μ : n → ℂ} (hdiag : P⁻¹ * H * P = diagonal μ) (q : ℂ[X])
    {M : ℝ} (hM : ∀ i, ‖Complex.exp (μ i) - q.eval (μ i)‖ ≤ M) :
    ‖NormedSpace.exp H - Polynomial.aeval H q‖ ≤ ‖P‖ * ‖P⁻¹‖ * M := by
  have hH : H = P * diagonal μ * P⁻¹ := diag_conj_eq hP hdiag
  have hexp : NormedSpace.exp H = P * diagonal (fun i ↦ Complex.exp (μ i)) * P⁻¹ := by
    conv_lhs => rw [hH]
    rw [Matrix.exp_conj P (diagonal μ) hP, Matrix.exp_diagonal, Pi.exp_def]
    simp_rw [Complex.exp_eq_exp_ℂ]
  rw [hexp]; exact l2_opNorm_sub_aeval_le_of_diagonalizable Complex.exp hP hdiag q hM

private lemma unitary_diagonal_mem_spectrum {H U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {μ : n → ℂ} (hdiag : star U * H * U = diagonal μ)
    (i : n) : μ i ∈ spectrum ℂ H := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  have hU_unit : IsUnit U :=
    ⟨⟨U, star U, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩, rfl⟩
  have hUstar_unit : IsUnit (star U) :=
    ⟨⟨star U, U, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.mem_unitaryGroup_iff.mp hU⟩, rfl⟩
  have hprod : IsUnit (star U * (μ i • (1 : Matrix n n ℂ) - H) * U) :=
    (hUstar_unit.mul hunit).mul hU_unit
  have heq : star U * (μ i • (1 : Matrix n n ℂ) - H) * U = diagonal (fun j ↦ μ i - μ j) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mem_unitaryGroup_iff'.mp hU, hdiag, smul_one_eq_diagonal, ← diagonal_sub]
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal] at hprod
  exact hprod.ne_zero (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (μ i)))

/-- **Normal-matrix exponential polynomial error bound**: for normal $H$ with
$\sigma(H) \subseteq S$, $\|\exp(H) - q(H)\|_2 \le M$. -/
theorem l2_opNorm_exp_sub_aeval_le_of_isStarNormal (H : Matrix n n ℂ) [IsStarNormal H]
    {S : Set ℂ} (hspec : spectrum ℂ H ⊆ S) (q : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ S, ‖Complex.exp z - q.eval z‖ ≤ M) :
    ‖NormedSpace.exp H - Polynomial.aeval H q‖ ≤ M := by
  obtain ⟨U, hU, μ, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal H
  have hU_unit : IsUnit U :=
    ⟨⟨U, star U, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff'.mp hU⟩, rfl⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hU)
  have hbound : ‖NormedSpace.exp H - Polynomial.aeval H q‖ ≤ ‖U‖ * ‖U⁻¹‖ * M :=
    l2_opNorm_exp_sub_aeval_le_of_diagonalizable hU_unit (by rwa [hU_inv]) q fun i ↦
      hM (μ i) (hspec (unitary_diagonal_mem_spectrum hU hdiag i))
  have hU_norm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, show Uᴴ * U = star U * U by rfl,
        Matrix.mem_unitaryGroup_iff'.mp hU]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUinv_norm : ‖U⁻¹‖ ≤ 1 := by
    rw [hU_inv, show star U = Uᴴ by rfl, Matrix.l2_opNorm_conjTranspose]; exact hU_norm
  have hcond : ‖U‖ * ‖U⁻¹‖ ≤ 1 :=
    (mul_le_mul hU_norm hUinv_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact hbound.trans (by nlinarith)

/-- Normal-matrix exponential polynomial error bound on `Complex.closedFaberEllipse (d : ℂ) a b`
(requiring no nonnegativity assumption on $M$). -/
theorem l2_opNorm_exp_sub_aeval_le_of_isStarNormal_closedFaberEllipse (H : Matrix n n ℂ)
    [IsStarNormal H] {d a b : ℝ}
    (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b) (q : ℂ[X]) {M : ℝ}
    (hM : ∀ z ∈ Complex.closedFaberEllipse (d : ℂ) a b, ‖Complex.exp z - q.eval z‖ ≤ M) :
    ‖NormedSpace.exp H - Polynomial.aeval H q‖ ≤ M :=
  l2_opNorm_exp_sub_aeval_le_of_isStarNormal H hspec q
    ((norm_nonneg _).trans (hM (d : ℂ) (Complex.center_mem_closedFaberEllipse (d : ℂ) a b))) hM

/-- **Normal-matrix Faber exponential series tail bound**. -/
theorem l2_opNorm_exp_sub_faberPartialSum_le_of_isStarNormal (H : Matrix n n ℂ) [IsStarNormal H]
    {d a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b) (m : ℕ) :
    let F : ℕ → ℂ[X] := fun j ↦
      (Polynomial.faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j).map
        (algebraMap ℝ ℂ)
    let coeff := Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap d a b) 1
    ‖NormedSpace.exp H - Polynomial.aeval H (Complex.faberPartialSum F coeff m)‖ ≤
      ∑' j : ℕ, ‖coeff (m + 1 + j)‖ * (1 + |Complex.faberC1 a b| ^ (m + 1 + j)) :=
  l2_opNorm_exp_sub_aeval_le_of_isStarNormal_closedFaberEllipse H hspec _ fun _ hz ↦
    Complex.norm_sub_eval_faberPartialSum_closedFaberEllipse_le ha hb
      (Complex.hasUniformFaberSeries_exp_closedFaberEllipse d ha hb)
      (Complex.summable_norm_faberCoeff_exp_closedFaberEllipse d ha hb) m hz

/-- **Normal-matrix finite-truncation Faber error bound** for $m \le M$. -/
theorem l2_opNorm_exp_sub_faberPartialSum_le_finset_add_of_isStarNormal (H : Matrix n n ℂ)
    [IsStarNormal H] {d a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hspec : spectrum ℂ H ⊆ Complex.closedFaberEllipse (d : ℂ) a b) {m M : ℕ} (hmM : m ≤ M)
    (hrem : ∀ z ∈ Complex.closedFaberEllipse (d : ℂ) a b,
      ‖Complex.exp z - (Complex.faberPartialSum
        (fun j ↦ (Polynomial.faberEllipsePoly d (Complex.faberCapacity a b)
          (Complex.faberC1 a b) j).map (algebraMap ℝ ℂ))
        (Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap d a b) 1) M).eval z‖ ≤
        ε / 2) :
    let F : ℕ → ℂ[X] := fun j ↦
      (Polynomial.faberEllipsePoly d (Complex.faberCapacity a b) (Complex.faberC1 a b) j).map
        (algebraMap ℝ ℂ)
    let coeff := Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap d a b) 1
    ‖NormedSpace.exp H - Polynomial.aeval H (Complex.faberPartialSum F coeff m)‖ ≤
      (∑ j ∈ Finset.Ico (m + 1) (M + 1), ‖coeff j‖ * (1 + |Complex.faberC1 a b| ^ j)) +
        ε / 2 :=
  l2_opNorm_exp_sub_aeval_le_of_isStarNormal_closedFaberEllipse H hspec _ fun _ hz ↦
    Complex.norm_sub_eval_faberPartialSum_closedFaberEllipse_le_finset_add Complex.exp _ ha hb
      hmM hrem hz

/-- **Telescoping matrix power bound for scaling and squaring**:
$\|A^s - B^s\|_2 \le s \cdot (\max(\|A\|_2, \|B\|_2))^{s - 1} \cdot \|A - B\|_2$. -/
theorem l2_opNorm_pow_sub_pow_le (A B : Matrix n n ℂ) (s : ℕ) :
    ‖A ^ s - B ^ s‖ ≤ (s : ℝ) * (max ‖A‖ ‖B‖) ^ (s - 1) * ‖A - B‖ := by
  set M : ℝ := max ‖A‖ ‖B‖
  have hA : ‖A‖ ≤ M := le_max_left _ _; have hB : ‖B‖ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  induction s with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : A ^ (k + 1) - B ^ (k + 1) = A * (A ^ k - B ^ k) + (A - B) * B ^ k := by
        rw [pow_succ', pow_succ', Matrix.mul_sub, Matrix.sub_mul]; abel
      have hBk : ‖B ^ k‖ ≤ M ^ k :=
        (norm_pow_le' B (Nat.pos_of_ne_zero hk)).trans (pow_le_pow_left₀ (norm_nonneg B) hB k)
      have hMpow : M * ((k : ℝ) * M ^ (k - 1)) = (k : ℝ) * M ^ k := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk1]
      calc ‖A ^ (k + 1) - B ^ (k + 1)‖
          ≤ ‖A * (A ^ k - B ^ k)‖ + ‖(A - B) * B ^ k‖ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖A‖ * ‖A ^ k - B ^ k‖ + ‖A - B‖ * ‖B ^ k‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ M * ((k : ℝ) * M ^ (k - 1) * ‖A - B‖) + ‖A - B‖ * M ^ k :=
            add_le_add (mul_le_mul hA ih (norm_nonneg _) hM)
              (mul_le_mul_of_nonneg_left hBk (norm_nonneg _))
        _ = ((k : ℝ) + 1) * M ^ k * ‖A - B‖ := by
            rw [← mul_assoc M _ ‖A - B‖, hMpow]; ring
        _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * ‖A - B‖ := by
            simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]

/-- **Scaling-and-squaring matrix exponential error bound** for $s \ge 1$. -/
theorem l2_opNorm_exp_sub_pow_le_of_scaling (H Q : Matrix n n ℂ) {s : ℕ} (hs : 1 ≤ s) :
    ‖NormedSpace.exp H - Q ^ s‖ ≤
      (s : ℝ) * (max ‖NormedSpace.exp (((s : ℂ)⁻¹) • H)‖ ‖Q‖) ^ (s - 1) *
        ‖NormedSpace.exp (((s : ℂ)⁻¹) • H) - Q‖ := by
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH : H = s • (((s : ℂ)⁻¹) • H) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ s, smul_smul, mul_inv_cancel₀ hsC, one_smul]
  have hexp : NormedSpace.exp H = (NormedSpace.exp (((s : ℂ)⁻¹) • H)) ^ s := by
    conv_lhs => rw [hH, Matrix.exp_nsmul]
  rw [hexp]; exact l2_opNorm_pow_sub_pow_le (NormedSpace.exp (((s : ℂ)⁻¹) • H)) Q s

end MatrixBounds
end Matrix
/-! ### 5. Non-Vacuity & Sharpness Witnesses -/
namespace Complex
section Witnesses
/-- Negative eccentricity witness for the vertical ellipse $a = 1, b = 2$:
`faberC1 1 2 = -1 / 3`. -/
theorem faberC1_one_two : faberC1 1 2 = -1 / 3 := by rw [faberC1_eq_div (by norm_num)]; norm_num

/-- Vertical ellipse witness ($d = 0, a = 1, b = 2$). -/
theorem exists_vertical_ellipse_witness :
    (1 : ℂ) ∈ closedFaberEllipse 0 1 2 ∧
    (2 : ℂ) * I ∈ closedFaberEllipse 0 1 2 ∧
    (2 : ℂ) ∉ closedFaberEllipse 0 1 2 ∧
    ‖aeval ((2 : ℂ) * I) (faberEllipsePoly 0 (faberCapacity 1 2) (faberC1 1 2) 2)‖ =
      1 + |faberC1 1 2| ^ 2 ∧
    ‖aeval (1 : ℂ) (faberEllipsePoly 0 (faberCapacity 1 2) (faberC1 1 2) 1)‖ <
      1 + |faberC1 1 2| ^ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [zero_add, Complex.ofReal_one] using
      add_ofReal_mem_closedFaberEllipse (0 : ℂ) one_pos (2 : ℝ)
  · simpa only [zero_add, Complex.ofReal_ofNat] using
      add_ofReal_mul_I_mem_closedFaberEllipse (0 : ℂ) (1 : ℝ) two_pos
  · rw [mem_closedFaberEllipse_iff]; norm_num
  · simpa using Polynomial.norm_aeval_faberEllipsePoly_vertex_vert 0 one_pos two_pos
      (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2)
  · rw [Polynomial.aeval_faberEllipsePoly_one, faberCapacity_def, faberC1_one_two]; norm_num
end Witnesses
end Complex
namespace Matrix
section Witnesses
open scoped Matrix.Norms.L2Operator
private def skewRotTwoFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => -2 | 1, 0 => 2 | 1, 1 => 0

private theorem isStarNormal_skewRotTwoFinTwo : IsStarNormal skewRotTwoFinTwo := by
  refine ⟨?_⟩; ext i j
  fin_cases i <;> fin_cases j <;> simp [skewRotTwoFinTwo, Matrix.mul_apply] <;> ring

private theorem spectrum_skewRotTwoFinTwo_subset :
    spectrum ℂ skewRotTwoFinTwo ⊆ Complex.closedFaberEllipse 0 1 2 := by
  intro z hz
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hz
  have hz' : z * z + 2 * 2 = 0 := by simpa [skewRotTwoFinTwo] using hz
  have hfac : (z - 2 * Complex.I) * (z + 2 * Complex.I) = 0 := by
    calc (z - 2 * Complex.I) * (z + 2 * Complex.I)
        = z * z - 4 * (Complex.I ^ 2) := by ring
      _ = z * z + 2 * 2 := by rw [Complex.I_sq]; ring
      _ = 0 := hz'
  rw [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hfac
  rcases hfac with rfl | rfl
  · simpa only [zero_add, Complex.ofReal_ofNat] using
      Complex.add_ofReal_mul_I_mem_closedFaberEllipse (0 : ℂ) (1 : ℝ) two_pos
  · simpa only [zero_sub, Complex.ofReal_ofNat] using
      Complex.sub_ofReal_mul_I_mem_closedFaberEllipse (0 : ℂ) (1 : ℝ) two_pos

/-- Non-Hermitian normal matrix witness on `Fin 2`: the skew-symmetric `2 × 2` rotation matrix
with entries `(0, -2)` and `(2, 0)` is normal, has non-real spectrum
`{± 2i} ⊆ closedFaberEllipse 0 1 2`, and satisfies the Faber exponential error bound. -/
theorem exists_isStarNormal_faber_witness :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, IsStarNormal H ∧
      spectrum ℂ H ⊆ Complex.closedFaberEllipse 0 1 2 ∧
      ∀ m : ℕ, ‖NormedSpace.exp H - Polynomial.aeval H (Complex.faberPartialSum
        (fun j ↦ (Polynomial.faberEllipsePoly 0 (Complex.faberCapacity 1 2)
          (Complex.faberC1 1 2) j).map (algebraMap ℝ ℂ))
        (Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap 0 1 2) 1) m)‖ ≤
        ∑' j : ℕ, ‖Complex.faberCoeff Complex.exp (Complex.ellipseExteriorMap 0 1 2) 1
          (m + 1 + j)‖ * (1 + |Complex.faberC1 1 2| ^ (m + 1 + j)) :=
  ⟨skewRotTwoFinTwo, isStarNormal_skewRotTwoFinTwo, spectrum_skewRotTwoFinTwo_subset, fun m ↦
    let _ := isStarNormal_skewRotTwoFinTwo
    l2_opNorm_exp_sub_faberPartialSum_le_of_isStarNormal skewRotTwoFinTwo one_pos two_pos
      spectrum_skewRotTwoFinTwo_subset m⟩

/-- Negative witness for `IsStarNormal`: the `2 × 2` Jordan nilpotent matrix `E_{0,1}`
is not normal. -/
theorem exists_not_isStarNormal_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, ¬ IsStarNormal H := by
  refine ⟨Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0, fun h ↦ ?_⟩
  have hcomm := congr_fun (congr_fun h.star_comm_self.eq 0) 0
  simp [Matrix.mul_apply] at hcomm

end Witnesses

end Matrix
