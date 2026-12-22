module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

/-!
# Neural Network Gaussian Process Activation Kernels and Bivariate Covariance Matrices

This module defines the closed-form bivariate Gaussian activation kernels for error-function
(`TauCeti.Real.erf`), Gaussian-derivative, rectified linear unit ($\mathrm{ReLU}$), and Heaviside
step activations, together with the $2 \times 2$ covariance matrix parameterization
`PaperLib.ProbabilityTheory.covMat2` and their elementary algebraic, symmetry, diagonal,
collinear, orthogonal, and positive-definiteness properties, all proved under standard Lean axioms:

1. **Activation Kernel Definitions**:
   `PaperLib.ProbabilityTheory.erfActivationKernel`,
   `PaperLib.ProbabilityTheory.erfDerivActivationKernel`,
   `PaperLib.ProbabilityTheory.arcCosineAngle`, `PaperLib.ProbabilityTheory.reluActivationKernel`,
   and `PaperLib.ProbabilityTheory.reluDerivActivationKernel`, accompanied by defining unfold
   lemmas (`_def`).
2. **Symmetry, Specializations, and Range Bounds**:
   variance-exchange symmetry (`_comm`), covariance sign-flip identities (`_neg_right`), diagonal
   evaluations at $u = v = c$ (`_self`), same-sign and opposite-sign collinear specializations at
   $c = \pm\sqrt{uv}$, orthogonal ($c = 0$) evaluations, the algebraic simplification
   `PaperLib.ProbabilityTheory.reluActivationKernel_eq_of_sq_le`, and uniform range bounds.
3. **Bivariate Covariance Matrices**:
   `PaperLib.ProbabilityTheory.covMat2` with entry `@[simp]` lemmas, symmetry, determinant formula
   `PaperLib.ProbabilityTheory.covMat2_det`, and necessary-and-sufficient
   positive-semidefiniteness and positive-definiteness characterizations
   `PaperLib.ProbabilityTheory.posSemidef_covMat2_iff` and
   `PaperLib.ProbabilityTheory.posDef_covMat2_iff`.

## Main definitions

* `PaperLib.ProbabilityTheory.erfActivationKernel`,
  `PaperLib.ProbabilityTheory.erfDerivActivationKernel`,
  `PaperLib.ProbabilityTheory.arcCosineAngle`,
  `PaperLib.ProbabilityTheory.reluActivationKernel`,
  `PaperLib.ProbabilityTheory.reluDerivActivationKernel`: closed-form neural network Gaussian
  process activation kernels and arc-cosine angle.
* `PaperLib.ProbabilityTheory.covMat2`: $2 \times 2$ symmetric covariance matrix parameterization
  on `Fin 2`.

## Main results

* `PaperLib.ProbabilityTheory.erfActivationKernel_comm`,
  `PaperLib.ProbabilityTheory.reluActivationKernel_comm`,
  `PaperLib.ProbabilityTheory.reluDerivActivationKernel_comm`: variance-exchange symmetry of the
  activation kernels, together with diagonal, collinear, orthogonal, and range properties.
* `PaperLib.ProbabilityTheory.reluActivationKernel_eq_of_sq_le`: closed-form expression for
  $\kappa_{\mathrm{ReLU}}(u, v, c)$ without trigonometric evaluations of $\theta$ in the $\sin$
  term.
* `PaperLib.ProbabilityTheory.covMat2_det`,
  `PaperLib.ProbabilityTheory.posSemidef_covMat2_iff`,
  `PaperLib.ProbabilityTheory.posDef_covMat2_iff`: determinant identity and
  positive-(semi)definiteness characterizations for `PaperLib.ProbabilityTheory.covMat2`.

## References

* R. M. Neal, *Bayesian Learning for Neural Networks*, Springer, 1996,
  doi:10.1007/978-1-4612-0745-0.
* Y. Cho and L. K. Saul, *Analysis and Extension of Arc-Cosine Kernels for Large Margin
  Classification*, 2011, arXiv:1112.3712.
* J. Lee, Y. Bahri, R. Novak, S. S. Schoenholz, J. Pennington, and J. Sohl-Dickstein,
  *Deep Neural Networks as Gaussian Processes*, 2018, arXiv:1711.00165.
* A. Jacot, F. Gabriel, and C. Hongler, *Neural Tangent Kernel: Convergence and Generalization in
  Neural Networks*, 2018, arXiv:1806.07572.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* Vignesh Kothapalli, Tom Tirer, *Can Kernel Methods Explain How the Data Affects Neural
  Collapse?*, arXiv:2406.02105 (2024) (source licensed under CC BY 4.0).

## Tags

Gaussian process, neural tangent kernel, activation kernel, arc-cosine kernel, ReLU, erf,
covariance matrix, positive definite
-/

public section

noncomputable section

open Set
open scoped MatrixOrder

namespace PaperLib.ProbabilityTheory

/-! ### Bivariate Gaussian activation kernels -/

section Definitions

/-- **Williams's error-function activation kernel** for bivariate centered Gaussian inputs with
variances `u`, `v` and covariance `c`:
$$\kappa_{\mathrm{erf}}(u, v, c)
  = \frac{2}{\pi} \arcsin\!\left(\frac{2c}{\sqrt{1 + 2u}\sqrt{1 + 2v}}\right).$$ -/
@[expose] noncomputable def erfActivationKernel (u v c : ℝ) : ℝ :=
  2 / Real.pi * Real.arcsin (2 * c / (Real.sqrt (1 + 2 * u) * Real.sqrt (1 + 2 * v)))

/-- **Gaussian-derivative activation kernel** for bivariate centered Gaussian inputs with
variances `u`, `v` and covariance `c`, corresponding to
$\sigma'(x) = \frac{2}{\sqrt{\pi}} e^{-x^2}$:
$$\kappa_{\mathrm{erf}'}(u, v, c) = \frac{4}{\pi \sqrt{(1 + 2u)(1 + 2v) - 4c^2}}.$$ -/
@[expose] noncomputable def erfDerivActivationKernel (u v c : ℝ) : ℝ :=
  4 / Real.pi / Real.sqrt ((1 + 2 * u) * (1 + 2 * v) - 4 * c ^ 2)

/-- **Arc-cosine correlation angle** between Gaussian pre-activations with variances `u`, `v` and
covariance `c`:
$$\theta(u, v, c) = \arccos\!\left(\frac{c}{\sqrt{uv}}\right).$$ -/
@[expose] noncomputable def arcCosineAngle (u v c : ℝ) : ℝ :=
  Real.arccos (c / Real.sqrt (u * v))

/-- **Cho--Saul $\mathrm{ReLU}$ activation kernel** (arc-cosine kernel of order $1$) for bivariate
centered Gaussian inputs with variances `u`, `v` and covariance `c`:
$$\kappa_{\mathrm{ReLU}}(u, v, c)
  = \frac{\sqrt{uv}}{2\pi}\bigl(\sin\theta + (\pi - \theta)\cos\theta\bigr),
  \qquad \theta = \theta(u, v, c).$$ -/
@[expose] noncomputable def reluActivationKernel (u v c : ℝ) : ℝ :=
  Real.sqrt (u * v) / (2 * Real.pi) *
    (Real.sin (arcCosineAngle u v c) +
      (Real.pi - arcCosineAngle u v c) * Real.cos (arcCosineAngle u v c))

/-- **Cho--Saul Heaviside step activation kernel** (arc-cosine kernel of order $0$, matching the
weak derivative of $\mathrm{ReLU}$) for bivariate centered Gaussian inputs with variances `u`, `v`
and covariance `c`:
$$\kappa_{\mathrm{ReLU}'}(u, v, c) = \frac{\pi - \theta(u, v, c)}{2\pi}.$$ -/
@[expose] noncomputable def reluDerivActivationKernel (u v c : ℝ) : ℝ :=
  (Real.pi - arcCosineAngle u v c) / (2 * Real.pi)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.erfActivationKernel`. -/
theorem erfActivationKernel_def (u v c : ℝ) :
    erfActivationKernel u v c =
      2 / Real.pi * Real.arcsin (2 * c / (Real.sqrt (1 + 2 * u) * Real.sqrt (1 + 2 * v))) :=
  rfl

/-- Unfolding formula for `PaperLib.ProbabilityTheory.erfDerivActivationKernel`. -/
theorem erfDerivActivationKernel_def (u v c : ℝ) :
    erfDerivActivationKernel u v c =
      4 / Real.pi / Real.sqrt ((1 + 2 * u) * (1 + 2 * v) - 4 * c ^ 2) :=
  rfl

/-- Unfolding formula for `PaperLib.ProbabilityTheory.arcCosineAngle`. -/
theorem arcCosineAngle_def (u v c : ℝ) :
    arcCosineAngle u v c = Real.arccos (c / Real.sqrt (u * v)) :=
  rfl

/-- Unfolding formula for `PaperLib.ProbabilityTheory.reluActivationKernel`. -/
theorem reluActivationKernel_def (u v c : ℝ) :
    reluActivationKernel u v c =
      Real.sqrt (u * v) / (2 * Real.pi) *
        (Real.sin (arcCosineAngle u v c) +
          (Real.pi - arcCosineAngle u v c) * Real.cos (arcCosineAngle u v c)) :=
  rfl

/-- Unfolding formula for `PaperLib.ProbabilityTheory.reluDerivActivationKernel`. -/
theorem reluDerivActivationKernel_def (u v c : ℝ) :
    reluDerivActivationKernel u v c = (Real.pi - arcCosineAngle u v c) / (2 * Real.pi) :=
  rfl

end Definitions

section ElementaryProperties

/-- `erfActivationKernel` is symmetric in the two marginal variances `u` and `v`. -/
theorem erfActivationKernel_comm (u v c : ℝ) :
    erfActivationKernel u v c = erfActivationKernel v u c := by
  simp only [erfActivationKernel_def, mul_comm (Real.sqrt (1 + 2 * u))]

/-- `erfDerivActivationKernel` is symmetric in the two marginal variances `u` and `v`. -/
theorem erfDerivActivationKernel_comm (u v c : ℝ) :
    erfDerivActivationKernel u v c = erfDerivActivationKernel v u c := by
  simp only [erfDerivActivationKernel_def, mul_comm (1 + 2 * u)]

/-- `arcCosineAngle` is symmetric in the two marginal variances `u` and `v`. -/
theorem arcCosineAngle_comm (u v c : ℝ) :
    arcCosineAngle u v c = arcCosineAngle v u c := by
  simp only [arcCosineAngle_def, mul_comm u v]

/-- `reluActivationKernel` is symmetric in the two marginal variances `u` and `v`. -/
theorem reluActivationKernel_comm (u v c : ℝ) :
    reluActivationKernel u v c = reluActivationKernel v u c := by
  simp only [reluActivationKernel_def, mul_comm u v, arcCosineAngle_comm u v c]

/-- `reluDerivActivationKernel` is symmetric in the two marginal variances `u` and `v`. -/
theorem reluDerivActivationKernel_comm (u v c : ℝ) :
    reluDerivActivationKernel u v c = reluDerivActivationKernel v u c := by
  simp only [reluDerivActivationKernel_def, arcCosineAngle_comm u v c]

/-- Negating the covariance `c` negates `erfActivationKernel`. -/
theorem erfActivationKernel_neg_right (u v c : ℝ) :
    erfActivationKernel u v (-c) = -erfActivationKernel u v c := by
  simp only [erfActivationKernel_def, mul_neg, neg_div, Real.arcsin_neg, mul_neg]

/-- Negating the covariance `c` leaves `erfDerivActivationKernel` unchanged. -/
theorem erfDerivActivationKernel_neg_right (u v c : ℝ) :
    erfDerivActivationKernel u v (-c) = erfDerivActivationKernel u v c := by
  simp only [erfDerivActivationKernel_def, neg_sq]

/-- At zero covariance, `erfActivationKernel` vanishes. -/
@[simp]
theorem erfActivationKernel_zero_right (u v : ℝ) :
    erfActivationKernel u v 0 = 0 := by
  simp [erfActivationKernel_def]

/-- Diagonal evaluation of `erfActivationKernel` at `u = v = c` for `0 ≤ u`. -/
theorem erfActivationKernel_self {u : ℝ} (hu : 0 ≤ u) :
    erfActivationKernel u u u = 2 / Real.pi * Real.arcsin (2 * u / (1 + 2 * u)) := by
  rw [erfActivationKernel_def, Real.mul_self_sqrt (by linarith)]

/-- Diagonal evaluation of `erfDerivActivationKernel` at `u = v = c`. -/
theorem erfDerivActivationKernel_self (u : ℝ) :
    erfDerivActivationKernel u u u = 4 / Real.pi / Real.sqrt (1 + 4 * u) := by
  rw [erfDerivActivationKernel_def]
  congr 2
  ring

/-- On identical positive-variance inputs, the arc-cosine angle vanishes. -/
@[simp]
theorem arcCosineAngle_self {u : ℝ} (hu : 0 < u) :
    arcCosineAngle u u u = 0 := by
  rw [arcCosineAngle_def, Real.sqrt_mul_self hu.le, div_self hu.ne', Real.arccos_one]

/-- On identical nonnegative-variance inputs, `reluActivationKernel u u u = u / 2`. -/
@[simp]
theorem reluActivationKernel_self {u : ℝ} (hu : 0 ≤ u) :
    reluActivationKernel u u u = u / 2 := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp [reluActivationKernel_def]
  · rw [reluActivationKernel_def, arcCosineAngle_self hpos, Real.sqrt_mul_self hpos.le,
      Real.sin_zero, Real.cos_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

/-- On identical positive-variance inputs, `reluDerivActivationKernel u u u = 1 / 2`. -/
@[simp]
theorem reluDerivActivationKernel_self {u : ℝ} (hu : 0 < u) :
    reluDerivActivationKernel u u u = 1 / 2 := by
  rw [reluDerivActivationKernel_def, arcCosineAngle_self hu, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Same-sign collinear specialization: at $c = \sqrt{uv}$ ($u, v > 0$), the arc-cosine angle
vanishes. -/
@[simp]
theorem arcCosineAngle_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    arcCosineAngle u v (Real.sqrt (u * v)) = 0 := by
  have hpos : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 (mul_pos hu hv)
  rw [arcCosineAngle_def, div_self hpos.ne', Real.arccos_one]

/-- Opposite-sign collinear specialization: at $c = -\sqrt{uv}$ ($u, v > 0$), the arc-cosine angle
equals $\pi$. -/
@[simp]
theorem arcCosineAngle_neg_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    arcCosineAngle u v (-Real.sqrt (u * v)) = Real.pi := by
  have hpos : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 (mul_pos hu hv)
  rw [arcCosineAngle_def, neg_div, div_self hpos.ne', Real.arccos_neg_one]

/-- Same-sign collinear specialization: at $c = \sqrt{uv}$ ($u, v > 0$),
`reluActivationKernel` equals $\sqrt{uv} / 2$. -/
@[simp]
theorem reluActivationKernel_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    reluActivationKernel u v (Real.sqrt (u * v)) = Real.sqrt (u * v) / 2 := by
  rw [reluActivationKernel_def, arcCosineAngle_sqrt_mul hu hv, Real.sin_zero, Real.cos_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Opposite-sign collinear specialization: at $c = -\sqrt{uv}$ ($u, v > 0$),
`reluActivationKernel` vanishes. -/
@[simp]
theorem reluActivationKernel_neg_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    reluActivationKernel u v (-Real.sqrt (u * v)) = 0 := by
  simp [reluActivationKernel_def, arcCosineAngle_neg_sqrt_mul hu hv]

/-- Same-sign collinear specialization: at $c = \sqrt{uv}$ ($u, v > 0$),
`reluDerivActivationKernel` equals $1 / 2$. -/
@[simp]
theorem reluDerivActivationKernel_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    reluDerivActivationKernel u v (Real.sqrt (u * v)) = 1 / 2 := by
  rw [reluDerivActivationKernel_def, arcCosineAngle_sqrt_mul hu hv, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Opposite-sign collinear specialization: at $c = -\sqrt{uv}$ ($u, v > 0$),
`reluDerivActivationKernel` vanishes. -/
@[simp]
theorem reluDerivActivationKernel_neg_sqrt_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    reluDerivActivationKernel u v (-Real.sqrt (u * v)) = 0 := by
  simp [reluDerivActivationKernel_def, arcCosineAngle_neg_sqrt_mul hu hv]

/-- At zero covariance, the arc-cosine angle equals $\pi / 2$. -/
@[simp]
theorem arcCosineAngle_zero_right (u v : ℝ) :
    arcCosineAngle u v 0 = Real.pi / 2 := by
  simp [arcCosineAngle_def]

/-- At zero covariance, `reluActivationKernel` equals $\sqrt{uv} / (2\pi)$. -/
theorem reluActivationKernel_zero_right (u v : ℝ) :
    reluActivationKernel u v 0 = Real.sqrt (u * v) / (2 * Real.pi) := by
  simp [reluActivationKernel_def]

/-- At zero covariance, `reluDerivActivationKernel` equals $1 / 4$. -/
@[simp]
theorem reluDerivActivationKernel_zero_right (u v : ℝ) :
    reluDerivActivationKernel u v 0 = 1 / 4 := by
  rw [reluDerivActivationKernel_def, arcCosineAngle_zero_right]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- For $u > 0$, $v > 0$, and $c^2 \le uv$, `reluActivationKernel` simplifies to
$(\sqrt{uv - c^2} + c(\pi - \theta)) / (2\pi)$ where $\theta = \mathrm{arcCosineAngle}\ u\ v\ c$. -/
theorem reluActivationKernel_eq_of_sq_le {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : c ^ 2 ≤ u * v) :
    reluActivationKernel u v c =
      (Real.sqrt (u * v - c ^ 2) + c * (Real.pi - arcCosineAngle u v c)) / (2 * Real.pi) := by
  have huv : 0 < u * v := mul_pos hu hv
  have hsqrt : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 huv
  have hsq : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt huv.le
  have habs : |c / Real.sqrt (u * v)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsqrt, div_le_one hsqrt]
    exact abs_le_of_sq_le_sq (by rwa [hsq]) hsqrt.le
  have hle : -1 ≤ c / Real.sqrt (u * v) ∧ c / Real.sqrt (u * v) ≤ 1 := abs_le.1 habs
  have hcos : Real.cos (arcCosineAngle u v c) = c / Real.sqrt (u * v) :=
    Real.cos_arccos hle.1 hle.2
  have hsin : Real.sin (arcCosineAngle u v c) = Real.sqrt (u * v - c ^ 2) / Real.sqrt (u * v) := by
    rw [arcCosineAngle_def, Real.sin_arccos, div_pow, hsq,
      show 1 - c ^ 2 / (u * v) = (u * v - c ^ 2) / (u * v) by field_simp,
      Real.sqrt_div (sub_nonneg.2 hc)]
  rw [reluActivationKernel_def, hsin, hcos]
  field_simp

/-- The arc-cosine angle is always nonnegative. -/
theorem arcCosineAngle_nonneg (u v c : ℝ) : 0 ≤ arcCosineAngle u v c :=
  Real.arccos_nonneg _

/-- The arc-cosine angle is always at most $\pi$. -/
theorem arcCosineAngle_le_pi (u v c : ℝ) : arcCosineAngle u v c ≤ Real.pi :=
  Real.arccos_le_pi _

/-- `reluDerivActivationKernel` is always nonnegative. -/
theorem reluDerivActivationKernel_nonneg (u v c : ℝ) : 0 ≤ reluDerivActivationKernel u v c := by
  rw [reluDerivActivationKernel_def]
  exact div_nonneg (sub_nonneg.2 (arcCosineAngle_le_pi u v c)) (by positivity)

/-- `reluDerivActivationKernel` is always at most $1 / 2$. -/
theorem reluDerivActivationKernel_le_half (u v c : ℝ) :
    reluDerivActivationKernel u v c ≤ 1 / 2 := by
  rw [reluDerivActivationKernel_def]
  have h0 : 0 ≤ arcCosineAngle u v c := arcCosineAngle_nonneg u v c
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- `erfDerivActivationKernel` is strictly positive whenever $u \ge 0$, $v \ge 0$, and
$c^2 \le uv$. -/
theorem erfDerivActivationKernel_pos {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : c ^ 2 ≤ u * v) :
    0 < erfDerivActivationKernel u v c := by
  rw [erfDerivActivationKernel_def]
  have hdisc : 0 < (1 + 2 * u) * (1 + 2 * v) - 4 * c ^ 2 := by nlinarith
  positivity

/-- `erfActivationKernel` is bounded in absolute value by $1$. -/
theorem abs_erfActivationKernel_le_one (u v c : ℝ) :
    |erfActivationKernel u v c| ≤ 1 := by
  rw [erfActivationKernel_def, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  have hasin : |Real.arcsin (2 * c / (Real.sqrt (1 + 2 * u) * Real.sqrt (1 + 2 * v)))| ≤
      Real.pi / 2 :=
    abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  calc
    2 / Real.pi * |Real.arcsin _| ≤ 2 / Real.pi * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left hasin (by positivity)
    _ = 1 := by field_simp

end ElementaryProperties

/-! ### Two-dimensional covariance matrices -/

section CovMat2

/-- The $2 \times 2$ symmetric covariance matrix $\begin{pmatrix} u & c \\ c & v \end{pmatrix}$
on `Fin 2`. -/
@[expose] def covMat2 (u v c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![u, c], ![c, v]]

/-- Unfolding formula for `PaperLib.ProbabilityTheory.covMat2`. -/
theorem covMat2_def (u v c : ℝ) : covMat2 u v c = Matrix.of ![![u, c], ![c, v]] := rfl

/-- The `(0, 0)` entry of `covMat2 u v c` is `u`. -/
@[simp]
theorem covMat2_apply_zero_zero (u v c : ℝ) : covMat2 u v c 0 0 = u := rfl

/-- The `(0, 1)` entry of `covMat2 u v c` is `c`. -/
@[simp]
theorem covMat2_apply_zero_one (u v c : ℝ) : covMat2 u v c 0 1 = c := rfl

/-- The `(1, 0)` entry of `covMat2 u v c` is `c`. -/
@[simp]
theorem covMat2_apply_one_zero (u v c : ℝ) : covMat2 u v c 1 0 = c := rfl

/-- The `(1, 1)` entry of `covMat2 u v c` is `v`. -/
@[simp]
theorem covMat2_apply_one_one (u v c : ℝ) : covMat2 u v c 1 1 = v := rfl

/-- `covMat2 u v c` is symmetric. -/
theorem covMat2_isSymm (u v c : ℝ) : (covMat2 u v c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `covMat2 u v c` is real Hermitian. -/
theorem covMat2_isHermitian (u v c : ℝ) : (covMat2 u v c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (covMat2_isSymm u v c)

/-- The determinant of `covMat2 u v c` is $uv - c^2$. -/
@[simp]
theorem covMat2_det (u v c : ℝ) : (covMat2 u v c).det = u * v - c ^ 2 := by
  rw [covMat2_def, Matrix.det_fin_two_of]
  ring

/-- `covMat2 u v c` is positive semidefinite if and only if $u \ge 0$, $v \ge 0$, and
$c^2 \le uv$. -/
theorem posSemidef_covMat2_iff (u v c : ℝ) :
    (covMat2 u v c).PosSemidef ↔ 0 ≤ u ∧ 0 ≤ v ∧ c ^ 2 ≤ u * v := by
  refine ⟨fun h => ?_, fun ⟨hu, hv, hc⟩ => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa using h.diag_nonneg (i := 0)
    · simpa using h.diag_nonneg (i := 1)
    · have hdet : 0 ≤ (covMat2 u v c).det := h.det_nonneg
      rw [covMat2_det] at hdet
      linarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covMat2_isHermitian u v c) fun x => ?_
    have hquad : star x ⬝ᵥ Matrix.mulVec (covMat2 u v c) x =
        u * x 0 ^ 2 + 2 * c * x 0 * x 1 + v * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        covMat2_apply_zero_zero, covMat2_apply_zero_one, covMat2_apply_one_zero,
        covMat2_apply_one_one]
      ring
    rw [hquad]
    rcases hu.eq_or_lt with rfl | hupos
    · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
      subst hc0
      nlinarith [sq_nonneg (x 1)]
    · have hmul : 0 ≤ u * (u * x 0 ^ 2 + 2 * c * x 0 * x 1 + v * x 1 ^ 2) := by
        nlinarith [sq_nonneg (u * x 0 + c * x 1), sq_nonneg (x 1)]
      exact nonneg_of_mul_nonneg_right hmul hupos

/-- Constructor for `(covMat2 u v c).PosSemidef` from $u \ge 0$, $v \ge 0$, and $c^2 \le uv$. -/
theorem posSemidef_covMat2 {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : c ^ 2 ≤ u * v) :
    (covMat2 u v c).PosSemidef :=
  (posSemidef_covMat2_iff u v c).2 ⟨hu, hv, hc⟩

/-- `covMat2 u v c` is positive definite if and only if $u > 0$, $v > 0$, and $c^2 < uv$. -/
theorem posDef_covMat2_iff (u v c : ℝ) :
    (covMat2 u v c).PosDef ↔ 0 < u ∧ 0 < v ∧ c ^ 2 < u * v := by
  refine ⟨fun h => ?_, fun ⟨hu, hv, hc⟩ => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa using h.diag_pos (i := 0)
    · simpa using h.diag_pos (i := 1)
    · have hdet : 0 < (covMat2 u v c).det := h.det_pos
      rw [covMat2_det] at hdet
      linarith
  · have hpsd : (covMat2 u v c).PosSemidef := posSemidef_covMat2 hu.le hv.le hc.le
    rw [hpsd.posDef_iff_det_ne_zero, covMat2_det]
    linarith

/-- Constructor for `(covMat2 u v c).PosDef` from $u > 0$, $v > 0$, and $c^2 < uv$. -/
theorem posDef_covMat2 {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : c ^ 2 < u * v) :
    (covMat2 u v c).PosDef :=
  (posDef_covMat2_iff u v c).2 ⟨hu, hv, hc⟩

end CovMat2

end PaperLib.ProbabilityTheory
