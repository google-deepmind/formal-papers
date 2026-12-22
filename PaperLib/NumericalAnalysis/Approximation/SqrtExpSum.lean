module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exponential Sum Approximation of the Inverse Square Root and Symmetric Matrix Preconditioning

This module develops exponentially convergent infinite and truncated sinc-quadrature exponential
sums for $t^{-1/2}$ on positive intervals and lifts them via the matrix exponential functional
calculus to symmetric positive definite preconditioners $S(W) \approx W^{-1/2}$ for real symmetric
matrices $W$.

1. **Whole-line Laplace–Gaussian integral and Fourier–Gamma Poisson summation**: from the universal
   kernel $g_0(y) = e^{y/2} \exp(-e^y)$ (`invSqrtKernel`), we establish $0 < g_0(y) \le e^{-|y|/2}$,
   the whole-line identity
   $t^{-1/2} = \pi^{-1/2} \int_{\mathbb{R}} e^{x/2} \exp(-e^x t)\,\mathrm{d}x$ ($t > 0$),
   the Fourier–Gamma transform $\widehat{g_0}(\xi) = \Gamma(\frac{1}{2} - 2\pi i \xi)$,
   Euler's reflection identity $|\Gamma(\frac{1}{2} - 2\pi i \xi)|^2 = \pi / \cosh(2\pi^2 \xi) \le
   2\pi e^{-2\pi^2 |\xi|}$, and the Scholz–Yserentant infinite-sum relative error bound.
2. **Asymmetric tail truncation on $[1, T]$**: for $c_0 \in (0, 1)$ and $T \ge 1$, we define
   `invSqrtStepSize`, `invSqrtUpperIdx`, `invSqrtLowerIdx`, and `invSqrtExpSum`, prove step
   positivity, index ordering $M^- < M^+$, geometric lower-tail and integral upper-tail bounds, and
   uniform relative accuracy $|t^{-1/2} - S(t)| \le c_0 t^{-1/2}$ on $[1, T]$.
3. **Symmetric matrix functional calculus and spectral preconditioning**: for `matrixInvSqrtExpSum`,
   we prove diagonal evaluation, similarity equivariance, symmetry, commutativity with $W$,
   eigenbasis action, positive definiteness, equivalence of real-spectrum inclusion and Rayleigh
   sandwiches, the $[1, T]$ spectral sandwich $(1 - c_0)^2 \langle x, x \rangle \le
   \langle S(W) W S(W) x, x \rangle \le (1 + c_0)^2 \langle x, x \rangle$, the condition-number
   bound $\le (1 + c_0)^2 / (1 - c_0)^2$, rescaled $[t_{\min}, t_{\max}]$ bounds, and sharpness
   witnesses on `Fin 2` and as $t \to 0^+$.

## Main declarations

* `NumericalAnalysis.invSqrtKernel`, `NumericalAnalysis.invSqrtExpSumInf`,
  `NumericalAnalysis.integral_invSqrtKernel`, `NumericalAnalysis.one_div_sqrt_eq_integral_exp`,
  `NumericalAnalysis.integral_invSqrtKernel_mul_exp_eq_Gamma`,
  `NumericalAnalysis.norm_Gamma_one_half_sub_two_pi_I_mul_sq`,
  `NumericalAnalysis.abs_one_div_sqrt_sub_invSqrtExpSumInf_le`: Laplace–Gaussian kernel, Fourier–
  Gamma reflection modulus formulas, and infinite sinc-quadrature relative error bound.
* `NumericalAnalysis.invSqrtStepSize`, `NumericalAnalysis.invSqrtUpperIdx`,
  `NumericalAnalysis.invSqrtLowerIdx`, `NumericalAnalysis.invSqrtExpSum`,
  `NumericalAnalysis.invSqrtStepSize_pos`, `NumericalAnalysis.invSqrtLowerIdx_le_invSqrtUpperIdx`,
  `NumericalAnalysis.abs_one_div_sqrt_sub_invSqrtExpSum_le`,
  `NumericalAnalysis.invSqrtExpSum_sq_mul_bounds`: explicit truncation parameters, tail bounds, and
  uniform $[1, T]$ relative error and squared multiplicative bounds.
* `NumericalAnalysis.matrixInvSqrtExpSum`, `NumericalAnalysis.matrixInvSqrtExpSum_diagonal`,
  `NumericalAnalysis.isHermitian_matrixInvSqrtExpSum`,
  `NumericalAnalysis.commute_matrixInvSqrtExpSum`, `NumericalAnalysis.posDef_matrixInvSqrtExpSum`,
  `NumericalAnalysis.spectrum_subset_Icc_iff_inner_toEuclideanLin_bounds`,
  `NumericalAnalysis.inner_matrixInvSqrtExpSum_mul_self_bounds`,
  `NumericalAnalysis.inner_matrixInvSqrtExpSum_mul_self_bounds_of_rayleigh`,
  `NumericalAnalysis.cond_matrixInvSqrtExpSum_mul_self_le`,
  `NumericalAnalysis.inner_matrixInvSqrtExpSum_rescaled_bounds`: matrix exponential sum, spectral
  sandwich, condition-number bound, and $[t_{\min}, t_{\max}]$ rescaling.
* `NumericalAnalysis.matrixInvSqrtExpSum_fin_two_witness`,
  `NumericalAnalysis.tendsto_abs_one_div_sqrt_sub_invSqrtExpSum_mul_sqrt_nhdsGT_zero`,
  `NumericalAnalysis.exists_gt_abs_one_div_sqrt_sub_invSqrtExpSum_of_lt_one`,
  `NumericalAnalysis.not_integrable_exp_div_two_zero_pole`,
  `NumericalAnalysis.not_summable_exp_div_two_zero_pole`: positive `Fin 2` and $t \to 0^+$ / pole
  sharpness witnesses.

## References

* Markus Bachmayr, Sebastian Krämer, Max Pfeffer, *Low-rank eigenvalue solvers for block-sparse
  matrix product states*, arXiv:2604.16118 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace NumericalAnalysis

open Complex Filter MeasureTheory Set
open scoped Topology Real FourierTransform InnerProductSpace Matrix

/-! ### 1. Whole-Line Laplace–Gaussian Integral and Fourier–Gamma Transform -/

section FourierGamma

/-- Universal whole-line Laplace–Gaussian kernel $g_0(y) = e^{y / 2} \exp(-e^y)$ arising from
Euler's $\Gamma(1 / 2)$ integral under the substitution $s = e^y$. -/
def invSqrtKernel (y : ℝ) : ℝ := Real.exp (y / 2) * Real.exp (-Real.exp y)

theorem invSqrtKernel_def (y : ℝ) :
    invSqrtKernel y = Real.exp (y / 2) * Real.exp (-Real.exp y) := rfl

/-- Infinite sinc-quadrature exponential sum
$S_{\infty, h}(t) = \frac{h}{\sqrt{\pi}} \sum_{m \in \mathbb{Z}} e^{m h / 2} \exp(-e^{m h} t)$
approximating $t^{-1 / 2}$ on $(0, \infty)$. -/
def invSqrtExpSumInf (h t : ℝ) : ℝ :=
  (h / Real.sqrt Real.pi) *
    ∑' m : ℤ, Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * t)

theorem invSqrtExpSumInf_def (h t : ℝ) :
    invSqrtExpSumInf h t = (h / Real.sqrt Real.pi) *
      ∑' m : ℤ, Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * t) := rfl

@[simp, grind =]
theorem invSqrtExpSumInf_zero_left (t : ℝ) : invSqrtExpSumInf 0 t = 0 := by simp [invSqrtExpSumInf]

/-- `invSqrtKernel y` is strictly positive for all $y \in \mathbb{R}$. -/
theorem invSqrtKernel_pos (y : ℝ) : 0 < invSqrtKernel y :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Global symmetric exponential bound $g_0(y) \le e^{-|y| / 2}$ for all $y \in \mathbb{R}$. -/
theorem invSqrtKernel_le_exp_neg_abs_div_two (y : ℝ) :
    invSqrtKernel y ≤ Real.exp (-|y| / 2) := by
  rw [invSqrtKernel_def, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy]; linarith [Real.exp_pos y]
  · rw [abs_of_nonneg hy]; linarith [Real.add_one_le_exp y]

private lemma integrable_exp_neg_abs_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ Real.exp (-a * |y|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (IntegrableOn.congr_fun (integrableOn_exp_mul_Iic ha 0)
    (fun y (hy : y ≤ 0) ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic).union
    (IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
      (fun y (hy : 0 < y) ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)

/-- `invSqrtKernel` is Lebesgue integrable over $\mathbb{R}$. -/
theorem integrable_invSqrtKernel : Integrable invSqrtKernel := by
  refine (integrable_exp_neg_abs_mul (a := 1 / 2) (by positivity)).mono'
    (by rw [funext invSqrtKernel_def]; fun_prop) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (invSqrtKernel_pos y).le]
  simpa [div_eq_inv_mul] using invSqrtKernel_le_exp_neg_abs_div_two y

/-- **Critical-line Fourier–Gamma identity**: for every real frequency $\xi \in \mathbb{R}$,
$\int_{\mathbb{R}} g_0(y) e^{-2\pi i \xi y}\,\mathrm{d}y = \Gamma(\frac{1}{2} - 2\pi i \xi)$. -/
theorem integral_invSqrtKernel_mul_exp_eq_Gamma (ξ : ℝ) :
    (∫ y : ℝ, (invSqrtKernel y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ξ * y)) =
      Complex.Gamma (1 / 2 - 2 * Real.pi * Complex.I * ξ) := by
  set z : ℂ := 1 / 2 - 2 * Real.pi * Complex.I * ξ
  rw [Complex.Gamma_eq_integral (by simp [z] : 0 < z.re), Complex.GammaIntegral]
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn
    (fun s : ℝ ↦ (Real.exp (-s) : ℂ) * (s : ℂ) ^ (z - 1))
  rw [Set.image_univ, Real.range_exp, setIntegral_univ] at hcov; rw [hcov]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Complex.real_smul, abs_of_pos (Real.exp_pos y),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp, invSqrtKernel_def]
  push_cast
  calc Complex.exp ((y : ℂ) / 2) * Complex.exp (-Complex.exp (y : ℂ)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑ξ * ↑y)
      = Complex.exp (-Complex.exp (y : ℂ)) *
          Complex.exp ((y : ℂ) / 2 + (-2 * ↑Real.pi * Complex.I * ↑ξ * ↑y)) := by
          rw [Complex.exp_add]; ring
    _ = Complex.exp (-Complex.exp (y : ℂ)) * Complex.exp ((y : ℂ) + (y : ℂ) * (z - 1)) := by
          congr 2; dsimp [z]; ring
    _ = Complex.exp (y : ℂ) *
          (Complex.exp (-Complex.exp (y : ℂ)) * Complex.exp ((y : ℂ) * (z - 1))) := by
          rw [Complex.exp_add]; ring

private lemma gamma_one_half_complex : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    Real.Gamma_one_half_eq]

/-- Whole-line integral of `invSqrtKernel` equals $\sqrt{\pi}$. -/
theorem integral_invSqrtKernel : (∫ y : ℝ, invSqrtKernel y) = Real.sqrt Real.pi := by
  have h0 := congr_arg Complex.re (integral_invSqrtKernel_mul_exp_eq_Gamma 0)
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero,
    gamma_one_half_complex, ofReal_re] at h0
  have hre : (∫ y : ℝ, (invSqrtKernel y : ℂ)).re = ∫ y : ℝ, invSqrtKernel y := by
    simpa using (Complex.reCLM.integral_comp_comm
      (Complex.ofRealCLM.integrable_comp integrable_invSqrtKernel)).symm
  exact hre.symm.trans h0

private lemma exp_log_div_two {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; congr 1; ring

/-- Log-translation scaling identity $e^{x / 2} \exp(-e^x t) = t^{-1 / 2} g_0(x + \ln t)$ for
$t > 0$. -/
theorem exp_div_two_mul_exp_neg_exp_mul_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp (x / 2) * Real.exp (-Real.exp x * t) =
      (1 / Real.sqrt t) * invSqrtKernel (x + Real.log t) := by
  rw [invSqrtKernel_def, add_div, Real.exp_add, Real.exp_add, Real.exp_log ht, exp_log_div_two ht]
  field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- **Whole-line Laplace–Gaussian integral representation of $1 / \sqrt{t}$**: for every $t > 0$,
$1 / \sqrt{t} = \frac{1}{\sqrt{\pi}} \int_{\mathbb{R}} e^{x / 2} \exp(-e^x t)\,\mathrm{d}x$. -/
theorem one_div_sqrt_eq_integral_exp {t : ℝ} (ht : 0 < t) :
    1 / Real.sqrt t =
      (1 / Real.sqrt Real.pi) * ∫ x : ℝ, Real.exp (x / 2) * Real.exp (-Real.exp x * t) := by
  simp_rw [exp_div_two_mul_exp_neg_exp_mul_eq ht, MeasureTheory.integral_const_mul,
    integral_add_right_eq_self (μ := volume) invSqrtKernel (Real.log t), integral_invSqrtKernel]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Exact reflection modulus formula** on the critical line:
$\|\Gamma(\frac{1}{2} - 2\pi i \xi)\|^2 = \frac{\pi}{\cosh(2\pi^2 \xi)}$ for every
$\xi \in \mathbb{R}$. -/
theorem norm_Gamma_one_half_sub_two_pi_I_mul_sq (ξ : ℝ) :
    ‖Complex.Gamma (1 / 2 - 2 * Real.pi * Complex.I * ξ)‖ ^ 2 =
      Real.pi / Real.cosh (2 * Real.pi ^ 2 * ξ) := by
  set z : ℂ := 1 / 2 - 2 * Real.pi * Complex.I * ξ
  have h1sub : 1 - z = starRingEnd ℂ z := by apply Complex.ext <;> simp [z]; norm_num
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1sub, Complex.Gamma_conj, Complex.mul_conj'] at hrefl
  have hsin : Complex.sin (↑Real.pi * z) = (Real.cosh (2 * Real.pi ^ 2 * ξ) : ℂ) := by
    rw [show (Real.pi : ℂ) * z =
        ((Real.pi / 2 : ℝ) : ℂ) - ((2 * Real.pi ^ 2 * ξ : ℝ) : ℂ) * Complex.I by
        dsimp [z]; push_cast; ring,
      Complex.sin_sub, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two,
      Real.cos_pi_div_two, ofReal_one, ofReal_zero, one_mul, zero_mul, sub_zero,
      Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hsin, ← Complex.ofReal_div, ← ofReal_pow] at hrefl
  exact ofReal_inj.mp hrefl

/-- Exponential upper bound $\|\Gamma(\frac{1}{2} - 2\pi i \xi)\|^2 \le 2\pi e^{-2\pi^2 |\xi|}$
for every $\xi \in \mathbb{R}$. -/
theorem norm_Gamma_one_half_sub_two_pi_I_mul_sq_le (ξ : ℝ) :
    ‖Complex.Gamma (1 / 2 - 2 * Real.pi * Complex.I * ξ)‖ ^ 2 ≤
      2 * Real.pi * Real.exp (-2 * Real.pi ^ 2 * |ξ|) := by
  rw [norm_Gamma_one_half_sub_two_pi_I_mul_sq]
  have hcosh_ge : Real.exp (2 * Real.pi ^ 2 * |ξ|) / 2 ≤ Real.cosh (2 * Real.pi ^ 2 * ξ) := by
    rw [← Real.cosh_abs (2 * Real.pi ^ 2 * ξ), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2), Real.cosh_eq]
    linarith [Real.exp_pos (-(2 * Real.pi ^ 2 * |ξ|))]
  calc Real.pi / Real.cosh (2 * Real.pi ^ 2 * ξ)
      ≤ Real.pi / (Real.exp (2 * Real.pi ^ 2 * |ξ|) / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
    _ = 2 * Real.pi * Real.exp (-2 * Real.pi ^ 2 * |ξ|) := by
        rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg,
          show -(2 * Real.pi ^ 2 * |ξ|) = -2 * Real.pi ^ 2 * |ξ| by ring]
        ring

/-- Modulus upper bound $\|\Gamma(\frac{1}{2} - 2\pi i \xi)\| \le \sqrt{2\pi}\, e^{-\pi^2 |\xi|}$
for every $\xi \in \mathbb{R}$. -/
theorem norm_Gamma_one_half_sub_two_pi_I_mul_le (ξ : ℝ) :
    ‖Complex.Gamma (1 / 2 - 2 * Real.pi * Complex.I * ξ)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi ^ 2 * |ξ|) := by
  have hsq := norm_Gamma_one_half_sub_two_pi_I_mul_sq_le ξ
  rw [show 2 * Real.pi * Real.exp (-2 * Real.pi ^ 2 * |ξ|) =
      (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi ^ 2 * |ξ|)) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]; congr 2; ring] at hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma summable_exp_neg_mul_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ ↦ Real.exp (-a * (j : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun j ↦ by
      rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma summable_exp_neg_mul_abs_int {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ ↦ Real.exp (-a * |(n : ℝ)|)) := by
  refine Summable.of_nat_of_neg_add_one
    ((summable_exp_neg_mul_nat ha).congr fun j ↦ by simp [abs_of_nonneg]) ?_
  refine ((summable_exp_neg_mul_nat ha).mul_left (Real.exp (-a))).congr fun j ↦ ?_
  rw [← Real.exp_add]; congr 1
  rw [abs_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
  push_cast; ring

/-- For every $h > 0$ and $t > 0$, $m \mapsto e^{m h / 2} \exp(-e^{m h} t)$ is summable over
$\mathbb{Z}$. -/
theorem summable_invSqrtExpTerm {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    Summable (fun m : ℤ ↦ Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * t)) := by
  set B : ℝ := (1 / Real.sqrt t) * Real.exp (|Real.log t| / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_exp_neg_mul_abs_int (a := h / 2) (by positivity)).mul_left B)
  rw [exp_div_two_mul_exp_neg_exp_mul_eq ht ((m : ℝ) * h)]
  have h1 := abs_add_le ((m : ℝ) * h + Real.log t) (-Real.log t)
  rw [add_neg_cancel_right, abs_mul, abs_of_pos hh, abs_neg] at h1
  calc (1 / Real.sqrt t) * invSqrtKernel ((m : ℝ) * h + Real.log t)
      ≤ (1 / Real.sqrt t) * Real.exp (-|(m : ℝ) * h + Real.log t| / 2) :=
        mul_le_mul_of_nonneg_left (invSqrtKernel_le_exp_neg_abs_div_two _) (by positivity)
    _ ≤ B * Real.exp (-(h / 2) * |(m : ℝ)|) := by
        dsimp [B]; rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private def invSqrtSample (h t u : ℝ) : ℂ :=
  (((h / Real.sqrt Real.pi) * (Real.exp (u * h / 2) * Real.exp (-Real.exp (u * h) * t)) : ℝ) : ℂ)

private def invSqrtPoissonMap (h t : ℝ) : C(ℝ, ℂ) :=
  ⟨invSqrtSample h t, by unfold invSqrtSample; fun_prop⟩

@[simp] private lemma coe_invSqrtPoissonMap (h t : ℝ) :
    (invSqrtPoissonMap h t : ℝ → ℂ) = invSqrtSample h t := rfl

@[simp] private lemma invSqrtPoissonMap_apply (h t u : ℝ) :
    invSqrtPoissonMap h t u = invSqrtSample h t u := rfl

private lemma locally_summable_invSqrtPoissonMap {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (K : TopologicalSpace.Compacts ℝ) :
    Summable (fun n : ℤ ↦
      ‖((invSqrtPoissonMap h t).comp (ContinuousMap.addRight n)).restrict K‖) := by
  obtain ⟨M, hM⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max M 0
  have hK_le : ∀ u ∈ K, |u| ≤ R := fun u hu ↦
    (show |u| ≤ M by simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hM hu)).trans
      (le_max_left M 0)
  set C : ℝ := (h / (Real.sqrt Real.pi * Real.sqrt t)) * Real.exp ((R * h + |Real.log t|) / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_exp_neg_mul_abs_int (a := h / 2) (by positivity)).mul_left C)
  rw [ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨u, hu⟩
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight,
    invSqrtPoissonMap_apply, invSqrtSample, Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity),
    exp_div_two_mul_exp_neg_exp_mul_eq ht ((u + (n : ℝ)) * h)]
  have h1 := abs_add_le ((u + (n : ℝ)) * h + Real.log t) (-(u * h + Real.log t))
  rw [show ((u + (n : ℝ)) * h + Real.log t) + -(u * h + Real.log t) = (n : ℝ) * h by ring,
    abs_mul, abs_of_pos hh, abs_neg] at h1
  have h2 : |u * h + Real.log t| ≤ R * h + |Real.log t| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hh]; nlinarith [hK_le u hu])
  have hexp_le : Real.exp (-|((u + (n : ℝ)) * h + Real.log t)| / 2) ≤
      Real.exp ((R * h + |Real.log t|) / 2) * Real.exp (-(h / 2) * |(n : ℝ)|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc (h / Real.sqrt Real.pi) * (1 / Real.sqrt t * invSqrtKernel ((u + (n : ℝ)) * h + Real.log t))
      = (h / (Real.sqrt Real.pi * Real.sqrt t)) *
          invSqrtKernel ((u + (n : ℝ)) * h + Real.log t) := by ring
    _ ≤ (h / (Real.sqrt Real.pi * Real.sqrt t)) *
          Real.exp (-|((u + (n : ℝ)) * h + Real.log t)| / 2) :=
        mul_le_mul_of_nonneg_left (invSqrtKernel_le_exp_neg_abs_div_two _) (by positivity)
    _ ≤ C * Real.exp (-(h / 2) * |(n : ℝ)|) := by
        dsimp [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma fourier_invSqrtPoissonMap {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (η : ℝ) :
    𝓕 (invSqrtPoissonMap h t : ℝ → ℂ) η =
      (Complex.exp (2 * Real.pi * Complex.I * Real.log t * η / h) /
        ((Real.sqrt Real.pi * Real.sqrt t : ℝ) : ℂ)) *
        Complex.Gamma (1 / 2 - 2 * Real.pi * Complex.I * (η / h)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let φ : ℝ → ℂ := fun y : ℝ ↦
    (Complex.exp (2 * Real.pi * Complex.I * Real.log t * η / h) /
      ((Real.sqrt Real.pi * Real.sqrt t : ℝ) : ℂ)) *
      ((invSqrtKernel y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((η / h : ℝ) : ℂ) * y))
  have hsub1 := MeasureTheory.integral_add_right_eq_self (μ := volume) φ (Real.log t)
  have hsub2 := congr_arg (h • ·)
    (MeasureTheory.Measure.integral_comp_mul_right (fun z : ℝ ↦ φ (z + Real.log t)) h)
  rw [abs_of_pos (inv_pos.mpr hh), smul_inv_smul₀ hh.ne', ← MeasureTheory.integral_smul] at hsub2
  have hint_eq : (∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * η) * Complex.I) •
      (invSqrtPoissonMap h t : ℝ → ℂ) u) = ∫ u : ℝ, h • φ (u * h + Real.log t) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    rw [coe_invSqrtPoissonMap]; dsimp only [φ, invSqrtSample]
    rw [exp_div_two_mul_exp_neg_exp_mul_eq ht (u * h), Complex.real_smul, smul_eq_mul]
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Real.log t) * ↑η / ↑h) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(η / h) * ↑(u * h + Real.log t)) =
          Complex.exp (↑(-2 * Real.pi * u * η) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [ofReal_ne_zero.mpr hh.ne']; ring
    rw [← hexp]; push_cast; ring
  rw [hint_eq, hsub2, hsub1]; dsimp only [φ]
  rw [MeasureTheory.integral_const_mul, integral_invSqrtKernel_mul_exp_eq_Gamma (η / h), ofReal_div]

private lemma hasSum_exp_neg_pi_sq_div {h : ℝ} (hh : 0 < h) :
    HasSum (fun j : ℕ ↦ Real.exp (-Real.pi ^ 2 * (j + 1 : ℕ) / h))
      (1 / (Real.exp (Real.pi ^ 2 / h) - 1)) := by
  let r : ℝ := Real.exp (-Real.pi ^ 2 / h)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -Real.pi ^ 2 / h = -(Real.pi ^ 2 / h) by ring]; exact neg_lt_zero.mpr (by positivity))
  have heq : (fun j : ℕ ↦ Real.exp (-Real.pi ^ 2 * (j + 1 : ℕ) / h)) = fun j ↦ r * r ^ j := by
    ext j; dsimp [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hval : r * (1 - r)⁻¹ = 1 / (Real.exp (Real.pi ^ 2 / h) - 1) := by
    dsimp [r]; rw [← div_eq_mul_inv]
    have hexp_gt : 1 < Real.exp (Real.pi ^ 2 / h) := Real.one_lt_exp_iff.mpr (by positivity)
    have hinv : Real.exp (-Real.pi ^ 2 / h) * Real.exp (Real.pi ^ 2 / h) = 1 := by
      rw [← Real.exp_add, show -Real.pi ^ 2 / h + Real.pi ^ 2 / h = 0 by ring, Real.exp_zero]
    rw [div_eq_div_iff (by linarith) (by linarith)]; linear_combination hinv
  rw [heq, ← hval]; exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left r

/-- **Scholz–Yserentant infinite sinc-quadrature relative error bound**: for every step size
$h > 0$ and every $t > 0$,
$\left|\frac{1}{\sqrt{t}} - S_{\infty, h}(t)\right| \le
\frac{2\sqrt{2}}{(e^{\pi^2 / h} - 1)\sqrt{t}}$. -/
theorem abs_one_div_sqrt_sub_invSqrtExpSumInf_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    |1 / Real.sqrt t - invSqrtExpSumInf h t| ≤
      (2 * Real.sqrt 2 / (Real.exp (Real.pi ^ 2 / h) - 1)) / Real.sqrt t := by
  have hf_fourier_le : ∀ η : ℝ, ‖𝓕 (invSqrtPoissonMap h t : ℝ → ℂ) η‖ ≤
      (Real.sqrt 2 / Real.sqrt t) * Real.exp (-Real.pi ^ 2 * |η| / h) := fun η ↦ by
    rw [fourier_invSqrtPoissonMap hh ht η, norm_mul, norm_div]
    have hnorm_exp : ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Real.log t) * ↑η / ↑h)‖ = 1 := by
      rw [show (2 * ↑Real.pi * Complex.I * ↑(Real.log t) * ↑η / ↑h : ℂ) =
        (((2 * Real.pi * Real.log t * η / h : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hnorm_exp, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hg := norm_Gamma_one_half_sub_two_pi_I_mul_le (η / h)
    rw [abs_div, abs_of_pos hh] at hg
    have hg' : (1 / (Real.sqrt Real.pi * Real.sqrt t)) *
        ‖Complex.Gamma (1 / 2 - 2 * ↑Real.pi * Complex.I * (↑η / ↑h))‖ ≤
        (1 / (Real.sqrt Real.pi * Real.sqrt t)) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-Real.pi ^ 2 * |η| / h)) := by
      rw [← ofReal_div, show -Real.pi ^ 2 * |η| / h = -Real.pi ^ 2 * (|η| / h) by ring]
      exact mul_le_mul_of_nonneg_left hg
        (div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    refine hg'.trans_eq ?_
    rw [Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht).ne']
  have hgeom := hasSum_exp_neg_pi_sq_div hh
  let a : ℤ → ℂ := fun n ↦ 𝓕 (invSqrtPoissonMap h t : ℝ → ℂ) (n : ℝ)
  have hpos_le : ∀ j : ℕ, ‖a ((j : ℤ) + 1)‖ ≤
      Real.exp (-Real.pi ^ 2 * (j + 1 : ℕ) / h) * (Real.sqrt 2 / Real.sqrt t) := fun j ↦ by
    refine (hf_fourier_le (((j : ℤ) + 1 : ℤ) : ℝ)).trans_eq ?_
    rw [abs_of_nonneg (by positivity), mul_comm,
      show -Real.pi ^ 2 * (((j : ℤ) + 1 : ℤ) : ℝ) / h = -Real.pi ^ 2 * (j + 1 : ℕ) / h by
        push_cast; ring]
  have hneg_le : ∀ j : ℕ, ‖a (-((j : ℤ) + 1))‖ ≤
      Real.exp (-Real.pi ^ 2 * (j + 1 : ℕ) / h) * (Real.sqrt 2 / Real.sqrt t) := fun j ↦ by
    refine (hf_fourier_le ((-((j : ℤ) + 1) : ℤ) : ℝ)).trans_eq ?_
    rw [abs_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]), mul_comm,
      show -Real.pi ^ 2 * -(((-((j : ℤ) + 1) : ℤ) : ℝ)) / h = -Real.pi ^ 2 * (j + 1 : ℕ) / h by
        push_cast; ring]
  have hf_sum : Summable a :=
    Summable.of_norm (Summable.of_add_one_of_neg_add_one
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpos_le (hgeom.summable.mul_right _))
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hneg_le (hgeom.summable.mul_right _)))
  have hpoisson := Real.tsum_eq_tsum_fourier (f := invSqrtPoissonMap h t)
    (locally_summable_invSqrtPoissonMap hh ht) hf_sum 0
  have hlhs : (∑' n : ℤ, invSqrtPoissonMap h t (0 + (n : ℝ))) = (invSqrtExpSumInf h t : ℂ) := by
    rw [invSqrtExpSumInf_def, ← tsum_mul_left, ofReal_tsum]
    exact tsum_congr fun n ↦ by simp [invSqrtPoissonMap_apply, invSqrtSample]
  have hrhs : (∑' n : ℤ, a n * AddCircle.fourier n ((0 : ℝ) : UnitAddCircle)) = ∑' n : ℤ, a n :=
    tsum_congr fun n ↦ by
      rw [show ((0 : ℝ) : UnitAddCircle) =
        0 from QuotientAddGroup.mk_zero _, AddCircle.fourier_eval_zero,
        mul_one]
  have hzero : a 0 = ((1 / Real.sqrt t : ℝ) : ℂ) := by
    change 𝓕 (invSqrtPoissonMap h t : ℝ → ℂ) ((0 : ℤ) : ℝ) = _
    rw [Int.cast_zero, fourier_invSqrtPoissonMap hh ht 0]
    simp only [ofReal_zero, mul_zero, zero_div, Complex.exp_zero, sub_zero, gamma_one_half_complex]
    push_cast; field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hnorm_eq : |1 / Real.sqrt t - invSqrtExpSumInf h t| = ‖a 0 - ∑' n : ℤ, a n‖ := by
    rw [hzero, ← hrhs, ← hpoisson, hlhs, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have ha_pos : Summable (fun j : ℕ ↦ a ((j : ℤ) + 1)) :=
    hf_sum.comp_injective ((add_left_injective 1).comp Nat.cast_injective)
  have ha_neg : Summable (fun j : ℕ ↦ a (-((j : ℤ) + 1))) :=
    hf_sum.comp_injective ((neg_injective.comp (add_left_injective 1)).comp Nat.cast_injective)
  rw [show a 0 - ∑' n : ℤ, a n =
      -((∑' j : ℕ, a (-((j : ℤ) + 1))) + ∑' j : ℕ, a ((j : ℤ) + 1)) by
    rw [tsum_of_add_one_of_neg_add_one ha_pos ha_neg]; ring, norm_neg]
  have hb1 : ‖∑' j : ℕ, a (-((j : ℤ) + 1))‖ ≤
      (1 / (Real.exp (Real.pi ^ 2 / h) - 1)) * (Real.sqrt 2 / Real.sqrt t) :=
    (norm_tsum_le_tsum_norm ha_neg.norm).trans
      ((Summable.tsum_le_tsum hneg_le ha_neg.norm (hgeom.summable.mul_right _)).trans_eq
        (by rw [tsum_mul_right, hgeom.tsum_eq]))
  have hb2 : ‖∑' j : ℕ, a ((j : ℤ) + 1)‖ ≤
      (1 / (Real.exp (Real.pi ^ 2 / h) - 1)) * (Real.sqrt 2 / Real.sqrt t) :=
    (norm_tsum_le_tsum_norm ha_pos.norm).trans
      ((Summable.tsum_le_tsum hpos_le ha_pos.norm (hgeom.summable.mul_right _)).trans_eq
        (by rw [tsum_mul_right, hgeom.tsum_eq]))
  refine (norm_add_le _ _).trans ?_
  have hcomb : (1 / (Real.exp (Real.pi ^ 2 / h) - 1)) * (Real.sqrt 2 / Real.sqrt t) +
      (1 / (Real.exp (Real.pi ^ 2 / h) - 1)) * (Real.sqrt 2 / Real.sqrt t) =
      (2 * Real.sqrt 2 / (Real.exp (Real.pi ^ 2 / h) - 1)) / Real.sqrt t := by ring
  linarith

end FourierGamma

/-! ### 2. Truncated Exponential Sum and Tail Bounds on $[1, T]$ -/

section TruncatedExpSum

/-- Explicit sinc-quadrature step size $h(c_0) = \frac{\pi^2}{\ln(8\sqrt{2} / c_0 + 1)}$ ensuring
an infinite-sum discretization error at most $\frac{c_0}{4\sqrt{t}}$. -/
def invSqrtStepSize (c₀ : ℝ) : ℝ := Real.pi ^ 2 / Real.log (8 * Real.sqrt 2 / c₀ + 1)

/-- Explicit upper summation index
$M^+(c_0) = \lceil h(c_0)^{-1} \ln |\ln(\sqrt{\pi} c_0 / 4)| \rceil$. -/
def invSqrtUpperIdx (c₀ : ℝ) : ℤ :=
  ⌈(invSqrtStepSize c₀)⁻¹ * Real.log |Real.log (Real.sqrt Real.pi * c₀ / 4)|⌉

/-- Explicit lower summation index
$M^-(c_0, T) = -\lceil h(c_0)^{-1}(2 |\ln(\sqrt{\pi} c_0 / 4)| + \ln T) \rceil$ on $[1, T]$. -/
def invSqrtLowerIdx (c₀ T : ℝ) : ℤ :=
  -⌈(invSqrtStepSize c₀)⁻¹ * (2 * |Real.log (Real.sqrt Real.pi * c₀ / 4)| + Real.log T)⌉

/-- Finite truncated exponential sum
$S_{h, M^-, M^+}(t) = \frac{h}{\sqrt{\pi}} \sum_{m = M^-}^{M^+} e^{m h / 2} \exp(-e^{m h} t)$
approximating $t^{-1 / 2}$. -/
def invSqrtExpSum (h : ℝ) (M_neg M_pos : ℤ) (t : ℝ) : ℝ :=
  (h / Real.sqrt Real.pi) * ∑ m ∈ Finset.Icc M_neg M_pos,
    Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * t)

theorem invSqrtStepSize_def (c₀ : ℝ) :
    invSqrtStepSize c₀ = Real.pi ^ 2 / Real.log (8 * Real.sqrt 2 / c₀ + 1) := rfl

theorem invSqrtUpperIdx_def (c₀ : ℝ) :
    invSqrtUpperIdx c₀ =
      ⌈(invSqrtStepSize c₀)⁻¹ * Real.log |Real.log (Real.sqrt Real.pi * c₀ / 4)|⌉ := rfl

theorem invSqrtLowerIdx_def (c₀ T : ℝ) :
    invSqrtLowerIdx c₀ T =
      -⌈(invSqrtStepSize c₀)⁻¹ * (2 * |Real.log (Real.sqrt Real.pi * c₀ / 4)| + Real.log T)⌉ := rfl

theorem invSqrtExpSum_def (h : ℝ) (M_neg M_pos : ℤ) (t : ℝ) :
    invSqrtExpSum h M_neg M_pos t = (h / Real.sqrt Real.pi) *
      ∑ m ∈ Finset.Icc M_neg M_pos,
        Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * t) := rfl

@[simp, grind =]
theorem invSqrtExpSum_zero_step (M_neg M_pos : ℤ) (t : ℝ) :
    invSqrtExpSum 0 M_neg M_pos t = 0 := by simp [invSqrtExpSum]

/-- `invSqrtExpSum h M_neg M_pos t` is strictly positive whenever $h > 0$ and $M^- \le M^+$. -/
theorem invSqrtExpSum_pos {h : ℝ} {M_neg M_pos : ℤ} (hh : 0 < h) (hM : M_neg ≤ M_pos) (t : ℝ) :
    0 < invSqrtExpSum h M_neg M_pos t :=
  mul_pos (div_pos hh (Real.sqrt_pos.mpr Real.pi_pos))
    (Finset.sum_pos (fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (Finset.nonempty_Icc.mpr hM))

/-- `invSqrtStepSize c₀` is strictly positive for every $c_0 > 0$. -/
theorem invSqrtStepSize_pos {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < invSqrtStepSize c₀ :=
  div_pos (sq_pos_of_pos Real.pi_pos)
    (Real.log_pos (by linarith [div_pos (mul_pos (by positivity : (0 : ℝ) < 8)
      (Real.sqrt_pos.mpr two_pos)) hc₀]))

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  refine (Real.lt_log_iff_exp_lt two_pos).mpr (lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_)
  rw [← Real.exp_natCast_mul, show (3 : ℕ) * (2 / 3 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num,
    Real.exp_natCast_mul]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private lemma log_sqrt_pi_mul_div_four_neg {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    Real.log (Real.sqrt Real.pi * c₀ / 4) < -Real.log 2 := by
  have hsqrt_pi : Real.sqrt Real.pi < 2 :=
    (Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four] : Real.pi < 2 ^ 2)).trans_eq
      (Real.sqrt_sq zero_le_two)
  have hpos : 0 < Real.sqrt Real.pi * c₀ / 4 :=
    div_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hc₀.1) (by positivity)
  exact (Real.log_lt_log hpos (by nlinarith [hc₀.1, hc₀.2] : Real.sqrt Real.pi * c₀ / 4 < 1 / 2)
    ).trans_eq (by rw [one_div, Real.log_inv])

private lemma two_thirds_lt_abs_log_param {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    (2 / 3 : ℝ) < |Real.log (Real.sqrt Real.pi * c₀ / 4)| ∧
      |Real.log (Real.sqrt Real.pi * c₀ / 4)| = -Real.log (Real.sqrt Real.pi * c₀ / 4) := by
  have hneg := log_sqrt_pi_mul_div_four_neg hc₀
  have h23 := two_thirds_lt_log_two
  rw [abs_of_neg (by linarith)]
  exact ⟨by linarith, rfl⟩

/-- For every $c_0 \in (0, 1)$ and $T \ge 1$, `invSqrtLowerIdx c₀ T < invSqrtUpperIdx c₀`. -/
theorem invSqrtLowerIdx_lt_invSqrtUpperIdx {c₀ T : ℝ} (hc₀ : c₀ ∈ Set.Ioo 0 1) (hT : 1 ≤ T) :
    invSqrtLowerIdx c₀ T < invSqrtUpperIdx c₀ := by
  rw [invSqrtLowerIdx_def, invSqrtUpperIdx_def]
  set h := invSqrtStepSize c₀
  have hh : 0 < h := invSqrtStepSize_pos hc₀.1
  set A := |Real.log (Real.sqrt Real.pi * c₀ / 4)|
  have hA : (2 / 3 : ℝ) < A := (two_thirds_lt_abs_log_param hc₀).1
  have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr Real.exp_one_gt_two
  have hlogA : -1 < Real.log A := by
    calc (-1 : ℝ) < -Real.log 2 := neg_lt_neg hlog2_lt
      _ = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
      _ < Real.log A := Real.log_lt_log (by positivity) (by linarith)
  have hmid : -(h⁻¹ * (2 * A + Real.log T)) < h⁻¹ * Real.log A := by
    rw [show -(h⁻¹ * (2 * A + Real.log T)) = h⁻¹ * (-(2 * A + Real.log T)) by ring]
    exact mul_lt_mul_of_pos_left (by linarith [Real.log_nonneg hT]) (inv_pos.mpr hh)
  have hleft : ((-⌈h⁻¹ * (2 * A + Real.log T)⌉ : ℤ) : ℝ) ≤ -(h⁻¹ * (2 * A + Real.log T)) := by
    rw [Int.cast_neg]; exact neg_le_neg (Int.le_ceil _)
  exact Int.cast_lt.mp (hleft.trans_lt (hmid.trans_le (Int.le_ceil _)))

/-- For every $c_0 \in (0, 1)$ and $T \ge 1$, `invSqrtLowerIdx c₀ T ≤ invSqrtUpperIdx c₀`. -/
theorem invSqrtLowerIdx_le_invSqrtUpperIdx {c₀ T : ℝ} (hc₀ : c₀ ∈ Set.Ioo 0 1) (hT : 1 ≤ T) :
    invSqrtLowerIdx c₀ T ≤ invSqrtUpperIdx c₀ :=
  (invSqrtLowerIdx_lt_invSqrtUpperIdx hc₀ hT).le

private lemma tsum_sub_sum_Icc_eq_tails {a : ℤ → ℝ} (ha : Summable a)
    {M_neg M_pos : ℤ} (hM : M_neg ≤ M_pos) :
    (∑' m : ℤ, a m) - (∑ m ∈ Finset.Icc M_neg M_pos, a m) =
      (∑' k : ℕ, a (M_neg - 1 - (k : ℤ))) + ∑' k : ℕ, a (M_pos + 1 + (k : ℤ)) := by
  have hshift := (Equiv.addRight M_neg).tsum_eq a
  simp only [Equiv.coe_addRight] at hshift
  have hpos_sum : Summable (fun n : ℕ ↦ a ((n : ℤ) + M_neg)) :=
    (ha.comp_injective (add_left_injective M_neg)).comp_injective Nat.cast_injective
  have hneg_sum : Summable (fun k : ℕ ↦ a (M_neg - 1 - (k : ℤ))) :=
    ha.comp_injective fun _ _ hij ↦ by omega
  have hsplitZ : (∑' m : ℤ, a m) =
      (∑' n : ℕ, a ((n : ℤ) + M_neg)) + ∑' k : ℕ, a (M_neg - 1 - (k : ℤ)) := by
    rw [← hshift, tsum_of_nat_of_neg_add_one (f := fun z : ℤ ↦ a (z + M_neg))
      hpos_sum (hneg_sum.congr fun k ↦ by congr 1; omega)]
    exact congrArg _ (tsum_congr fun k ↦ by congr 1; omega)
  set N : ℕ := (M_pos - M_neg).toNat
  have hN : (N : ℤ) = M_pos - M_neg := Int.toNat_of_nonneg (sub_nonneg.mpr hM)
  have hfin_eq : (∑ i ∈ Finset.range (N + 1), a ((i : ℤ) + M_neg)) =
      ∑ m ∈ Finset.Icc M_neg M_pos, a m :=
    Finset.sum_bij (fun i _ ↦ (i : ℤ) + M_neg)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ hij ↦ by omega)
      (fun m hm ↦ ⟨(m - M_neg).toNat,
        by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun _ _ ↦ rfl)
  have hup_eq : (∑' k : ℕ, a ((((k + (N + 1) : ℕ) : ℤ) + M_neg))) =
      ∑' k : ℕ, a (M_pos + 1 + (k : ℤ)) := tsum_congr fun k ↦ by congr 1; omega
  rw [hsplitZ, ← hpos_sum.sum_add_tsum_nat_add (N + 1), hfin_eq, hup_eq]; ring

/-- **General lower-tail geometric bound**: for every $h > 0$, $M^- \in \mathbb{Z}$, and $t > 0$,
$\frac{h}{\sqrt{\pi}} \sum_{k = 0}^\infty e^{(M^- - 1 - k) h / 2} \exp(-e^{(M^- - 1 - k) h} t)
\le \frac{2}{\sqrt{\pi}} e^{M^- h / 2}$. -/
theorem invSqrtLowerTail_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (M_neg : ℤ) :
    (h / Real.sqrt Real.pi) *
        (∑' k : ℕ, Real.exp (((M_neg - 1 - (k : ℤ) : ℤ) : ℝ) * h / 2) *
          Real.exp (-Real.exp (((M_neg - 1 - (k : ℤ) : ℤ) : ℝ) * h) * t)) ≤
      (2 / Real.sqrt Real.pi) * Real.exp ((M_neg : ℝ) * h / 2) := by
  let r : ℝ := Real.exp (-h / 2)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun k : ℕ ↦ Real.exp ((M_neg : ℝ) * h / 2) * (r * r ^ k))
      (Real.exp ((M_neg : ℝ) * h / 2) * (1 / (Real.exp (h / 2) - 1))) := by
    have hval : r * (1 - r)⁻¹ = 1 / (Real.exp (h / 2) - 1) := by
      dsimp [r]; rw [← div_eq_mul_inv]
      have hexp_gt : 1 < Real.exp (h / 2) := Real.one_lt_exp_iff.mpr (by linarith)
      have hinv : Real.exp (-h / 2) * Real.exp (h / 2) = 1 := by
        rw [← Real.exp_add, show -h / 2 + h / 2 = 0 by ring, Real.exp_zero]
      rw [div_eq_div_iff (by linarith) (by linarith)]; linear_combination hinv
    rw [← hval]
    exact ((hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left r).mul_left _
  have hterm_le : ∀ k : ℕ, Real.exp (((M_neg - 1 - (k : ℤ) : ℤ) : ℝ) * h / 2) *
      Real.exp (-Real.exp (((M_neg - 1 - (k : ℤ) : ℤ) : ℝ) * h) * t) ≤
      Real.exp ((M_neg : ℝ) * h / 2) * (r * r ^ k) := fun k ↦ by
    have hexp1 : Real.exp (-Real.exp (((M_neg - 1 - (k : ℤ) : ℤ) : ℝ) * h) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (((M_neg - 1 - (k : ℤ) : ℤ) : ℝ) * h)])
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hexp1).trans_eq ?_
    dsimp [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have htsum_le := (Summable.tsum_le_tsum hterm_le
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom.summable)
    hgeom.summable).trans_eq hgeom.tsum_eq
  have hfrac : h / (Real.exp (h / 2) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [Real.add_one_le_exp (h / 2)])]
    linarith [Real.add_one_le_exp (h / 2)]
  calc (h / Real.sqrt Real.pi) * ∑' k : ℕ, _
      ≤ (h / Real.sqrt Real.pi) *
          (Real.exp ((M_neg : ℝ) * h / 2) * (1 / (Real.exp (h / 2) - 1))) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = ((h / (Real.exp (h / 2) - 1)) / Real.sqrt Real.pi) * Real.exp ((M_neg : ℝ) * h / 2) := by
        ring
    _ ≤ (2 / Real.sqrt Real.pi) * Real.exp ((M_neg : ℝ) * h / 2) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hfrac (Real.sqrt_nonneg _)) (Real.exp_pos _).le

private lemma antitoneOn_invSqrtTerm {t x₀ : ℝ} (ht : 0 < t) (hx₀ : 1 / 2 ≤ Real.exp x₀ * t) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (x / 2) * Real.exp (-Real.exp x * t)) (Ici x₀) := by
  intro x₁ hx₁ x₂ hx₂ h12
  rw [mem_Ici] at hx₁ hx₂; dsimp only; rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hexp_diff : Real.exp x₀ * (x₂ - x₁) ≤ Real.exp x₂ - Real.exp x₁ := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x₂ - x₁)) (Real.exp_pos x₁).le
    rw [← Real.exp_add, show x₁ + (x₂ - x₁) = x₂ by ring] at hm
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx₁) (sub_nonneg.mpr h12)).trans
      (by linarith)
  have hmul2 : (Real.exp x₀ * t) * (x₂ - x₁) ≤ (Real.exp x₂ - Real.exp x₁) * t := by
    simpa [mul_assoc, mul_comm t] using mul_le_mul_of_nonneg_right hexp_diff ht.le
  linarith [mul_le_mul_of_nonneg_right hx₀ (sub_nonneg.mpr h12)]

private lemma hasDerivAt_upperTailPrimitive (C α t u₀ x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -C * Real.exp (-2 * α * (Real.exp (x / 2) * Real.sqrt t - u₀)))
      ((C * α * Real.sqrt t) * Real.exp (x / 2) *
        Real.exp (-2 * α * (Real.exp (x / 2) * Real.sqrt t - u₀))) x := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2) * Real.sqrt t - u₀)
      ((Real.exp (x / 2) * (1 / 2)) * Real.sqrt t) x :=
    ((((hasDerivAt_id x).div_const 2).exp).mul_const (Real.sqrt t)).sub_const u₀
  convert (hd1.const_mul (-2 * α)).exp.const_mul (-C) using 1; ring

private lemma integral_Ioi_invSqrtTerm_le {t x₀ : ℝ} (ht : 0 < t)
    (hx₀ : (4 / 5 : ℝ) ^ 2 ≤ Real.exp x₀ * t) :
    (∫ x in Ioi x₀, Real.exp (x / 2) * Real.exp (-Real.exp x * t)) ≤
      Real.exp (-Real.exp x₀ * t) / Real.sqrt t := by
  set u₀ : ℝ := Real.exp (x₀ / 2) * Real.sqrt t
  have hu₀_sq : u₀ ^ 2 = Real.exp x₀ * t := by
    dsimp [u₀]; rw [mul_pow, Real.sq_sqrt ht.le, ← Real.exp_natCast_mul]; congr 2; ring
  have hu₀_ge : (4 / 5 : ℝ) ≤ u₀ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hu₀_sq ▸ hx₀)
  set α : ℝ := u₀ + 1 / 3
  have hα_pos : 0 < α := by dsimp [α]; linarith
  set C : ℝ := Real.exp (1 / 9) * Real.exp (-(u₀ ^ 2)) / (α * Real.sqrt t)
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  let G : ℝ → ℝ := fun x ↦ -C * Real.exp (-2 * α * (Real.exp (x / 2) * Real.sqrt t - u₀))
  let G' : ℝ → ℝ := fun x ↦ (C * α * Real.sqrt t) * Real.exp (x / 2) *
    Real.exp (-2 * α * (Real.exp (x / 2) * Real.sqrt t - u₀))
  have hderiv : ∀ x ∈ Ici x₀, HasDerivAt G (G' x) x :=
    fun x _ ↦ hasDerivAt_upperTailPrimitive C α t u₀ x
  have hG'_nonneg : ∀ x ∈ Ioi x₀, 0 ≤ G' x := fun _ _ ↦ by dsimp [G']; positivity
  have hG_tendsto : Tendsto G atTop (𝓝 0) := by
    have hu_top : Tendsto (fun x : ℝ ↦ Real.exp (x / 2) * Real.sqrt t - u₀) atTop atTop :=
      ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).atTop_mul_const
        (Real.sqrt_pos.mpr ht)).atTop_add tendsto_const_nhds
    have hexp_bot : Tendsto (fun x : ℝ ↦ -2 * α * (Real.exp (x / 2) * Real.sqrt t - u₀))
        atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hu_top.const_mul_atTop (mul_pos two_pos hα_pos))).congr
        fun x ↦ by dsimp; ring
    simpa [G] using (Real.tendsto_exp_atBot.comp hexp_bot).const_mul (-C)
  have hint_f : IntegrableOn (fun x : ℝ ↦ Real.exp (x / 2) * Real.exp (-Real.exp x * t))
      (Ioi x₀) := by
    have hint_all : Integrable (fun x : ℝ ↦ Real.exp (x / 2) * Real.exp (-Real.exp x * t)) := by
      simp_rw [exp_div_two_mul_exp_neg_exp_mul_eq ht]
      exact (integrable_invSqrtKernel.comp_add_right (Real.log t)).const_mul _
    exact hint_all.integrableOn
  have hcoef : C * α * Real.sqrt t = Real.exp (1 / 9) * Real.exp (-(u₀ ^ 2)) := by
    dsimp [C]; field_simp [mul_ne_zero hα_pos.ne' (Real.sqrt_pos.mpr ht).ne']
  have hpt : ∀ x ∈ Ioi x₀, Real.exp (x / 2) * Real.exp (-Real.exp x * t) ≤ G' x := fun x _ ↦ by
    set u : ℝ := Real.exp (x / 2) * Real.sqrt t
    have hu_sq : u ^ 2 = Real.exp x * t := by
      dsimp [u]; rw [mul_pow, Real.sq_sqrt ht.le, ← Real.exp_natCast_mul]; congr 2; ring
    have hquad : -Real.exp x * t ≤ 1 / 9 - u₀ ^ 2 - 2 * α * (u - u₀) := by
      have hid : u ^ 2 = u₀ ^ 2 + 2 * (u₀ + 1 / 3) * (u - u₀) - 1 / 9 + (u - u₀ - 1 / 3) ^ 2 := by
        ring
      dsimp [α]; linarith [sq_nonneg (u - u₀ - 1 / 3)]
    dsimp only [G']; rw [hcoef]
    calc Real.exp (x / 2) * Real.exp (-Real.exp x * t)
        ≤ Real.exp (x / 2) * Real.exp (1 / 9 - u₀ ^ 2 - 2 * α * (u - u₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (Real.exp_pos _).le
      _ = Real.exp (1 / 9) * Real.exp (-(u₀ ^ 2)) * Real.exp (x / 2) *
            Real.exp (-2 * α * (u - u₀)) := by
          rw [show 1 / 9 - u₀ ^ 2 - 2 * α * (u - u₀) =
            (1 / 9 + -(u₀ ^ 2)) + (-2 * α * (u - u₀)) by ring, Real.exp_add, Real.exp_add]; ring
  have hint_le : (∫ x in Ioi x₀, Real.exp (x / 2) * Real.exp (-Real.exp x * t)) ≤ C :=
    (setIntegral_mono_on hint_f
      (integrableOn_Ioi_deriv_of_nonneg' hderiv hG'_nonneg hG_tendsto) measurableSet_Ioi hpt
      ).trans_eq (by
        rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hG'_nonneg hG_tendsto]; simp [G, u₀])
  have he19 : Real.exp (1 / 9) < 17 / 15 := by
    refine lt_of_pow_lt_pow_left₀ 9 (by positivity) ?_
    rw [← Real.exp_natCast_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
  refine hint_le.trans ?_
  dsimp [C]; rw [hu₀_sq]
  calc Real.exp (1 / 9) * Real.exp (-(Real.exp x₀ * t)) / (α * Real.sqrt t)
      ≤ α * Real.exp (-(Real.exp x₀ * t)) / (α * Real.sqrt t) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (Real.exp_pos _).le) (by positivity)
    _ = Real.exp (-Real.exp x₀ * t) / Real.sqrt t := by
        rw [neg_mul]; field_simp [hα_pos.ne', (Real.sqrt_pos.mpr ht).ne']

/-- **General upper-tail integral bound**: if $h > 0$, $t > 0$, and $e^{M^+ h} t \ge (4 / 5)^2$,
then $\frac{h}{\sqrt{\pi}} \sum_{k = 0}^\infty e^{(M^+ + 1 + k) h / 2} \exp(-e^{(M^+ + 1 + k) h} t)
\le \frac{\exp(-e^{M^+ h} t)}{\sqrt{\pi}\sqrt{t}}$. -/
theorem invSqrtUpperTail_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {M_pos : ℤ}
    (hM_pos : (4 / 5 : ℝ) ^ 2 ≤ Real.exp ((M_pos : ℝ) * h) * t) :
    (h / Real.sqrt Real.pi) *
        (∑' k : ℕ, Real.exp (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h / 2) *
          Real.exp (-Real.exp (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h) * t)) ≤
      Real.exp (-Real.exp ((M_pos : ℝ) * h) * t) / (Real.sqrt Real.pi * Real.sqrt t) := by
  set x₀ : ℝ := (M_pos : ℝ) * h
  let φ : ℝ → ℝ := fun x ↦ Real.exp (x / 2) * Real.exp (-Real.exp x * t)
  have hanti := antitoneOn_invSqrtTerm ht (by nlinarith : 1 / 2 ≤ Real.exp x₀ * t)
  have hint_all : Integrable φ := by
    dsimp [φ]; simp_rw [exp_div_two_mul_exp_neg_exp_mul_eq ht]
    exact (integrable_invSqrtKernel.comp_add_right (Real.log t)).const_mul _
  have hsum_tail : Summable (fun k : ℕ ↦ φ (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h)) :=
    (summable_invSqrtExpTerm hh ht).comp_injective fun _ _ hij ↦ by omega
  have hstep : ∀ k : ℕ, h * φ (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h) ≤
      ∫ x in x₀ + (k : ℝ) * h..x₀ + ((k + 1 : ℕ) : ℝ) * h, φ x := fun k ↦ by
    set a := x₀ + (k : ℝ) * h; set b := x₀ + ((k + 1 : ℕ) : ℝ) * h
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
    rw [show (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h) = b by dsimp [b, x₀]; push_cast; ring,
      intervalIntegral.integral_of_le hab,
      show h * φ b = ∫ _ in Ioc a b, φ b by
        rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
          show b - a = h by dsimp [a, b]; push_cast; ring]]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint_all.integrableOn
      measurableSet_Ioc fun x hx ↦ ?_
    have ha_ge : x₀ ≤ a := by dsimp [a]; nlinarith
    exact hanti (ha_ge.trans hx.1.le) (ha_ge.trans hab) hx.2
  have hpart : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, h * φ (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h)) ≤ ∫ x in Ioi x₀, φ x :=
    fun K ↦ (Finset.sum_le_sum fun k _ ↦ hstep k).trans <| by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hint_all.intervalIntegrable]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity))]
      exact setIntegral_mono_set hint_all.integrableOn
        (Eventually.of_forall fun x ↦ by dsimp [φ]; positivity)
        (Eventually.of_forall fun _ hx ↦ hx.1)
  have htsum_le : h * (∑' k : ℕ, φ (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h)) ≤ ∫ x in Ioi x₀, φ x := by
    rw [← tsum_mul_left]; exact (hsum_tail.mul_left h).tsum_le_of_sum_range_le hpart
  calc (h / Real.sqrt Real.pi) * (∑' k : ℕ, φ (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h))
      = (1 / Real.sqrt Real.pi) * (h * ∑' k : ℕ, φ (((M_pos + 1 + (k : ℤ) : ℤ) : ℝ) * h)) := by
          ring
    _ ≤ (1 / Real.sqrt Real.pi) * ∫ x in Ioi x₀, φ x :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ ≤ (1 / Real.sqrt Real.pi) * (Real.exp (-Real.exp x₀ * t) / Real.sqrt t) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_invSqrtTerm_le ht hM_pos) (by positivity)
    _ = Real.exp (-Real.exp ((M_pos : ℝ) * h) * t) / (Real.sqrt Real.pi * Real.sqrt t) := by
        dsimp [x₀]; ring

/-- **Bachmayr uniform relative error bound** on $[1, T]$: for every $c_0 \in (0, 1)$, $T \ge 1$,
and $t \in [1, T]$,
$\left|\frac{1}{\sqrt{t}} - S_{h(c_0), M^-(c_0, T), M^+(c_0)}(t)\right| \le \frac{c_0}{\sqrt{t}}$.
-/
theorem abs_one_div_sqrt_sub_invSqrtExpSum_le {c₀ T t : ℝ}
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (hT : 1 ≤ T) (ht : t ∈ Set.Icc 1 T) :
    |1 / Real.sqrt t -
        invSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) t| ≤
      c₀ / Real.sqrt t := by
  have hc₀_pos : 0 < c₀ := hc₀.1
  set h := invSqrtStepSize c₀
  set M_neg := invSqrtLowerIdx c₀ T
  set M_pos := invSqrtUpperIdx c₀
  have hh : 0 < h := invSqrtStepSize_pos hc₀_pos
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht.1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos hT
  have hM : M_neg ≤ M_pos := invSqrtLowerIdx_le_invSqrtUpperIdx hc₀ hT
  set A := |Real.log (Real.sqrt Real.pi * c₀ / 4)|
  obtain ⟨hA_23, hA_eq⟩ := two_thirds_lt_abs_log_param hc₀
  have hexp_negA : Real.exp (-A) = Real.sqrt Real.pi * c₀ / 4 := by
    rw [show A = |Real.log (Real.sqrt Real.pi * c₀ / 4)| from rfl, hA_eq, neg_neg]
    exact Real.exp_log (by positivity)
  have halias : |1 / Real.sqrt t - invSqrtExpSumInf h t| ≤ (c₀ / 4) / Real.sqrt t := by
    refine (abs_one_div_sqrt_sub_invSqrtExpSumInf_le hh ht_pos).trans_eq ?_
    rw [show Real.pi ^ 2 / h = Real.log (8 * Real.sqrt 2 / c₀ + 1) by
        dsimp [h]; rw [invSqrtStepSize_def, div_div_cancel₀ (sq_pos_of_pos Real.pi_pos).ne'],
      Real.exp_log (by positivity), add_sub_cancel_right]
    field_simp [hc₀_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']; ring
  let a : ℤ → ℝ := fun m ↦ Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * t)
  have htail_eq : invSqrtExpSumInf h t - invSqrtExpSum h M_neg M_pos t =
      (h / Real.sqrt Real.pi) * (∑' k : ℕ, a (M_neg - 1 - (k : ℤ))) +
        (h / Real.sqrt Real.pi) * (∑' k : ℕ, a (M_pos + 1 + (k : ℤ))) := by
    rw [invSqrtExpSumInf_def, invSqrtExpSum_def, ← mul_sub,
      tsum_sub_sum_Icc_eq_tails (summable_invSqrtExpTerm hh ht_pos) hM, mul_add]
  have htail_nonneg : 0 ≤ invSqrtExpSumInf h t - invSqrtExpSum h M_neg M_pos t := by
    rw [htail_eq]
    exact add_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by dsimp [a]; positivity))
      (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by dsimp [a]; positivity))
  have hlow : (h / Real.sqrt Real.pi) * (∑' k : ℕ, a (M_neg - 1 - (k : ℤ))) ≤
      (c₀ / 2) / Real.sqrt t := by
    have hM_neg_h : (M_neg : ℝ) * h ≤ -(2 * A + Real.log T) := by
      dsimp [M_neg]; rw [invSqrtLowerIdx_def, Int.cast_neg, neg_mul]; refine neg_le_neg ?_
      have hm := mul_le_mul_of_nonneg_right (Int.le_ceil (h⁻¹ * (2 * A + Real.log T))) hh.le
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hm
    have hexp_M_neg :
        Real.exp ((M_neg : ℝ) * h / 2) ≤ (Real.sqrt Real.pi * c₀ / 4) / Real.sqrt T := by
      calc Real.exp ((M_neg : ℝ) * h / 2)
          ≤ Real.exp (-A - Real.log T / 2) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.sqrt Real.pi * c₀ / 4) / Real.sqrt T := by
            rw [Real.exp_sub, hexp_negA, exp_log_div_two hT_pos]
    calc (h / Real.sqrt Real.pi) * (∑' k : ℕ, a (M_neg - 1 - (k : ℤ)))
        ≤ (2 / Real.sqrt Real.pi) * Real.exp ((M_neg : ℝ) * h / 2) :=
          invSqrtLowerTail_le hh ht_pos M_neg
      _ ≤ (2 / Real.sqrt Real.pi) * ((Real.sqrt Real.pi * c₀ / 4) / Real.sqrt T) :=
          mul_le_mul_of_nonneg_left hexp_M_neg (by positivity)
      _ = (c₀ / 2) / Real.sqrt T := by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
      _ ≤ (c₀ / 2) / Real.sqrt t :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr ht_pos)
            (Real.sqrt_le_sqrt ht.2)
  have hup : (h / Real.sqrt Real.pi) * (∑' k : ℕ, a (M_pos + 1 + (k : ℤ))) ≤
      (c₀ / 4) / Real.sqrt t := by
    have hM_pos_h : Real.log A ≤ (M_pos : ℝ) * h := by
      dsimp [M_pos]; rw [invSqrtUpperIdx_def]
      have hm := mul_le_mul_of_nonneg_right (Int.le_ceil (h⁻¹ * Real.log A)) hh.le
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hm
    have hexp_M_pos : A ≤ Real.exp ((M_pos : ℝ) * h) * t := by
      have h1 : A ≤ Real.exp ((M_pos : ℝ) * h) := by
        rw [← Real.exp_log (by linarith : 0 < A)]; exact Real.exp_le_exp.mpr hM_pos_h
      nlinarith [ht.1, Real.exp_pos ((M_pos : ℝ) * h)]
    calc (h / Real.sqrt Real.pi) * (∑' k : ℕ, a (M_pos + 1 + (k : ℤ)))
        ≤ Real.exp (-Real.exp ((M_pos : ℝ) * h) * t) / (Real.sqrt Real.pi * Real.sqrt t) :=
          invSqrtUpperTail_le hh ht_pos (by nlinarith)
      _ ≤ Real.exp (-A) / (Real.sqrt Real.pi * Real.sqrt t) :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = (c₀ / 4) / Real.sqrt t := by
          rw [hexp_negA]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have htri : |1 / Real.sqrt t - invSqrtExpSum h M_neg M_pos t| ≤
      |1 / Real.sqrt t - invSqrtExpSumInf h t| +
        |invSqrtExpSumInf h t - invSqrtExpSum h M_neg M_pos t| := by
    simpa using abs_add_le (1 / Real.sqrt t - invSqrtExpSumInf h t)
      (invSqrtExpSumInf h t - invSqrtExpSum h M_neg M_pos t)
  rw [abs_of_nonneg htail_nonneg, htail_eq] at htri
  have hsum_budget : (c₀ / 4) / Real.sqrt t + ((c₀ / 2) / Real.sqrt t + (c₀ / 4) / Real.sqrt t) =
      c₀ / Real.sqrt t := by ring
  linarith

/-- Multiplicative two-sided sandwich $1 - c_0 \le S(t)\sqrt{t} \le 1 + c_0$ on $[1, T]$. -/
theorem invSqrtExpSum_mul_sqrt_bounds {c₀ T t : ℝ}
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (hT : 1 ≤ T) (ht : t ∈ Set.Icc 1 T) :
    1 - c₀ ≤ invSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) t *
        Real.sqrt t ∧
      invSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) t *
        Real.sqrt t ≤ 1 + c₀ := by
  set S := invSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) t
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos ht.1)
  have herr : |1 - S * Real.sqrt t| ≤ c₀ := by
    calc |1 - S * Real.sqrt t| = |(1 / Real.sqrt t - S) * Real.sqrt t| := by
          congr 1; field_simp [hsq_pos.ne']
      _ = |1 / Real.sqrt t - S| * Real.sqrt t := by rw [abs_mul, abs_of_pos hsq_pos]
      _ ≤ (c₀ / Real.sqrt t) * Real.sqrt t :=
          mul_le_mul_of_nonneg_right (abs_one_div_sqrt_sub_invSqrtExpSum_le hc₀ hT ht) hsq_pos.le
      _ = c₀ := div_mul_cancel₀ c₀ hsq_pos.ne'
  rw [abs_le] at herr; exact ⟨by linarith [herr.2], by linarith [herr.1]⟩

/-- Squared multiplicative sandwich $(1 - c_0)^2 \le S(t)^2 t \le (1 + c_0)^2$ on $[1, T]$. -/
theorem invSqrtExpSum_sq_mul_bounds {c₀ T t : ℝ}
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (hT : 1 ≤ T) (ht : t ∈ Set.Icc 1 T) :
    (1 - c₀) ^ 2 ≤
        invSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) t ^ 2 * t ∧
      invSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) t ^ 2 * t ≤
        (1 + c₀) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := invSqrtExpSum_mul_sqrt_bounds hc₀ hT ht
  set S := invSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) t
  have h1c : 0 ≤ 1 - c₀ := sub_nonneg.mpr hc₀.2.le
  have hSsq : (S * Real.sqrt t) ^ 2 = S ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans ht.1)]
  rw [← hSsq]
  exact ⟨pow_le_pow_left₀ h1c hlo 2, pow_le_pow_left₀ (h1c.trans hlo) hhi 2⟩

end TruncatedExpSum

/-! ### 3. Symmetric Matrix Functional Calculus and Spectral Sandwich -/

section MatrixFunctionalCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix exponential-sum approximation to $W^{-1 / 2}$:
$S_{h, M^-, M^+}(W) = \frac{h}{\sqrt{\pi}} \sum_{m = M^-}^{M^+} e^{m h / 2} \exp(-e^{m h} W)$. -/
def matrixInvSqrtExpSum (h : ℝ) (M_neg M_pos : ℤ) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (h / Real.sqrt Real.pi) •
    ∑ m ∈ Finset.Icc M_neg M_pos,
      Real.exp ((m : ℝ) * h / 2) • NormedSpace.exp (-Real.exp ((m : ℝ) * h) • W)

theorem matrixInvSqrtExpSum_def (h : ℝ) (M_neg M_pos : ℤ) (W : Matrix ι ι ℝ) :
    matrixInvSqrtExpSum h M_neg M_pos W = (h / Real.sqrt Real.pi) •
      ∑ m ∈ Finset.Icc M_neg M_pos,
        Real.exp ((m : ℝ) * h / 2) • NormedSpace.exp (-Real.exp ((m : ℝ) * h) • W) := rfl

@[simp, grind =]
theorem matrixInvSqrtExpSum_zero_step (M_neg M_pos : ℤ) (W : Matrix ι ι ℝ) :
    matrixInvSqrtExpSum 0 M_neg M_pos W = 0 := by simp [matrixInvSqrtExpSum]

/-- `matrixInvSqrtExpSum` evaluates entrywise as `invSqrtExpSum` on any diagonal matrix. -/
@[simp, grind =]
theorem matrixInvSqrtExpSum_diagonal (h : ℝ) (M_neg M_pos : ℤ) (d : ι → ℝ) :
    matrixInvSqrtExpSum h M_neg M_pos (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ invSqrtExpSum h M_neg M_pos (d i)) := by
  rw [matrixInvSqrtExpSum_def]
  have hterm : ∀ m : ℤ,
      Real.exp ((m : ℝ) * h / 2) • NormedSpace.exp (-Real.exp ((m : ℝ) * h) • Matrix.diagonal d) =
        Matrix.diagonal (fun i ↦
          Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * d i)) := fun m ↦ by
    have hd : -Real.exp ((m : ℝ) * h) • Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ -Real.exp ((m : ℝ) * h) * d i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
    ext i j; by_cases hij : i = j <;> simp [hij]
  simp_rw [hterm]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.sum_apply, invSqrtExpSum_def]
  · simp [Matrix.sum_apply, hij]

/-- Similarity equivariance of `matrixInvSqrtExpSum` under conjugation by matrix units. -/
theorem matrixInvSqrtExpSum_units_conj (h : ℝ) (M_neg M_pos : ℤ)
    (U : (Matrix ι ι ℝ)ˣ) (W : Matrix ι ι ℝ) :
    matrixInvSqrtExpSum h M_neg M_pos ((U : Matrix ι ι ℝ) * W * (↑(U⁻¹) : Matrix ι ι ℝ)) =
      (U : Matrix ι ι ℝ) * matrixInvSqrtExpSum h M_neg M_pos W * (↑(U⁻¹) : Matrix ι ι ℝ) := by
  rw [matrixInvSqrtExpSum_def, matrixInvSqrtExpSum_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.exp_units_conj U (-Real.exp ((m : ℝ) * h) • W),
    Matrix.mul_smul, Matrix.smul_mul]

/-- Similarity equivariance of `matrixInvSqrtExpSum` under conjugation by any invertible matrix. -/
theorem matrixInvSqrtExpSum_conj (h : ℝ) (M_neg M_pos : ℤ)
    {U : Matrix ι ι ℝ} (hU : IsUnit U) (W : Matrix ι ι ℝ) :
    matrixInvSqrtExpSum h M_neg M_pos (U * W * U⁻¹) =
      U * matrixInvSqrtExpSum h M_neg M_pos W * U⁻¹ := by
  obtain ⟨u, rfl⟩ := hU; rw [← Matrix.coe_units_inv]
  exact matrixInvSqrtExpSum_units_conj h M_neg M_pos u W

/-- Spectral diagonalization of `matrixInvSqrtExpSum` on a real symmetric (`IsHermitian`) matrix `W`
via `hW.eigenvectorUnitary`. -/
theorem matrixInvSqrtExpSum_eq_conjStarAlgAut (h : ℝ) (M_neg M_pos : ℤ)
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    matrixInvSqrtExpSum h M_neg M_pos W =
      Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
        (Matrix.diagonal (fun i ↦ invSqrtExpSum h M_neg M_pos (hW.eigenvalues i))) := by
  set Q : Matrix ι ι ℝ := (hW.eigenvectorUnitary : Matrix ι ι ℝ)
  have hQ_inv : Q⁻¹ = star Q :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hW.eigenvectorUnitary)
  have hspec : W = Q * Matrix.diagonal hW.eigenvalues * Q⁻¹ := by
    rw [hQ_inv]
    simpa [Q, Unitary.conjStarAlgAut_apply, Function.comp_def] using hW.spectral_theorem
  conv_lhs => rw [hspec]
  rw [matrixInvSqrtExpSum_conj h M_neg M_pos Unitary.isUnit_coe, matrixInvSqrtExpSum_diagonal,
    hQ_inv]
  simp [Q, Unitary.conjStarAlgAut_apply]

/-- If `W` is real symmetric (`IsHermitian`), then `matrixInvSqrtExpSum h M_neg M_pos W` is real
symmetric (`IsHermitian`). -/
theorem isHermitian_matrixInvSqrtExpSum (h : ℝ) (M_neg M_pos : ℤ)
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    (matrixInvSqrtExpSum h M_neg M_pos W).IsHermitian := by
  rw [matrixInvSqrtExpSum_def]
  have h_sum : ∀ s : Finset ℤ, (∑ m ∈ s, Real.exp ((m : ℝ) * h / 2) •
      NormedSpace.exp (-Real.exp ((m : ℝ) * h) • W)).IsHermitian := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons m s _ ih =>
      rw [Finset.sum_cons]
      have hneg : (-Real.exp ((m : ℝ) * h) • W).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hW.eq]
      have hexp : (Real.exp ((m : ℝ) * h / 2) •
          NormedSpace.exp (-Real.exp ((m : ℝ) * h) • W)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hneg.exp.eq]
      exact hexp.add ih
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (h_sum _).eq]

/-- Real transpose symmetry of `matrixInvSqrtExpSum` for symmetric `W`. -/
theorem isSymm_matrixInvSqrtExpSum (h : ℝ) (M_neg M_pos : ℤ)
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) :
    (matrixInvSqrtExpSum h M_neg M_pos W).IsSymm := by
  have hWherm : W.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hW
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using
    isHermitian_matrixInvSqrtExpSum h M_neg M_pos hWherm

/-- If `W` is real symmetric (`IsHermitian`), then `matrixInvSqrtExpSum h M_neg M_pos W` commutes
with `W`. -/
theorem commute_matrixInvSqrtExpSum (h : ℝ) (M_neg M_pos : ℤ)
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    Commute (matrixInvSqrtExpSum h M_neg M_pos W) W := by
  rw [Commute, SemiconjBy]
  have hSW := matrixInvSqrtExpSum_eq_conjStarAlgAut h M_neg M_pos hW
  have hWeq := hW.spectral_theorem
  calc matrixInvSqrtExpSum h M_neg M_pos W * W
      = Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
          (Matrix.diagonal (fun i ↦ invSqrtExpSum h M_neg M_pos (hW.eigenvalues i)) *
            Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues)) :=
          (congrArg₂ (· * ·) hSW hWeq).trans (map_mul _ _ _).symm
    _ = Unitary.conjStarAlgAut ℝ _ hW.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
            Matrix.diagonal (fun i ↦ invSqrtExpSum h M_neg M_pos (hW.eigenvalues i))) := by
          congr 1; simp [Matrix.diagonal_mul_diagonal, mul_comm]
    _ = W * matrixInvSqrtExpSum h M_neg M_pos W := by
          rw [map_mul]; exact (congrArg₂ (· * ·) hWeq hSW).symm

/-- Action of `matrixInvSqrtExpSum` on each orthonormal eigenvector `hW.eigenvectorBasis j`. -/
theorem matrixInvSqrtExpSum_mulVec_eigenvectorBasis (h : ℝ) (M_neg M_pos : ℤ)
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (j : ι) :
    matrixInvSqrtExpSum h M_neg M_pos W *ᵥ ⇑(hW.eigenvectorBasis j) =
      invSqrtExpSum h M_neg M_pos (hW.eigenvalues j) • ⇑(hW.eigenvectorBasis j) := by
  rw [matrixInvSqrtExpSum_eq_conjStarAlgAut h M_neg M_pos hW, Unitary.conjStarAlgAut_apply,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW.star_eigenvectorUnitary_mulVec j,
    Matrix.diagonal_mulVec_single, mul_one,
    show Pi.single j (invSqrtExpSum h M_neg M_pos (hW.eigenvalues j)) =
      invSqrtExpSum h M_neg M_pos (hW.eigenvalues j) • Pi.single j (1 : ℝ) by
      ext k; simp [Pi.single_apply],
    Matrix.mulVec_smul, hW.eigenvectorUnitary_mulVec j]

/-- Action of `S(W) * W * S(W)` on each orthonormal eigenvector `hW.eigenvectorBasis j`. -/
theorem matrixInvSqrtExpSum_mul_self_mulVec_eigenvectorBasis (h : ℝ) (M_neg M_pos : ℤ)
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (j : ι) :
    (matrixInvSqrtExpSum h M_neg M_pos W * W * matrixInvSqrtExpSum h M_neg M_pos W) *ᵥ
        ⇑(hW.eigenvectorBasis j) =
      (invSqrtExpSum h M_neg M_pos (hW.eigenvalues j) ^ 2 * hW.eigenvalues j) •
        ⇑(hW.eigenvectorBasis j) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    matrixInvSqrtExpSum_mulVec_eigenvectorBasis h M_neg M_pos hW j, Matrix.mulVec_smul,
    hW.mulVec_eigenvectorBasis j, Matrix.mulVec_smul, Matrix.mulVec_smul,
    matrixInvSqrtExpSum_mulVec_eigenvectorBasis h M_neg M_pos hW j, smul_smul, smul_smul]
  congr 1; ring

private lemma inner_toEuclideanLin_eq_sum_eigenvectorBasis
    {A W : Matrix ι ι ℝ} (hW : W.IsHermitian) {μ : ι → ℝ}
    (heig : ∀ i : ι, A *ᵥ ⇑(hW.eigenvectorBasis i) = μ i • ⇑(hW.eigenvectorBasis i))
    (x : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin x, x⟫_ℝ = ∑ i : ι, μ i * ‖hW.eigenvectorBasis.repr x i‖ ^ 2 := by
  set b := hW.eigenvectorBasis
  have hAb : ∀ i : ι, A.toEuclideanLin (b i) = μ i • b i := fun i ↦
    PiLp.ext fun k ↦ by simpa [Matrix.toLpLin_apply] using congr_fun (heig i) k
  have hAx : A.toEuclideanLin x = ∑ i : ι, b.repr x i • (μ i • b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hAb i]
  rw [hAx, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, ← b.repr_apply_apply x i, Real.norm_eq_abs,
    sq_abs]
  ring

/-- For any real symmetric (`IsHermitian`) matrix `W`, `h > 0`, and `M_neg ≤ M_pos`,
`matrixInvSqrtExpSum h M_neg M_pos W` is symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_matrixInvSqrtExpSum {h : ℝ} {M_neg M_pos : ℤ} (hh : 0 < h) (hM : M_neg ≤ M_pos)
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    (matrixInvSqrtExpSum h M_neg M_pos W).PosDef := by
  rw [matrixInvSqrtExpSum_eq_conjStarAlgAut h M_neg M_pos hW, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]
  exact fun i ↦ invSqrtExpSum_pos hh hM (hW.eigenvalues i)

/-- **Equivalence between real-spectrum inclusion and Euclidean Rayleigh bounds**: for any real
symmetric matrix `W : Matrix ι ι ℝ` and any `a b : ℝ`, `spectrum ℝ W ⊆ Set.Icc a b` if and only if
`a * ‖x‖ ^ 2 ≤ ⟪W.toEuclideanLin x, x⟫_ℝ ≤ b * ‖x‖ ^ 2` for every `x : EuclideanSpace ℝ ι`. -/
theorem spectrum_subset_Icc_iff_inner_toEuclideanLin_bounds
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (a b : ℝ) :
    spectrum ℝ W ⊆ Set.Icc a b ↔
      ∀ x : EuclideanSpace ℝ ι,
        a * ‖x‖ ^ 2 ≤ ⟪W.toEuclideanLin x, x⟫_ℝ ∧ ⟪W.toEuclideanLin x, x⟫_ℝ ≤ b * ‖x‖ ^ 2 := by
  rw [hW.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff]
  constructor
  · intro heig x
    have hparseval : ∑ i : ι, ‖hW.eigenvectorBasis.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [hW.eigenvectorBasis.repr_apply_apply] using
        hW.eigenvectorBasis.sum_sq_norm_inner_right x
    rw [inner_toEuclideanLin_eq_sum_eigenvectorBasis hW hW.mulVec_eigenvectorBasis x, ← hparseval,
      Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i).2 (sq_nonneg _)⟩
  · intro hquad i
    have hv := hquad (hW.eigenvectorBasis i)
    have hWv : W.toEuclideanLin (hW.eigenvectorBasis i) =
        hW.eigenvalues i • hW.eigenvectorBasis i :=
      PiLp.ext fun k ↦ by
        simpa [Matrix.toLpLin_apply] using congr_fun (hW.mulVec_eigenvectorBasis i) k
    rw [hWv, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hW.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one] at hv
    simp only [mul_one] at hv; exact hv

private lemma spectrum_subset_Icc_one_iff_inner_toEuclideanLin_bounds
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (T : ℝ) :
    spectrum ℝ W ⊆ Set.Icc 1 T ↔
      ∀ x : EuclideanSpace ℝ ι,
        ‖x‖ ^ 2 ≤ ⟪W.toEuclideanLin x, x⟫_ℝ ∧ ⟪W.toEuclideanLin x, x⟫_ℝ ≤ T * ‖x‖ ^ 2 := by
  simpa only [one_mul] using spectrum_subset_Icc_iff_inner_toEuclideanLin_bounds hW 1 T

/-- Congruence product `S(W) * W * S(W)` is symmetric (`IsHermitian`) whenever `W` is symmetric. -/
theorem isHermitian_matrixInvSqrtExpSum_mul_self (h : ℝ) (M_neg M_pos : ℤ)
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    (matrixInvSqrtExpSum h M_neg M_pos W * W *
      matrixInvSqrtExpSum h M_neg M_pos W).IsHermitian := by
  have hS := isHermitian_matrixInvSqrtExpSum h M_neg M_pos hW
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq, hW.eq,
    Matrix.mul_assoc]

/-- **Symmetric matrix $[1, T]$ spectral sandwich** (under `spectrum ℝ W ⊆ Set.Icc 1 T`): for any
real symmetric `W : Matrix ι ι ℝ` with spectrum in $[1, T]$, $c_0 \in (0, 1)$, and
$S_W = S_{h(c_0), M^-(c_0, T), M^+(c_0)}(W)$,
$(1 - c_0)^2 \langle x, x \rangle \le \langle S_W W S_W x, x \rangle \le
(1 + c_0)^2 \langle x, x \rangle$ for every $x \in \mathbb{R}^\iota$. -/
theorem inner_matrixInvSqrtExpSum_mul_self_bounds
    {W : Matrix ι ι ℝ} {T c₀ : ℝ} (hW : W.IsHermitian)
    (hspec : spectrum ℝ W ⊆ Set.Icc 1 T) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ ι) :
    let S_W := matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
      (invSqrtUpperIdx c₀) W
    (1 - c₀) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ≤ (1 + c₀) ^ 2 * ⟪x, x⟫_ℝ := by
  intro S_W
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hi₀ := hspec (hW.eigenvalues_mem_spectrum_real i₀)
    have hT : 1 ≤ T := hi₀.1.trans hi₀.2
    have hparseval : ∑ i : ι, ‖hW.eigenvectorBasis.repr x i‖ ^ 2 = ⟪x, x⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      simpa only [hW.eigenvectorBasis.repr_apply_apply] using
        hW.eigenvectorBasis.sum_sq_norm_inner_right x
    have hdiag := inner_toEuclideanLin_eq_sum_eigenvectorBasis hW
      (matrixInvSqrtExpSum_mul_self_mulVec_eigenvectorBasis
        (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) hW) x
    dsimp only [S_W]; rw [hdiag, ← hparseval, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (invSqrtExpSum_sq_mul_bounds hc₀ hT (hspec (hW.eigenvalues_mem_spectrum_real i))).1
        (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (invSqrtExpSum_sq_mul_bounds hc₀ hT (hspec (hW.eigenvalues_mem_spectrum_real i))).2
        (sq_nonneg _)⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [Subsingleton.elim x 0]

/-- **Symmetric matrix $[1, T]$ spectral sandwich** (under quadratic-form Rayleigh hypotheses
`‖x‖ ^ 2 ≤ ⟪W x, x⟫_ℝ ≤ T * ‖x‖ ^ 2`). -/
theorem inner_matrixInvSqrtExpSum_mul_self_bounds_of_rayleigh
    {W : Matrix ι ι ℝ} {T c₀ : ℝ} (hW : W.IsHermitian)
    (hquad : ∀ x : EuclideanSpace ℝ ι,
      ‖x‖ ^ 2 ≤ ⟪W.toEuclideanLin x, x⟫_ℝ ∧ ⟪W.toEuclideanLin x, x⟫_ℝ ≤ T * ‖x‖ ^ 2)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ ι) :
    let S_W := matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
      (invSqrtUpperIdx c₀) W
    (1 - c₀) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ≤ (1 + c₀) ^ 2 * ⟪x, x⟫_ℝ :=
  inner_matrixInvSqrtExpSum_mul_self_bounds hW
    ((spectrum_subset_Icc_one_iff_inner_toEuclideanLin_bounds hW T).mpr hquad) hc₀ x

/-- Under `spectrum ℝ W ⊆ Set.Icc 1 T` and $c_0 \in (0, 1)$, the real spectrum of $S_W W S_W$ is
contained in $[(1 - c_0)^2, (1 + c_0)^2]$. -/
theorem spectrum_matrixInvSqrtExpSum_mul_self_subset
    {W : Matrix ι ι ℝ} {T c₀ : ℝ} (hW : W.IsHermitian)
    (hspec : spectrum ℝ W ⊆ Set.Icc 1 T) (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    let S_W := matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
      (invSqrtUpperIdx c₀) W
    spectrum ℝ (S_W * W * S_W) ⊆ Set.Icc ((1 - c₀) ^ 2) ((1 + c₀) ^ 2) := by
  intro S_W
  rw [spectrum_subset_Icc_iff_inner_toEuclideanLin_bounds
    (isHermitian_matrixInvSqrtExpSum_mul_self _ _ _ hW)]
  intro x
  simpa only [real_inner_self_eq_norm_sq] using
    inner_matrixInvSqrtExpSum_mul_self_bounds hW hspec hc₀ x

/-- Under `spectrum ℝ W ⊆ Set.Icc 1 T` and $c_0 \in (0, 1)$, $S_W W S_W$ is symmetric positive
definite (`Matrix.PosDef`). -/
theorem posDef_matrixInvSqrtExpSum_mul_self
    {W : Matrix ι ι ℝ} {T c₀ : ℝ} (hW : W.IsHermitian)
    (hspec : spectrum ℝ W ⊆ Set.Icc 1 T) (hc₀ : c₀ ∈ Set.Ioo 0 1) :
    let S_W := matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
      (invSqrtUpperIdx c₀) W
    (S_W * W * S_W).PosDef := by
  intro S_W
  have hSWS := isHermitian_matrixInvSqrtExpSum_mul_self
    (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T) (invSqrtUpperIdx c₀) hW
  rw [hSWS.posDef_iff_eigenvalues_pos]
  exact fun i ↦ lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hc₀.2))
    (spectrum_matrixInvSqrtExpSum_mul_self_subset hW hspec hc₀
      (hSWS.eigenvalues_mem_spectrum_real i)).1

/-- Extremal sorted eigenvalue bounds for $S_W W S_W$ on a nonempty finite index type `ι`:
$(1 - c_0)^2 \le \lambda_{\min}(S_W W S_W) \le \lambda_{\max}(S_W W S_W) \le (1 + c_0)^2$. -/
theorem eigenvalues₀_matrixInvSqrtExpSum_mul_self_bounds [Nonempty ι]
    {W : Matrix ι ι ℝ} {T c₀ : ℝ} (hW : W.IsHermitian)
    (hspec : spectrum ℝ W ⊆ Set.Icc 1 T) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (hSWS : (matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
      (invSqrtUpperIdx c₀) W * W *
      matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
        (invSqrtUpperIdx c₀) W).IsHermitian :=
      isHermitian_matrixInvSqrtExpSum_mul_self _ _ _ hW) :
    (1 - c₀) ^ 2 ≤
        hSWS.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ∧
      hSWS.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        hSWS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      hSWS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ (1 + c₀) ^ 2 := by
  have hsub := spectrum_matrixInvSqrtExpSum_mul_self_subset hW hspec hc₀
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hmem_k : ∀ k : Fin (Fintype.card ι),
      hSWS.eigenvalues₀ k ∈ Set.Icc ((1 - c₀) ^ 2) ((1 + c₀) ^ 2) := fun k ↦ by
    rw [show hSWS.eigenvalues₀ k = hSWS.eigenvalues (e k) by
      simp [Matrix.IsHermitian.eigenvalues, e]]
    exact hsub (hSWS.eigenvalues_mem_spectrum_real (e k))
  exact ⟨(hmem_k _).1, hSWS.eigenvalues₀_antitone (Fin.zero_le _), (hmem_k _).2⟩

/-- **Spectral condition-number bound**: for a nonempty finite index type `ι` and symmetric `W`
with spectrum in $[1, T]$,
$\lambda_{\max}(S_W W S_W) / \lambda_{\min}(S_W W S_W) \le (1 + c_0)^2 / (1 - c_0)^2$. -/
theorem cond_matrixInvSqrtExpSum_mul_self_le [Nonempty ι]
    {W : Matrix ι ι ℝ} {T c₀ : ℝ} (hW : W.IsHermitian)
    (hspec : spectrum ℝ W ⊆ Set.Icc 1 T) (hc₀ : c₀ ∈ Set.Ioo 0 1)
    (hSWS : (matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
      (invSqrtUpperIdx c₀) W * W *
      matrixInvSqrtExpSum (invSqrtStepSize c₀) (invSqrtLowerIdx c₀ T)
        (invSqrtUpperIdx c₀) W).IsHermitian :=
      isHermitian_matrixInvSqrtExpSum_mul_self _ _ _ hW) :
    hSWS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        hSWS.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (1 + c₀) ^ 2 / (1 - c₀) ^ 2 := by
  obtain ⟨hmin, _, hmax⟩ := eigenvalues₀_matrixInvSqrtExpSum_mul_self_bounds hW hspec hc₀ hSWS
  have h1c_pos : 0 < (1 - c₀) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc₀.2)
  exact (div_le_div_of_nonneg_right hmax (h1c_pos.trans_le hmin).le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) h1c_pos hmin)

/-- **Unscaled $[t_{\min}, t_{\max}]$ spectral sandwich** for
$\widetilde{S} = S_{h(c_0), M^-(c_0, t_{\max} / t_{\min}), M^+(c_0)}(t_{\min}^{-1} W)$. -/
theorem inner_matrixInvSqrtExpSum_unscaled_bounds
    {W : Matrix ι ι ℝ} {t_min t_max c₀ : ℝ} (hW : W.IsHermitian)
    (ht_min : 0 < t_min) (hspec : spectrum ℝ W ⊆ Set.Icc t_min t_max)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ ι) :
    let S_tilde := matrixInvSqrtExpSum (invSqrtStepSize c₀)
      (invSqrtLowerIdx c₀ (t_max / t_min)) (invSqrtUpperIdx c₀) (t_min⁻¹ • W)
    t_min * (1 - c₀) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪(S_tilde * W * S_tilde).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(S_tilde * W * S_tilde).toEuclideanLin x, x⟫_ℝ ≤ t_min * (1 + c₀) ^ 2 * ⟪x, x⟫_ℝ := by
  intro S_tilde
  have hW_scaled : (t_min⁻¹ • W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hW.eq]
  have hquad_W := (spectrum_subset_Icc_iff_inner_toEuclideanLin_bounds hW t_min t_max).mp hspec
  have hquad_scaled : ∀ y : EuclideanSpace ℝ ι,
      ‖y‖ ^ 2 ≤ ⟪(t_min⁻¹ • W).toEuclideanLin y, y⟫_ℝ ∧
        ⟪(t_min⁻¹ • W).toEuclideanLin y, y⟫_ℝ ≤ (t_max / t_min) * ‖y‖ ^ 2 := fun y ↦ by
    have hy := hquad_W y
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_left]
    refine ⟨?_, by simpa [div_eq_inv_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left hy.2 (inv_pos.mpr ht_min).le⟩
    have hm := mul_le_mul_of_nonneg_left hy.1 (inv_pos.mpr ht_min).le
    rwa [inv_mul_cancel_left₀ ht_min.ne'] at hm
  have hb := inner_matrixInvSqrtExpSum_mul_self_bounds_of_rayleigh hW_scaled hquad_scaled hc₀ x
  have hrel : ⟪(S_tilde * W * S_tilde).toEuclideanLin x, x⟫_ℝ =
      t_min * ⟪(S_tilde * (t_min⁻¹ • W) * S_tilde).toEuclideanLin x, x⟫_ℝ := by
    rw [show S_tilde * W * S_tilde = t_min • (S_tilde * (t_min⁻¹ • W) * S_tilde) by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ht_min.ne', one_smul],
      map_smul, LinearMap.smul_apply, real_inner_smul_left]
  rw [hrel]; exact ⟨by nlinarith [hb.1, ht_min], by nlinarith [hb.2, ht_min]⟩

/-- **Normalized $[t_{\min}, t_{\max}]$ spectral sandwich** (under
`spectrum ℝ W ⊆ Set.Icc t_min t_max`): for $S_{\mathrm{scaled}} = t_{\min}^{-1 / 2}
S_{h(c_0), M^-(c_0, t_{\max} / t_{\min}), M^+(c_0)}(t_{\min}^{-1} W)$,
$(1 - c_0)^2 \langle x, x \rangle \le \langle S_{\mathrm{scaled}} W S_{\mathrm{scaled}} x, x \rangle
\le (1 + c_0)^2 \langle x, x \rangle$. -/
theorem inner_matrixInvSqrtExpSum_rescaled_bounds
    {W : Matrix ι ι ℝ} {t_min t_max c₀ : ℝ} (hW : W.IsHermitian)
    (ht_min : 0 < t_min) (hspec : spectrum ℝ W ⊆ Set.Icc t_min t_max)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ ι) :
    let S_scaled := (1 / Real.sqrt t_min) • matrixInvSqrtExpSum (invSqrtStepSize c₀)
      (invSqrtLowerIdx c₀ (t_max / t_min)) (invSqrtUpperIdx c₀) (t_min⁻¹ • W)
    (1 - c₀) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪(S_scaled * W * S_scaled).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(S_scaled * W * S_scaled).toEuclideanLin x, x⟫_ℝ ≤ (1 + c₀) ^ 2 * ⟪x, x⟫_ℝ := by
  intro S_scaled
  set S_tilde := matrixInvSqrtExpSum (invSqrtStepSize c₀)
    (invSqrtLowerIdx c₀ (t_max / t_min)) (invSqrtUpperIdx c₀) (t_min⁻¹ • W)
  have hb := inner_matrixInvSqrtExpSum_unscaled_bounds hW ht_min hspec hc₀ x
  have hrel : ⟪(S_scaled * W * S_scaled).toEuclideanLin x, x⟫_ℝ =
      t_min⁻¹ * ⟪(S_tilde * W * S_tilde).toEuclideanLin x, x⟫_ℝ := by
    have hsq : (1 / Real.sqrt t_min) * (1 / Real.sqrt t_min) = t_min⁻¹ := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt ht_min.le, one_div]
    rw [show S_scaled * W * S_scaled = t_min⁻¹ • (S_tilde * W * S_tilde) by
      dsimp [S_scaled]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq],
      map_smul, LinearMap.smul_apply, real_inner_smul_left]
  rw [hrel]
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hb.1 (inv_pos.mpr ht_min).le
    rwa [← mul_assoc, inv_mul_cancel_left₀ ht_min.ne'] at hm
  · have hm := mul_le_mul_of_nonneg_left hb.2 (inv_pos.mpr ht_min).le
    rwa [← mul_assoc, inv_mul_cancel_left₀ ht_min.ne'] at hm

/-- **Normalized $[t_{\min}, t_{\max}]$ spectral sandwich** under Rayleigh quadratic-form bounds
`t_min * ‖x‖ ^ 2 ≤ ⟪W x, x⟫_ℝ ≤ t_max * ‖x‖ ^ 2`. -/
theorem inner_matrixInvSqrtExpSum_rescaled_bounds_of_rayleigh
    {W : Matrix ι ι ℝ} {t_min t_max c₀ : ℝ} (hW : W.IsHermitian) (ht_min : 0 < t_min)
    (hquad : ∀ x : EuclideanSpace ℝ ι,
      t_min * ‖x‖ ^ 2 ≤ ⟪W.toEuclideanLin x, x⟫_ℝ ∧ ⟪W.toEuclideanLin x, x⟫_ℝ ≤ t_max * ‖x‖ ^ 2)
    (hc₀ : c₀ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ ι) :
    let S_scaled := (1 / Real.sqrt t_min) • matrixInvSqrtExpSum (invSqrtStepSize c₀)
      (invSqrtLowerIdx c₀ (t_max / t_min)) (invSqrtUpperIdx c₀) (t_min⁻¹ • W)
    (1 - c₀) ^ 2 * ⟪x, x⟫_ℝ ≤ ⟪(S_scaled * W * S_scaled).toEuclideanLin x, x⟫_ℝ ∧
      ⟪(S_scaled * W * S_scaled).toEuclideanLin x, x⟫_ℝ ≤ (1 + c₀) ^ 2 * ⟪x, x⟫_ℝ :=
  inner_matrixInvSqrtExpSum_rescaled_bounds hW ht_min
    ((spectrum_subset_Icc_iff_inner_toEuclideanLin_bounds hW t_min t_max).mpr hquad) hc₀ x

end MatrixFunctionalCalculus

/-! ### 4. Nontrivial Two-Dimensional Witness and Pole-Failure Sharpness -/

section Witnesses

/-- **Nontrivial $2 \times 2$ matrix witness**: the non-scalar symmetric diagonal matrix
$W = \mathrm{diag}(1, 4)$ on `Fin 2` satisfies $W_{00} \ne W_{11}$ and
$\sigma_{\mathbb{R}}(W) \subseteq [1, 4]$, and for $c_0 = 1 / 2$ its exponential-sum preconditioner
$S_W$ yields positive-definite $S_W$ and $S_W W S_W$ with
$(1 / 4)\langle x, x \rangle \le \langle S_W W S_W x, x \rangle \le (9 / 4)\langle x, x \rangle$
for all $x \in \mathbb{R}^2$. -/
theorem matrixInvSqrtExpSum_fin_two_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let S_W := matrixInvSqrtExpSum (invSqrtStepSize (1 / 2))
      (invSqrtLowerIdx (1 / 2) 4) (invSqrtUpperIdx (1 / 2)) W
    W.IsHermitian ∧ W 0 0 ≠ W 1 1 ∧ spectrum ℝ W ⊆ Set.Icc 1 4 ∧
      S_W.PosDef ∧ (S_W * W * S_W).PosDef ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        (1 / 4 : ℝ) * ⟪x, x⟫_ℝ ≤ ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ∧
          ⟪(S_W * W * S_W).toEuclideanLin x, x⟫_ℝ ≤ (9 / 4 : ℝ) * ⟪x, x⟫_ℝ := by
  intro W S_W
  have hW : W.IsHermitian := Matrix.isHermitian_diagonal _
  have hspec : spectrum ℝ W ⊆ Set.Icc 1 4 := by
    rw [spectrum_subset_Icc_one_iff_inner_toEuclideanLin_bounds hW 4]
    intro x
    have hquad : ⟪W.toEuclideanLin x, x⟫_ℝ = ∑ i : Fin 2, ‖x i‖ ^ 2 * (![1, 4] i) :=
      Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) ![1, 4] x
    rw [hquad, EuclideanSpace.norm_sq_eq x, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖],
      by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]⟩
  have hc₀ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  refine ⟨hW, by simp [W], hspec,
    posDef_matrixInvSqrtExpSum (invSqrtStepSize_pos hc₀.1)
      (invSqrtLowerIdx_le_invSqrtUpperIdx hc₀ (by norm_num)) hW,
    posDef_matrixInvSqrtExpSum_mul_self hW hspec hc₀, fun x ↦ ?_⟩
  have hb := inner_matrixInvSqrtExpSum_mul_self_bounds hW hspec hc₀ x
  rwa [show (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num,
    show (1 + (1 / 2 : ℝ)) ^ 2 = 9 / 4 by norm_num] at hb

/-- **Small-$t$ relative-error limit**: for *every* step size $h \in \mathbb{R}$ and *every* finite
truncation window $[M^-, M^+]$, $|t^{-1 / 2} - S_{h, M^-, M^+}(t)| \sqrt{t} \to 1$ as $t \to 0^+$.
-/
theorem tendsto_abs_one_div_sqrt_sub_invSqrtExpSum_mul_sqrt_nhdsGT_zero
    (h : ℝ) (M_neg M_pos : ℤ) :
    Tendsto (fun t : ℝ ↦ |1 / Real.sqrt t - invSqrtExpSum h M_neg M_pos t| * Real.sqrt t)
      (𝓝[>] 0) (𝓝 1) := by
  have hcont_S : Continuous (invSqrtExpSum h M_neg M_pos) := by
    rw [funext (invSqrtExpSum_def h M_neg M_pos)]; fun_prop
  have htend_prod : Tendsto (fun t : ℝ ↦ Real.sqrt t * invSqrtExpSum h M_neg M_pos t)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_sqrt.tendsto 0).mul (hcont_S.tendsto 0)).mono_left
      nhdsWithin_le_nhds)
  refine (show Tendsto (fun t : ℝ ↦ |1 - Real.sqrt t * invSqrtExpSum h M_neg M_pos t|)
      (𝓝[>] 0) (𝓝 1) by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_prod).abs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  rw [show 1 - Real.sqrt t * invSqrtExpSum h M_neg M_pos t =
    (1 / Real.sqrt t - invSqrtExpSum h M_neg M_pos t) * Real.sqrt t by field_simp [hsq.ne'],
    abs_mul, abs_of_pos hsq]

/-- **Sharpness of the positive lower spectral cutoff**: for every $c_0 < 1$, $h \in \mathbb{R}$,
$M^-, M^+ \in \mathbb{Z}$, and $T > 0$, there exists $t \in (0, T)$ violating
$|t^{-1 / 2} - S_{h, M^-, M^+}(t)| \le c_0 / \sqrt{t}$. -/
theorem exists_gt_abs_one_div_sqrt_sub_invSqrtExpSum_of_lt_one
    {c₀ T : ℝ} (hc₀ : c₀ < 1) (hT : 0 < T) (h : ℝ) (M_neg M_pos : ℤ) :
    ∃ t ∈ Set.Ioo 0 T,
      c₀ / Real.sqrt t < |1 / Real.sqrt t - invSqrtExpSum h M_neg M_pos t| := by
  have hev := ((tendsto_abs_one_div_sqrt_sub_invSqrtExpSum_mul_sqrt_nhdsGT_zero h M_neg M_pos
    ).eventually (Ioi_mem_nhds hc₀)).and (Ioo_mem_nhdsGT hT)
  obtain ⟨t, ⟨ht_gt, ht_mem⟩⟩ := hev.exists
  exact ⟨t, ht_mem, (div_lt_iff₀ (Real.sqrt_pos.mpr ht_mem.1)).mpr ht_gt⟩

/-- **Pole-divergence witness for the Laplace–Gaussian integral at $t = 0$**: the untranslated
integrand $x \mapsto e^{x / 2} \exp(-e^x \cdot 0)$ is not integrable on $\mathbb{R}$. -/
theorem not_integrable_exp_div_two_zero_pole :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (x / 2) * Real.exp (-Real.exp x * 0)) := by
  intro hint
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (x / 2)) (Ioi 0) := by
    simpa using hint.integrableOn (s := Ioi 0)
  have hconst_Ioi : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
    refine hint_Ioi.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg zero_le_one]; exact Real.one_le_exp (by linarith)
  rw [integrableOn_const_iff] at hconst_Ioi
  rcases hconst_Ioi with hzero | hlt
  · simp at hzero
  · simp [Real.volume_Ioi] at hlt

/-- **Pole-divergence witness for the infinite exponential sum at $t = 0$**: for every $h > 0$,
$m \mapsto e^{m h / 2} \exp(-e^{m h} \cdot 0)$ is not summable over $\mathbb{Z}$. -/
theorem not_summable_exp_div_two_zero_pole {h : ℝ} (hh : 0 < h) :
    ¬ Summable (fun m : ℤ ↦
      Real.exp ((m : ℝ) * h / 2) * Real.exp (-Real.exp ((m : ℝ) * h) * 0)) := by
  intro hsum
  have hnat : Summable (fun n : ℕ ↦ Real.exp ((n : ℝ) * h / 2)) :=
    (hsum.comp_injective Nat.cast_injective).congr fun _ ↦ by simp
  linarith [ge_of_tendsto' hnat.tendsto_atTop_zero
    (fun n : ℕ ↦ Real.one_le_exp (by positivity : 0 ≤ (n : ℝ) * h / 2))]

end Witnesses

end NumericalAnalysis
