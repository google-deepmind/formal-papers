module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# First-Order Edgeworth Density Factor and Approximation

This module defines the first-order Edgeworth density factor
`ProbabilityTheory.edgeworthDensityFactor x = (1 - x ^ 2) * gaussianPDFReal 0 1 x` and the
first-order Edgeworth approximation
`ProbabilityTheory.edgeworthApprox κ₃ σ n x = Φ(x) + (κ₃ / (6 * σ ^ 3 * √n)) * ψ₁(x)`, and
establishes their symmetry, exact derivatives, uniform bounds, Lebesgue integrability, global
Lipschitz constants, and uniform CDF error bounds.

## Main declarations

* `ProbabilityTheory.edgeworthDensityFactor`, `ProbabilityTheory.edgeworthDensityFactor_def`,
  `ProbabilityTheory.edgeworthDensityFactor_neg`, `ProbabilityTheory.edgeworthDensityFactor_zero`,
  `ProbabilityTheory.edgeworthDensityFactor_one`,
  `ProbabilityTheory.edgeworthDensityFactor_neg_one`: definition and algebraic evaluation API.
* `ProbabilityTheory.continuous_edgeworthDensityFactor`,
  `ProbabilityTheory.hasDerivAt_edgeworthDensityFactor`,
  `ProbabilityTheory.differentiable_edgeworthDensityFactor`,
  `ProbabilityTheory.deriv_edgeworthDensityFactor`: continuity and smooth derivative
  `(x ^ 3 - 3 * x) * gaussianPDFReal 0 1 x`.
* `ProbabilityTheory.abs_edgeworthDensityFactor_le`,
  `ProbabilityTheory.integrable_edgeworthDensityFactor`,
  `ProbabilityTheory.integral_edgeworthDensityFactor`,
  `ProbabilityTheory.abs_deriv_edgeworthDensityFactor_le`,
  `ProbabilityTheory.lipschitzWith_edgeworthDensityFactor`,
  `ProbabilityTheory.abs_edgeworthDensityFactor_sub_le`: uniform bounds, vanishing integral,
  and global `2`-Lipschitz regularity.
* `ProbabilityTheory.edgeworthApprox`, `ProbabilityTheory.edgeworthApprox_def`,
  `ProbabilityTheory.edgeworthApprox_zero_left`, `ProbabilityTheory.edgeworthApprox_zero_scale`,
  `ProbabilityTheory.edgeworthApprox_zero_right`,
  `ProbabilityTheory.lipschitzWith_edgeworthApprox`,
  `ProbabilityTheory.continuous_edgeworthApprox`, `ProbabilityTheory.abs_edgeworthApprox_sub_le`,
  `ProbabilityTheory.abs_cdf_sub_edgeworthApprox_le`: first-order Edgeworth approximation,
  degenerate-parameter reductions, global Lipschitz regularity, and uniform CDF error bound.

## References

* Zoe Shapcott, *Approximating the distribution of the $L_q$-norm of a random point in a
  $d$-dimensional cube*, arXiv:2312.05932 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### First-Order Edgeworth Density Factor -/

/-- The first-order Edgeworth density factor `(1 - x ^ 2) * gaussianPDFReal 0 1 x`. -/
@[expose, pp_nodot]
noncomputable def edgeworthDensityFactor (x : ℝ) : ℝ :=
  (1 - x ^ 2) * gaussianPDFReal 0 1 x

/-- Unfolding equation for `ProbabilityTheory.edgeworthDensityFactor`. -/
theorem edgeworthDensityFactor_def (x : ℝ) :
    edgeworthDensityFactor x = (1 - x ^ 2) * gaussianPDFReal 0 1 x := rfl

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2; ring

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_zero_one_eq]; fun_prop

private lemma inv_sqrt_two_pi_le_half : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
  have h2lt : (2 : ℝ) < √(2 * Real.pi) := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  rw [one_div]; exact inv_anti₀ zero_lt_two h2lt.le

/-- Evenness of `edgeworthDensityFactor`. -/
@[simp, grind =]
theorem edgeworthDensityFactor_neg (x : ℝ) :
    edgeworthDensityFactor (-x) = edgeworthDensityFactor x := by
  simp only [edgeworthDensityFactor_def, neg_sq, gaussianPDFReal_zero_one_eq]

/-- Value of `edgeworthDensityFactor` at `0`. -/
@[simp, grind =]
theorem edgeworthDensityFactor_zero :
    edgeworthDensityFactor 0 = (√(2 * Real.pi))⁻¹ := by
  simp [edgeworthDensityFactor_def]

/-- `edgeworthDensityFactor` vanishes at `1`. -/
@[simp, grind =]
theorem edgeworthDensityFactor_one : edgeworthDensityFactor 1 = 0 := by
  simp [edgeworthDensityFactor_def]

/-- `edgeworthDensityFactor` vanishes at `-1`. -/
theorem edgeworthDensityFactor_neg_one : edgeworthDensityFactor (-1) = 0 := by
  simp [edgeworthDensityFactor_def]

/-- `edgeworthDensityFactor` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_edgeworthDensityFactor : Continuous edgeworthDensityFactor := by
  rw [funext edgeworthDensityFactor_def]
  exact (continuous_const.sub (continuous_pow 2)).mul continuous_gaussianPDFReal_zero_one

private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simp_rw [funext gaussianPDFReal_zero_one_eq]
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).neg) using 1; ring
  convert (hd.exp).const_mul (√(2 * Real.pi))⁻¹ using 1; ring

/-- Derivative of `edgeworthDensityFactor`: `(x ^ 3 - 3 * x) * gaussianPDFReal 0 1 x`. -/
theorem hasDerivAt_edgeworthDensityFactor (x : ℝ) :
    HasDerivAt edgeworthDensityFactor ((x ^ 3 - 3 * x) * gaussianPDFReal 0 1 x) x := by
  rw [funext edgeworthDensityFactor_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x 1).sub (hasDerivAt_pow 2 x) using 1; ring
  convert h1.mul (hasDerivAt_gaussianPDFReal_zero_one x) using 1; ring

/-- `edgeworthDensityFactor` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_edgeworthDensityFactor : Differentiable ℝ edgeworthDensityFactor :=
  fun x ↦ (hasDerivAt_edgeworthDensityFactor x).differentiableAt

/-- Explicit formula for `deriv edgeworthDensityFactor`. -/
@[simp]
theorem deriv_edgeworthDensityFactor (x : ℝ) :
    deriv edgeworthDensityFactor x = (x ^ 3 - 3 * x) * gaussianPDFReal 0 1 x :=
  (hasDerivAt_edgeworthDensityFactor x).deriv

/-- Uniform bound `|edgeworthDensityFactor x| ≤ 1` for all `x : ℝ`. -/
theorem abs_edgeworthDensityFactor_le (x : ℝ) : |edgeworthDensityFactor x| ≤ 1 := by
  rw [edgeworthDensityFactor_def, gaussianPDFReal_zero_one_eq, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  have hexp : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (x ^ 2 / 2)
  have h1 : |1 - x ^ 2| * Real.exp (-(x ^ 2 / 2)) ≤ 2 := by
    have hpoly : |1 - x ^ 2| ≤ 2 * (1 + x ^ 2 / 2) := by
      have hab : |1 - x ^ 2| ≤ 1 + x ^ 2 := by
        calc |1 - x ^ 2| ≤ |1| + |x ^ 2| := abs_sub (1 : ℝ) (x ^ 2)
          _ = 1 + x ^ 2 := by rw [abs_one, abs_of_nonneg (sq_nonneg x)]
      linarith
    calc |1 - x ^ 2| * Real.exp (-(x ^ 2 / 2))
        ≤ 2 * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by gcongr; linarith
      _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc |1 - x ^ 2| * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (√(2 * Real.pi))⁻¹ * (|1 - x ^ 2| * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ (1 / 2) * 2 := mul_le_mul inv_sqrt_two_pi_le_half h1 (by positivity) (by positivity)
    _ = 1 := by norm_num

private lemma integrable_abs_pow_mul_gaussianPDFReal (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun x : ℝ ↦ |x| ^ k * gaussianPDFReal 0 1 x) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4))) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr ?_
    exact ae_of_all _ fun x ↦ congrArg Real.exp (by ring)
  have hdom : Integrable (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * (512 * Real.exp (-(x ^ 2 / 4)))) :=
    (hbase.const_mul 512).const_mul _
  refine hdom.mono'
    ((continuous_abs.pow k).mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_zero_one_eq]
  have hsum : 1 + x ^ 2 / 4 + (x ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 4) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [Nat.factorial] using h
  have hpow : |x| ^ k ≤ 1 + |x| ^ 4 := by
    rcases le_or_gt |x| 1 with hx1 | hx1
    · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := k), pow_nonneg (abs_nonneg x) 4]
    · linarith [pow_le_pow_right₀ hx1.le hk]
  have hx4 : 1 + |x| ^ 4 ≤ 512 * Real.exp (x ^ 2 / 4) := by
    have h4eq : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    nlinarith [sq_nonneg (x ^ 2 / 4)]
  have hsplit : Real.exp (-(x ^ 2 / 2)) =
      Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| ^ k * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (√(2 * Real.pi))⁻¹ *
          (|x| ^ k * Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4))) := by
        rw [hsplit]; ring
    _ ≤ (√(2 * Real.pi))⁻¹ *
        (512 * Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4))) := by
        gcongr; exact hpow.trans hx4
    _ = (√(2 * Real.pi))⁻¹ * (512 * Real.exp (-(x ^ 2 / 4))) := by
        rw [mul_assoc 512, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `edgeworthDensityFactor` is Lebesgue integrable on `ℝ`. -/
theorem integrable_edgeworthDensityFactor : Integrable edgeworthDensityFactor := by
  refine ((integrable_abs_pow_mul_gaussianPDFReal 0 (by omega)).add
    (integrable_abs_pow_mul_gaussianPDFReal 2 (by omega))).mono'
    continuous_edgeworthDensityFactor.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, edgeworthDensityFactor_def, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  have hab : |1 - x ^ 2| ≤ |x| ^ 0 + |x| ^ 2 := by
    calc |1 - x ^ 2| ≤ |1| + |x ^ 2| := abs_sub (1 : ℝ) (x ^ 2)
      _ = |x| ^ 0 + |x| ^ 2 := by rw [abs_one, pow_zero, abs_pow]
  exact (mul_le_mul_of_nonneg_right hab (gaussianPDFReal_nonneg 0 1 x)).trans_eq (by
    simp only [Pi.add_apply, add_mul, pow_zero, one_mul])

/-- The integral of `edgeworthDensityFactor` over `ℝ` vanishes. -/
theorem integral_edgeworthDensityFactor : ∫ x : ℝ, edgeworthDensityFactor x = 0 := by
  let f : ℝ → ℝ := fun x ↦ x * gaussianPDFReal 0 1 x
  have hderiv : ∀ x : ℝ, HasDerivAt f (edgeworthDensityFactor x) x := fun x ↦ by
    refine ((hasDerivAt_id x).mul (hasDerivAt_gaussianPDFReal_zero_one x)).congr_deriv ?_
    rw [edgeworthDensityFactor_def]
    simp only [id_eq, one_mul]
    ring
  have hf_int : Integrable f := by
    refine (integrable_abs_pow_mul_gaussianPDFReal 1 (by omega)).mono'
      (continuous_id.mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp [f, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv integrable_edgeworthDensityFactor hf_int

/-- Uniform derivative bound `|deriv edgeworthDensityFactor x| ≤ 2` on `ℝ`. -/
theorem abs_deriv_edgeworthDensityFactor_le (x : ℝ) :
    |deriv edgeworthDensityFactor x| ≤ 2 := by
  rw [deriv_edgeworthDensityFactor, gaussianPDFReal_zero_one_eq, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  have hsum : 1 + x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [Nat.factorial] using h
  have hpoly : |x ^ 3 - 3 * x| ≤ 4 * Real.exp (x ^ 2 / 2) := by
    have hab : |x ^ 3 - 3 * x| ≤ |x| ^ 3 + 3 * |x| := by
      calc |x ^ 3 - 3 * x| ≤ |x ^ 3| + |3 * x| := abs_sub _ _
        _ = |x| ^ 3 + 3 * |x| := by
            rw [abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [sq_abs x, sq_nonneg (x ^ 2 - |x|), sq_nonneg (|x| - 1)]
  calc |x ^ 3 - 3 * x| * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (√(2 * Real.pi))⁻¹ * (|x ^ 3 - 3 * x| * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ (1 / 2) * 4 := by
        refine mul_le_mul inv_sqrt_two_pi_le_half ?_ (by positivity) (by positivity)
        calc |x ^ 3 - 3 * x| * Real.exp (-(x ^ 2 / 2))
            ≤ 4 * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by gcongr
          _ = 4 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = 2 := by norm_num

/-- `edgeworthDensityFactor` is globally `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_edgeworthDensityFactor : LipschitzWith 2 edgeworthDensityFactor := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_edgeworthDensityFactor fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs]
  exact abs_deriv_edgeworthDensityFactor_le x

/-- Quantitative global Lipschitz bound for `edgeworthDensityFactor`. -/
theorem abs_edgeworthDensityFactor_sub_le (u v : ℝ) :
    |edgeworthDensityFactor u - edgeworthDensityFactor v| ≤ 2 * |u - v| := by
  simpa [Real.dist_eq, NNReal.coe_ofNat] using
    lipschitzWith_edgeworthDensityFactor.dist_le_mul u v

private lemma abs_cdf_gaussianReal_zero_one_sub_le (u v : ℝ) :
    |cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v| ≤ (√(2 * Real.pi))⁻¹ * |u - v| := by
  have hpdf_le : ∀ z : ℝ, ‖gaussianPDFReal 0 1 z‖ ≤ (√(2 * Real.pi))⁻¹ := fun z ↦ by
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 z), gaussianPDFReal_zero_one_eq]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := cdf (gaussianReal 0 1)) (f' := gaussianPDFReal 0 1) (s := Set.univ)
    (C := (√(2 * Real.pi))⁻¹)
    (fun z _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).hasDerivWithinAt)
    (fun z _ ↦ hpdf_le z) convex_univ (Set.mem_univ v) (Set.mem_univ u)

/-! ### First-Order Edgeworth Approximation -/

/-- The first-order Edgeworth approximation
`Φ(x) + (κ₃ / (6 * σ ^ 3 * √n)) * (1 - x ^ 2) * φ(x)`. -/
@[expose, pp_nodot]
noncomputable def edgeworthApprox (κ₃ σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x + (κ₃ / (6 * σ ^ 3 * √(n : ℝ))) * edgeworthDensityFactor x

/-- Unfolding equation for `ProbabilityTheory.edgeworthApprox`. -/
theorem edgeworthApprox_def (κ₃ σ : ℝ) (n : ℕ) (x : ℝ) :
    edgeworthApprox κ₃ σ n x =
      cdf (gaussianReal 0 1) x + (κ₃ / (6 * σ ^ 3 * √(n : ℝ))) * edgeworthDensityFactor x :=
  rfl

/-- When `κ₃ = 0`, `edgeworthApprox` reduces to `cdf (gaussianReal 0 1)`. -/
@[simp, grind =]
theorem edgeworthApprox_zero_left (σ : ℝ) (n : ℕ) (x : ℝ) :
    edgeworthApprox 0 σ n x = cdf (gaussianReal 0 1) x := by simp [edgeworthApprox_def]

/-- When `σ = 0`, `edgeworthApprox` reduces to `cdf (gaussianReal 0 1)`. -/
@[simp, grind =]
theorem edgeworthApprox_zero_scale (κ₃ : ℝ) (n : ℕ) (x : ℝ) :
    edgeworthApprox κ₃ 0 n x = cdf (gaussianReal 0 1) x := by simp [edgeworthApprox_def]

/-- When `n = 0`, `edgeworthApprox` reduces to `cdf (gaussianReal 0 1)`. -/
@[simp, grind =]
theorem edgeworthApprox_zero_right (κ₃ σ : ℝ) (x : ℝ) :
    edgeworthApprox κ₃ σ 0 x = cdf (gaussianReal 0 1) x := by simp [edgeworthApprox_def]

/-- Global Lipschitz property for `edgeworthApprox κ₃ σ n`. -/
theorem lipschitzWith_edgeworthApprox (κ₃ σ : ℝ) (n : ℕ) :
    LipschitzWith
      (NNReal.mk ((√(2 * Real.pi))⁻¹ + 2 * |κ₃ / (6 * σ ^ 3 * √(n : ℝ))|) (by positivity))
      (edgeworthApprox κ₃ σ n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.dist_eq, Real.dist_eq, edgeworthApprox_def, edgeworthApprox_def, NNReal.coe_mk]
  have hcdf := abs_cdf_gaussianReal_zero_one_sub_le u v
  have hedg : |(κ₃ / (6 * σ ^ 3 * √(n : ℝ))) * edgeworthDensityFactor u -
      (κ₃ / (6 * σ ^ 3 * √(n : ℝ))) * edgeworthDensityFactor v| ≤
      2 * |κ₃ / (6 * σ ^ 3 * √(n : ℝ))| * |u - v| := by
    rw [← mul_sub, abs_mul]
    calc |κ₃ / (6 * σ ^ 3 * √(n : ℝ))| * |edgeworthDensityFactor u - edgeworthDensityFactor v|
        ≤ |κ₃ / (6 * σ ^ 3 * √(n : ℝ))| * (2 * |u - v|) :=
          mul_le_mul_of_nonneg_left (abs_edgeworthDensityFactor_sub_le u v) (abs_nonneg _)
      _ = 2 * |κ₃ / (6 * σ ^ 3 * √(n : ℝ))| * |u - v| := by ring
  calc |(cdf (gaussianReal 0 1) u + _ * edgeworthDensityFactor u) -
        (cdf (gaussianReal 0 1) v + _ * edgeworthDensityFactor v)|
      = |(cdf (gaussianReal 0 1) u - cdf (gaussianReal 0 1) v) +
          (_ * edgeworthDensityFactor u - _ * edgeworthDensityFactor v)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hcdf hedg)
    _ = ((√(2 * Real.pi))⁻¹ + 2 * |κ₃ / (6 * σ ^ 3 * √(n : ℝ))|) * |u - v| := by ring

/-- Continuity of `edgeworthApprox κ₃ σ n` on `ℝ`. -/
@[fun_prop]
theorem continuous_edgeworthApprox (κ₃ σ : ℝ) (n : ℕ) : Continuous (edgeworthApprox κ₃ σ n) :=
  (lipschitzWith_edgeworthApprox κ₃ σ n).continuous

/-- Quantitative global Lipschitz bound for `edgeworthApprox κ₃ σ n`. -/
theorem abs_edgeworthApprox_sub_le (κ₃ σ : ℝ) (n : ℕ) (u v : ℝ) :
    |edgeworthApprox κ₃ σ n u - edgeworthApprox κ₃ σ n v| ≤
      ((√(2 * Real.pi))⁻¹ + 2 * |κ₃ / (6 * σ ^ 3 * √(n : ℝ))|) * |u - v| := by
  simpa [Real.dist_eq] using (lipschitzWith_edgeworthApprox κ₃ σ n).dist_le_mul u v

/-- Uniform boundedness of `|cdf μ x - edgeworthApprox κ₃ σ n x|` for any real measure `μ`. -/
theorem abs_cdf_sub_edgeworthApprox_le (μ : Measure ℝ)
    (κ₃ σ : ℝ) (n : ℕ) (x : ℝ) :
    |cdf μ x - edgeworthApprox κ₃ σ n x| ≤ 1 + |κ₃ / (6 * σ ^ 3 * √(n : ℝ))| := by
  rw [edgeworthApprox_def]
  have hcdf : |cdf μ x - cdf (gaussianReal 0 1) x| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [cdf_nonneg μ x, cdf_le_one (gaussianReal 0 1) x],
      by linarith [cdf_le_one μ x, cdf_nonneg (gaussianReal 0 1) x]⟩
  have hedg : |(κ₃ / (6 * σ ^ 3 * √(n : ℝ))) * edgeworthDensityFactor x| ≤
      |κ₃ / (6 * σ ^ 3 * √(n : ℝ))| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_edgeworthDensityFactor_le x)
  calc |cdf μ x - (cdf (gaussianReal 0 1) x + _ * edgeworthDensityFactor x)|
      = |(cdf μ x - cdf (gaussianReal 0 1) x) - _ * edgeworthDensityFactor x| := by congr 1; ring
    _ ≤ 1 + |κ₃ / (6 * σ ^ 3 * √(n : ℝ))| := (abs_sub _ _).trans (add_le_add hcdf hedg)

end ProbabilityTheory
