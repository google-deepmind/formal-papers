module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Quantitative Lower, Upper, and Reciprocal Bounds for Macdonald's `besselK`

Quantitative inequalities for Macdonald's modified Bessel function of the second kind
`Real.besselK` defined in `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`,
covering reciprocal monotonicity on `(0, ∞)` and `(0, 1]`, uniform-in-order exponential-square-root
lower and reciprocal bounds on `[1, ∞)`, Gaussian and logarithmic upper bounds on `(0, ∞)` and
`(0, 2]`, and sharp domain and regime witnesses.

## Main declarations

* `Real.inv_besselK_le_inv_besselK_of_le`, `Real.one_div_besselK_le_one_div_of_le`,
  `Real.inv_besselK_zero_le_inv_one`, `Real.one_div_besselK_zero_le_one_div_one`: reciprocal
  monotonicity of `besselK ν` on `(0, ∞)` and specialization to `besselK 0` on `(0, 1]`.
* `Real.exp_neg_add_one_div_sqrt_le_besselK`, `Real.exp_neg_add_one_div_sqrt_le_besselK_zero`,
  `Real.exp_neg_div_mul_sqrt_le_besselK`, `Real.exp_neg_div_mul_sqrt_le_besselK_zero`:
  uniform-in-order lower bounds `exp (-(x + 1)) / √x ≤ besselK ν x` and
  `exp (-x) / (2 * √3 * √x) ≤ besselK ν x` for `1 ≤ x`.
* `Real.one_div_besselK_le_exp`, `Real.one_div_besselK_zero_le_exp`,
  `Real.one_div_besselK_le`, `Real.one_div_besselK_zero_le`: reciprocal upper bounds on `[1, ∞)`.
* `Real.besselK_le_sqrt_two_mul_pi_div_mul_exp`,
  `Real.besselK_zero_le_sqrt_pi_div_two_mul_exp_neg`,
  `Real.besselK_zero_le_sqrt_two_div_mul_exp_neg`,
  `Real.besselK_zero_le_log_two_div_add_exp_neg_one`,
  `Real.besselK_zero_one_le_two_mul_exp_neg_one`, `Real.besselK_zero_one_lt_one`: Gaussian and
  logarithmic upper bounds for `besselK` on `(0, ∞)` and `(0, 2]`, plus `x = 1` bounds.
* `Real.besselK_zero_one_bracket`, `Real.one_div_four_lt_besselK_zero_one`,
  `Real.inv_besselK_zero_one_lt_four`, `Real.one_div_besselK_zero_one_lt_four`,
  `Real.exists_besselK_zero_Ioc_one_witness`, `Real.not_besselKIntegrable_zero_zero`,
  `Real.exists_besselK_zero_lt_exp_neg_add_one_div_sqrt`:
  positive, concrete `x = 1` bracket (`1 / 4 < besselK 0 1`), and sharpness witnesses.
-/

public section

noncomputable section

open Filter Set MeasureTheory

namespace Real

/-! ### Elementary hyperbolic and exponential helper inequalities -/

private lemma cosh_le_one_add_half_sq_add_half_pow_four {t : ℝ} (ht : |t| ≤ 1) :
    cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 2 := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  set u : ℝ := t ^ 2 / 2
  have hu0 : 0 ≤ u := by positivity
  have hu1 : 2 * u ≤ 1 := by dsimp [u]; linarith
  have h1mu : 0 < 1 - u := by linarith
  have hexp_neg : 1 - u ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
  have hmul_le : (1 - u) * exp u ≤ 1 := by
    calc (1 - u) * exp u ≤ exp (-u) * exp u := mul_le_mul_of_nonneg_right hexp_neg (exp_pos u).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hone_le : 1 ≤ (1 - u) * (1 + u + 2 * u ^ 2) := by
    have hrem : 0 ≤ u ^ 2 * (1 - 2 * u) := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)
    linarith
  have hexp_u : exp u ≤ 1 + u + 2 * u ^ 2 :=
    le_of_mul_le_mul_left (hmul_le.trans hone_le) h1mu
  have h2u : 1 + u + 2 * u ^ 2 = 1 + t ^ 2 / 2 + t ^ 4 / 2 := by dsimp [u]; ring
  exact (cosh_le_exp_half_sq t).trans (by simpa [u, h2u] using hexp_u)

private lemma cosh_le_one_add_sq {t : ℝ} (ht : |t| ≤ 1) : cosh t ≤ 1 + t ^ 2 := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have hp4 : t ^ 4 ≤ t ^ 2 := by
    calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
      _ = t ^ 2 := mul_one _
  linarith [cosh_le_one_add_half_sq_add_half_pow_four ht]

private lemma one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ cosh t := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ ↦ by
      rw [mul_comm 2 n, pow_mul]
      positivity)
    (hasSum_cosh t)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private lemma exp_one_lt_two_mul_sqrt_three : exp 1 < 2 * √3 := by
  refine exp_one_lt_three.trans ?_
  have hsq : (3 : ℝ) ^ 2 < (2 * √3) ^ 2 := by
    rw [mul_pow, sq_sqrt (by positivity)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-! ### Reciprocal monotonicity on `(0, ∞)` and `(0, 1]` -/

/-- Reciprocal monotonicity of `besselK ν` on `(0, ∞)` in `⁻¹` form: for `0 < x ≤ y`,
`(besselK ν x)⁻¹ ≤ (besselK ν y)⁻¹`. -/
theorem inv_besselK_le_inv_besselK_of_le (ν : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (besselK ν x)⁻¹ ≤ (besselK ν y)⁻¹ :=
  inv_anti₀ (besselK_pos ν (hx.trans_le hxy)) (besselK_anti_right ν hx hxy)

/-- Reciprocal monotonicity of `besselK ν` on `(0, ∞)` in `1 /` form: for `0 < x ≤ y`,
`1 / besselK ν x ≤ 1 / besselK ν y`. -/
theorem one_div_besselK_le_one_div_of_le (ν : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    1 / besselK ν x ≤ 1 / besselK ν y :=
  one_div_le_one_div_of_le (besselK_pos ν (hx.trans_le hxy)) (besselK_anti_right ν hx hxy)

/-- Specialization of reciprocal monotonicity to `besselK 0` on `(0, 1]` in `⁻¹` form:
for `0 < x ≤ 1`, `(besselK 0 x)⁻¹ ≤ (besselK 0 1)⁻¹`. -/
theorem inv_besselK_zero_le_inv_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (besselK 0 x)⁻¹ ≤ (besselK 0 1)⁻¹ :=
  inv_besselK_le_inv_besselK_of_le 0 hx hx1

/-- Specialization of reciprocal monotonicity to `besselK 0` on `(0, 1]` in `1 /` form:
for `0 < x ≤ 1`, `1 / besselK 0 x ≤ 1 / besselK 0 1`. -/
theorem one_div_besselK_zero_le_one_div_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 / besselK 0 x ≤ 1 / besselK 0 1 :=
  one_div_besselK_le_one_div_of_le 0 hx hx1

/-! ### Uniform-in-order lower and reciprocal bounds on `[1, ∞)` -/

/-- Uniform-in-order lower bound on `[1, ∞)`: for all `ν : ℝ` and `1 ≤ x`,
`exp (-(x + 1)) / √x ≤ besselK ν x`. -/
theorem exp_neg_add_one_div_sqrt_le_besselK (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    exp (-(x + 1)) / √x ≤ besselK ν x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hsq_ge : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hinv_le : 1 / √x ≤ 1 := div_le_one_of_le₀ hsq_ge (sqrt_nonneg x)
  have hinv_pos : 0 < 1 / √x := by positivity
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ exp (-(x + 1))) (Ioc 0 (1 / √x)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hf_int : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (ν * t)) (Ioc 0 (1 / √x)) :=
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx0).mono_set Ioc_subset_Ioi_self
  have hmono :
      ∫ _ in Ioc (0 : ℝ) (1 / √x), exp (-(x + 1)) ≤
        ∫ t in Ioc (0 : ℝ) (1 / √x), exp (-x * cosh t) * cosh (ν * t) := by
    refine setIntegral_mono_on hconst_int hf_int measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : |t| ≤ 1 := by
      rw [abs_of_nonneg ht0]
      exact ht.2.trans hinv_le
    have htsq : t ^ 2 ≤ 1 / x := by
      calc t ^ 2 ≤ (1 / √x) ^ 2 := sq_le_sq' (by linarith) ht.2
        _ = 1 / x := by rw [div_pow, one_pow, sq_sqrt hx0.le]
    have hxcosh : x * cosh t ≤ x + 1 := by
      calc x * cosh t ≤ x * (1 + t ^ 2) :=
            mul_le_mul_of_nonneg_left (cosh_le_one_add_sq ht1) hx0.le
        _ ≤ x * (1 + 1 / x) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
        _ = x + 1 := by field_simp [hx0.ne']
    have hexp : exp (-(x + 1)) ≤ exp (-x * cosh t) :=
      exp_le_exp.mpr (by linarith)
    calc exp (-(x + 1)) = exp (-(x + 1)) * 1 := (mul_one _).symm
      _ ≤ exp (-x * cosh t) * cosh (ν * t) :=
        mul_le_mul hexp (one_le_cosh (ν * t)) zero_le_one (exp_pos _).le
  have hset :
      ∫ t in Ioc (0 : ℝ) (1 / √x), exp (-x * cosh t) * cosh (ν * t) ≤ besselK ν x := by
    rw [besselK_def]
    exact setIntegral_mono_set (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx0)
      (ae_of_all _ fun t ↦ (mul_pos (exp_pos _) (cosh_pos _)).le)
      Ioc_subset_Ioi_self.eventuallySubset
  have heval : ∫ _ in Ioc (0 : ℝ) (1 / √x), exp (-(x + 1)) = exp (-(x + 1)) / √x := by
    rw [setIntegral_const, volume_real_Ioc_of_le hinv_pos.le, sub_zero, smul_eq_mul, mul_comm,
      one_div, div_eq_mul_inv]
  exact heval ▸ hmono.trans hset

/-- Lower bound for `besselK 0` on `[1, ∞)`: for `1 ≤ x`,
`exp (-(x + 1)) / √x ≤ besselK 0 x`. -/
theorem exp_neg_add_one_div_sqrt_le_besselK_zero {x : ℝ} (hx : 1 ≤ x) :
    exp (-(x + 1)) / √x ≤ besselK 0 x :=
  exp_neg_add_one_div_sqrt_le_besselK 0 hx

/-- Uniform-in-order lower bound on `[1, ∞)` with factor `(2 * √3)⁻¹`: for all `ν : ℝ` and
`1 ≤ x`, `exp (-x) / (2 * √3 * √x) ≤ besselK ν x`. -/
theorem exp_neg_div_mul_sqrt_le_besselK (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    exp (-x) / (2 * √3 * √x) ≤ besselK ν x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : exp (-x) / (2 * √3 * √x) ≤ exp (-(x + 1)) / √x := by
    have hsplit : exp (-(x + 1)) / √x = exp (-x) / (exp 1 * √x) := by
      rw [show -(x + 1) = -x - 1 by ring, exp_sub]; ring
    rw [hsplit]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
      (mul_le_mul_of_nonneg_right exp_one_lt_two_mul_sqrt_three.le (sqrt_nonneg x))
  exact h1.trans (exp_neg_add_one_div_sqrt_le_besselK ν hx)

/-- Lower bound for `besselK 0` on `[1, ∞)` with factor `(2 * √3)⁻¹`: for `1 ≤ x`,
`exp (-x) / (2 * √3 * √x) ≤ besselK 0 x`. -/
theorem exp_neg_div_mul_sqrt_le_besselK_zero {x : ℝ} (hx : 1 ≤ x) :
    exp (-x) / (2 * √3 * √x) ≤ besselK 0 x :=
  exp_neg_div_mul_sqrt_le_besselK 0 hx

/-- Sharp reciprocal upper bound on `[1, ∞)`: for all `ν : ℝ` and `1 ≤ x`,
`1 / besselK ν x ≤ exp 1 * √x * exp x`. -/
theorem one_div_besselK_le_exp (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 / besselK ν x ≤ exp 1 * √x * exp x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h := one_div_le_one_div_of_le (by positivity) (exp_neg_add_one_div_sqrt_le_besselK ν hx)
  refine h.trans_eq ?_
  rw [one_div_div, show -(x + 1) = -1 - x by ring, exp_sub, exp_neg]
  field_simp [(exp_pos 1).ne', (exp_pos x).ne']

/-- Sharp reciprocal upper bound for `besselK 0` on `[1, ∞)`: for `1 ≤ x`,
`1 / besselK 0 x ≤ exp 1 * √x * exp x`. -/
theorem one_div_besselK_zero_le_exp {x : ℝ} (hx : 1 ≤ x) :
    1 / besselK 0 x ≤ exp 1 * √x * exp x :=
  one_div_besselK_le_exp 0 hx

/-- Reciprocal upper bound on `[1, ∞)` with factor `2 * √3`: for all `ν : ℝ` and `1 ≤ x`,
`1 / besselK ν x ≤ 2 * √3 * √x * exp x`. -/
theorem one_div_besselK_le (ν : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 / besselK ν x ≤ 2 * √3 * √x * exp x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h := one_div_le_one_div_of_le (by positivity) (exp_neg_div_mul_sqrt_le_besselK ν hx)
  refine h.trans_eq ?_
  rw [one_div_div, exp_neg]
  field_simp [(exp_pos x).ne']

/-- Reciprocal upper bound for `besselK 0` on `[1, ∞)` with factor `2 * √3`: for `1 ≤ x`,
`1 / besselK 0 x ≤ 2 * √3 * √x * exp x`. -/
theorem one_div_besselK_zero_le {x : ℝ} (hx : 1 ≤ x) :
    1 / besselK 0 x ≤ 2 * √3 * √x * exp x :=
  one_div_besselK_le 0 hx

/-! ### Gaussian and logarithmic upper bounds for `besselK` -/

/-- General Gaussian upper bound on `(0, ∞)`: for all `ν : ℝ` and `0 < x`,
`besselK ν x ≤ √(2 * π / x) * exp (-x + ν ^ 2 / (2 * x))`. -/
theorem besselK_le_sqrt_two_mul_pi_div_mul_exp (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK ν x ≤ √(2 * π / x) * exp (-x + ν ^ 2 / (2 * x)) := by
  have hx2 : 0 < x / 2 := half_pos hx
  let g : ℝ → ℝ := fun t ↦ exp (-x + ν ^ 2 / (2 * x)) * exp (-(x / 2) * (t - |ν| / x) ^ 2)
  have hg_int : Integrable g := by
    have hshift : Integrable (fun t : ℝ ↦ exp (-(x / 2) * (t - |ν| / x) ^ 2)) :=
      (integrable_exp_neg_mul_sq hx2).comp_sub_right (|ν| / x)
    exact hshift.const_mul (exp (-x + ν ^ 2 / (2 * x)))
  have hmono :
      besselK ν x ≤ ∫ t in Ioi (0 : ℝ), g t := by
    rw [besselK_def]
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx)
      hg_int.integrableOn measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hc1 : exp (-x * cosh t) ≤ exp (-x * (1 + t ^ 2 / 2)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (one_add_sq_div_two_le_cosh t) (by linarith))
    have hc2 : cosh (ν * t) ≤ exp (|ν| * t) := by
      have hab : cosh (ν * t) ≤ exp |ν * t| := by
        rw [cosh_eq]
        rcases le_or_gt 0 (ν * t) with hnt | hnt
        · rw [abs_of_nonneg hnt]
          linarith [exp_le_exp.mpr (by linarith : -(ν * t) ≤ ν * t)]
        · rw [abs_of_neg hnt]
          linarith [exp_le_exp.mpr (by linarith : ν * t ≤ -(ν * t))]
      simpa [abs_mul, abs_of_pos ht] using hab
    calc exp (-x * cosh t) * cosh (ν * t)
        ≤ exp (-x * (1 + t ^ 2 / 2)) * exp (|ν| * t) :=
          mul_le_mul hc1 hc2 (cosh_pos _).le (exp_pos _).le
      _ = g t := by
          dsimp [g]
          rw [← exp_add, ← exp_add]
          congr 1
          rw [sub_sq, div_pow, sq_abs]
          field_simp [hx.ne']
          ring
  have hset : ∫ t in Ioi (0 : ℝ), g t ≤ ∫ t : ℝ, g t :=
    setIntegral_le_integral hg_int (ae_of_all _ fun t ↦ by dsimp [g]; positivity)
  have heval : ∫ t : ℝ, g t = √(2 * π / x) * exp (-x + ν ^ 2 / (2 * x)) := by
    dsimp [g]
    rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ exp (-(x / 2) * u ^ 2)),
      integral_gaussian (x / 2)]
    rw [show π / (x / 2) = 2 * π / x by ring, mul_comm]
  exact hmono.trans (hset.trans_eq heval)

/-- Gaussian upper bound for `besselK 0` on `(0, ∞)`: for `0 < x`,
`besselK 0 x ≤ √(π / (2 * x)) * exp (-x)`. -/
theorem besselK_zero_le_sqrt_pi_div_two_mul_exp_neg {x : ℝ} (hx : 0 < x) :
    besselK 0 x ≤ √(π / (2 * x)) * exp (-x) := by
  have hx2 : 0 < x / 2 := half_pos hx
  let g : ℝ → ℝ := fun t ↦ exp (-x) * exp (-(x / 2) * t ^ 2)
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrable_exp_neg_mul_sq hx2).integrableOn.const_mul (exp (-x))
  have hmono : besselK 0 x ≤ ∫ t in Ioi (0 : ℝ), g t := by
    rw [besselK_def]
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx)
      hg_int measurableSet_Ioi fun t _ ↦ ?_
    simp only [zero_mul, cosh_zero, mul_one, g, ← exp_add]
    exact exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left (one_add_sq_div_two_le_cosh t) hx.le])
  have heval : ∫ t in Ioi (0 : ℝ), g t = √(π / (2 * x)) * exp (-x) := by
    dsimp [g]
    rw [integral_const_mul, integral_gaussian_Ioi (x / 2), mul_comm]
    congr 1
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    ring
  exact hmono.trans_eq heval

/-- Rational-radicand upper bound for `besselK 0` on `(0, ∞)`: for `0 < x`,
`besselK 0 x ≤ √(2 / x) * exp (-x)`. -/
theorem besselK_zero_le_sqrt_two_div_mul_exp_neg {x : ℝ} (hx : 0 < x) :
    besselK 0 x ≤ √(2 / x) * exp (-x) := by
  refine (besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hx).trans ?_
  have hpi : π / (2 * x) ≤ 2 / x := by
    rw [div_le_div_iff₀ (by positivity) hx]
    nlinarith [pi_lt_four]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt hpi) (exp_pos _).le

/-- Concrete upper bound at `x = 1`: `besselK 0 1 ≤ 2 * exp (-1)`. -/
theorem besselK_zero_one_le_two_mul_exp_neg_one : besselK 0 1 ≤ 2 * exp (-1) := by
  refine (besselK_zero_le_sqrt_two_div_mul_exp_neg zero_lt_one).trans ?_
  rw [div_one]
  gcongr
  have hsq : √2 ≤ 2 := by
    rw [sqrt_le_left (by positivity)]
    norm_num
  exact hsq

/-- Strict unit upper bound at `x = 1`: `besselK 0 1 < 1`. -/
theorem besselK_zero_one_lt_one : besselK 0 1 < 1 := by
  calc besselK 0 1 ≤ 2 * exp (-1) := besselK_zero_one_le_two_mul_exp_neg_one
    _ < 2 * (1 / 2) := mul_lt_mul_of_pos_left exp_neg_one_lt_half zero_lt_two
    _ = 1 := by norm_num

/-- Small-argument logarithmic upper bound for `besselK 0` on `(0, 2]`: for `0 < x ≤ 2`,
`besselK 0 x ≤ log (2 / x) + exp (-1)`. -/
theorem besselK_zero_le_log_two_div_add_exp_neg_one {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    besselK 0 x ≤ log (2 / x) + exp (-1) := by
  set T : ℝ := log (2 / x)
  have hT_nonneg : 0 ≤ T := log_nonneg ((one_le_div hx).mpr hx2)
  have hint := integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx
  have hint1 : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (0 * t)) (Ioc 0 T) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (0 * t)) (Ioi T) :=
    hint.mono_set (Ioi_subset_Ioi hT_nonneg)
  have hsplit : besselK 0 x =
      (∫ t in Ioc (0 : ℝ) T, exp (-x * cosh t) * cosh (0 * t)) +
        ∫ t in Ioi T, exp (-x * cosh t) * cosh (0 * t) := by
    rw [besselK_def, ← Ioc_union_Ioi_eq_Ioi hT_nonneg,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
  have hb1 : ∫ t in Ioc (0 : ℝ) T, exp (-x * cosh t) * cosh (0 * t) ≤ T := by
    have hconst : ∫ _ in Ioc (0 : ℝ) T, (1 : ℝ) = T := by
      rw [setIntegral_const, volume_real_Ioc_of_le hT_nonneg, sub_zero, smul_eq_mul, mul_one]
    refine (setIntegral_mono_on hint1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun t _ ↦ ?_).trans_eq hconst
    simp only [zero_mul, cosh_zero, mul_one, exp_le_one_iff]
    nlinarith [cosh_pos t]
  have hb2 : ∫ t in Ioi T, exp (-x * cosh t) * cosh (0 * t) ≤ exp (-1) := by
    have hrhs_int : IntegrableOn (fun t : ℝ ↦ exp (T - 1) * exp (-t)) (Ioi T) :=
      (integrableOn_exp_neg_Ioi T).const_mul (exp (T - 1))
    have hmono :
        ∫ t in Ioi T, exp (-x * cosh t) * cosh (0 * t) ≤
          ∫ t in Ioi T, exp (T - 1) * exp (-t) := by
      refine setIntegral_mono_on hint2 hrhs_int measurableSet_Ioi fun t _ ↦ ?_
      simp only [zero_mul, cosh_zero, mul_one, ← exp_add]
      refine exp_le_exp.mpr ?_
      have hexpT : exp T = 2 / x := exp_log (by positivity)
      have hcosh : exp t / 2 ≤ cosh t := by
        rw [cosh_eq]
        linarith [exp_pos (-t)]
      have hexp_tT : 1 + (t - T) ≤ exp (t - T) := by linarith [add_one_le_exp (t - T)]
      have hxt : x * (exp t / 2) = exp (t - T) := by
        rw [exp_sub, hexpT]
        field_simp [hx.ne']
      nlinarith
    have heval : ∫ t in Ioi T, exp (T - 1) * exp (-t) = exp (-1) := by
      rw [integral_const_mul, integral_exp_neg_Ioi T, ← exp_add]
      ring_nf
    exact hmono.trans_eq heval
  rw [hsplit]
  exact add_le_add hb1 hb2

/-! ### Domain, bracket, and sharpness witnesses -/

/-- Strict numerical lower bound at `x = 1`: `1 / 4 < besselK 0 1`. -/
theorem one_div_four_lt_besselK_zero_one : (1 / 4 : ℝ) < besselK 0 1 := by
  let p : ℝ → ℝ := fun t ↦ exp (-1) * (1 - t ^ 2 / 2 - t ^ 4 / 2)
  have hp_int : IntegrableOn p (Ioc 0 1) :=
    (by fun_prop : Continuous p).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_int : IntegrableOn (fun t : ℝ ↦ exp (-1 * cosh t) * cosh (0 * t)) (Ioc 0 1) :=
    (integrableOn_exp_neg_mul_cosh_mul_cosh 0 zero_lt_one).mono_set Ioc_subset_Ioi_self
  have hmono :
      ∫ t in Ioc (0 : ℝ) 1, p t ≤ ∫ t in Ioc (0 : ℝ) 1, exp (-1 * cosh t) * cosh (0 * t) := by
    refine setIntegral_mono_on hp_int hf_int measurableSet_Ioc fun t ht ↦ ?_
    have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1.le]; exact ht.2
    have h1 : 1 - t ^ 2 / 2 - t ^ 4 / 2 ≤ exp (1 - cosh t) := by
      linarith [cosh_le_one_add_half_sq_add_half_pow_four ht1, add_one_le_exp (1 - cosh t)]
    have hmul : p t ≤ exp (-cosh t) := by
      calc p t ≤ exp (-1) * exp (1 - cosh t) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
        _ = exp (-cosh t) := by rw [← exp_add]; ring_nf
    simpa using hmul
  have hset : ∫ t in Ioc (0 : ℝ) 1, exp (-1 * cosh t) * cosh (0 * t) ≤ besselK 0 1 := by
    rw [besselK_def]
    exact setIntegral_mono_set (integrableOn_exp_neg_mul_cosh_mul_cosh 0 zero_lt_one)
      (ae_of_all _ fun t ↦ (mul_pos (exp_pos _) (cosh_pos _)).le)
        Ioc_subset_Ioi_self.eventuallySubset
  have heval : ∫ t in Ioc (0 : ℝ) 1, p t = (11 / 15 : ℝ) * exp (-1) := by
    have hftc : ∫ t in (0 : ℝ)..1, (1 - t ^ 2 / 2 - t ^ 4 / 2) = 11 / 15 := by
      let F : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 - t ^ 5 / 10
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (1 - t ^ 2 / 2 - t ^ 4 / 2) t := by
        intro t _
        refine (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).sub
          ((hasDerivAt_pow 5 t).div_const 10)).congr_deriv (by norm_num; ring)
      have hi : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 2 / 2 - t ^ 4 / 2) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 2 - t ^ 4 / 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
      dsimp [F]; norm_num
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [p, intervalIntegral.integral_const_mul, hftc]
    ring
  have hexp_gt : (4 / 11 : ℝ) < exp (-1) := by
    rw [exp_neg, lt_inv_comm₀ (by positivity) (exp_pos 1)]
    simpa using exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 11 / 4)
  calc (1 / 4 : ℝ) < (11 / 15 : ℝ) * (4 / 11) := by norm_num
    _ < (11 / 15 : ℝ) * exp (-1) := mul_lt_mul_of_pos_left hexp_gt (by positivity)
    _ = ∫ t in Ioc (0 : ℝ) 1, p t := heval.symm
    _ ≤ besselK 0 1 := hmono.trans hset

/-- Strict reciprocal upper bound at `x = 1` in `⁻¹` form: `(besselK 0 1)⁻¹ < 4`. -/
theorem inv_besselK_zero_one_lt_four : (besselK 0 1)⁻¹ < 4 := by
  simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 4) one_div_four_lt_besselK_zero_one

/-- Strict reciprocal upper bound at `x = 1` in `1 /` form: `1 / besselK 0 1 < 4`. -/
theorem one_div_besselK_zero_one_lt_four : 1 / besselK 0 1 < 4 := by
  simpa [one_div] using inv_besselK_zero_one_lt_four

/-- Concrete positive bracket at `x = 1`:
`0 < besselK 0 1`, `1 / 4 < besselK 0 1`, `besselK 0 1 ≤ 2 * exp (-1)`, and `besselK 0 1 < 1`. -/
theorem besselK_zero_one_bracket :
    0 < besselK 0 1 ∧ (1 / 4 : ℝ) < besselK 0 1 ∧
      besselK 0 1 ≤ 2 * exp (-1) ∧ besselK 0 1 < 1 :=
  ⟨besselK_pos 0 zero_lt_one, one_div_four_lt_besselK_zero_one,
    besselK_zero_one_le_two_mul_exp_neg_one, besselK_zero_one_lt_one⟩

/-- Active domain witness in `(0, 1)` illustrating reciprocal monotonicity against `x = 1`:
at `x = 1 / 2`, `0 < 1 / 2 < 1`, `0 < besselK 0 (1 / 2)`, and
`1 / besselK 0 (1 / 2) ≤ 1 / besselK 0 1`. -/
theorem exists_besselK_zero_Ioc_one_witness :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 0 < besselK 0 x ∧ 1 / besselK 0 x ≤ 1 / besselK 0 1 := by
  refine ⟨1 / 2, by norm_num, by norm_num, besselK_pos 0 (by norm_num), ?_⟩
  exact one_div_besselK_zero_le_one_div_one (by norm_num) (by norm_num)

/-- Negative domain witness: Schläfli's integral defining `besselK 0 0` is not integrable. -/
theorem not_besselKIntegrable_zero_zero : ¬ BesselKIntegrable 0 0 :=
  not_besselKIntegrable_of_nonpos 0 le_rfl

/-- Sharpness witness for the `1 ≤ x` hypothesis in `exp_neg_add_one_div_sqrt_le_besselK`:
there exists `x ∈ (0, 1)` where `besselK 0 x < exp (-(x + 1)) / √x`. -/
theorem exists_besselK_zero_lt_exp_neg_add_one_div_sqrt :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ besselK 0 x < exp (-(x + 1)) / √x := by
  let x : ℝ := (1 / 256 : ℝ) ^ 2
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by dsimp [x]; norm_num
  have hlog : log (2 / x) < 17 := by
    have h2 : (2 : ℝ) / x = (2 : ℝ) ^ 17 := by dsimp [x]; norm_num
    rw [h2, log_lt_iff_lt_exp (by positivity)]
    have h17 : (2 : ℝ) ^ 17 < (exp 1) ^ 17 :=
      pow_lt_pow_left₀ exp_one_gt_two (by positivity) (by norm_num)
    simpa [← exp_natCast_mul] using h17
  have hk_lt : besselK 0 x < 18 := by
    calc besselK 0 x ≤ log (2 / x) + exp (-1) :=
          besselK_zero_le_log_two_div_add_exp_neg_one hx0 (hx1.le.trans one_le_two)
      _ < 17 + 1 := add_lt_add hlog (exp_neg_one_lt_half.trans (by norm_num))
      _ = 18 := by norm_num
  have hsqrt : √x = 1 / 256 := by
    dsimp [x]
    rw [sqrt_sq (by positivity)]
  have hexp_gt : (1 / 9 : ℝ) < exp (-(x + 1)) := by
    have h3 : (1 / 9 : ℝ) = (3 : ℝ)⁻¹ ^ 2 := by norm_num
    have h2 : (exp 1)⁻¹ ^ 2 < exp (-(x + 1)) := by
      rw [← exp_neg, ← exp_natCast_mul]
      apply exp_lt_exp.mpr
      dsimp [x]
      norm_num
    have hpow : (3 : ℝ)⁻¹ ^ 2 < (exp 1)⁻¹ ^ 2 := by
      gcongr
      exact exp_one_lt_three
    exact h3 ▸ hpow.trans h2
  have hrhs : (18 : ℝ) < exp (-(x + 1)) / √x := by
    calc (18 : ℝ) < (1 / 9) * 256 := by norm_num
      _ < exp (-(x + 1)) * 256 := mul_lt_mul_of_pos_right hexp_gt (by norm_num)
      _ = exp (-(x + 1)) / √x := by rw [hsqrt]; ring
  exact ⟨x, hx0, hx1, hk_lt.trans hrhs⟩

end Real

end
