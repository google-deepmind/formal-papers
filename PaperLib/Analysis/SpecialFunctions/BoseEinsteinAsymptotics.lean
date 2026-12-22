module

public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral

import Mathlib.NumberTheory.ZetaValues
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Real-Weight Polylogarithms via the Appel–Jonquière Integral

This module develops the real-variable analytic theory of the real Bose–Einstein / polylogarithm
function `Real.boseEinsteinIntegral s y` (`PaperLib.Analysis.SpecialFunctions.PolylogIntegral`)
on the cut-free interval `y < 1` for `0 < s` and up to the boundary point `y = 1` for `1 < s`.
It establishes global Bose–Einstein denominator lower bounds, boundary kernel integrability at
`y = 1`, Dirichlet power-series expansions on `(-1, 1)` and at `y = 1`, compatibility with
`Complex.polylog` and `riemannZeta`, strict positivity on `(0, 1]` and two-sided Gaussian integral
representations over `ℝ`, continuity on `(-∞, 1)` and `(-∞, 1]`, derivative at `0`, improper
integration by parts, the Euler shift-by-one derivative law on `(-∞, 1)`, the strict half-integer
log-convexity inequality `3 * (Li_{3/2}(y)) ^ 2 < 5 * Li_{1/2}(y) * Li_{5/2}(y)`, Sommerfeld's
degenerate Fermi–Dirac asymptotic `-Li_s(y) / (log (-y)) ^ s → 1 / Γ(s + 1)` as `y → -∞`, and
its half-integer specializations at `s ∈ {1/2, 3/2, 5/2}` showing sharpness of `3 / 5`.

## Main declarations

* `Real.boseEinsteinIntegral_eq_mul_integral`, `Real.min_mul_exp_le_exp_sub`,
  `Real.min_mul_exp_le_exp_sub_of_le`, `Real.half_mul_exp_half_le_exp_sub`,
  `Real.integrableOn_boseEinsteinKernel_one`: factored Bose–Einstein integral representation,
  global exponential denominator bounds on `(0, ∞)`, and boundary integrability at `y = 1`
  for `1 < s`.
* `Real.hasSum_boseEinsteinIntegral`, `Real.boseEinsteinIntegral_eq_tsum`,
  `Real.ofReal_boseEinsteinIntegral_eq_complexPolylog`, `Real.hasSum_boseEinsteinIntegral_one`,
  `Real.boseEinsteinIntegral_one_right_eq_tsum`,
  `Real.boseEinsteinIntegral_one_right_eq_re_riemannZeta`, `Real.boseEinsteinIntegral_two_one`:
  Dirichlet series on `|y| < 1` and at `y = 1`, bridge to `Complex.polylog` and `riemannZeta`, and
  Basel evaluation `Li_2(1) = π^2 / 6`.
* `Real.boseEinsteinIntegral_pos_of_mem_Ioo`, `Real.boseEinsteinIntegral_one_right_pos`,
  `Real.boseEinsteinIntegral_pos_of_mem_Ioc`, `Real.integrable_abs_rpow_div_exp_half_sq_sub`,
  `Real.integrable_abs_rpow_div_exp_half_sq_sub_one`,
  `Real.boseEinsteinIntegral_eq_gaussian_integral`: strict positivity on `(0, 1)` and `(0, 1]`,
  two-sided Gaussian integrability, and two-sided Gaussian integral representation over `ℝ`.
* `Real.integrableOn_rpow_mul_exp_div_sub_sq`, `Real.integral_rpow_mul_exp_div_sub_sq`,
  `Real.continuousOn_boseEinsteinIntegral_Iio`, `Real.continuousOn_boseEinsteinIntegral_Iic`,
  `Real.hasDerivAt_boseEinsteinIntegral_zero`, `Real.tendsto_boseEinsteinIntegral_neg_mul_div`,
  `Real.hasDerivAt_boseEinsteinIntegral`, `Real.mul_deriv_boseEinsteinIntegral`,
  `Real.three_mul_boseEinsteinIntegral_three_halves_sq_lt`: logistic-Bose IBP, continuity on
  `(-∞, 1)` and `(-∞, 1]`, derivative at `0` and small-argument scaling, Euler derivative
  recurrence on `(-∞, 1)`, and strict half-integer moment log-convexity inequality.
* `Real.tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot`,
  `Real.tendsto_neg_boseEinsteinIntegral_one_half_atBot`,
  `Real.tendsto_neg_boseEinsteinIntegral_three_halves_atBot`,
  `Real.tendsto_neg_boseEinsteinIntegral_five_halves_atBot`,
  `Real.tendsto_three_mul_boseEinsteinIntegral_sq_div_five_atBot`: Sommerfeld's degenerate
  Fermi–Dirac asymptotic as `y → -∞`, half-integer specializations, and optimality of `3 / 5`.

## References

* Ruo Li, Yixiao Lu, Yanli Wang, *A highly efficient asymptotic preserving IMEX method for the
  quantum BGK equation*, arXiv:2312.16585 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Factored Integral Form, Denominator Bounds, and Boundary Integrability -/

/-- Factored form of `Real.boseEinsteinIntegral` pulling the parameter `y` outside the
Appel–Jonquière integral:
`boseEinsteinIntegral s y = (y / Γ(s)) ∫_{0}^{∞} x^{s - 1} / (e^x - y) dx`. -/
theorem boseEinsteinIntegral_eq_mul_integral (s y : ℝ) :
    boseEinsteinIntegral s y =
      y / Real.Gamma s * ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y) := by
  rw [boseEinsteinIntegral_def, div_eq_mul_inv, mul_comm y, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  ring

private lemma exp_sub_pos_of_le_one {x y : ℝ} (hx : 0 < x) (hy : y ≤ 1) :
    0 < Real.exp x - y := by
  linarith [Real.one_lt_exp_iff.mpr hx]

/-- Global exponential lower bound for the Bose–Einstein denominator at `x > 0`:
`min 1 (1 - y) * exp x ≤ exp x - y`. -/
theorem min_mul_exp_le_exp_sub {x y : ℝ} (hx : 0 < x) :
    min 1 (1 - y) * Real.exp x ≤ Real.exp x - y := by
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rcases le_or_gt y 0 with hy0 | hy0
  · nlinarith [min_le_left 1 (1 - y)]
  · nlinarith [min_le_right 1 (1 - y)]

/-- Uniform global exponential lower bound for the Bose–Einstein denominator on `y ≤ r < 1`:
`min 1 (1 - r) * exp x ≤ exp x - y` for all `x > 0`. -/
theorem min_mul_exp_le_exp_sub_of_le {x y r : ℝ} (hr : r < 1) (hyr : y ≤ r) (hx : 0 < x) :
    0 < min 1 (1 - r) ∧ min 1 (1 - r) * Real.exp x ≤ Real.exp x - y :=
  ⟨lt_min zero_lt_one (sub_pos.mpr hr),
    (mul_le_mul_of_nonneg_right (min_le_min_left 1 (by linarith)) (Real.exp_pos x).le).trans
      (min_mul_exp_le_exp_sub hx)⟩

/-- Global boundary exponential lower bound for the Bose–Einstein denominator on `y ≤ 1` and
`x > 0`: `(x / 2) * exp (x / 2) ≤ exp x - y`. -/
theorem half_mul_exp_half_le_exp_sub {x y : ℝ} (hx : 0 < x) (hy : y ≤ 1) :
    x / 2 * Real.exp (x / 2) ≤ Real.exp x - y := by
  have h1 : x / 2 ≤ Real.exp (x / 2) - 1 := by linarith [Real.add_one_le_exp (x / 2)]
  have hsq : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add, add_halves]
  nlinarith [Real.exp_pos (x / 2)]

private lemma kernel_le_of_le_lt_one {s y r x : ℝ} (hr : r < 1) (hyr : y ≤ r) (hx : 0 < x) :
    ‖x ^ (s - 1) / (Real.exp x - y)‖ ≤
      (min 1 (1 - r))⁻¹ * (x ^ (s - 1) * Real.exp (-(1 * x))) := by
  obtain ⟨hc, hden⟩ := min_mul_exp_le_exp_sub_of_le hr hyr hx
  have hpos : 0 ≤ x ^ (s - 1) / (Real.exp x - y) :=
    div_nonneg (rpow_nonneg hx.le _) (exp_sub_pos_of_le_one hx (hyr.trans hr.le)).le
  rw [Real.norm_of_nonneg hpos, one_mul, Real.exp_neg]
  exact (div_le_div_of_nonneg_left (rpow_nonneg hx.le _)
    (mul_pos hc (Real.exp_pos x)) hden).trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)

private lemma integrableOn_kernel_of_lt_one {s y : ℝ} (hs : 0 < s) (hy : y < 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (Real.exp x - y)) (Set.Ioi 0) := by
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs zero_lt_one).const_mul
    (min 1 (1 - y))⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact kernel_le_of_le_lt_one hy le_rfl hx

private lemma kernel_le_of_le_one {s y x : ℝ} (hy : y ≤ 1) (hx : 0 < x) :
    ‖x ^ (s - 1) / (Real.exp x - y)‖ ≤
      2 * (x ^ ((s - 1) - 1) * Real.exp (-(1 / 2 * x))) := by
  have hpos : 0 ≤ x ^ (s - 1) / (Real.exp x - y) :=
    div_nonneg (rpow_nonneg hx.le _) (exp_sub_pos_of_le_one hx hy).le
  rw [Real.norm_of_nonneg hpos]
  calc
    x ^ (s - 1) / (Real.exp x - y) ≤ x ^ (s - 1) / (x / 2 * Real.exp (x / 2)) :=
      div_le_div_of_nonneg_left (rpow_nonneg hx.le _) (by positivity)
        (half_mul_exp_half_le_exp_sub hx hy)
    _ = 2 * ((x ^ (s - 1) / x) * (Real.exp (x / 2))⁻¹) := by
      field_simp [(Real.exp_pos (x / 2)).ne', hx.ne']
    _ = 2 * (x ^ ((s - 1) - 1) * Real.exp (-(1 / 2 * x))) := by
      rw [← rpow_sub_one hx.ne', ← Real.exp_neg, show -(x / 2) = -(1 / 2 * x) by ring]

/-- For `1 < s`, the boundary Appel–Jonquière kernel `x ↦ x ^ (s - 1) / (exp x - 1)` is
integrable on `(0, ∞)`. -/
theorem integrableOn_boseEinsteinKernel_one {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (Real.exp x - 1)) (Set.Ioi 0) := by
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hs)
    (by positivity : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact kernel_le_of_le_one le_rfl hx

/-! ### Power Series on `(-1, 1)`, Bridge to `Complex.polylog`, and Boundary Zeta Values -/

private lemma hasSum_kernel_geometric {s w x : ℝ} (hw : |w| ≤ 1) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ w ^ (n + 1) * (x ^ (s - 1) * Real.exp (-((n + 1 : ℝ) * x))))
      (w * (x ^ (s - 1) / (Real.exp x - w))) := by
  have hr : |w * Real.exp (-x)| < 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-x))]
    exact (mul_le_of_le_one_left (Real.exp_pos (-x)).le hw).trans_lt
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (w * x ^ (s - 1) * Real.exp (-x))
  have hval : w * x ^ (s - 1) * Real.exp (-x) * (1 - w * Real.exp (-x))⁻¹ =
      w * (x ^ (s - 1) / (Real.exp x - w)) := by
    have hsub : Real.exp x - w ≠ 0 := (exp_sub_pos_of_le_one hx (le_abs_self w |>.trans hw)).ne'
    have h1 : 1 - w * Real.exp (-x) ≠ 0 := fun h0 ↦ by
      linarith [le_abs_self (w * Real.exp (-x)), show w * Real.exp (-x) = 1 by linarith]
    rw [Real.exp_neg] at h1 ⊢
    field_simp [hsub, h1, (Real.exp_pos x).ne']
  rw [← hval]
  refine hgeom.congr_fun fun n ↦ ?_
  rw [mul_pow, ← exp_natCast_mul]
  have hexp_eq : Real.exp (-x) * Real.exp ((n : ℝ) * -x) = Real.exp (-((n + 1 : ℝ) * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp_eq, pow_succ']
  ring

private lemma hasSum_boseEinstein_of_integrableOn {s y : ℝ} (hs : 0 < s) (hy_le : |y| ≤ 1)
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (Real.exp x - |y|)) (Ioi 0)) :
    HasSum (fun n : ℕ ↦ y ^ (n + 1) / (n + 1 : ℝ) ^ s) (boseEinsteinIntegral s y) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := fun n x ↦ y ^ (n + 1) * (x ^ (s - 1) * Real.exp (-((n + 1 : ℝ) * x)))
  let B : ℕ → ℝ → ℝ := fun n x ↦ |y| ^ (n + 1) * (x ^ (s - 1) * Real.exp (-((n + 1 : ℝ) * x)))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun _ ↦
    Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B n x := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    dsimp [F, B]
    rw [abs_mul, abs_pow, abs_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (Real.exp_pos _).le)]
  have hy_abs : |(|y|)| ≤ 1 := by rwa [abs_abs]
  have hB_hasSum : ∀ x : ℝ, 0 < x →
      HasSum (fun n ↦ B n x) (|y| * (x ^ (s - 1) / (Real.exp x - |y|))) := fun x hx ↦
    hasSum_kernel_geometric hy_abs hx
  have h_summable : ∀ᵐ x ∂μ, Summable fun n ↦ B n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hB_hasSum x hx).summable
  have h_int : Integrable (fun x ↦ ∑' n, B n x) μ := by
    refine (hint.const_mul |y|).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hB_hasSum x hx).tsum_eq.symm
  have h_lim : ∀ᵐ x ∂μ, HasSum (fun n ↦ F n x) (y * (x ^ (s - 1) / (Real.exp x - y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hasSum_kernel_geometric hy_le hx
  have hmain := (hasSum_integral_of_dominated_convergence B hF_meas h_bound h_summable h_int
    h_lim).mul_left (Real.Gamma s)⁻¹
  have hΓ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hrhs : (Real.Gamma s)⁻¹ * ∫ x in Ioi 0, y * (x ^ (s - 1) / (Real.exp x - y)) =
      boseEinsteinIntegral s y := by
    rw [integral_const_mul, boseEinsteinIntegral_eq_mul_integral, div_eq_mul_inv]; ring
  rw [hrhs] at hmain
  refine hmain.congr_fun fun n ↦ ?_
  dsimp [F, μ]
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hn, one_div, inv_rpow hn.le]
  field_simp [hΓ, (rpow_pos_of_pos hn s).ne']

/-- On `(-1, 1)` for `0 < s`, `Real.boseEinsteinIntegral s y` has the Dirichlet power-series
expansion `∑_{n=0}^∞ y^{n+1} / (n + 1)^s`. -/
theorem hasSum_boseEinsteinIntegral {s y : ℝ} (hs : 0 < s) (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ y ^ (n + 1) / (n + 1 : ℝ) ^ s) (boseEinsteinIntegral s y) :=
  hasSum_boseEinstein_of_integrableOn hs hy.le (integrableOn_kernel_of_lt_one hs hy)

/-- On `(-1, 1)` for `0 < s`, `Real.boseEinsteinIntegral s y` equals
`∑' n : ℕ, y ^ (n + 1) / (n + 1) ^ s`. -/
theorem boseEinsteinIntegral_eq_tsum {s y : ℝ} (hs : 0 < s) (hy : |y| < 1) :
    boseEinsteinIntegral s y = ∑' n : ℕ, y ^ (n + 1) / (n + 1 : ℝ) ^ s :=
  (hasSum_boseEinsteinIntegral hs hy).tsum_eq.symm

/-- Compatibility between `Real.boseEinsteinIntegral` and `Complex.polylog` on `|y| < 1` for
`0 < s`. -/
theorem ofReal_boseEinsteinIntegral_eq_complexPolylog {s y : ℝ} (hs : 0 < s) (hy : |y| < 1) :
    (boseEinsteinIntegral s y : ℂ) = Complex.polylog (s : ℂ) (y : ℂ) := by
  have hyC : ‖(y : ℂ)‖ < 1 := by simpa using hy
  have hsC : 0 < (s : ℂ).re := by simpa using hs
  exact (Complex.boseEinsteinIntegral_ofReal hs (abs_lt.mp hy).2).symm.trans
    (Complex.polylog_eq_boseEinsteinIntegral hsC hyC).symm

/-- At `y = 1` for `1 < s`, `Real.boseEinsteinIntegral s 1` is the sum of the `p`-series
`∑_{n=0}^∞ 1 / (n + 1)^s`. -/
theorem hasSum_boseEinsteinIntegral_one {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ s) (boseEinsteinIntegral s 1) := by
  simpa using hasSum_boseEinstein_of_integrableOn (s := s) (y := 1) (zero_lt_one.trans hs)
    (by norm_num) (by simpa using integrableOn_boseEinsteinKernel_one hs)

/-- At `y = 1` for `1 < s`, `Real.boseEinsteinIntegral s 1` equals
`∑' n : ℕ, 1 / (n + 1) ^ s`. -/
theorem boseEinsteinIntegral_one_right_eq_tsum {s : ℝ} (hs : 1 < s) :
    boseEinsteinIntegral s 1 = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s :=
  (hasSum_boseEinsteinIntegral_one hs).tsum_eq.symm

/-- At `y = 1` for `1 < s`, `Real.boseEinsteinIntegral s 1` equals `(riemannZeta s).re`. -/
theorem boseEinsteinIntegral_one_right_eq_re_riemannZeta {s : ℝ} (hs : 1 < s) :
    boseEinsteinIntegral s 1 = (riemannZeta (s : ℂ)).re := by
  have hre : 1 < (s : ℂ).re := by simpa using hs
  have hzeta : riemannZeta (s : ℂ) = (boseEinsteinIntegral s 1 : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    have hsum : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℂ) ^ (s : ℂ)))
        (boseEinsteinIntegral s 1 : ℂ) := by
      refine Complex.hasSum_ofReal.mpr (hasSum_boseEinsteinIntegral_one hs) |>.congr_fun fun n ↦ ?_
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    exact hsum.tsum_eq
  simpa using (congrArg Complex.re hzeta).symm

/-- Concrete Basel evaluation at `(s, y) = (2, 1)`: `Li_2(1) = π ^ 2 / 6`. -/
theorem boseEinsteinIntegral_two_one : boseEinsteinIntegral 2 1 = Real.pi ^ 2 / 6 := by
  have hbase : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 + ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2) := by
    simpa using hasSum_zeta_two
  have hshift := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hbase
  have h2 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      (boseEinsteinIntegral 2 1) := by
    refine (hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 2)).congr_fun fun n ↦ ?_
    push_cast
    rw [rpow_ofNat]
  exact h2.unique hshift

/-! ### Sign Properties and Two-Sided Gaussian Integral Representation -/

private lemma setIntegral_Ioi_pos_of_pos_on {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hint : IntegrableOn f (Ioi 0)) (hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hpos : ∀ x ∈ Ioi a, 0 < f x) :
    0 < ∫ x in Ioi (0 : ℝ), f x := by
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hnn x hx
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_ae hint]
  have hsub : Ioo a (a + 1) ⊆ Function.support f ∩ Ioi 0 := fun x hx ↦
    ⟨(hpos x hx.1).ne', lt_of_le_of_lt ha hx.1⟩
  have hvol : (0 : ENNReal) < volume (Ioo a (a + 1)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hvol.trans_le (measure_mono hsub)

private lemma boseEinstein_kernel_integral_pos {s y : ℝ}
    (h : (0 < s ∧ y < 1) ∨ (1 < s ∧ y = 1)) :
    0 < ∫ x in Set.Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y) := by
  have hy_le : y ≤ 1 := h.elim (fun h1 ↦ h1.2.le) (fun h2 ↦ h2.2.le)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (Real.exp x - y)) (Ioi 0) :=
    h.elim (fun h1 ↦ integrableOn_kernel_of_lt_one h1.1 h1.2)
      (fun h2 ↦ h2.2 ▸ integrableOn_boseEinsteinKernel_one h2.1)
  have hpos_pt : ∀ x ∈ Ioi (0 : ℝ), 0 < x ^ (s - 1) / (Real.exp x - y) := fun x hx ↦
    div_pos (rpow_pos_of_pos hx _) (exp_sub_pos_of_le_one hx hy_le)
  exact setIntegral_Ioi_pos_of_pos_on le_rfl hint (fun x hx ↦ (hpos_pt x hx).le) hpos_pt

/-- For `0 < s` and `y ∈ (0, 1)`, `Real.boseEinsteinIntegral s y` is strictly positive. -/
theorem boseEinsteinIntegral_pos_of_mem_Ioo {s y : ℝ} (hs : 0 < s) (hy : y ∈ Set.Ioo 0 1) :
    0 < boseEinsteinIntegral s y := by
  rw [boseEinsteinIntegral_eq_mul_integral]
  exact mul_pos (div_pos hy.1 (Real.Gamma_pos_of_pos hs))
    (boseEinstein_kernel_integral_pos (Or.inl ⟨hs, hy.2⟩))

/-- For `1 < s`, the boundary value `Real.boseEinsteinIntegral s 1` is strictly positive. -/
theorem boseEinsteinIntegral_one_right_pos {s : ℝ} (hs : 1 < s) :
    0 < boseEinsteinIntegral s 1 := by
  rw [boseEinsteinIntegral_eq_mul_integral]
  exact mul_pos (div_pos zero_lt_one (Real.Gamma_pos_of_pos (zero_lt_one.trans hs)))
    (boseEinstein_kernel_integral_pos (Or.inr ⟨hs, rfl⟩))

/-- For `1 < s` and `y ∈ (0, 1]`, `Real.boseEinsteinIntegral s y` is strictly positive. -/
theorem boseEinsteinIntegral_pos_of_mem_Ioc {s y : ℝ} (hs : 1 < s) (hy : y ∈ Set.Ioc 0 1) :
    0 < boseEinsteinIntegral s y := by
  rcases lt_or_eq_of_le hy.2 with hy1 | rfl
  · exact boseEinsteinIntegral_pos_of_mem_Ioo (zero_lt_one.trans hs) ⟨hy.1, hy1⟩
  · exact boseEinsteinIntegral_one_right_pos hs

private lemma gaussian_kernel_pointwise {s y t : ℝ} (ht : 0 < t) :
    t ^ (2 * s - 1) / (Real.exp (t ^ 2 / 2) - y) =
      (2 : ℝ) ^ (s - 2) *
        ((2 * t ^ ((2 : ℝ) - 1)) * (((1 / 2 : ℝ) * t ^ (2 : ℝ)) ^ (s - 1) /
          (Real.exp ((1 / 2 : ℝ) * t ^ (2 : ℝ)) - y))) := by
  have ht2 : t ^ (2 : ℝ) = t ^ 2 := rpow_ofNat t 2
  have hmul : ((1 / 2 : ℝ) * t ^ (2 : ℝ)) ^ (s - 1) =
      (2 : ℝ) ^ (1 - s) * t ^ (2 * (s - 1)) := by
    rw [mul_rpow (by positivity) (rpow_nonneg ht.le _), one_div, inv_rpow zero_le_two,
      ← rpow_neg zero_le_two, ← rpow_mul ht.le]
    congr 2; ring
  have h1 : t ^ ((2 : ℝ) - 1) * t ^ (2 * (s - 1)) = t ^ (2 * s - 1) := by
    rw [← rpow_add ht]; congr 1; ring
  have h2 : (2 : ℝ) ^ (s - 2) * 2 * (2 : ℝ) ^ (1 - s) = 1 := by
    have h21 : (2 : ℝ) ^ (s - 2) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - s) =
        (2 : ℝ) ^ (0 : ℝ) := by
      rw [← rpow_add zero_lt_two, ← rpow_add zero_lt_two]; congr 1; ring
    simpa using h21
  rw [hmul, show (1 / 2 : ℝ) * t ^ (2 : ℝ) = t ^ 2 / 2 by rw [ht2]; ring]
  calc
    t ^ (2 * s - 1) / (Real.exp (t ^ 2 / 2) - y)
        = ((2 : ℝ) ^ (s - 2) * 2 * (2 : ℝ) ^ (1 - s)) *
            ((t ^ ((2 : ℝ) - 1) * t ^ (2 * (s - 1))) / (Real.exp (t ^ 2 / 2) - y)) := by
          rw [h2, h1, one_mul]
    _ = (2 : ℝ) ^ (s - 2) *
          ((2 * t ^ ((2 : ℝ) - 1)) * ((2 : ℝ) ^ (1 - s) * t ^ (2 * (s - 1)) /
            (Real.exp (t ^ 2 / 2) - y))) := by ring

private lemma integrable_comp_abs_of_integrableOn_Ioi {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) : Integrable fun x : ℝ ↦ f |x| := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hIoi

private lemma integrable_gaussian_of_kernel {s y : ℝ}
    (hk : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) / (Real.exp u - y)) (Ioi 0)) :
    Integrable fun x : ℝ ↦ |x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - y) := by
  let g : ℝ → ℝ := fun u ↦ u ^ (s - 1) / (Real.exp u - y)
  let h : ℝ → ℝ := fun v ↦ g ((1 / 2 : ℝ) * v)
  have hh : IntegrableOn h (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 (by positivity : (0 : ℝ) < 1 / 2)).mpr
      (by simpa [g] using hk)
  have hrpow : IntegrableOn (fun t : ℝ ↦ (|2| * t ^ ((2 : ℝ) - 1)) • h (t ^ (2 : ℝ))) (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff h two_ne_zero).mpr hh
  have hpos : IntegrableOn (fun t : ℝ ↦ t ^ (2 * s - 1) / (Real.exp (t ^ 2 / 2) - y)) (Ioi 0) := by
    refine (hrpow.const_mul ((2 : ℝ) ^ (s - 2))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [h, g, smul_eq_mul, abs_of_pos (zero_lt_two' ℝ)] using (gaussian_kernel_pointwise ht).symm
  simpa only [sq_abs] using
    integrable_comp_abs_of_integrableOn_Ioi
      (f := fun t ↦ t ^ (2 * s - 1) / (Real.exp (t ^ 2 / 2) - y)) hpos

/-- For `0 < s` and `y < 1`, the two-sided Gaussian polylogarithm integrand
`x ↦ |x| ^ (2 * s - 1) / (exp (x ^ 2 / 2) - y)` is integrable on `ℝ`. -/
theorem integrable_abs_rpow_div_exp_half_sq_sub {s y : ℝ} (hs : 0 < s) (hy : y < 1) :
    Integrable fun x : ℝ ↦ |x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - y) :=
  integrable_gaussian_of_kernel (integrableOn_kernel_of_lt_one hs hy)

/-- For `1 < s`, the boundary two-sided Gaussian polylogarithm integrand
`x ↦ |x| ^ (2 * s - 1) / (exp (x ^ 2 / 2) - 1)` is integrable on `ℝ`. -/
theorem integrable_abs_rpow_div_exp_half_sq_sub_one {s : ℝ} (hs : 1 < s) :
    Integrable fun x : ℝ ↦ |x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - 1) :=
  integrable_gaussian_of_kernel (integrableOn_boseEinsteinKernel_one hs)

/-- Two-sided Gaussian integral representation of `Real.boseEinsteinIntegral` on `(0 < s ∧ y < 1)`
and at the boundary `(1 < s ∧ y = 1)`:
`Li_s(y) = 2 ^ (-s) * y / Γ(s) * ∫ x : ℝ, |x| ^ (2 * s - 1) / (exp (x ^ 2 / 2) - y)`. -/
theorem boseEinsteinIntegral_eq_gaussian_integral {s y : ℝ}
    (h : (0 < s ∧ y < 1) ∨ (1 < s ∧ y = 1)) :
    boseEinsteinIntegral s y =
      2 ^ (-s) * y / Real.Gamma s *
        ∫ x : ℝ, |x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - y) := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;>
  · let g : ℝ → ℝ := fun u ↦ u ^ (s - 1) / (Real.exp u - y)
    let fn : ℝ → ℝ := fun t ↦ t ^ (2 * s - 1) / (Real.exp (t ^ 2 / 2) - y)
    have habs : (∫ x : ℝ, |x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - y)) =
        2 * ∫ t in Ioi (0 : ℝ), fn t := by
      simpa only [fn, sq_abs] using integral_comp_abs (f := fn)
    have hIoi : (∫ t in Ioi (0 : ℝ), fn t) = (2 : ℝ) ^ (s - 1) * ∫ u in Ioi (0 : ℝ), g u := by
      have hcongr : EqOn fn (fun t : ℝ ↦ (2 : ℝ) ^ (s - 2) *
          ((2 * t ^ ((2 : ℝ) - 1)) • g ((1 / 2 : ℝ) * t ^ (2 : ℝ)))) (Ioi 0) :=
        fun t ht ↦ by simpa [fn, g, smul_eq_mul] using gaussian_kernel_pointwise ht
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_comp_rpow_Ioi_of_pos (g := fun v ↦ g ((1 / 2 : ℝ) * v)) zero_lt_two,
        integral_comp_mul_left_Ioi g 0 (by positivity : (0 : ℝ) < 1 / 2), mul_zero]
      simp only [smul_eq_mul, inv_div, div_one]
      have hpow : (2 : ℝ) ^ (s - 2) * 2 = (2 : ℝ) ^ (s - 1) := by
        have := (rpow_add zero_lt_two (s - 2) 1).symm
        rwa [rpow_one, show s - 2 + 1 = s - 1 by ring] at this
      rw [← mul_assoc, hpow]
    have hcancel : (2 : ℝ) ^ (-s) * (2 * (2 : ℝ) ^ (s - 1)) = 1 := by
      have h1 : 2 * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s := by
        have := (rpow_add zero_lt_two 1 (s - 1)).symm
        rwa [rpow_one, show 1 + (s - 1) = s by ring] at this
      rw [h1, ← rpow_add zero_lt_two, neg_add_cancel, rpow_zero]
    rw [habs, hIoi, boseEinsteinIntegral_eq_mul_integral]
    calc
      y / Real.Gamma s * ∫ x in Ioi 0, g x
          = ((2 : ℝ) ^ (-s) * (2 * (2 : ℝ) ^ (s - 1))) *
              (y / Real.Gamma s * ∫ x in Ioi 0, g x) := by rw [hcancel, one_mul]
      _ = 2 ^ (-s) * y / Real.Gamma s * (2 * ((2 : ℝ) ^ (s - 1) * ∫ u in Ioi 0, g u)) := by ring

/-! ### Continuity, Euler Differentiation, Log-Convexity Ratio, and Sommerfeld Asymptotic -/

private lemma continuousAt_kernel_integral_of_lt_one {s y₀ : ℝ} (hs : 0 < s) (hy₀ : y₀ < 1) :
    ContinuousAt (fun y : ℝ ↦ ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y)) y₀ := by
  let r : ℝ := (y₀ + 1) / 2
  have hyr : y₀ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  refine continuousAt_of_dominated
    (bound := fun x ↦ (min 1 (1 - r))⁻¹ * (x ^ (s - 1) * Real.exp (-(1 * x)))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Iio_mem_nhds hyr] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact kernel_le_of_le_lt_one hr1 (le_of_lt hy) hx
  · exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs zero_lt_one).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (exp_sub_pos_of_le_one hx hy₀.le).ne'

/-- For `0 < s`, `Real.boseEinsteinIntegral s` is continuous on `(-∞, 1)`. -/
theorem continuousOn_boseEinsteinIntegral_Iio {s : ℝ} (hs : 0 < s) :
    ContinuousOn (boseEinsteinIntegral s) (Set.Iio 1) := by
  have heq : boseEinsteinIntegral s = fun y : ℝ ↦
      y / Real.Gamma s * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y) :=
    funext (boseEinsteinIntegral_eq_mul_integral s)
  rw [heq, isOpen_Iio.continuousOn_iff]
  exact fun y₀ hy₀ ↦ (continuousAt_id.div_const (Real.Gamma s)).mul
    (continuousAt_kernel_integral_of_lt_one hs hy₀)

/-- For `1 < s`, `Real.boseEinsteinIntegral s` is continuous up to the boundary on `(-∞, 1]`. -/
theorem continuousOn_boseEinsteinIntegral_Iic {s : ℝ} (hs : 1 < s) :
    ContinuousOn (boseEinsteinIntegral s) (Set.Iic 1) := by
  have heq : boseEinsteinIntegral s = fun y : ℝ ↦
      y / Real.Gamma s * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y) :=
    funext (boseEinsteinIntegral_eq_mul_integral s)
  have hint_cont : ContinuousOn
      (fun y : ℝ ↦ ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y)) (Iic 1) := by
    refine continuousOn_of_dominated
      (bound := fun x ↦ 2 * (x ^ ((s - 1) - 1) * Real.exp (-(1 / 2 * x)))) ?_ ?_ ?_ ?_
    · exact fun _ _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact kernel_le_of_le_one hy hx
    · exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hs)
        (by positivity : (0 : ℝ) < 1 / 2)).const_mul 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx y hy
      exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (exp_sub_pos_of_le_one hx hy).ne').continuousWithinAt
  rw [heq]
  exact (continuousOn_id.div_const (Real.Gamma s)).mul hint_cont

/-- Every real Bose–Einstein integral with `0 < s` has unit derivative at the origin. -/
theorem hasDerivAt_boseEinsteinIntegral_zero {s : ℝ} (hs : 0 < s) :
    HasDerivAt (boseEinsteinIntegral s) 1 0 := by
  let J : ℝ → ℝ := fun y ↦ (Real.Gamma s)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y)
  have hJ_cont : ContinuousAt J 0 :=
    continuousAt_const.mul (continuousAt_kernel_integral_of_lt_one hs zero_lt_one)
  have hJ0 : J 0 = 1 := by
    dsimp [J]
    have hcongr : EqOn (fun x : ℝ ↦ x ^ (s - 1) / (Real.exp x - 0))
        (fun x : ℝ ↦ x ^ (s - 1) * Real.exp (-(1 * x))) (Ioi 0) := fun x _ ↦ by
      dsimp only
      rw [sub_zero, one_mul, Real.exp_neg, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs zero_lt_one, one_div, inv_one, one_rpow, one_mul,
      inv_mul_cancel₀ (Real.Gamma_pos_of_pos hs).ne']
  have hmul : HasDerivAt (fun y : ℝ ↦ y * J y) (1 * J 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (hJ_cont.continuousWithinAt.congr' ?_).trans_eq (by rw [one_mul])
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [smul_eq_mul, inv_mul_cancel_left₀ (mem_compl_singleton_iff.mp ht)]
  rw [hJ0, one_mul] at hmul
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp [J]; rw [boseEinsteinIntegral_eq_mul_integral]; ring

/-- Small-argument linear scaling of `Real.boseEinsteinIntegral`: for `0 < s` and `z : ℝ`,
`boseEinsteinIntegral s (-z * θ) / θ → -z` as `θ → 0` (`θ ≠ 0`). -/
theorem tendsto_boseEinsteinIntegral_neg_mul_div {s : ℝ} (hs : 0 < s) (z : ℝ) :
    Filter.Tendsto (fun θ : ℝ ↦ boseEinsteinIntegral s (-z * θ) / θ)
      (nhdsWithin 0 {0}ᶜ) (nhds (-z)) := by
  have hlin : HasDerivAt (fun θ : ℝ ↦ -z * θ) (-z) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-z)
  have hp0 : HasDerivAt (boseEinsteinIntegral s) 1 (-z * (0 : ℝ)) := by
    simpa using hasDerivAt_boseEinsteinIntegral_zero hs
  have hd : HasDerivAt (fun θ : ℝ ↦ boseEinsteinIntegral s (-z * θ)) (-z) 0 := by
    simpa [Function.comp_def] using hp0.comp (0 : ℝ) hlin
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ _
  simp [smul_eq_mul, div_eq_inv_mul]

private lemma rpow_mul_exp_div_sub_sq_le {a y r x : ℝ} (hr : r < 1) (hyr : y ≤ r) (hx : 0 < x) :
    ‖x ^ a * Real.exp x / (Real.exp x - y) ^ 2‖ ≤
      (min 1 (1 - r)) ^ (-2 : ℤ) * (x ^ a * Real.exp (-(1 * x))) := by
  obtain ⟨hc, hden⟩ := min_mul_exp_le_exp_sub_of_le hr hyr hx
  have hsq : (min 1 (1 - r)) ^ 2 * (Real.exp x) ^ 2 ≤ (Real.exp x - y) ^ 2 :=
    (by ring : (min 1 (1 - r)) ^ 2 * (Real.exp x) ^ 2 = (min 1 (1 - r) * Real.exp x) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) hden 2)
  have hpos : 0 ≤ x ^ a * Real.exp x / (Real.exp x - y) ^ 2 := by
    positivity [rpow_nonneg hx.le a]
  rw [Real.norm_of_nonneg hpos, show (min 1 (1 - r)) ^ (-2 : ℤ) = ((min 1 (1 - r)) ^ 2)⁻¹ by
    rw [zpow_neg, zpow_ofNat], one_mul, Real.exp_neg]
  exact (div_le_div_of_nonneg_left (mul_nonneg (rpow_nonneg hx.le a) (Real.exp_pos x).le)
    (by positivity) hsq).trans_eq (by field_simp [(Real.exp_pos x).ne', hc.ne'])

/-- For `0 < a` and `y < 1`, the logistic–Bose derivative kernel `x ↦ x^a exp x / (exp x - y)^2`
is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_div_sub_sq {a y : ℝ} (ha : 0 < a) (hy : y < 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ a * Real.exp x / (Real.exp x - y) ^ 2) (Set.Ioi 0) := by
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < a + 1)
    zero_lt_one).const_mul ((min 1 (1 - y)) ^ (-2 : ℤ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa only [add_sub_cancel_right] using rpow_mul_exp_div_sub_sq_le hy le_rfl hx

/-- Integration by parts against the logistic–Bose derivative kernel: for `0 < a` and `y < 1`,
`∫_{0}^{∞} x^a exp x / (exp x - y)^2 dx = a * ∫_{0}^{∞} x^{a - 1} / (exp x - y) dx`. -/
theorem integral_rpow_mul_exp_div_sub_sq {a y : ℝ} (ha : 0 < a) (hy : y < 1) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ a * Real.exp x / (Real.exp x - y) ^ 2 =
      a * ∫ x in Set.Ioi (0 : ℝ), x ^ (a - 1) / (Real.exp x - y) := by
  let g : ℝ → ℝ := fun x ↦ -x ^ a / (Real.exp x - y)
  let g' : ℝ → ℝ := fun x ↦
    -(a * (x ^ (a - 1) / (Real.exp x - y))) + x ^ a * Real.exp x / (Real.exp x - y) ^ 2
  have hg0 : g 0 = 0 := by simp [g, zero_rpow ha.ne']
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    have hrpow : ContinuousAt (fun x : ℝ ↦ -x ^ a) 0 :=
      (continuousAt_id.rpow_const (Or.inr ha.le)).neg
    have hden : Real.exp 0 - y ≠ 0 := by rw [Real.exp_zero]; linarith
    exact
      (hrpow.div (Real.continuous_exp.continuousAt.sub continuousAt_const) hden).continuousWithinAt
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ a) (-(a * x ^ (a - 1))) x :=
      (hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t - y) (Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).sub_const y
    have hne : Real.exp x - y ≠ 0 := (exp_sub_pos_of_le_one hx hy.le).ne'
    exact (h1.div h2 hne).congr_deriv (by dsimp [g']; field_simp [hne]; ring)
  have hint1 : IntegrableOn (fun x : ℝ ↦ -(a * (x ^ (a - 1) / (Real.exp x - y)))) (Ioi 0) :=
    ((integrableOn_kernel_of_lt_one ha hy).const_mul a).neg
  have hint2 : IntegrableOn (fun x : ℝ ↦ x ^ a * Real.exp x / (Real.exp x - y) ^ 2) (Ioi 0) :=
    integrableOn_rpow_mul_exp_div_sub_sq ha hy
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hmaj : Tendsto (fun x : ℝ ↦ (min 1 (1 - y))⁻¹ * (x ^ a * Real.exp (-1 * x)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 zero_lt_one).const_mul
        (min 1 (1 - y))⁻¹
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hkl := kernel_le_of_le_lt_one (s := a + 1) hy le_rfl hx
    rw [add_sub_cancel_right, Real.norm_eq_abs, abs_div] at hkl
    simpa [g, neg_div, neg_mul] using hkl
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv (hint1.add hint2) hg_top
  rw [hg0, sub_zero, integral_add hint1 hint2, integral_neg, integral_const_mul] at hftc
  linarith

private lemma hasDerivAt_boseEinstein_aux {s y : ℝ} (hs : 1 < s) (hy : y < 1) :
    HasDerivAt (boseEinsteinIntegral s)
      ((Real.Gamma (s - 1))⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ ((s - 1) - 1) / (Real.exp x - y)) y := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  let δ : ℝ := (1 - y) / 2
  let r : ℝ := (y + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hball_le : ∀ w ∈ Metric.ball y δ, w ≤ r := fun w hw ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hw; dsimp [δ, r] at hw ⊢; linarith [(abs_lt.mp hw).2]
  let F : ℝ → ℝ → ℝ := fun w x ↦ x ^ (s - 1) / (Real.exp x - w)
  let F' : ℝ → ℝ → ℝ := fun w x ↦ x ^ (s - 1) / (Real.exp x - w) ^ 2
  let bound : ℝ → ℝ := fun x ↦ (min 1 (1 - r)) ^ (-2 : ℤ) * (x ^ (s - 1) * Real.exp (-(1 * x)))
  have hF_meas : ∀ᶠ w in 𝓝 y, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF_int : Integrable (F y) (volume.restrict (Ioi 0)) :=
    integrableOn_kernel_of_lt_one hs0 hy
  have hF'_meas : AEStronglyMeasurable (F' y) (volume.restrict (Ioi 0)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 zero_lt_one).const_mul _
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball y δ, ‖F' w x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) w hw
    dsimp [F', bound]
    have hle : |x ^ (s - 1) / (Real.exp x - w) ^ 2| ≤
        ‖x ^ (s - 1) * Real.exp x / (Real.exp x - w) ^ 2‖ := by
      rw [abs_of_nonneg (by positivity [rpow_nonneg hx.le (s - 1)]),
        Real.norm_of_nonneg (by positivity [rpow_nonneg hx.le (s - 1)])]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (rpow_nonneg hx.le _) (Real.one_lt_exp_iff.mpr hx).le) (sq_nonneg _)
    exact hle.trans (rpow_mul_exp_div_sub_sq_le hr1 (hball_le w hw) hx)
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball y δ,
      HasDerivAt (F · x) (F' w x) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
    have hne : Real.exp x - w ≠ 0 := (exp_sub_pos_of_le_one hx ((hball_le w hw).trans hr1.le)).ne'
    exact ((hasDerivAt_const w (x ^ (s - 1))).div
      ((hasDerivAt_const w (Real.exp x)).sub (hasDerivAt_id w)) hne).congr_deriv
      (by dsimp [F']; ring)
  obtain ⟨hF'y_int, hJ_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds y (half_pos (sub_pos.mpr hy))) hF_meas hF_int hF'_meas h_bound hbound_int
    h_diff
  have hprod := ((hasDerivAt_id y).div_const (Real.Gamma s)).mul hJ_deriv
  refine (hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      simpa [F] using boseEinsteinIntegral_eq_mul_integral s w)).congr_deriv ?_
  dsimp only [id_eq]
  have hcomb : 1 / Real.Gamma s * (∫ x in Ioi 0, F y x) +
      y / Real.Gamma s * ∫ x in Ioi 0, F' y x =
      (Real.Gamma s)⁻¹ * ∫ x in Ioi 0, x ^ (s - 1) * Real.exp x / (Real.exp x - y) ^ 2 := by
    have hadd_eq : EqOn (fun x : ℝ ↦ F y x + y * F' y x)
        (fun x : ℝ ↦ x ^ (s - 1) * Real.exp x / (Real.exp x - y) ^ 2) (Ioi 0) := fun x hx ↦ by
      have hne : Real.exp x - y ≠ 0 := (exp_sub_pos_of_le_one hx hy.le).ne'
      dsimp [F, F']; field_simp [hne]; ring
    calc
      1 / Real.Gamma s * (∫ x in Ioi 0, F y x) + y / Real.Gamma s * ∫ x in Ioi 0, F' y x
          = (Real.Gamma s)⁻¹ * ((∫ x in Ioi 0, F y x) + y * ∫ x in Ioi 0, F' y x) := by
            rw [one_div, div_eq_mul_inv]; ring
      _ = (Real.Gamma s)⁻¹ * ∫ x in Ioi 0, (F y x + y * F' y x) := by
            rw [← integral_const_mul, ← integral_add hF_int (hF'y_int.const_mul y)]
      _ = (Real.Gamma s)⁻¹ * ∫ x in Ioi 0, x ^ (s - 1) * Real.exp x / (Real.exp x - y) ^ 2 := by
            rw [setIntegral_congr_fun measurableSet_Ioi hadd_eq]
  rw [hcomb, integral_rpow_mul_exp_div_sub_sq hs1 hy,
    show Real.Gamma s = (s - 1) * Real.Gamma (s - 1) by
      conv_lhs => rw [show s = (s - 1) + 1 by ring, Real.Gamma_add_one hs1.ne']]
  field_simp [hs1.ne', (Real.Gamma_pos_of_pos hs1).ne']

/-- Euler differentiation law for `Real.boseEinsteinIntegral` on `y < 1` away from `0` when
`1 < s`: `(d/dy) Li_s(y) = Li_{s - 1}(y) / y`. -/
theorem hasDerivAt_boseEinsteinIntegral {s y : ℝ} (hs : 1 < s) (hy : y < 1) (hy0 : y ≠ 0) :
    HasDerivAt (boseEinsteinIntegral s) (boseEinsteinIntegral (s - 1) y / y) y := by
  refine (hasDerivAt_boseEinstein_aux hs hy).congr_deriv ?_
  rw [boseEinsteinIntegral_eq_mul_integral]
  field_simp [hy0, (Real.Gamma_pos_of_pos (sub_pos.mpr hs)).ne']

/-- Euler derivative recurrence on `(-∞, 1)` for `1 < s`:
`y * deriv (boseEinsteinIntegral s) y = boseEinsteinIntegral (s - 1) y`. -/
theorem mul_deriv_boseEinsteinIntegral {s y : ℝ} (hs : 1 < s) (hy : y < 1) :
    y * deriv (boseEinsteinIntegral s) y = boseEinsteinIntegral (s - 1) y := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [(hasDerivAt_boseEinsteinIntegral hs hy hy0).deriv, mul_div_cancel₀ _ hy0]

/-- Strict half-integer log-convexity inequality for `Real.boseEinsteinIntegral` on `y < 1`,
`y ≠ 0`: `3 * (Li_{3/2}(y)) ^ 2 < 5 * Li_{1/2}(y) * Li_{5/2}(y)`. -/
theorem three_mul_boseEinsteinIntegral_three_halves_sq_lt {y : ℝ} (hy : y < 1) (hy0 : y ≠ 0) :
    3 * (boseEinsteinIntegral (3 / 2) y) ^ 2 <
      5 * boseEinsteinIntegral (1 / 2) y * boseEinsteinIntegral (5 / 2) y := by
  let ν : ℝ → ℝ := fun x ↦ Real.exp x / (Real.exp x - y) ^ 2
  let M : ℝ → ℝ := fun a ↦ ∫ x in Ioi (0 : ℝ), x ^ a * ν x
  have hν_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < ν x := fun x hx ↦
    div_pos (Real.exp_pos x) (pow_pos (exp_sub_pos_of_le_one hx hy.le) 2)
  have hM_int : ∀ a : ℝ, 0 < a → IntegrableOn (fun x ↦ x ^ a * ν x) (Ioi 0) := fun a ha ↦ by
    simpa [ν, mul_div_assoc'] using integrableOn_rpow_mul_exp_div_sub_sq ha hy
  have hM_eq : ∀ a : ℝ, 0 < a →
      ∫ x in Ioi (0 : ℝ), x ^ (a - 1) / (Real.exp x - y) = a⁻¹ * M a := fun a ha ↦ by
    have h := integral_rpow_mul_exp_div_sub_sq ha hy
    simp_rw [← mul_div_assoc'] at h
    change M a = a * ∫ x in Ioi (0 : ℝ), x ^ (a - 1) / (Real.exp x - y) at h
    rw [h, inv_mul_cancel_left₀ ha.ne']
  have hM12_pos : 0 < M (1 / 2) :=
    setIntegral_Ioi_pos_of_pos_on le_rfl (hM_int (1 / 2) (by positivity))
      (fun x hx ↦ mul_nonneg (rpow_nonneg hx.le _) (hν_pos x hx).le)
      (fun x hx ↦ mul_pos (rpow_pos_of_pos hx _) (hν_pos x hx))
  let t₀ : ℝ := M (3 / 2) / M (1 / 2)
  let q : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) * (x - t₀) ^ 2 * ν x
  have hq_decomp : EqOn q (fun x ↦
      (x ^ (5 / 2 : ℝ) * ν x - (2 * t₀) * (x ^ (3 / 2 : ℝ) * ν x)) +
        t₀ ^ 2 * (x ^ (1 / 2 : ℝ) * ν x)) (Ioi 0) := fun x hx ↦ by
    have hx5 : x ^ (1 / 2 : ℝ) * x ^ 2 = x ^ (5 / 2 : ℝ) := by
      rw [← rpow_ofNat x 2, ← rpow_add hx]; norm_num
    have hx3 : x ^ (1 / 2 : ℝ) * x = x ^ (3 / 2 : ℝ) := by
      calc
        x ^ (1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [rpow_one]
        _ = x ^ (3 / 2 : ℝ) := by rw [← rpow_add hx]; norm_num
    dsimp [q]
    calc
      x ^ (1 / 2 : ℝ) * (x - t₀) ^ 2 * ν x
          = (x ^ (1 / 2 : ℝ) * x ^ 2) * ν x -
              2 * t₀ * ((x ^ (1 / 2 : ℝ) * x) * ν x) +
              t₀ ^ 2 * (x ^ (1 / 2 : ℝ) * ν x) := by ring
      _ = (x ^ (5 / 2 : ℝ) * ν x - (2 * t₀) * (x ^ (3 / 2 : ℝ) * ν x)) +
            t₀ ^ 2 * (x ^ (1 / 2 : ℝ) * ν x) := by rw [hx5, hx3]
  have h5 : IntegrableOn (fun x ↦ x ^ (5 / 2 : ℝ) * ν x) (Ioi 0) := hM_int (5 / 2) (by positivity)
  have h3 : IntegrableOn (fun x ↦ x ^ (3 / 2 : ℝ) * ν x) (Ioi 0) := hM_int (3 / 2) (by positivity)
  have h1 : IntegrableOn (fun x ↦ x ^ (1 / 2 : ℝ) * ν x) (Ioi 0) := hM_int (1 / 2) (by positivity)
  have hsub_int : IntegrableOn
      (fun x ↦ x ^ (5 / 2 : ℝ) * ν x - (2 * t₀) * (x ^ (3 / 2 : ℝ) * ν x)) (Ioi 0) :=
    h5.sub (h3.const_mul (2 * t₀))
  have hterm3_int : IntegrableOn (fun x ↦ t₀ ^ 2 * (x ^ (1 / 2 : ℝ) * ν x)) (Ioi 0) :=
    h1.const_mul (t₀ ^ 2)
  have hq_int : IntegrableOn q (Ioi 0) := by
    refine (hsub_int.add hterm3_int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hq_decomp hx).symm
  have hq_pos : 0 < ∫ x in Ioi (0 : ℝ), q x := by
    refine setIntegral_Ioi_pos_of_pos_on (a := max 0 t₀ + 1) (by positivity) hq_int
      (fun x hx ↦ mul_nonneg (mul_nonneg (rpow_nonneg hx.le _) (sq_nonneg _)) (hν_pos x hx).le)
      (fun x hx ↦ ?_)
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
    have hxt : t₀ < x := lt_of_le_of_lt (by linarith [le_max_right (0 : ℝ) t₀]) hx
    exact mul_pos (mul_pos (rpow_pos_of_pos hx0 _) (pow_pos (sub_pos.mpr hxt) 2)) (hν_pos x hx0)
  have hq_val : ∫ x in Ioi (0 : ℝ), q x =
      (M (1 / 2) * M (5 / 2) - M (3 / 2) ^ 2) / M (1 / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hq_decomp, integral_add hsub_int hterm3_int,
      integral_sub h5 (h3.const_mul (2 * t₀)), integral_const_mul, integral_const_mul]
    change (M (5 / 2) - 2 * t₀ * M (3 / 2)) + t₀ ^ 2 * M (1 / 2) = _
    dsimp [t₀]; field_simp [hM12_pos.ne']; ring
  rw [hq_val, div_pos_iff_of_pos_right hM12_pos] at hq_pos
  have hΓ12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ32 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hΓ52 : Real.Gamma (5 / 2) = (3 / 4) * Real.Gamma (1 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ32]; ring
  have hp1 : boseEinsteinIntegral (1 / 2) y = 2 * (y / Real.Gamma (1 / 2)) * M (1 / 2) := by
    rw [boseEinsteinIntegral_eq_mul_integral, hM_eq (1 / 2) (by positivity)]; ring
  have hp3 : boseEinsteinIntegral (3 / 2) y =
      (4 / 3) * (y / Real.Gamma (1 / 2)) * M (3 / 2) := by
    rw [boseEinsteinIntegral_eq_mul_integral, hΓ32, hM_eq (3 / 2) (by positivity)]
    field_simp [hΓ12]; ring
  have hp5 : boseEinsteinIntegral (5 / 2) y =
      (8 / 15) * (y / Real.Gamma (1 / 2)) * M (5 / 2) := by
    rw [boseEinsteinIntegral_eq_mul_integral, hΓ52, hM_eq (5 / 2) (by positivity)]
    field_simp [hΓ12]; ring
  have hκ_pos : 0 < (y / Real.Gamma (1 / 2)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hy0 hΓ12)
  rw [hp1, hp3, hp5]
  nlinarith

private lemma tendsto_sommerfeld_scaled {s : ℝ} (hs : 0 < s) :
    Tendsto (fun M : ℝ ↦ ∫ u in Ioi (0 : ℝ), u ^ (s - 1) / (Real.exp (M * (u - 1)) + 1))
      atTop (𝓝 (1 / s)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ := fun M u ↦ u ^ (s - 1) / (Real.exp (M * (u - 1)) + 1)
  let f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun u ↦ u ^ (s - 1))
  let bound : ℝ → ℝ := fun u ↦ Real.exp 1 * (u ^ (s - 1) * Real.exp (-(1 * u)))
  have h_meas : ∀ᶠ M in atTop, AEStronglyMeasurable (F M) μ :=
    Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ᶠ M in atTop, ∀ᵐ u ∂μ, ‖F M u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp [F, bound]
    have hpos : 0 ≤ u ^ (s - 1) / (Real.exp (M * (u - 1)) + 1) := by
      positivity [rpow_nonneg hu.le (s - 1)]
    have hden : Real.exp (u - 1) ≤ Real.exp (M * (u - 1)) + 1 := by
      rcases le_or_gt u 1 with hu1 | hu1
      · linarith [Real.exp_le_one_iff.mpr (by linarith : u - 1 ≤ 0), Real.exp_pos (M * (u - 1))]
      · have hle : Real.exp (u - 1) ≤ Real.exp (M * (u - 1)) :=
          Real.exp_le_exp.mpr (le_mul_of_one_le_left (by linarith : 0 ≤ u - 1) hM)
        linarith
    rw [abs_of_nonneg hpos, one_mul, Real.exp_neg]
    calc
      u ^ (s - 1) / (Real.exp (M * (u - 1)) + 1)
          ≤ u ^ (s - 1) / Real.exp (u - 1) :=
        div_le_div_of_nonneg_left (rpow_nonneg hu.le _) (Real.exp_pos _) hden
      _ = Real.exp 1 * (u ^ (s - 1) * (Real.exp u)⁻¹) := by
        rw [Real.exp_sub, div_div_eq_mul_div, div_eq_mul_inv]; ring
  have h_int : Integrable bound μ :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs zero_lt_one).const_mul (Real.exp 1)
  have h_ne1 : ∀ᵐ u ∂μ, u ≠ 1 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))
  have h_lim : ∀ᵐ u ∂μ, Tendsto (fun M ↦ F M u) atTop (𝓝 (f u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h_ne1] with u (hu : 0 < u) hu1
    rcases lt_or_gt_of_ne hu1 with hlt | hgt
    · rw [show f u = u ^ (s - 1) from indicator_of_mem (mem_Ioo.mpr ⟨hu, hlt⟩) _]
      have hexp0 : Tendsto (fun M : ℝ ↦ Real.exp (M * (u - 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hlt))
      have h1 : Tendsto (fun M : ℝ ↦ u ^ (s - 1) / (Real.exp (M * (u - 1)) + 1)) atTop
          (𝓝 (u ^ (s - 1) / (0 + 1))) :=
        tendsto_const_nhds.div (hexp0.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
      simpa [F] using h1
    · have hnot : u ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt_of_gt hgt h.2
      rw [show f u = 0 from indicator_of_notMem hnot _]
      have hexp_top : Tendsto (fun M : ℝ ↦ Real.exp (M * (u - 1)) + 1) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hgt))).atTop_add
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hexp_top
  have hmain := tendsto_integral_filter_of_dominated_convergence bound h_meas h_bound h_int h_lim
  have hf_int_val : ∫ u, f u ∂μ = 1 / s := by
    dsimp [μ, f]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < s - 1)),
      show s - 1 + 1 = s by ring, one_rpow, zero_rpow hs.ne', sub_zero]
  rwa [hf_int_val] at hmain

/-- Sommerfeld's leading degenerate asymptotic for `Real.boseEinsteinIntegral` as `y → -∞`:
`-boseEinsteinIntegral s y / (log (-y)) ^ s → 1 / Γ(s + 1)` for every `0 < s`. -/
theorem tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun y : ℝ ↦ -boseEinsteinIntegral s y / (Real.log (-y)) ^ s)
      Filter.atBot (nhds (1 / Real.Gamma (s + 1))) := by
  have hlog : Tendsto (fun y : ℝ ↦ Real.log (-y)) atBot atTop :=
    Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop
  have hlim := ((tendsto_sommerfeld_scaled hs).comp hlog).const_mul (Real.Gamma s)⁻¹
  have hval : (Real.Gamma s)⁻¹ * (1 / s) = 1 / Real.Gamma (s + 1) := by
    rw [Real.Gamma_add_one hs.ne']; field_simp [hs.ne', (Real.Gamma_pos_of_pos hs).ne']
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with y hy
  dsimp only [Function.comp_def]
  have hny_pos : 0 < -y := by linarith
  have hy_ne : y ≠ 0 := by linarith
  set M : ℝ := Real.log (-y)
  have hM_pos : 0 < M := Real.log_pos (by linarith)
  have hexpM : Real.exp M = -y := Real.exp_log hny_pos
  have hsub := integral_comp_mul_left_Ioi (fun x : ℝ ↦ x ^ (s - 1) / (Real.exp x - y)) 0 hM_pos
  rw [mul_zero, smul_eq_mul] at hsub
  have hint_eq : ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (Real.exp x - y) =
      M * ∫ u in Ioi (0 : ℝ), (M * u) ^ (s - 1) / (Real.exp (M * u) - y) := by
    rw [hsub, mul_inv_cancel_left₀ hM_pos.ne']
  have hcongr : EqOn (fun u : ℝ ↦ (M * u) ^ (s - 1) / (Real.exp (M * u) - y))
      (fun u : ℝ ↦ (M ^ (s - 1) / (-y)) * (u ^ (s - 1) / (Real.exp (M * (u - 1)) + 1)))
      (Ioi 0) := fun u hu ↦ by
    have hden_eq : Real.exp (M * u) - y = (-y) * (Real.exp (M * (u - 1)) + 1) := by
      have : (-y) * (Real.exp (M * (u - 1)) + 1) = Real.exp (M * u) + Real.exp M := by
        rw [← hexpM, mul_add, mul_one, ← Real.exp_add, show M + M * (u - 1) = M * u by ring]
      linarith [hexpM]
    dsimp only
    rw [mul_rpow hM_pos.le (mem_Ioi.mp hu).le, hden_eq]
    field_simp [hny_pos.ne', (add_pos (Real.exp_pos _) zero_lt_one).ne']
  rw [boseEinsteinIntegral_eq_mul_integral, hint_eq,
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hMs : M * M ^ (s - 1) = M ^ s := by
    calc
      M * M ^ (s - 1) = M ^ (1 : ℝ) * M ^ (s - 1) := by rw [rpow_one]
      _ = M ^ s := by rw [← rpow_add hM_pos]; congr 1; ring
  have hΓ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hMpow : M ^ s ≠ 0 := (rpow_pos_of_pos hM_pos s).ne'
  set J := ∫ u in Ioi (0 : ℝ), u ^ (s - 1) / (Real.exp (M * (u - 1)) + 1)
  have hdiv : M * (M ^ (s - 1) / (-y) * J) = M ^ s * J / (-y) := by
    field_simp [hny_pos.ne']
    rw [hMs]; ring
  rw [hdiv]
  field_simp [hΓ, hMpow, hy_ne, hny_pos.ne']

/-- Half-integer Sommerfeld specialization at `s = 1 / 2`:
`-boseEinsteinIntegral (1 / 2) y / (log (-y)) ^ (1 / 2) → 2 / √π` as `y → -∞`. -/
theorem tendsto_neg_boseEinsteinIntegral_one_half_atBot :
    Filter.Tendsto
      (fun y : ℝ ↦ -boseEinsteinIntegral (1 / 2) y / (Real.log (-y)) ^ (1 / 2 : ℝ))
      Filter.atBot (nhds (2 / Real.sqrt Real.pi)) := by
  have hΓ : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hlim := tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot (by norm_num : (0 : ℝ) < 1 / 2)
  rwa [hΓ, show (1 : ℝ) / (Real.sqrt Real.pi / 2) = 2 / Real.sqrt Real.pi by ring] at hlim

/-- Half-integer Sommerfeld specialization at `s = 3 / 2`:
`-boseEinsteinIntegral (3 / 2) y / (log (-y)) ^ (3 / 2) → 4 / (3 * √π)` as `y → -∞`. -/
theorem tendsto_neg_boseEinsteinIntegral_three_halves_atBot :
    Filter.Tendsto
      (fun y : ℝ ↦ -boseEinsteinIntegral (3 / 2) y / (Real.log (-y)) ^ (3 / 2 : ℝ))
      Filter.atBot (nhds (4 / (3 * Real.sqrt Real.pi))) := by
  have hΓ : Real.Gamma (3 / 2 + 1) = 3 * Real.sqrt Real.pi / 4 := by
    rw [Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hlim := tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot (by norm_num : (0 : ℝ) < 3 / 2)
  rwa [hΓ, show (1 : ℝ) / (3 * Real.sqrt Real.pi / 4) = 4 / (3 * Real.sqrt Real.pi) by ring] at
    hlim

/-- Half-integer Sommerfeld specialization at `s = 5 / 2`:
`-boseEinsteinIntegral (5 / 2) y / (log (-y)) ^ (5 / 2) → 8 / (15 * √π)` as `y → -∞`. -/
theorem tendsto_neg_boseEinsteinIntegral_five_halves_atBot :
    Filter.Tendsto
      (fun y : ℝ ↦ -boseEinsteinIntegral (5 / 2) y / (Real.log (-y)) ^ (5 / 2 : ℝ))
      Filter.atBot (nhds (8 / (15 * Real.sqrt Real.pi))) := by
  have hΓ : Real.Gamma (5 / 2 + 1) = 15 * Real.sqrt Real.pi / 8 := by
    rw [Real.Gamma_add_one (by norm_num), show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hlim := tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot (by norm_num : (0 : ℝ) < 5 / 2)
  rwa [hΓ, show (1 : ℝ) / (15 * Real.sqrt Real.pi / 8) = 8 / (15 * Real.sqrt Real.pi) by ring] at
    hlim

/-- Asymptotic optimality of the constant `3 / 5` in
`three_mul_boseEinsteinIntegral_three_halves_sq_lt`:
`3 * (Li_{3/2}(y))^2 / (5 * Li_{1/2}(y) * Li_{5/2}(y)) → 1` as `y → -∞`. -/
theorem tendsto_three_mul_boseEinsteinIntegral_sq_div_five_atBot :
    Filter.Tendsto
      (fun y : ℝ ↦ 3 * (boseEinsteinIntegral (3 / 2) y) ^ 2 /
        (5 * boseEinsteinIntegral (1 / 2) y * boseEinsteinIntegral (5 / 2) y))
      Filter.atBot (nhds 1) := by
  have hnum : Tendsto
      (fun y : ℝ ↦
        3 * (-boseEinsteinIntegral (3 / 2) y / (Real.log (-y)) ^ (3 / 2 : ℝ)) ^ 2)
      atBot (nhds (3 * (4 / (3 * Real.sqrt Real.pi)) ^ 2)) :=
    (tendsto_neg_boseEinsteinIntegral_three_halves_atBot.pow 2).const_mul 3
  have hden : Tendsto
      (fun y : ℝ ↦
        5 * (-boseEinsteinIntegral (1 / 2) y / (Real.log (-y)) ^ (1 / 2 : ℝ)) *
          (-boseEinsteinIntegral (5 / 2) y / (Real.log (-y)) ^ (5 / 2 : ℝ)))
      atBot (nhds (5 * (2 / Real.sqrt Real.pi) * (8 / (15 * Real.sqrt Real.pi)))) :=
    ((tendsto_neg_boseEinsteinIntegral_one_half_atBot.const_mul 5).mul
      tendsto_neg_boseEinsteinIntegral_five_halves_atBot)
  have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hden_ne : 5 * (2 / Real.sqrt Real.pi) * (8 / (15 * Real.sqrt Real.pi)) ≠ 0 := by
    positivity
  have hratio : 3 * (4 / (3 * Real.sqrt Real.pi)) ^ 2 /
      (5 * (2 / Real.sqrt Real.pi) * (8 / (15 * Real.sqrt Real.pi))) = 1 := by
    field_simp [hsq_pi]
    norm_num
  have hlim := hnum.div hden hden_ne
  rw [hratio] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with y hy
  have hlog : 0 < Real.log (-y) := Real.log_pos (by linarith)
  have hp12 : (Real.log (-y)) ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hlog _).ne'
  have hp32 : (Real.log (-y)) ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hlog _).ne'
  have hp52 : (Real.log (-y)) ^ (5 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hlog _).ne'
  have hpow : ((Real.log (-y)) ^ (3 / 2 : ℝ)) ^ 2 =
      (Real.log (-y)) ^ (1 / 2 : ℝ) * (Real.log (-y)) ^ (5 / 2 : ℝ) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hlog.le, ← rpow_add hlog]; norm_num
  have hl12 : boseEinsteinIntegral (1 / 2) y ≠ 0 :=
    (boseEinsteinIntegral_neg_of_neg (by norm_num) (by linarith)).ne
  have hl52 : boseEinsteinIntegral (5 / 2) y ≠ 0 :=
    (boseEinsteinIntegral_neg_of_neg (by norm_num) (by linarith)).ne
  dsimp only [Pi.div_apply]
  field_simp [hp12, hp32, hp52, hl12, hl52]
  rw [hpow]; ring

end Real
