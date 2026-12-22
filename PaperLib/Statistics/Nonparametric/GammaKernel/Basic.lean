module

public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Chen's Boundary-Free Gamma Kernel, Exact Moments, and Stirling $L^p$ Asymptotics

Foundational theory for Chen's asymmetric boundary-free Gamma smoothing kernel on $[0, \infty)$:
the scale-parametrized Gamma density `gammaScalePDFReal` on $(0, \infty)$ with exact raw and
centered moments up to order $4$, Chen's Gamma kernel `gammaKernel x h y`, the $L^p$
normalization factor `gammaKernelPowerNorm` ($B(p, x, h)$) with exact $p$-norm integral
factorization, Stirling ratio asymptotics derived from `TauCeti.abs_log_norm_Gamma_sub_stirling_le`,
mode supremum bounds, and concrete regime witnesses.

## Main declarations

- `ProbabilityTheory.gammaScalePDFReal`, `ProbabilityTheory.integral_gammaScalePDFReal_eq_one`,
  `ProbabilityTheory.integral_pow_mul_gammaScalePDFReal`,
  `ProbabilityTheory.integral_id_mul_gammaScalePDFReal`,
  `ProbabilityTheory.integral_sub_mean_sq_mul_gammaScalePDFReal`,
  `ProbabilityTheory.integral_sub_mean_cube_mul_gammaScalePDFReal`,
  `ProbabilityTheory.integral_sub_mean_pow_four_mul_gammaScalePDFReal`: scale-parametrized Gamma
  density on $(0, \infty)$ with unit mass and exact raw and centered moments up to order $4$.
- `ProbabilityTheory.gammaKernel`, `ProbabilityTheory.integral_gammaKernel_eq_one`,
  `ProbabilityTheory.gammaKernel_zero_left`, `ProbabilityTheory.gammaKernel_zero_le_inv`,
  `ProbabilityTheory.integral_id_mul_gammaKernel`,
  `ProbabilityTheory.integral_sub_mul_gammaKernel`,
  `ProbabilityTheory.integral_sub_sq_mul_gammaKernel`: Chen's Gamma kernel
  $K(x, h, y) = \mathrm{Gamma}(x/h + 1, h)(y)$, boundary exponential behavior at $x = 0$, and
  first two centered moments.
- `ProbabilityTheory.gammaKernelPowerNorm`, `ProbabilityTheory.gammaKernel_rpow_eq_powerNorm_mul`,
  `ProbabilityTheory.integral_mul_gammaKernel_rpow_eq`,
  `ProbabilityTheory.rpow_mul_gammaKernelPowerNorm_zero`: Chen's $L^p$ normalization $B(p, x, h)$,
  exact power-kernel factorization, and boundary identity $h^{p - 1} B(p, 0, h) = 1 / p$.
- `ProbabilityTheory.stirlingRatio`, `ProbabilityTheory.abs_log_stirlingRatio_le`,
  `ProbabilityTheory.tendsto_stirlingRatio_atTop`,
  `ProbabilityTheory.rpow_mul_gammaKernelPowerNorm_eq_stirlingRatio`,
  `ProbabilityTheory.tendsto_rpow_mul_gammaKernelPowerNorm`,
  `ProbabilityTheory.tendsto_rpow_mul_gammaKernelPowerNorm_of_tendsto`,
  `ProbabilityTheory.tendsto_sqrt_mul_gammaKernelPowerNorm_two`,
  `ProbabilityTheory.tendsto_sqrt_mul_gammaKernelPowerNorm_two_of_tendsto`: Stirling ratio bounds
  and $L^p$ normalization asymptotics along `𝓝[>] 0` and positive sequences.
- `ProbabilityTheory.gammaKernel_le_mode`,
  `ProbabilityTheory.gammaKernel_self_eq_stirlingRatio_div_sqrt`,
  `ProbabilityTheory.exists_pos_gammaKernel_le_div_sqrt`: mode supremum bound and uniform
  $C / \sqrt{x h}$ kernel envelope away from the boundary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TauCeti TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

/-! ### Scale-parametrized Gamma density and exact moments -/

/-- Scale-parametrized Gamma density on $(0, \infty)$ with shape $a > 0$ and scale $b > 0$,
evaluating to $y^{a - 1} e^{-y / b} / (b^a \Gamma(a))$ for $y > 0$ and $0$ otherwise. -/
def gammaScalePDFReal (a b y : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < y then gammaPDFReal a b⁻¹ y else 0

/-- Unfolding lemma for `gammaScalePDFReal`. -/
lemma gammaScalePDFReal_def (a b : ℝ) :
    gammaScalePDFReal a b = fun y ↦ if 0 < a ∧ 0 < b ∧ 0 < y then gammaPDFReal a b⁻¹ y else 0 :=
  rfl

/-- Pointwise evaluation of `gammaScalePDFReal`. -/
@[simp, grind =] lemma gammaScalePDFReal_apply (a b y : ℝ) :
    gammaScalePDFReal a b y = if 0 < a ∧ 0 < b ∧ 0 < y then gammaPDFReal a b⁻¹ y else 0 :=
  rfl

/-- `gammaScalePDFReal` vanishes for all $y \le 0$. -/
lemma gammaScalePDFReal_of_nonpos {a b y : ℝ} (hy : y ≤ 0) :
    gammaScalePDFReal a b y = 0 := by
  simp [not_lt.mpr hy]

/-- On $a > 0, b > 0, y > 0$, `gammaScalePDFReal a b y` agrees with `gammaPDFReal a b⁻¹ y`. -/
lemma gammaScalePDFReal_eq_gammaPDFReal_of_pos {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    gammaScalePDFReal a b y = gammaPDFReal a b⁻¹ y := by
  simp [ha, hb, hy]

/-- Closed-form expression for `gammaScalePDFReal a b y` when $a, b, y > 0$. -/
lemma gammaScalePDFReal_eq_formula {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    gammaScalePDFReal a b y = y ^ (a - 1) * Real.exp (-(y / b)) / (b ^ a * Real.Gamma a) := by
  rw [gammaScalePDFReal_eq_gammaPDFReal_of_pos ha hb hy, gammaPDFReal_of_nonneg hy.le,
    Real.inv_rpow hb.le, inv_mul_eq_div]
  have hb_ne : b ^ a ≠ 0 := (Real.rpow_pos_of_pos hb a).ne'
  have hG_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

/-- `gammaScalePDFReal a b y` is strictly positive whenever $a, b, y > 0$. -/
lemma gammaScalePDFReal_pos {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    0 < gammaScalePDFReal a b y := by
  rw [gammaScalePDFReal_eq_gammaPDFReal_of_pos ha hb hy]
  exact gammaPDFReal_pos ha (inv_pos.mpr hb) hy

/-- `gammaScalePDFReal` is pointwise nonnegative everywhere on $\mathbb{R}$. -/
lemma gammaScalePDFReal_nonneg (a b y : ℝ) : 0 ≤ gammaScalePDFReal a b y := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < y
  · rw [gammaScalePDFReal_eq_gammaPDFReal_of_pos h.1 h.2.1 h.2.2]
    exact gammaPDFReal_nonneg h.1 (inv_pos.mpr h.2.1) y
  · simp [h]

/-- For $a > 0$ and $b > 0$, `gammaScalePDFReal a b` agrees Lebesgue-a.e. with
`gammaPDFReal a b⁻¹`. -/
lemma gammaScalePDFReal_ae_eq_gammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaScalePDFReal a b =ᵐ[volume] gammaPDFReal a b⁻¹ := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · rw [gammaScalePDFReal_of_nonpos hneg.le, gammaPDFReal, ite_eq_right (not_le.mpr hneg)]
  · exact gammaScalePDFReal_eq_gammaPDFReal_of_pos ha hb hpos

/-- Borel measurability of `gammaScalePDFReal a b` for all real parameters $a, b$. -/
@[fun_prop] lemma measurable_gammaScalePDFReal (a b : ℝ) : Measurable (gammaScalePDFReal a b) := by
  by_cases hab : 0 < a ∧ 0 < b
  · have h_eq : gammaScalePDFReal a b = (Set.Ioi (0 : ℝ)).indicator (gammaPDFReal a b⁻¹) := by
      ext y; by_cases hy : 0 < y <;> simp [hab.1, hab.2, hy]
    rw [h_eq]
    exact (measurable_gammaPDFReal a b⁻¹).indicator measurableSet_Ioi
  · have h_eq : gammaScalePDFReal a b = fun _ ↦ 0 := by
      ext y; simp only [gammaScalePDFReal_apply, ite_eq_right_iff, and_imp]
      intro ha hb _; exact (hab ⟨ha, hb⟩).elim
    rw [h_eq]; exact measurable_const

/-- For $a > 0$ and $b > 0$, `gammaScalePDFReal a b` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (gammaScalePDFReal a b) volume :=
  (integrable_gammaPDFReal ha (inv_pos.mpr hb)).congr
    (gammaScalePDFReal_ae_eq_gammaPDFReal ha hb).symm

/-- Integrability against `gammaScalePDFReal a b` is equivalent to integrability under
`gammaMeasure a b⁻¹`. -/
theorem integrable_mul_gammaScalePDFReal_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ} :
    Integrable (fun y ↦ f y * gammaScalePDFReal a b y) volume ↔
      Integrable f (gammaMeasure a b⁻¹) := by
  rw [integrable_gammaMeasure_iff ha (inv_pos.mpr hb)]
  refine integrable_congr ?_
  filter_upwards [gammaScalePDFReal_ae_eq_gammaPDFReal ha hb] with y hy
  simp only [smul_eq_mul, hy, mul_comm]

/-- Integrating against `gammaScalePDFReal a b` coincides with integration under
`gammaMeasure a b⁻¹`. -/
theorem integral_mul_gammaScalePDFReal_eq_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) :
    ∫ y, f y * gammaScalePDFReal a b y = ∫ y, f y ∂gammaMeasure a b⁻¹ := by
  rw [integral_gammaMeasure_eq ha (inv_pos.mpr hb)]
  refine integral_congr_ae ?_
  filter_upwards [gammaScalePDFReal_ae_eq_gammaPDFReal ha hb] with y hy
  simp only [smul_eq_mul, hy, mul_comm]

/-- For $a > 0$ and $b > 0$, `gammaScalePDFReal a b` integrates to $1$ on $\mathbb{R}$. -/
theorem integral_gammaScalePDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, gammaScalePDFReal a b y = 1 := by
  have h1 : (fun y ↦ (1 : ℝ) * gammaScalePDFReal a b y) = gammaScalePDFReal a b :=
    funext fun y ↦ one_mul _
  have hprob : IsProbabilityMeasure (gammaMeasure a b⁻¹) :=
    isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hb)
  rw [← h1, integral_mul_gammaScalePDFReal_eq_gammaMeasure ha hb (fun _ ↦ (1 : ℝ)),
    integral_const, probReal_univ, one_smul]

/-- Every nonnegative integer power $y^n$ is integrable against `gammaScalePDFReal a b`. -/
theorem integrable_pow_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Integrable (fun y ↦ y ^ n * gammaScalePDFReal a b y) volume :=
  (integrable_mul_gammaScalePDFReal_iff ha hb).mpr
    (integrable_pow_gammaMeasure ha (inv_pos.mpr hb) n)

/-- Every shifted integer power $(y - c)^n$ is integrable against `gammaScalePDFReal a b`. -/
theorem integrable_sub_pow_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) (n : ℕ) :
    Integrable (fun y ↦ (y - c) ^ n * gammaScalePDFReal a b y) volume := by
  have hexp : (fun y ↦ (y - c) ^ n * gammaScalePDFReal a b y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1),
        ((-c) ^ (n - k) * (n.choose k : ℝ)) * (y ^ k * gammaScalePDFReal a b y) := by
    ext y; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_pow_mul_gammaScalePDFReal ha hb k).const_mul _

/-- Exact $n$-th raw moment of `gammaScalePDFReal a b`:
$\int y^n g_{a,b}(y)\,\mathrm{d}y = (\Gamma(a + n) / \Gamma(a)) b^n$. -/
theorem integral_pow_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ y, y ^ n * gammaScalePDFReal a b y = Real.Gamma (a + n) / Real.Gamma a * b ^ n := by
  rw [integral_mul_gammaScalePDFReal_eq_gammaMeasure ha hb (fun y ↦ y ^ n),
    integral_pow_gammaMeasure ha (inv_pos.mpr hb) n, inv_pow]
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hb_ne : b ^ n ≠ 0 := (pow_pos hb n).ne'
  field_simp

/-- First raw moment (mean) of `gammaScalePDFReal a b`: $\int y\,g_{a,b}(y)\,\mathrm{d}y = a b$. -/
theorem integral_id_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, y * gammaScalePDFReal a b y = a * b := by
  have h := integral_pow_mul_gammaScalePDFReal ha hb 1
  simp only [pow_one, Nat.cast_one] at h
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [h, Real.Gamma_add_one ha.ne']; field_simp

/-- Second raw moment of `gammaScalePDFReal a b`:
$\int y^2 g_{a,b}(y)\,\mathrm{d}y = a(a + 1)b^2$. -/
theorem integral_sq_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, y ^ 2 * gammaScalePDFReal a b y = a * (a + 1) * b ^ 2 := by
  have h := integral_pow_mul_gammaScalePDFReal ha hb 2
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [h, show a + ((2 : ℕ) : ℝ) = (a + 1) + 1 by norm_num; ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one ha.ne']
  field_simp

/-- Third raw moment of `gammaScalePDFReal a b`:
$\int y^3 g_{a,b}(y)\,\mathrm{d}y = a(a + 1)(a + 2)b^3$. -/
theorem integral_cube_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, y ^ 3 * gammaScalePDFReal a b y = a * (a + 1) * (a + 2) * b ^ 3 := by
  have h := integral_pow_mul_gammaScalePDFReal ha hb 3
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [h, show a + ((3 : ℕ) : ℝ) = (a + 2) + 1 by norm_num; ring,
    Real.Gamma_add_one (by linarith), show a + 2 = (a + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one ha.ne']
  field_simp

/-- Fourth raw moment of `gammaScalePDFReal a b`:
$\int y^4 g_{a,b}(y)\,\mathrm{d}y = a(a + 1)(a + 2)(a + 3)b^4$. -/
theorem integral_pow_four_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, y ^ 4 * gammaScalePDFReal a b y = a * (a + 1) * (a + 2) * (a + 3) * b ^ 4 := by
  have h := integral_pow_mul_gammaScalePDFReal ha hb 4
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [h, show a + ((4 : ℕ) : ℝ) = (a + 3) + 1 by norm_num; ring,
    Real.Gamma_add_one (by linarith), show a + 3 = (a + 2) + 1 by ring,
    Real.Gamma_add_one (by linarith), show a + 2 = (a + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one ha.ne']
  field_simp

/-- Shifted $n$-th moment expansion in terms of raw Gamma moments. -/
private lemma integral_sub_pow_mul_gammaScalePDFReal_eq_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) (n : ℕ) :
    ∫ y, (y - c) ^ n * gammaScalePDFReal a b y =
      ∑ k ∈ Finset.range (n + 1),
        (-c) ^ (n - k) * (n.choose k : ℝ) * ∫ y, y ^ k * gammaScalePDFReal a b y := by
  have hexp : (fun y ↦ (y - c) ^ n * gammaScalePDFReal a b y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1),
        ((-c) ^ (n - k) * (n.choose k : ℝ)) * (y ^ k * gammaScalePDFReal a b y) := by
    ext y; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum _ fun k _ ↦
    (integrable_pow_mul_gammaScalePDFReal ha hb k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- First centered moment of `gammaScalePDFReal a b` vanishes:
$\int (y - a b) g_{a,b}(y)\,\mathrm{d}y = 0$. -/
theorem integral_sub_mean_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, (y - a * b) * gammaScalePDFReal a b y = 0 := by
  have h := integral_sub_pow_mul_gammaScalePDFReal_eq_sum ha hb (a * b) 1
  simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, one_mul, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
    Nat.sub_zero, integral_gammaScalePDFReal_eq_one ha hb,
    integral_id_mul_gammaScalePDFReal ha hb] at h
  linarith

/-- Second centered moment (variance) of `gammaScalePDFReal a b`:
$\int (y - a b)^2 g_{a,b}(y)\,\mathrm{d}y = a b^2$. -/
theorem integral_sub_mean_sq_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, (y - a * b) ^ 2 * gammaScalePDFReal a b y = a * b ^ 2 := by
  have hvar := variance_id_gammaMeasure ha (inv_pos.mpr hb)
  rw [variance_eq_integral (memLp_id_gammaMeasure ha (inv_pos.mpr hb)).aemeasurable] at hvar
  simp only [id_eq] at hvar
  rw [integral_id_gammaMeasure ha (inv_pos.mpr hb), div_inv_eq_mul, inv_pow, div_inv_eq_mul] at hvar
  rw [integral_mul_gammaScalePDFReal_eq_gammaMeasure ha hb (fun y ↦ (y - a * b) ^ 2)]
  exact hvar

/-- Third centered moment of `gammaScalePDFReal a b`:
$\int (y - a b)^3 g_{a,b}(y)\,\mathrm{d}y = 2 a b^3$. -/
theorem integral_sub_mean_cube_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, (y - a * b) ^ 3 * gammaScalePDFReal a b y = 2 * a * b ^ 3 := by
  rw [integral_sub_pow_mul_gammaScalePDFReal_eq_sum ha hb (a * b) 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, one_mul, integral_gammaScalePDFReal_eq_one ha hb,
    integral_id_mul_gammaScalePDFReal ha hb, integral_sq_mul_gammaScalePDFReal ha hb,
    integral_cube_mul_gammaScalePDFReal ha hb]
  norm_num; ring

/-- Fourth centered moment of `gammaScalePDFReal a b`:
$\int (y - a b)^4 g_{a,b}(y)\,\mathrm{d}y = 3 a(a + 2)b^4$. -/
theorem integral_sub_mean_pow_four_mul_gammaScalePDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y, (y - a * b) ^ 4 * gammaScalePDFReal a b y = 3 * a * (a + 2) * b ^ 4 := by
  rw [integral_sub_pow_mul_gammaScalePDFReal_eq_sum ha hb (a * b) 4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, one_mul, integral_gammaScalePDFReal_eq_one ha hb,
    integral_id_mul_gammaScalePDFReal ha hb, integral_sq_mul_gammaScalePDFReal ha hb,
    integral_cube_mul_gammaScalePDFReal ha hb, integral_pow_four_mul_gammaScalePDFReal ha hb]
  have hc42 : Nat.choose 4 2 = 6 := rfl
  norm_num [hc42]; ring

/-! ### Chen's boundary-free Gamma kernel -/

/-- Chen's boundary-free Gamma smoothing kernel at design point $x \ge 0$ and bandwidth $h > 0$,
given by the Gamma density with shape $x / h + 1$ and scale $h$. -/
def gammaKernel (x h y : ℝ) : ℝ := gammaScalePDFReal (x / h + 1) h y

/-- Unfolding lemma for `gammaKernel`. -/
lemma gammaKernel_def (x h : ℝ) : gammaKernel x h = gammaScalePDFReal (x / h + 1) h := rfl

/-- Pointwise evaluation of `gammaKernel`. -/
@[simp, grind =] lemma gammaKernel_apply (x h y : ℝ) :
    gammaKernel x h y = gammaScalePDFReal (x / h + 1) h y := rfl

/-- `gammaKernel` is pointwise nonnegative everywhere on $\mathbb{R}$. -/
lemma gammaKernel_nonneg (x h y : ℝ) : 0 ≤ gammaKernel x h y :=
  gammaScalePDFReal_nonneg (x / h + 1) h y

/-- `gammaKernel` vanishes for all $y \le 0$. -/
lemma gammaKernel_of_nonpos {x h y : ℝ} (hy : y ≤ 0) : gammaKernel x h y = 0 :=
  gammaScalePDFReal_of_nonpos hy

/-- Closed-form expression for `gammaKernel x h y` when $x \ge 0, h > 0, y > 0$. -/
lemma gammaKernel_eq_formula {x h y : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (hy : 0 < y) :
    gammaKernel x h y =
      y ^ (x / h) * Real.exp (-(y / h)) / (h ^ (x / h + 1) * Real.Gamma (x / h + 1)) := by
  have ha : 0 < x / h + 1 := by positivity
  simpa only [gammaKernel_apply, add_sub_cancel_right] using
    gammaScalePDFReal_eq_formula ha hh hy

/-- `gammaKernel x h y` is strictly positive for $x \ge 0, h > 0, y > 0$. -/
lemma gammaKernel_pos {x h y : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (hy : 0 < y) :
    0 < gammaKernel x h y :=
  gammaScalePDFReal_pos (by positivity) hh hy

/-- Borel measurability of `gammaKernel x h`. -/
@[fun_prop] lemma measurable_gammaKernel (x h : ℝ) : Measurable (gammaKernel x h) :=
  measurable_gammaScalePDFReal (x / h + 1) h

/-- For $x \ge 0$ and $h > 0$, `gammaKernel x h` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_gammaKernel {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    Integrable (gammaKernel x h) volume :=
  integrable_gammaScalePDFReal (by positivity) hh

/-- For $x \ge 0$ and $h > 0$, `gammaKernel x h` integrates to $1$ on $\mathbb{R}$. -/
theorem integral_gammaKernel_eq_one {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, gammaKernel x h y = 1 :=
  integral_gammaScalePDFReal_eq_one (by positivity) hh

/-- At the boundary $x = 0$, Chen's Gamma kernel reduces to the exponential density
$h^{-1} e^{-y / h}$ on $(0, \infty)$. -/
theorem gammaKernel_zero_left {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    gammaKernel 0 h y = h⁻¹ * Real.exp (-(y / h)) := by
  rw [gammaKernel_eq_formula le_rfl hh hy]
  simp [div_eq_mul_inv, mul_comm]

/-- At the boundary $x = 0$, Chen's Gamma kernel is uniformly bounded by $h^{-1}$. -/
theorem gammaKernel_zero_le_inv {h : ℝ} (hh : 0 < h) (y : ℝ) :
    gammaKernel 0 h y ≤ h⁻¹ := by
  rcases le_or_gt y 0 with hy | hy
  · rw [gammaKernel_of_nonpos hy]; positivity
  · rw [gammaKernel_zero_left hh hy]
    have hdiv : 0 < y / h := div_pos hy hh
    have hexp : Real.exp (-(y / h)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [inv_pos.mpr hh]

/-- Every shifted integer power $(y - c)^n$ is integrable against `gammaKernel x h`. -/
theorem integrable_sub_pow_mul_gammaKernel {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (c : ℝ) (n : ℕ) :
    Integrable (fun y ↦ (y - c) ^ n * gammaKernel x h y) volume :=
  integrable_sub_pow_mul_gammaScalePDFReal (by positivity) hh c n

/-- Mean of Chen's Gamma kernel: $\int y\,K(x, h, y)\,\mathrm{d}y = x + h$. -/
theorem integral_id_mul_gammaKernel {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, y * gammaKernel x h y = x + h := by
  have ha : 0 < x / h + 1 := by positivity
  simpa only [gammaKernel_apply] using
    (integral_id_mul_gammaScalePDFReal ha hh).trans (by field_simp [hh.ne'])

/-- First centered moment around $x$: $\int (y - x) K(x, h, y)\,\mathrm{d}y = h$. -/
theorem integral_sub_mul_gammaKernel {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, (y - x) * gammaKernel x h y = h := by
  have h1 : Integrable (fun y ↦ y * gammaKernel x h y) volume := by
    simpa only [sub_zero, pow_one] using integrable_sub_pow_mul_gammaKernel hx hh 0 1
  have h0 : Integrable (fun y ↦ x * gammaKernel x h y) volume :=
    (integrable_gammaKernel hx hh).const_mul x
  have h_eq : (fun y ↦ (y - x) * gammaKernel x h y) =
      fun y ↦ y * gammaKernel x h y - x * gammaKernel x h y :=
    funext fun y ↦ sub_mul _ _ _
  rw [h_eq, integral_sub h1 h0, integral_const_mul, integral_id_mul_gammaKernel hx hh,
    integral_gammaKernel_eq_one hx hh]
  ring

/-- Second centered moment around $x$: $\int (y - x)^2 K(x, h, y)\,\mathrm{d}y = (x + 2h)h$. -/
theorem integral_sub_sq_mul_gammaKernel {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, (y - x) ^ 2 * gammaKernel x h y = (x + 2 * h) * h := by
  have ha : 0 < x / h + 1 := by positivity
  rw [gammaKernel_def, integral_sub_pow_mul_gammaScalePDFReal_eq_sum ha hh x 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, one_mul, integral_gammaScalePDFReal_eq_one ha hh,
    integral_id_mul_gammaScalePDFReal ha hh, integral_sq_mul_gammaScalePDFReal ha hh]
  norm_num; field_simp [hh.ne']; ring

/-! ### Chen's $L^p$ normalization and exact power-kernel factorization -/

/-- Chen's $L^p$ normalization factor
$B(p, x, h) = p^{-(p x / h + 1)} h^{1 - p} \Gamma(p x / h + 1) / \Gamma(x / h + 1)^p$
for $p > 0, x \ge 0, h > 0$ (and $0$ outside that domain). -/
def gammaKernelPowerNorm (p x h : ℝ) : ℝ :=
  if 0 < p ∧ 0 ≤ x ∧ 0 < h then
    p ^ (-(p * x / h + 1)) * h ^ (1 - p) *
      Real.Gamma (p * x / h + 1) / Real.Gamma (x / h + 1) ^ p
  else 0

/-- Unfolding lemma for `gammaKernelPowerNorm`. -/
lemma gammaKernelPowerNorm_def (p x : ℝ) :
    gammaKernelPowerNorm p x = fun h ↦
      if 0 < p ∧ 0 ≤ x ∧ 0 < h then
        p ^ (-(p * x / h + 1)) * h ^ (1 - p) *
          Real.Gamma (p * x / h + 1) / Real.Gamma (x / h + 1) ^ p
      else 0 :=
  rfl

/-- Pointwise evaluation of `gammaKernelPowerNorm`. -/
@[simp, grind =] lemma gammaKernelPowerNorm_apply (p x h : ℝ) :
    gammaKernelPowerNorm p x h =
      if 0 < p ∧ 0 ≤ x ∧ 0 < h then
        p ^ (-(p * x / h + 1)) * h ^ (1 - p) *
          Real.Gamma (p * x / h + 1) / Real.Gamma (x / h + 1) ^ p
      else 0 :=
  rfl

/-- `gammaKernelPowerNorm p x h` is strictly positive for $p > 0, x \ge 0, h > 0$. -/
lemma gammaKernelPowerNorm_pos {p x h : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hh : 0 < h) :
    0 < gammaKernelPowerNorm p x h := by
  rw [gammaKernelPowerNorm_apply, ite_eq_left ⟨hp, hx, hh⟩]
  have ha1 : 0 < p * x / h + 1 := by positivity
  have ha2 : 0 < x / h + 1 := by positivity
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hh _))
    (Real.Gamma_pos_of_pos ha1)) (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos ha2) _)

/-- `gammaKernelPowerNorm` is nonnegative everywhere. -/
lemma gammaKernelPowerNorm_nonneg (p x h : ℝ) : 0 ≤ gammaKernelPowerNorm p x h := by
  by_cases hcond : 0 < p ∧ 0 ≤ x ∧ 0 < h
  · exact (gammaKernelPowerNorm_pos hcond.1 hcond.2.1 hcond.2.2).le
  · simp [hcond]

/-- Pointwise power-kernel factorization:
$K(x, h, y)^p = B(p, x, h) \cdot g_{p x / h + 1, h / p}(y)$ for all $y \in \mathbb{R}$. -/
theorem gammaKernel_rpow_eq_powerNorm_mul {p x h : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hh : 0 < h)
    (y : ℝ) :
    gammaKernel x h y ^ p =
      gammaKernelPowerNorm p x h * gammaScalePDFReal (p * x / h + 1) (h / p) y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [gammaKernel_of_nonpos hy, gammaScalePDFReal_of_nonpos hy,
      Real.zero_rpow hp.ne', mul_zero]
  · have ha1 : 0 < x / h + 1 := by positivity
    have ha2 : 0 < p * x / h + 1 := by positivity
    have hbp : 0 < h / p := div_pos hh hp
    rw [gammaKernel_eq_formula hx hh hy, gammaKernelPowerNorm_apply, ite_eq_left ⟨hp, hx, hh⟩,
      gammaScalePDFReal_eq_formula ha2 hbp hy, add_sub_cancel_right]
    have hnum_nn : 0 ≤ y ^ (x / h) * Real.exp (-(y / h)) := by positivity
    have hden_nn : 0 ≤ h ^ (x / h + 1) * Real.Gamma (x / h + 1) :=
      mul_nonneg (Real.rpow_nonneg hh.le _) (Real.Gamma_pos_of_pos ha1).le
    rw [Real.div_rpow hnum_nn hden_nn,
      Real.mul_rpow (Real.rpow_nonneg hy.le _) (Real.exp_pos _).le,
      Real.mul_rpow (Real.rpow_nonneg hh.le _) (Real.Gamma_pos_of_pos ha1).le,
      ← Real.rpow_mul hy.le, ← Real.exp_mul, ← Real.rpow_mul hh.le,
      Real.div_rpow hh.le hp.le, Real.rpow_neg hp.le]
    have hexp_y : x / h * p = p * x / h := by ring
    have hexp_e : -(y / h) * p = -(y / (h / p)) := by field_simp [hh.ne', hp.ne']
    have hexp_h : h ^ ((x / h + 1) * p) = h ^ (p * x / h + 1) * h ^ (p - 1) := by
      rw [← Real.rpow_add hh]; congr 1; field_simp [hh.ne']; ring
    have hh1p : h ^ (1 - p) = (h ^ (p - 1))⁻¹ := by
      rw [← Real.rpow_neg hh.le]; congr 1; ring
    rw [hexp_y, hexp_e, hexp_h, hh1p]
    have hG1 : Real.Gamma (x / h + 1) ^ p ≠ 0 :=
      (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos ha1) _).ne'
    have hG2 : Real.Gamma (p * x / h + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha2).ne'
    have hpp : p ^ (p * x / h + 1) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hhp1 : h ^ (p * x / h + 1) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hhp2 : h ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    field_simp

/-- Exact $p$-norm integral factorization:
$\int g(y) K(x, h, y)^p\,\mathrm{d}y = B(p, x, h) \int g(y) g_{p x / h + 1, h / p}(y)\,\mathrm{d}y$.
-/
theorem integral_mul_gammaKernel_rpow_eq {p x h : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hh : 0 < h)
    (g : ℝ → ℝ) :
    ∫ y, g y * gammaKernel x h y ^ p =
      gammaKernelPowerNorm p x h * ∫ y, g y * gammaScalePDFReal (p * x / h + 1) (h / p) y := by
  have h_eq : (fun y ↦ g y * gammaKernel x h y ^ p) =
      fun y ↦ gammaKernelPowerNorm p x h * (g y * gammaScalePDFReal (p * x / h + 1) (h / p) y) := by
    ext y; rw [gammaKernel_rpow_eq_powerNorm_mul hp hx hh y]; ring
  rw [h_eq, integral_const_mul]

/-- Exact $L^p$ integral of Chen's Gamma kernel: $\int K(x, h, y)^p\,\mathrm{d}y = B(p, x, h)$. -/
theorem integral_gammaKernel_rpow_eq {p x h : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hh : 0 < h) :
    ∫ y, gammaKernel x h y ^ p = gammaKernelPowerNorm p x h := by
  have h1 := integral_mul_gammaKernel_rpow_eq hp hx hh (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h1
  rw [h1, integral_gammaScalePDFReal_eq_one (by positivity) (div_pos hh hp), mul_one]

/-- Boundary identity at $x = 0$: $h^{p - 1} B(p, 0, h) = 1 / p$ for all $p > 0$ and $h > 0$. -/
theorem rpow_mul_gammaKernelPowerNorm_zero {p h : ℝ} (hp : 0 < p) (hh : 0 < h) :
    h ^ (p - 1) * gammaKernelPowerNorm p 0 h = 1 / p := by
  rw [gammaKernelPowerNorm_apply, ite_eq_left ⟨hp, le_rfl, hh⟩]
  simp only [mul_zero, zero_div, zero_add, Real.Gamma_one, Real.one_rpow, div_one, mul_one]
  rw [Real.rpow_neg hp.le, Real.rpow_one, ← mul_assoc, mul_comm (h ^ (p - 1)) p⁻¹, mul_assoc,
    ← Real.rpow_add hh, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero, mul_one, one_div]

/-! ### Stirling ratio and $L^p$ normalization asymptotics -/

/-- Stirling ratio $S(z) = \sqrt{2\pi} e^{-z} z^{z + 1 / 2} / \Gamma(z + 1)$ for $z > 0$
(and $0$ for $z \le 0$). -/
def stirlingRatio (z : ℝ) : ℝ :=
  if 0 < z then Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z + 1 / 2) / Real.Gamma (z + 1)
  else 0

/-- Unfolding lemma for `stirlingRatio`. -/
lemma stirlingRatio_def :
    stirlingRatio = fun z ↦
      if 0 < z then
        Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z + 1 / 2) / Real.Gamma (z + 1)
      else 0 :=
  rfl

/-- Pointwise evaluation of `stirlingRatio`. -/
@[simp, grind =] lemma stirlingRatio_apply (z : ℝ) :
    stirlingRatio z =
      if 0 < z then
        Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z + 1 / 2) / Real.Gamma (z + 1)
      else 0 :=
  rfl

/-- `stirlingRatio z` is strictly positive for $z > 0$. -/
lemma stirlingRatio_pos {z : ℝ} (hz : 0 < z) : 0 < stirlingRatio z := by
  rw [stirlingRatio_apply, ite_eq_left hz]
  exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _))
    (Real.rpow_pos_of_pos hz _)) (Real.Gamma_pos_of_pos (by linarith))

/-- `stirlingRatio` is nonnegative everywhere. -/
lemma stirlingRatio_nonneg (z : ℝ) : 0 ≤ stirlingRatio z := by
  rcases lt_or_ge 0 z with hz | hz
  · exact (stirlingRatio_pos hz).le
  · simp [not_lt.mpr hz]

/-- Quantitative Stirling logarithm bound on $(0, \infty)$:
$|\log S(z)| \le 2 / z$ for all $z > 0$, derived from `TauCeti.abs_log_norm_Gamma_sub_stirling_lt`
at $\delta = \pi / 2$. -/
theorem abs_log_stirlingRatio_le {z : ℝ} (hz : 0 < z) :
    |Real.log (stirlingRatio z)| ≤ 2 / z := by
  have harg : |((z : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hz.le, abs_zero]; linarith [Real.pi_pos]
  have hst := (TauCeti.abs_log_norm_Gamma_sub_stirling_lt (half_pos Real.pi_pos) harg
    (Complex.ofReal_ne_zero.mpr hz.ne')).le
  have hnorm_z : ‖(z : ℂ)‖ = z := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  have hnorm_G : ‖Complex.Gamma (z : ℂ)‖ = Real.Gamma z := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos hz)]
  rw [hnorm_G, hnorm_z, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hst
  have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    ring_nf
    norm_num
  rw [hsin] at hst
  have hbound : 1 / (12 * (1 / 2) * z) ≤ 2 / z := by
    have h6 : 1 / (12 * (1 / 2) * z) = (1 / 6 : ℝ) / z := by ring
    rw [h6]
    exact div_le_div_of_nonneg_right (by norm_num) hz.le
  have hlogS : Real.log (stirlingRatio z) =
      -(Real.log (Real.Gamma z) - ((z - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2)) := by
    rw [stirlingRatio_apply, ite_eq_left hz, Real.Gamma_add_one hz.ne',
      Real.log_div (by positivity) (mul_ne_zero hz.ne' (Real.Gamma_pos_of_pos hz).ne'),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hz _).ne',
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_sqrt (by positivity), Real.log_exp, Real.log_rpow hz,
      Real.log_mul hz.ne' (Real.Gamma_pos_of_pos hz).ne']
    ring
  rw [hlogS, abs_neg]
  exact hst.trans hbound

/-- Uniform explicit Stirling envelope: $\exp(-2 / z) \le S(z) \le \exp(2 / z)$ for all $z > 0$. -/
theorem exp_neg_two_div_le_stirlingRatio_le {z : ℝ} (hz : 0 < z) :
    Real.exp (-(2 / z)) ≤ stirlingRatio z ∧ stirlingRatio z ≤ Real.exp (2 / z) := by
  have habs := abs_le.mp (abs_log_stirlingRatio_le hz)
  have hpos := stirlingRatio_pos hz
  exact ⟨by simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr habs.1,
    by simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr habs.2⟩

/-- Stirling's formula in ratio form: $\lim_{z \to \infty} S(z) = 1$. -/
theorem tendsto_stirlingRatio_atTop : Tendsto stirlingRatio atTop (𝓝 1) := by
  have h2div : Tendsto (fun z : ℝ ↦ 2 / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun z : ℝ ↦ Real.exp (-(2 / z))) atTop (𝓝 1) := by
    have hneg : Tendsto (fun z : ℝ ↦ -(2 / z)) atTop (𝓝 0) := by
      simpa only [neg_zero] using h2div.neg
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hneg
  have hhigh : Tendsto (fun z : ℝ ↦ Real.exp (2 / z)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp h2div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (exp_neg_two_div_le_stirlingRatio_le hz).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (exp_neg_two_div_le_stirlingRatio_le hz).2

/-- Exact Stirling-ratio representation of $h^{(p - 1)/2} B(p, x, h)$ for $p, x, h > 0$. -/
theorem rpow_mul_gammaKernelPowerNorm_eq_stirlingRatio {p x h : ℝ}
    (hp : 0 < p) (hx : 0 < x) (hh : 0 < h) :
    h ^ ((p - 1) / 2) * gammaKernelPowerNorm p x h =
      p ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * x) ^ ((1 - p) / 2) *
        (stirlingRatio (x / h) ^ p / stirlingRatio (p * x / h)) := by
  set z : ℝ := x / h
  have hz : 0 < z := div_pos hx hh
  have hpz : 0 < p * z := mul_pos hp hz
  have hpz_eq : p * x / h = p * z := by dsimp only [z]; ring
  rw [gammaKernelPowerNorm_apply, ite_eq_left ⟨hp, hx.le, hh⟩, hpz_eq]
  have hSz : stirlingRatio z =
      Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z + 1 / 2) / Real.Gamma (z + 1) := by
    rw [stirlingRatio_apply, ite_eq_left hz]
  have hSpz : stirlingRatio (p * z) =
      Real.sqrt (2 * Real.pi) * Real.exp (-(p * z)) * (p * z) ^ (p * z + 1 / 2) /
        Real.Gamma (p * z + 1) := by
    rw [stirlingRatio_apply, ite_eq_left hpz]
  have hG1 : Real.Gamma (z + 1) =
      Real.sqrt (2 * Real.pi) * Real.exp (-z) * z ^ (z + 1 / 2) / stirlingRatio z := by
    rw [hSz, div_div_cancel₀ (by positivity)]
  have hG2 : Real.Gamma (p * z + 1) =
      Real.sqrt (2 * Real.pi) * Real.exp (-(p * z)) * (p * z) ^ (p * z + 1 / 2) /
        stirlingRatio (p * z) := by
    rw [hSpz, div_div_cancel₀ (by positivity)]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = (2 * Real.pi) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hG1p : Real.Gamma (z + 1) ^ p =
      (2 * Real.pi) ^ (p / 2) * Real.exp (-(p * z)) * z ^ (p * z + p / 2) /
        stirlingRatio z ^ p := by
    rw [hG1, Real.div_rpow (by positivity) (stirlingRatio_pos hz).le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hz.le _),
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le,
      hsqrt2pi, ← Real.rpow_mul h2pi_pos.le, ← Real.exp_mul, ← Real.rpow_mul hz.le]
    have h1 : (1 / 2 : ℝ) * p = p / 2 := by ring
    have h2 : -z * p = -(p * z) := by ring
    have h3 : (z + 1 / 2) * p = p * z + p / 2 := by ring
    rw [h1, h2, h3]
  rw [hG2, hG1p, hsqrt2pi, Real.mul_rpow hp.le hz.le, Real.mul_rpow h2pi_pos.le hx.le]
  have h2pi_comb : (2 * Real.pi) ^ (1 / 2 : ℝ) / (2 * Real.pi) ^ (p / 2) =
      (2 * Real.pi) ^ ((1 - p) / 2) := by
    rw [← Real.rpow_sub h2pi_pos]; congr 1; ring
  have hp_comb : p ^ (-(p * z + 1)) * p ^ (p * z + 1 / 2) = p ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have hz_comb : z ^ (p * z + 1 / 2) / z ^ (p * z + p / 2) = z ^ ((1 - p) / 2) := by
    rw [← Real.rpow_sub hz]; congr 1; ring
  have hzh_comb : h ^ ((p - 1) / 2) * h ^ (1 - p) * z ^ ((1 - p) / 2) = x ^ ((1 - p) / 2) := by
    dsimp only [z]
    rw [Real.div_rpow hx.le hh.le, ← Real.rpow_add hh, mul_div_assoc',
      show (p - 1) / 2 + (1 - p) = (1 - p) / 2 by ring,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hh _).ne']
  have hSzp_ne : stirlingRatio z ^ p ≠ 0 := (Real.rpow_pos_of_pos (stirlingRatio_pos hz) _).ne'
  have hSpz_ne : stirlingRatio (p * z) ≠ 0 := (stirlingRatio_pos hpz).ne'
  have hexp_ne : Real.exp (-(p * z)) ≠ 0 := (Real.exp_pos _).ne'
  have h2pi_ne : (2 * Real.pi) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos h2pi_pos _).ne'
  have hz_ne : z ^ (p * z + p / 2) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
  calc h ^ ((p - 1) / 2) *
        (p ^ (-(p * z + 1)) * h ^ (1 - p) *
          ((2 * Real.pi) ^ (1 / 2 : ℝ) * Real.exp (-(p * z)) *
            (p ^ (p * z + 1 / 2) * z ^ (p * z + 1 / 2)) / stirlingRatio (p * z)) /
          ((2 * Real.pi) ^ (p / 2) * Real.exp (-(p * z)) * z ^ (p * z + p / 2) /
            stirlingRatio z ^ p))
      = (p ^ (-(p * z + 1)) * p ^ (p * z + 1 / 2)) *
          ((2 * Real.pi) ^ (1 / 2 : ℝ) / (2 * Real.pi) ^ (p / 2)) *
          (h ^ ((p - 1) / 2) * h ^ (1 - p) * (z ^ (p * z + 1 / 2) / z ^ (p * z + p / 2))) *
          (stirlingRatio z ^ p / stirlingRatio (p * z)) := by field_simp
    _ = p ^ (-(1 / 2 : ℝ)) * ((2 * Real.pi) ^ ((1 - p) / 2) * x ^ ((1 - p) / 2)) *
          (stirlingRatio z ^ p / stirlingRatio (p * z)) := by
            rw [hp_comb, h2pi_comb, hz_comb, hzh_comb]; ring

/-- **Interior $L^p$ normalization asymptotics**: for $p > 0$ and $x > 0$,
$\lim_{h \to 0^+} h^{(p - 1)/2} B(p, x, h) = p^{-1 / 2} (2\pi x)^{(1 - p) / 2}$. -/
theorem tendsto_rpow_mul_gammaKernelPowerNorm {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Tendsto (fun h ↦ h ^ ((p - 1) / 2) * gammaKernelPowerNorm p x h) (𝓝[>] 0)
      (𝓝 (p ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * x) ^ ((1 - p) / 2))) := by
  have hdiv : Tendsto (fun h : ℝ ↦ x / h) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero
  have hpdiv : Tendsto (fun h : ℝ ↦ p * x / h) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (mul_pos hp hx) tendsto_inv_nhdsGT_zero
  have hS1 : Tendsto (fun h : ℝ ↦ stirlingRatio (x / h) ^ p) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      ((Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp
        (tendsto_stirlingRatio_atTop.comp hdiv))
  have hS2 : Tendsto (fun h : ℝ ↦ stirlingRatio (p * x / h)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_stirlingRatio_atTop.comp hpdiv
  have hrat : Tendsto (fun h : ℝ ↦ stirlingRatio (x / h) ^ p / stirlingRatio (p * x / h))
      (𝓝[>] 0) (𝓝 1) := by
    have hdiv' := hS1.div hS2 one_ne_zero
    rw [div_one] at hdiv'
    exact hdiv'
  have hlim : Tendsto
      (fun h : ℝ ↦ p ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * x) ^ ((1 - p) / 2) *
        (stirlingRatio (x / h) ^ p / stirlingRatio (p * x / h)))
      (𝓝[>] 0) (𝓝 (p ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * x) ^ ((1 - p) / 2))) := by
    simpa only [mul_one] using hrat.const_mul _
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (rpow_mul_gammaKernelPowerNorm_eq_stirlingRatio hp hx hh).symm

/-- Sequential interior $L^p$ normalization asymptotics along any positive bandwidth family
converging to $0^+$. -/
theorem tendsto_rpow_mul_gammaKernelPowerNorm_of_tendsto {ι : Type*} {l : Filter ι} {h : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] 0)) {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Tendsto (fun n ↦ h n ^ ((p - 1) / 2) * gammaKernelPowerNorm p x (h n)) l
      (𝓝 (p ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * x) ^ ((1 - p) / 2))) :=
  (tendsto_rpow_mul_gammaKernelPowerNorm hp hx).comp hh

/-- Interior $L^2$ normalization asymptotics:
$\lim_{h \to 0^+} \sqrt{h}\,B(2, x, h) = (2 \sqrt{\pi x})^{-1}$ for $x > 0$. -/
theorem tendsto_sqrt_mul_gammaKernelPowerNorm_two {x : ℝ} (hx : 0 < x) :
    Tendsto (fun h ↦ Real.sqrt h * gammaKernelPowerNorm 2 x h) (𝓝[>] 0)
      (𝓝 (1 / (2 * Real.sqrt (Real.pi * x)))) := by
  have hlim := tendsto_rpow_mul_gammaKernelPowerNorm (p := (2 : ℝ)) (by norm_num) hx
  have hconst : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * x) ^ ((1 - (2 : ℝ)) / 2) =
      1 / (2 * Real.sqrt (Real.pi * x)) := by
    rw [show (1 - (2 : ℝ)) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show 2 * Real.pi * x = 2 * (Real.pi * x) by ring,
      Real.sqrt_mul zero_le_two, ← mul_inv, ← mul_assoc, Real.mul_self_sqrt zero_le_two, one_div]
  rw [hconst] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [Real.sqrt_eq_rpow]; norm_num

/-- Sequential interior $L^2$ normalization asymptotics along any positive bandwidth family
converging to $0^+$. -/
theorem tendsto_sqrt_mul_gammaKernelPowerNorm_two_of_tendsto {ι : Type*} {l : Filter ι}
    {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ Real.sqrt (h n) * gammaKernelPowerNorm 2 x (h n)) l
      (𝓝 (1 / (2 * Real.sqrt (Real.pi * x)))) :=
  (tendsto_sqrt_mul_gammaKernelPowerNorm_two hx).comp hh

/-! ### Mode supremum bound and uniform $C / \sqrt{x h}$ envelope -/

/-- Exact evaluation of Chen's Gamma kernel at its mode $y = x > 0$ via `stirlingRatio`:
$K(x, h, x) = S(x / h) / \sqrt{2 \pi x h}$. -/
theorem gammaKernel_self_eq_stirlingRatio_div_sqrt {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    gammaKernel x h x = stirlingRatio (x / h) / Real.sqrt (2 * Real.pi * x * h) := by
  have hz : 0 < x / h := div_pos hx hh
  rw [gammaKernel_eq_formula hx.le hh hx, stirlingRatio_apply, ite_eq_left hz]
  have h1 : x ^ (x / h) / h ^ (x / h + 1) = (x / h) ^ (x / h) / h := by
    rw [Real.div_rpow hx.le hh.le, Real.rpow_add hh, Real.rpow_one]
    have h1ne : h ^ (x / h) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    field_simp [hh.ne']
  have h2 : (x / h) ^ (x / h + 1 / 2) = (x / h) ^ (x / h) * Real.sqrt (x / h) := by
    rw [Real.rpow_add hz, Real.sqrt_eq_rpow]
  have h3 : Real.sqrt (2 * Real.pi * x * h) =
      h * (Real.sqrt (2 * Real.pi) * Real.sqrt (x / h)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have h4 : h * Real.sqrt (2 * Real.pi * (x / h)) =
        Real.sqrt (h ^ 2) * Real.sqrt (2 * Real.pi * (x / h)) := by rw [Real.sqrt_sq hh.le]
    rw [h4, ← Real.sqrt_mul (sq_nonneg h)]
    congr 1; field_simp [hh.ne']
  rw [h2, h3]
  have hG_ne : Real.Gamma (x / h + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsq1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : Real.sqrt (x / h) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  calc x ^ (x / h) * Real.exp (-(x / h)) / (h ^ (x / h + 1) * Real.Gamma (x / h + 1))
      = (x ^ (x / h) / h ^ (x / h + 1)) * Real.exp (-(x / h)) / Real.Gamma (x / h + 1) := by ring
    _ = ((x / h) ^ (x / h) / h) * Real.exp (-(x / h)) / Real.Gamma (x / h + 1) := by rw [h1]
    _ = Real.sqrt (2 * Real.pi) * Real.exp (-(x / h)) *
          ((x / h) ^ (x / h) * Real.sqrt (x / h)) / Real.Gamma (x / h + 1) /
          (h * (Real.sqrt (2 * Real.pi) * Real.sqrt (x / h))) := by field_simp [hh.ne']

/-- Exact relative profile of Chen's Gamma kernel around its mode $y = x > 0$:
$K(x, h, y) = K(x, h, x) \exp\bigl((x / h)(1 - y / x + \log(y / x))\bigr)$ for $y > 0$. -/
theorem gammaKernel_eq_self_mul_exp {x h y : ℝ} (hx : 0 < x) (hh : 0 < h) (hy : 0 < y) :
    gammaKernel x h y =
      gammaKernel x h x * Real.exp (x / h * (1 - y / x + Real.log (y / x))) := by
  rw [gammaKernel_eq_formula hx.le hh hy, gammaKernel_eq_formula hx.le hh hx]
  have hrel : Real.exp (x / h * (1 - y / x + Real.log (y / x))) =
      Real.exp (x / h - y / h) * (y / x) ^ (x / h) := by
    rw [mul_add, Real.exp_add, Real.rpow_def_of_pos (div_pos hy hx),
      show x / h * (1 - y / x) = x / h - y / h by field_simp [hx.ne', hh.ne'],
      mul_comm (x / h) (Real.log _)]
  rw [hrel, Real.div_rpow hy.le hx.le]
  have hexp : Real.exp (-(x / h)) * Real.exp (x / h - y / h) = Real.exp (-(y / h)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hxpow : x ^ (x / h) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  calc y ^ (x / h) * Real.exp (-(y / h)) / (h ^ (x / h + 1) * Real.Gamma (x / h + 1))
      = y ^ (x / h) * (Real.exp (-(x / h)) * Real.exp (x / h - y / h)) /
          (h ^ (x / h + 1) * Real.Gamma (x / h + 1)) := by rw [hexp]
    _ = x ^ (x / h) * Real.exp (-(x / h)) / (h ^ (x / h + 1) * Real.Gamma (x / h + 1)) *
          (Real.exp (x / h - y / h) * (y ^ (x / h) / x ^ (x / h))) := by field_simp

/-- **Mode supremum bound**: for $x > 0$ and $h > 0$, Chen's Gamma kernel attains its maximum
at $y = x$, i.e., $K(x, h, y) \le K(x, h, x)$ for every $y \in \mathbb{R}$. -/
theorem gammaKernel_le_mode {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (y : ℝ) :
    gammaKernel x h y ≤ gammaKernel x h x := by
  rcases le_or_gt y 0 with hy | hy
  · rw [gammaKernel_of_nonpos hy]; exact gammaKernel_nonneg x h x
  · rw [gammaKernel_eq_self_mul_exp hx hh hy]
    have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have hexp : Real.exp (x / h * (1 - y / x + Real.log (y / x))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (div_pos hx hh).le (by linarith))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (gammaKernel_nonneg x h x)

/-- **Uniform interior kernel envelope**: for any $x_0 > 0$ and $h_0 > 0$, there exists $C > 0$
such that $K(x, h, y) \le C / \sqrt{x h}$ for all $x \ge x_0$, $h \in (0, h_0]$, and
$y \in \mathbb{R}$. -/
theorem exists_pos_gammaKernel_le_div_sqrt {x₀ h₀ : ℝ} (hx₀ : 0 < x₀) (hh₀ : 0 < h₀) :
    ∃ C > 0, ∀ {x h : ℝ}, x₀ ≤ x → 0 < h → h ≤ h₀ → ∀ y : ℝ,
      gammaKernel x h y ≤ C / Real.sqrt (x * h) := by
  refine ⟨Real.exp (2 * h₀ / x₀) / Real.sqrt (2 * Real.pi), by positivity, ?_⟩
  intro x h hxx₀ hh hhh₀ y
  have hx : 0 < x := hx₀.trans_le hxx₀
  have hbound : 2 / (x / h) ≤ 2 * h₀ / x₀ := by
    rw [div_div_eq_mul_div]
    exact div_le_div₀ (by positivity) (by linarith) hx₀ hxx₀
  have hS : stirlingRatio (x / h) ≤ Real.exp (2 * h₀ / x₀) :=
    (exp_neg_two_div_le_stirlingRatio_le (div_pos hx hh)).2.trans (Real.exp_le_exp.mpr hbound)
  calc gammaKernel x h y
      ≤ gammaKernel x h x := gammaKernel_le_mode hx hh y
    _ = stirlingRatio (x / h) / Real.sqrt (2 * Real.pi * x * h) :=
          gammaKernel_self_eq_stirlingRatio_div_sqrt hx hh
    _ = stirlingRatio (x / h) / Real.sqrt (2 * Real.pi) / Real.sqrt (x * h) := by
          rw [show 2 * Real.pi * x * h = (2 * Real.pi) * (x * h) by ring,
            Real.sqrt_mul (by positivity), div_div]
    _ ≤ Real.exp (2 * h₀ / x₀) / Real.sqrt (2 * Real.pi) / Real.sqrt (x * h) := by gcongr

/-! ### Concrete regime witnesses -/

/-- Boundary exponential evaluation witness: $K(0, 1, 1) = e^{-1}$. -/
theorem gammaKernel_zero_one_one : gammaKernel 0 1 1 = Real.exp (-1) := by
  rw [gammaKernel_zero_left one_pos one_pos, inv_one, one_mul, div_one]

/-- Interior mode evaluation witness: $K(1, 1, 1) = e^{-1}$. -/
theorem gammaKernel_one_one_one : gammaKernel 1 1 1 = Real.exp (-1) := by
  rw [gammaKernel_eq_formula zero_le_one one_pos one_pos]; norm_num

/-- Boundary $L^2$ normalization witness: $B(2, 0, 1) = 1 / 2$. -/
theorem gammaKernelPowerNorm_two_zero_one : gammaKernelPowerNorm 2 0 1 = 1 / 2 := by
  simpa only [Real.one_rpow, one_mul] using
    rpow_mul_gammaKernelPowerNorm_zero (p := (2 : ℝ)) (h := (1 : ℝ)) (by norm_num) one_pos

/-- Interior $L^2$ normalization witness: $B(2, 1, 1) = 1 / 4$. -/
theorem gammaKernelPowerNorm_two_one_one : gammaKernelPowerNorm 2 1 1 = 1 / 4 := by
  rw [gammaKernelPowerNorm_apply, ite_eq_left ⟨by norm_num, zero_le_one, one_pos⟩]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [show (2 : ℝ) * 1 / 1 + 1 = 3 by norm_num, show (1 : ℝ) / 1 + 1 = 2 by norm_num,
    hG3, Real.Gamma_two, Real.one_rpow, Real.one_rpow, mul_one, div_one,
    Real.rpow_neg zero_le_two]
  norm_num

/-- Out-of-domain vanishing witness for `gammaKernelPowerNorm` at $p = 0$. -/
theorem gammaKernelPowerNorm_zero_left (x h : ℝ) : gammaKernelPowerNorm 0 x h = 0 := by
  simp

end ProbabilityTheory

end
