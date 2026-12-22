module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Second-Derivative Covariance Kernel for Bifractional Brownian Motion: $L^2$ Domination and FTC

For Hurst parameter `H ∈ (0, 1)` and bifractional index `K ∈ (0, 1]` satisfying `1 / 2 < H * K`,
the covariance function of bifractional Brownian motion
$$R^{H, K}(s, t) = 2^{-K} \bigl((s^{2 H} + t^{2 H})^K - |t - s|^{2 H K}\bigr)$$
admits the exact mixed-partial integral representation
$$R^{H, K}(s, t) = \int_0^s \int_0^t \mathcal{K}_{H, K}(u, v)\,du\,dv$$
against the second-derivative kernel
$$\mathcal{K}_{H, K}(u, v) = \alpha_{H, K} (u^{2 H} + v^{2 H})^{K - 2} (u v)^{2 H - 1}
  + \beta_{H, K} |u - v|^{2 H K - 2}$$
off the axes and diagonal (`0 < u`, `0 < v`, `u ≠ v`), where
$\alpha_{H, K} = 2^{-K + 2} H^2 K (K - 1)$ and $\beta_{H, K} = 2^{-K + 1} H K (2 H K - 1)$.

This module provides:

1. **Kernel definition and structural identities**: `ProbabilityTheory.bifbmKernelAlpha`,
   `ProbabilityTheory.bifbmKernelBeta`, `ProbabilityTheory.bifbmSecondDerivKernel`, symmetry,
   positive-homogeneity scaling `bifbmSecondDerivKernel_mul`, and Borel measurability.
2. **$L^2((0, T])$ domination and bilinear norm bounds**: exact interval bounds for
   `∫ v in 0..T, |u - v| ^ r`, AM-GM domination of the regular term by
   `2 ^ (K - 2) * (u * v) ^ (H * K - 1)`, product integrability for `f, g ∈ L²((0, T])`, and the
   explicit bilinear norm bound `ProbabilityTheory.bifbmKernelNormBound`.
3. **Fundamental Theorem of Calculus rectangle identity**:
   `ProbabilityTheory.integral_Ioc_prod_bifbmSecondDerivKernel`, recovering
   `2 ^ (-K) * ((s ^ (2 * H) + t ^ (2 * H)) ^ K - |t - s| ^ (2 * H * K))` for all `0 ≤ s, t`.

## Main declarations

* `ProbabilityTheory.bifbmKernelAlpha`, `ProbabilityTheory.bifbmKernelBeta`,
  `ProbabilityTheory.bifbmSecondDerivKernel`, `ProbabilityTheory.bifbmSecondDerivKernel_symm`,
  `ProbabilityTheory.bifbmSecondDerivKernel_mul`,
  `ProbabilityTheory.measurable_bifbmSecondDerivKernel`.
* `ProbabilityTheory.integrableOn_rpow_sub_abs`,
  `ProbabilityTheory.intervalIntegral_abs_sub_rpow_le`,
  `ProbabilityTheory.bifbmKernelNormBound`,
  `ProbabilityTheory.integrable_mul_bifbmSecondDerivKernel`,
  `ProbabilityTheory.abs_integral_Ioc_prod_mul_bifbmSecondDerivKernel_le`.
* `ProbabilityTheory.integral_Ioc_prod_bifbmSecondDerivKernel`.

## References

* C. Houdré and J. Villa, *An example of infinite dimensional quasi-helix*, Stochastic Models
  (Contemp. Math. **336**, Amer. Math. Soc., 2003), 195–201.
* F. Russo and C. A. Tudor, *On bifractional Brownian motion*, Stochastic Process. Appl. **116**
  (2006), no. 5, 830–856.
* B. L. S. Prakasa Rao, *Nonparametric estimation of linear multiplier for processes driven by a
  bifractional Brownian motion*, arXiv:2406.07889 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace ProbabilityTheory

/-! ### 1. Kernel coefficients, definition, symmetry, scaling, and measurability -/

section KernelDef

/-- Regular-term coefficient `2 ^ (-K + 2) * H ^ 2 * K * (K - 1)` of the second-derivative
covariance kernel of bifractional Brownian motion. -/
def bifbmKernelAlpha (H K : ℝ) : ℝ :=
  2 ^ (-K + 2) * H ^ 2 * K * (K - 1)

theorem bifbmKernelAlpha_def (H K : ℝ) :
    bifbmKernelAlpha H K = 2 ^ (-K + 2) * H ^ 2 * K * (K - 1) :=
  rfl

/-- Singular-term coefficient `2 ^ (-K + 1) * H * K * (2 * H * K - 1)` of the second-derivative
covariance kernel of bifractional Brownian motion. -/
def bifbmKernelBeta (H K : ℝ) : ℝ :=
  2 ^ (-K + 1) * H * K * (2 * H * K - 1)

theorem bifbmKernelBeta_def (H K : ℝ) :
    bifbmKernelBeta H K = 2 ^ (-K + 1) * H * K * (2 * H * K - 1) :=
  rfl

/-- For `0 < K ≤ 1`, the regular-term coefficient `bifbmKernelAlpha H K` is nonpositive. -/
theorem bifbmKernelAlpha_nonpos {H K : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1) :
    bifbmKernelAlpha H K ≤ 0 := by
  rw [bifbmKernelAlpha_def]
  have h1 : 0 ≤ 2 ^ (-K + 2) * H ^ 2 * K := by positivity
  have h2 : K - 1 ≤ 0 := sub_nonpos.mpr hK1
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

/-- For `0 < H`, `0 < K`, and `1 / 2 < H * K`, the singular-term coefficient
`bifbmKernelBeta H K` is strictly positive. -/
theorem bifbmKernelBeta_pos {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (hHK : 1 / 2 < H * K) :
    0 < bifbmKernelBeta H K := by
  rw [bifbmKernelBeta_def]
  have h1 : 0 < 2 ^ (-K + 1) * H * K := by positivity
  have h2 : 0 < 2 * H * K - 1 := by linarith
  exact mul_pos h1 h2

/-- Second-derivative covariance kernel of bifractional Brownian motion with parameters `(H, K)`,
extended by `0` on the axes `u ≤ 0`, `v ≤ 0` and on the diagonal `u = v`. -/
def bifbmSecondDerivKernel (H K u v : ℝ) : ℝ :=
  if u ≤ 0 ∨ v ≤ 0 ∨ u = v then 0
  else bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) +
    bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2)

theorem bifbmSecondDerivKernel_def (H K u v : ℝ) :
    bifbmSecondDerivKernel H K u v =
      if u ≤ 0 ∨ v ≤ 0 ∨ u = v then 0
      else bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) +
        bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2) :=
  rfl

theorem bifbmSecondDerivKernel_apply (H K u v : ℝ) :
    bifbmSecondDerivKernel H K u v =
      if u ≤ 0 ∨ v ≤ 0 ∨ u = v then 0
      else bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) +
        bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2) :=
  rfl

@[simp, grind =]
theorem bifbmSecondDerivKernel_self (H K u : ℝ) :
    bifbmSecondDerivKernel H K u u = 0 := by
  simp [bifbmSecondDerivKernel_def]

@[simp]
theorem bifbmSecondDerivKernel_of_nonpos_left {H K u : ℝ} (hu : u ≤ 0) (v : ℝ) :
    bifbmSecondDerivKernel H K u v = 0 := by
  simp [bifbmSecondDerivKernel_def, hu]

@[simp]
theorem bifbmSecondDerivKernel_of_nonpos_right {H K v : ℝ} (u : ℝ) (hv : v ≤ 0) :
    bifbmSecondDerivKernel H K u v = 0 := by
  simp [bifbmSecondDerivKernel_def, hv]

/-- Evaluation of `bifbmSecondDerivKernel` on the strictly positive off-diagonal locus. -/
theorem bifbmSecondDerivKernel_of_pos {H K u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    bifbmSecondDerivKernel H K u v =
      bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) +
        bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2) := by
  rw [bifbmSecondDerivKernel_def]
  split_ifs with h
  · exfalso
    rcases h with h | h | h
    · exact hu.not_ge h
    · exact hv.not_ge h
    · exact huv h
  · rfl

/-- Symmetry of the second-derivative bifractional kernel in its time arguments. -/
theorem bifbmSecondDerivKernel_symm (H K u v : ℝ) :
    bifbmSecondDerivKernel H K u v = bifbmSecondDerivKernel H K v u := by
  rw [bifbmSecondDerivKernel_def, bifbmSecondDerivKernel_def]
  have hcond : (u ≤ 0 ∨ v ≤ 0 ∨ u = v) ↔ (v ≤ 0 ∨ u ≤ 0 ∨ v = u) := by
    tauto
  simp only [hcond]
  split_ifs with h
  · rfl
  · rw [add_comm (u ^ (2 * H)) (v ^ (2 * H)), mul_comm u v, abs_sub_comm u v]

/-- Positive homogeneity of the second-derivative bifractional kernel of degree `2 * H * K - 2`. -/
theorem bifbmSecondDerivKernel_mul {H K c : ℝ} (hc : 0 < c) (u v : ℝ) :
    bifbmSecondDerivKernel H K (c * u) (c * v) =
      c ^ (2 * H * K - 2) * bifbmSecondDerivKernel H K u v := by
  by_cases h : u ≤ 0 ∨ v ≤ 0 ∨ u = v
  · rcases h with hu | hv | rfl
    · rw [bifbmSecondDerivKernel_of_nonpos_left hu,
        bifbmSecondDerivKernel_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hc.le hu), mul_zero]
    · rw [bifbmSecondDerivKernel_of_nonpos_right _ hv,
        bifbmSecondDerivKernel_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos hc.le hv),
        mul_zero]
    · simp only [bifbmSecondDerivKernel_self, mul_zero]
  · push Not at h
    rcases h with ⟨hu, hv, huv⟩
    have hcu : 0 < c * u := mul_pos hc hu
    have hcv : 0 < c * v := mul_pos hc hv
    have hcuv : c * u ≠ c * v := fun heq ↦ huv (mul_left_cancel₀ hc.ne' heq)
    rw [bifbmSecondDerivKernel_of_pos hcu hcv hcuv, bifbmSecondDerivKernel_of_pos hu hv huv]
    have hpow1 : ((c * u) ^ (2 * H) + (c * v) ^ (2 * H)) ^ (K - 2) =
        c ^ (2 * H * (K - 2)) * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) := by
      rw [Real.mul_rpow hc.le hu.le, Real.mul_rpow hc.le hv.le, ← mul_add,
        Real.mul_rpow (Real.rpow_nonneg hc.le _) (by positivity),
        ← Real.rpow_mul hc.le]
    have hpow2 : ((c * u) * (c * v)) ^ (2 * H - 1) =
        c ^ (2 * (2 * H - 1)) * (u * v) ^ (2 * H - 1) := by
      rw [show (c * u) * (c * v) = c ^ 2 * (u * v) by ring,
        Real.mul_rpow (sq_nonneg c) (mul_pos hu hv).le, ← Real.rpow_natCast c 2,
        ← Real.rpow_mul hc.le]
      simp
    have hpow3 : |c * u - c * v| ^ (2 * H * K - 2) =
        c ^ (2 * H * K - 2) * |u - v| ^ (2 * H * K - 2) := by
      rw [← mul_sub, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
    have hcomb : c ^ (2 * H * (K - 2)) * c ^ (2 * (2 * H - 1)) = c ^ (2 * H * K - 2) := by
      rw [← Real.rpow_add hc]
      congr 1; ring
    rw [hpow1, hpow2, hpow3]
    calc bifbmKernelAlpha H K *
            (c ^ (2 * H * (K - 2)) * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2)) *
            (c ^ (2 * (2 * H - 1)) * (u * v) ^ (2 * H - 1)) +
          bifbmKernelBeta H K * (c ^ (2 * H * K - 2) * |u - v| ^ (2 * H * K - 2))
        = (c ^ (2 * H * (K - 2)) * c ^ (2 * (2 * H - 1))) *
            (bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) *
              (u * v) ^ (2 * H - 1)) +
          c ^ (2 * H * K - 2) * (bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2)) := by ring
      _ = c ^ (2 * H * K - 2) *
            (bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) *
              (u * v) ^ (2 * H - 1) +
              bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2)) := by
          rw [hcomb]; ring

private lemma measurableSet_bifbmDegenerate :
    MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0 ∨ p.1 = p.2} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0} :=
    measurableSet_le measurable_fst (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ))
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 0} :=
    measurableSet_le measurable_snd (measurable_const : Measurable fun _ : ℝ × ℝ ↦ (0 : ℝ))
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  exact h1.union (h2.union h3)

/-- Joint Borel measurability of `(u, v) ↦ bifbmSecondDerivKernel H K u v` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_bifbmSecondDerivKernel (H K : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ bifbmSecondDerivKernel H K p.1 p.2) := by
  unfold bifbmSecondDerivKernel
  exact Measurable.ite measurableSet_bifbmDegenerate measurable_const (by fun_prop)

/-- Joint `AEStronglyMeasurable` property of `bifbmSecondDerivKernel H K` under any measure on
`ℝ × ℝ`. -/
theorem aestronglyMeasurable_bifbmSecondDerivKernel (H K : ℝ) (μ : Measure (ℝ × ℝ)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ bifbmSecondDerivKernel H K p.1 p.2) μ :=
  (measurable_bifbmSecondDerivKernel H K).aestronglyMeasurable

/-- Section measurability in the second variable of `bifbmSecondDerivKernel H K u`. -/
@[fun_prop]
theorem measurable_bifbmSecondDerivKernel_right (H K u : ℝ) :
    Measurable (fun v : ℝ ↦ bifbmSecondDerivKernel H K u v) :=
  (measurable_bifbmSecondDerivKernel H K).comp measurable_prodMk_left

end KernelDef

/-! ### 2. $L^2((0, T])$ domination and bilinear norm bounds -/

section L2Domination

private lemma intervalIntegrable_abs_sub_rpow {r : ℝ} (hr : -1 < r) (u a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ |u - v| ^ r) volume a b := by
  have hi1 : IntervalIntegrable (fun v : ℝ ↦ (u - v) ^ r) volume a b := by
    simpa using
      (intervalIntegral.intervalIntegrable_rpow' hr (a := u - a) (b := u - b)).comp_sub_left u
  have hi2 : IntervalIntegrable (fun v : ℝ ↦ (v - u) ^ r) volume a b := by
    simpa using
      (intervalIntegral.intervalIntegrable_rpow' hr (a := a - u) (b := b - u)).comp_sub_right u
  have hm : Measurable (fun v : ℝ ↦ |u - v| ^ r) := by fun_prop
  have hi_sum : IntervalIntegrable (fun v : ℝ ↦ ‖(u - v) ^ r‖ + ‖(v - u) ^ r‖) volume a b :=
    hi1.norm.add hi2.norm
  refine hi_sum.mono_fun hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_or_gt v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hvu) _)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [abs_of_neg (sub_neg.mpr huv), neg_sub,
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr huv).le _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- Integrability of `v ↦ |u - v| ^ r` on `Ioc a b` whenever `-1 < r`. -/
theorem integrableOn_rpow_sub_abs {r : ℝ} (hr : -1 < r) (u a b : ℝ) :
    IntegrableOn (fun v : ℝ ↦ |u - v| ^ r) (Ioc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_abs_sub_rpow hr u a b)
  · rw [Ioc_eq_empty hba.not_gt]
    exact integrableOn_empty

private lemma intervalIntegral_abs_sub_rpow_eq {r u a b : ℝ} (hr : -1 < r)
    (hau : a ≤ u) (hub : u ≤ b) :
    ∫ v in a..b, |u - v| ^ r = ((u - a) ^ (r + 1) + (b - u) ^ (r + 1)) / (r + 1) := by
  have hi := intervalIntegrable_abs_sub_rpow hr u
  have h1 : ∫ v in a..u, |u - v| ^ r = (u - a) ^ (r + 1) / (r + 1) := by
    have hcongr : ∫ v in a..u, |u - v| ^ r = ∫ v in a..u, (u - v) ^ r := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hau]
      exact Filter.Eventually.of_forall fun v hv ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hv.2)]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ r) u,
      integral_rpow (Or.inl hr), sub_self, Real.zero_rpow (by linarith), sub_zero]
  have h2 : ∫ v in u..b, |u - v| ^ r = (b - u) ^ (r + 1) / (r + 1) := by
    have hcongr : ∫ v in u..b, |u - v| ^ r = ∫ v in u..b, (v - u) ^ r := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hub]
      exact Filter.Eventually.of_forall fun v hv ↦ by
        rw [abs_of_neg (sub_neg.mpr hv.1), neg_sub]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ r) u,
      integral_rpow (Or.inl hr), sub_self, Real.zero_rpow (by linarith), sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a u) (hi u b), h1, h2, add_div]

/-- Uniform bound for the singular kernel integral: for `-1 < r` and `0 ≤ u ≤ T`,
`∫ v in (0 : ℝ)..T, |u - v| ^ r ≤ 2 * T ^ (r + 1) / (r + 1)`. -/
theorem intervalIntegral_abs_sub_rpow_le {r u T : ℝ} (hr : -1 < r) (hu : u ∈ Icc 0 T) :
    ∫ v in (0 : ℝ)..T, |u - v| ^ r ≤ 2 * T ^ (r + 1) / (r + 1) := by
  have hr1 : 0 < r + 1 := by linarith
  rw [intervalIntegral_abs_sub_rpow_eq hr hu.1 hu.2, sub_zero]
  have h1 : u ^ (r + 1) ≤ T ^ (r + 1) := Real.rpow_le_rpow hu.1 hu.2 hr1.le
  have h2 : (T - u) ^ (r + 1) ≤ T ^ (r + 1) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hu.2) (sub_le_self T hu.1) hr1.le
  have hnum : u ^ (r + 1) + (T - u) ^ (r + 1) ≤ 2 * T ^ (r + 1) := by linarith
  exact div_le_div_of_nonneg_right hnum hr1.le

private lemma rpow_add_rpow_mul_le {H K u v : ℝ} (hK1 : K ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) ≤
      2 ^ (K - 2) * (u * v) ^ (H * K - 1) := by
  have huH : 0 < u ^ (2 * H) := Real.rpow_pos_of_pos hu _
  have hvH : 0 < v ^ (2 * H) := Real.rpow_pos_of_pos hv _
  have h2uv : 2 * (u * v) ^ H ≤ u ^ (2 * H) + v ^ (2 * H) := by
    have hsq : 0 ≤ (u ^ H - v ^ H) ^ 2 := sq_nonneg _
    have h1 : 2 * (u ^ H * v ^ H) ≤ (u ^ H) ^ 2 + (v ^ H) ^ 2 := by nlinarith
    have hpow_u : (u ^ H) ^ 2 = u ^ (2 * H) := by
      rw [← Real.rpow_natCast (u ^ H) 2, ← Real.rpow_mul hu.le]
      congr 1; ring
    have hpow_v : (v ^ H) ^ 2 = v ^ (2 * H) := by
      rw [← Real.rpow_natCast (v ^ H) 2, ← Real.rpow_mul hv.le]
      congr 1; ring
    rw [← hpow_u, ← hpow_v, Real.mul_rpow hu.le hv.le]
    exact h1
  have hK2 : K - 2 ≤ 0 := by linarith
  have hpow : (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) ≤ (2 * (u * v) ^ H) ^ (K - 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h2uv hK2
  have huv : 0 < u * v := mul_pos hu hv
  have hsplit : (2 * (u * v) ^ H) ^ (K - 2) = 2 ^ (K - 2) * (u * v) ^ (H * (K - 2)) := by
    rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg huv.le _), ← Real.rpow_mul huv.le]
  calc (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1)
      ≤ (2 * (u * v) ^ H) ^ (K - 2) * (u * v) ^ (2 * H - 1) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg huv.le _)
    _ = 2 ^ (K - 2) * ((u * v) ^ (H * (K - 2)) * (u * v) ^ (2 * H - 1)) := by
        rw [hsplit]; ring
    _ = 2 ^ (K - 2) * (u * v) ^ (H * K - 1) := by
        rw [← Real.rpow_add huv]
        congr 2
        ring

/-- For `1 / 2 < α` and `0 ≤ T`, the power weight `u ↦ u ^ (α - 1)` belongs to
`L²(volume.restrict (Ioc 0 T))` with explicit `L²` integral `T ^ (2 * α - 1) / (2 * α - 1)`. -/
theorem memLp_rpow_sub_one_Ioc {α T : ℝ} (hα : 1 / 2 < α) (hT : 0 ≤ T) :
    MemLp (fun u : ℝ ↦ u ^ (α - 1)) 2 (volume.restrict (Ioc 0 T)) ∧
      ∫ u in Ioc 0 T, (u ^ (α - 1)) ^ 2 = T ^ (2 * α - 1) / (2 * α - 1) := by
  have hr : -1 < 2 * α - 2 := by linarith
  have hne : 2 * α - 1 ≠ 0 := by linarith
  have hint_sq : IntegrableOn (fun u : ℝ ↦ (u ^ (α - 1)) ^ 2) (Ioc 0 T) := by
    have hpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * α - 2)) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' hr
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hpow
    refine hpow.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    rw [← Real.rpow_natCast (u ^ (α - 1)) 2, ← Real.rpow_mul hu.1.le]
    ring_nf
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 hint_sq, ?_⟩
  rw [← intervalIntegral.integral_of_le hT]
  have hcongr : ∫ u in (0 : ℝ)..T, (u ^ (α - 1)) ^ 2 = ∫ u in (0 : ℝ)..T, u ^ (2 * α - 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT]
    exact Filter.Eventually.of_forall fun u hu ↦ by
      rw [← Real.rpow_natCast (u ^ (α - 1)) 2, ← Real.rpow_mul hu.1.le]
      ring_nf
  rw [hcongr, integral_rpow (Or.inl hr), show (2 * α - 2 + 1 : ℝ) = 2 * α - 1 by ring,
    Real.zero_rpow hne, sub_zero]

/-- Explicit `L²([0, T])` bilinear operator-norm bound for `bifbmSecondDerivKernel`. -/
def bifbmKernelNormBound (H K T : ℝ) : ℝ :=
  (|bifbmKernelAlpha H K| * 2 ^ (K - 2) + 2 * bifbmKernelBeta H K) *
    T ^ (2 * H * K - 1) / (2 * H * K - 1)

theorem bifbmKernelNormBound_def (H K T : ℝ) :
    bifbmKernelNormBound H K T =
      (|bifbmKernelAlpha H K| * 2 ^ (K - 2) + 2 * bifbmKernelBeta H K) *
        T ^ (2 * H * K - 1) / (2 * H * K - 1) :=
  rfl

/-- Nonnegativity of `bifbmKernelNormBound H K T` on the parameter domain. -/
theorem bifbmKernelNormBound_nonneg {H K T : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hHK : 1 / 2 < H * K) (hT : 0 ≤ T) :
    0 ≤ bifbmKernelNormBound H K T := by
  rw [bifbmKernelNormBound_def]
  have hβ := (bifbmKernelBeta_pos hH hK hHK).le
  have hden : 0 < 2 * H * K - 1 := by linarith
  positivity

private def bifbmRegKernel (H K u v : ℝ) : ℝ :=
  if u ≤ 0 ∨ v ≤ 0 ∨ u = v then 0
  else bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1)

private def bifbmSingKernel (H K u v : ℝ) : ℝ :=
  if u ≤ 0 ∨ v ≤ 0 ∨ u = v then 0
  else bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2)

private lemma bifbmSecondDerivKernel_eq_add (H K u v : ℝ) :
    bifbmSecondDerivKernel H K u v = bifbmRegKernel H K u v + bifbmSingKernel H K u v := by
  rw [bifbmSecondDerivKernel_def, bifbmRegKernel, bifbmSingKernel]
  split_ifs <;> ring

private lemma measurable_bifbmRegKernel (H K : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ bifbmRegKernel H K p.1 p.2) := by
  unfold bifbmRegKernel
  exact Measurable.ite measurableSet_bifbmDegenerate measurable_const (by fun_prop)

private lemma measurable_bifbmSingKernel (H K : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ bifbmSingKernel H K p.1 p.2) := by
  unfold bifbmSingKernel
  exact Measurable.ite measurableSet_bifbmDegenerate measurable_const (by fun_prop)

private lemma integrable_mul_bifbmRegKernel_and_bound {H K T : ℝ}
    (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) ∧
      ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T), ‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖ ≤
        |bifbmKernelAlpha H K| * 2 ^ (K - 2) * (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
          (∫ u in Ioc 0 T, f u ^ 2) ^ (1 / 2 : ℝ) *
          (∫ v in Ioc 0 T, g v ^ 2) ^ (1 / 2 : ℝ) := by
  set μT : Measure ℝ := volume.restrict (Ioc 0 T)
  set w : ℝ → ℝ := fun u ↦ u ^ (H * K - 1)
  obtain ⟨hw, hw_int⟩ := memLp_rpow_sub_one_Ioc hHK hT
  have hfw : Integrable (fun u ↦ |f u| * |w u|) μT := hf.abs.integrable_mul hw.abs
  have hgw : Integrable (fun v ↦ |g v| * |w v|) μT := hg.abs.integrable_mul hw.abs
  have hprod_maj : Integrable (fun p : ℝ × ℝ ↦
      (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) * ((|f p.1| * |w p.1|) * (|g p.2| * |w p.2|)))
      (μT.prod μT) := (hfw.mul_prod hgw).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2) (μT.prod μT) :=
    ((hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)).mul
      (measurable_bifbmRegKernel H K).aestronglyMeasurable
  have hdom : ∀ᵐ p ∂(μT.prod μT), ‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖ ≤
      (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) * ((|f p.1| * |w p.1|) * (|g p.2| * |w p.2|)) := by
    refine Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hcond : u ≤ 0 ∨ v ≤ 0 ∨ u = v
    · simp only [bifbmRegKernel, hcond, ↓reduceIte, abs_zero, mul_zero]
      positivity
    · push Not at hcond
      rcases hcond with ⟨hu, hv, huv⟩
      have hreg : |bifbmRegKernel H K u v| ≤
          |bifbmKernelAlpha H K| * 2 ^ (K - 2) * (|w u| * |w v|) := by
        have hnot : ¬(u ≤ 0 ∨ v ≤ 0 ∨ u = v) := by
          rintro (h | h | h)
          · exact hu.not_ge h
          · exact hv.not_ge h
          · exact huv h
        have hker : bifbmRegKernel H K u v =
            bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) *
              (u * v) ^ (2 * H - 1) := by
          dsimp only [bifbmRegKernel]
          rw [ite_eq_right hnot]
        rw [hker, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
          abs_of_nonneg (Real.rpow_nonneg (mul_pos hu hv).le _)]
        have ham := rpow_add_rpow_mul_le (H := H) hK1 hu hv
        have hwu : |w u| = w u := abs_of_nonneg (Real.rpow_nonneg hu.le _)
        have hwv : |w v| = w v := abs_of_nonneg (Real.rpow_nonneg hv.le _)
        rw [hwu, hwv, mul_assoc]
        calc |bifbmKernelAlpha H K| *
              ((u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1))
            ≤ |bifbmKernelAlpha H K| * (2 ^ (K - 2) * (u * v) ^ (H * K - 1)) :=
              mul_le_mul_of_nonneg_left ham (abs_nonneg _)
          _ = |bifbmKernelAlpha H K| * (2 ^ (K - 2) * (w u * w v)) := by
              rw [Real.mul_rpow hu.le hv.le]
          _ = |bifbmKernelAlpha H K| * 2 ^ (K - 2) * (w u * w v) := (mul_assoc _ _ _).symm
      calc |f u| * |g v| * |bifbmRegKernel H K u v|
          ≤ |f u| * |g v| * (|bifbmKernelAlpha H K| * 2 ^ (K - 2) * (|w u| * |w v|)) :=
            mul_le_mul_of_nonneg_left hreg (by positivity)
        _ = (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) * ((|f u| * |w u|) * (|g v| * |w v|)) := by
            ring
  have hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2)
      (μT.prod μT) := hprod_maj.mono' hmeas hdom
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict (Ioc 0 T) (Ioc 0 T)]
  change ∫ p, ‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖ ∂(μT.prod μT) ≤ _
  have h1 : ∫ p, ‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖ ∂(μT.prod μT) ≤
      (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) *
        ((∫ u, |f u| * |w u| ∂μT) * ∫ v, |g v| * |w v| ∂μT) := by
    calc ∫ p, ‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖ ∂(μT.prod μT)
        ≤ ∫ p, (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) *
            ((|f p.1| * |w p.1|) * (|g p.2| * |w p.2|)) ∂(μT.prod μT) :=
          integral_mono_ae hint.norm hprod_maj hdom
      _ = (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) *
            ((∫ u, |f u| * |w u| ∂μT) * ∫ v, |g v| * |w v| ∂μT) := by
          rw [integral_const_mul, integral_prod_mul (μ := μT) (ν := μT)
            (fun u ↦ |f u| * |w u|) (fun v ↦ |g v| * |w v|)]
  have hw_abs : MemLp (fun u ↦ |w u|) (ENNReal.ofReal 2) μT := by
    have hwa := (hw.norm : MemLp (fun u ↦ ‖w u‖) 2 μT)
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hwa
  have hf_cs : ∫ u, |f u| * |w u| ∂μT ≤
      (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ u, w u ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
    have hf_abs : MemLp (fun u ↦ |f u|) (ENNReal.ofReal 2) μT := by
      have hfa := (hf.norm : MemLp (fun u ↦ ‖f u‖) 2 μT)
      simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hfa
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun u ↦ abs_nonneg (f u))
      (Filter.Eventually.of_forall fun u ↦ abs_nonneg (w u)) hf_abs hw_abs
    calc ∫ u, |f u| * |w u| ∂μT
        ≤ (∫ u, |f u| ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) *
            (∫ u, |w u| ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) := by
          simpa using h
      _ = (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ u, w u ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
          congr 2
          · refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
            dsimp only
            rw [Real.rpow_two, sq_abs]
          · refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
            dsimp only
            rw [Real.rpow_two, sq_abs]
  have hg_cs : ∫ v, |g v| * |w v| ∂μT ≤
      (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, w v ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
    have hg_abs : MemLp (fun v ↦ |g v|) (ENNReal.ofReal 2) μT := by
      have hga := (hg.norm : MemLp (fun v ↦ ‖g v‖) 2 μT)
      simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hga
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun v ↦ abs_nonneg (g v))
      (Filter.Eventually.of_forall fun v ↦ abs_nonneg (w v)) hg_abs hw_abs
    calc ∫ v, |g v| * |w v| ∂μT
        ≤ (∫ v, |g v| ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) *
            (∫ v, |w v| ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) := by
          simpa using h
      _ = (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, w v ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
          congr 2
          · refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
            dsimp only
            rw [Real.rpow_two, sq_abs]
          · refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
            dsimp only
            rw [Real.rpow_two, sq_abs]
  have hw_sq_nonneg : 0 ≤ ∫ u, w u ^ 2 ∂μT := integral_nonneg fun _ ↦ sq_nonneg _
  have hw_sqrt : (∫ u, w u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, w v ^ 2 ∂μT) ^ (1 / 2 : ℝ) =
      T ^ (2 * H * K - 1) / (2 * H * K - 1) := by
    rw [← Real.rpow_add' hw_sq_nonneg (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    simpa [w, mul_assoc] using hw_int
  have h2 : (∫ u, |f u| * |w u| ∂μT) * ∫ v, |g v| * |w v| ∂μT ≤
      (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
        (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
    calc (∫ u, |f u| * |w u| ∂μT) * ∫ v, |g v| * |w v| ∂μT
        ≤ ((∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ u, w u ^ 2 ∂μT) ^ (1 / 2 : ℝ)) *
            ((∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, w v ^ 2 ∂μT) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hf_cs hg_cs (integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = ((∫ u, w u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, w v ^ 2 ∂μT) ^ (1 / 2 : ℝ)) *
            (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by ring
      _ = (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
            (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
          rw [hw_sqrt]
  calc ∫ p, ‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖ ∂(μT.prod μT)
      ≤ (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) *
          ((∫ u, |f u| * |w u| ∂μT) * ∫ v, |g v| * |w v| ∂μT) := h1
    _ ≤ (|bifbmKernelAlpha H K| * 2 ^ (K - 2)) *
          ((T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
            (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = |bifbmKernelAlpha H K| * 2 ^ (K - 2) * (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
          (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by ring

private lemma integrable_mul_bifbmSingKernel_and_bound {H K T : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hHK : 1 / 2 < H * K) (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) ∧
      ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T), ‖f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2‖ ≤
        2 * bifbmKernelBeta H K * (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
          (∫ u in Ioc 0 T, f u ^ 2) ^ (1 / 2 : ℝ) *
          (∫ v in Ioc 0 T, g v ^ 2) ^ (1 / 2 : ℝ) := by
  set μT : Measure ℝ := volume.restrict (Ioc 0 T)
  set r : ℝ := 2 * H * K - 2
  have hr : -1 < r := by linarith
  have hβ : 0 < bifbmKernelBeta H K := bifbmKernelBeta_pos hH hK hHK
  set M : ℝ := 2 * T ^ (2 * H * K - 1) / (2 * H * K - 1)
  have hM : 0 ≤ M := by
    have : 0 < 2 * H * K - 1 := by linarith
    positivity
  set k : ℝ → ℝ → ℝ := fun u v ↦ |u - v| ^ r
  have hk_meas : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2) := by
    dsimp only [k]; fun_prop
  have hk_nonneg : ∀ u v, 0 ≤ k u v := fun u v ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hk_int_right : ∀ u, Integrable (fun v ↦ k u v) μT := fun u ↦
    integrableOn_rpow_sub_abs hr u 0 T
  have hk_bound_right : ∀ u ∈ Ioc 0 T, ∫ v, k u v ∂μT ≤ M := fun u hu ↦ by
    change ∫ v in Ioc 0 T, |u - v| ^ r ≤ _
    rw [← intervalIntegral.integral_of_le hT]
    simpa [M, r, show (2 * H * K - 2) + 1 = 2 * H * K - 1 by ring] using
      intervalIntegral_abs_sub_rpow_le hr (Ioc_subset_Icc_self hu)
  have hk_bound_left : ∀ v ∈ Ioc 0 T, ∫ u, k u v ∂μT ≤ M := fun v hv ↦ by
    have hsym : (fun u ↦ k u v) = (fun u ↦ k v u) := funext fun u ↦ by
      simp [k, abs_sub_comm]
    rw [hsym]
    exact hk_bound_right v hv
  set F : ℝ × ℝ → ℝ := fun p ↦ |f p.1| * Real.sqrt (k p.1 p.2)
  set G : ℝ × ℝ → ℝ := fun p ↦ |g p.2| * Real.sqrt (k p.1 p.2)
  have hF_meas : AEStronglyMeasurable F (μT.prod μT) :=
    (hf.abs.aestronglyMeasurable.comp_fst).mul (hk_meas.sqrt).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable G (μT.prod μT) :=
    (hg.abs.aestronglyMeasurable.comp_snd).mul (hk_meas.sqrt).aestronglyMeasurable
  have hf2_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 ^ 2 * k p.1 p.2) (μT.prod μT) :=
    ((hf.aestronglyMeasurable.pow 2).comp_fst).mul hk_meas.aestronglyMeasurable
  have hg2_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 ^ 2 * k p.1 p.2) (μT.prod μT) :=
    ((hg.aestronglyMeasurable.pow 2).comp_snd).mul hk_meas.aestronglyMeasurable
  have hF2_int : Integrable (fun p : ℝ × ℝ ↦ F p ^ 2) (μT.prod μT) := by
    have hF2_eq : (fun p : ℝ × ℝ ↦ F p ^ 2) = fun p : ℝ × ℝ ↦ f p.1 ^ 2 * k p.1 p.2 := by
      ext ⟨u, v⟩
      dsimp only [F]
      rw [mul_pow, sq_abs, Real.sq_sqrt (hk_nonneg u v)]
    rw [hF2_eq, integrable_prod_iff hf2_aesm]
    refine ⟨Filter.Eventually.of_forall fun u ↦ (hk_int_right u).const_mul (f u ^ 2), ?_⟩
    have hf2 : Integrable (fun u ↦ M * f u ^ 2) μT :=
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).const_mul M
    refine hf2.mono' hf2_aesm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm : (fun v ↦ ‖f u ^ 2 * k u v‖) = fun v ↦ f u ^ 2 * k u v := by
      ext v
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hk_nonneg u v))]
    rw [hnorm, integral_const_mul]
    calc f u ^ 2 * ∫ v, k u v ∂μT ≤ f u ^ 2 * M :=
          mul_le_mul_of_nonneg_left (hk_bound_right u hu) (sq_nonneg _)
      _ = M * f u ^ 2 := mul_comm _ _
  have hG2_int : Integrable (fun p : ℝ × ℝ ↦ G p ^ 2) (μT.prod μT) := by
    have hG2_eq : (fun p : ℝ × ℝ ↦ G p ^ 2) = fun p : ℝ × ℝ ↦ g p.2 ^ 2 * k p.1 p.2 := by
      ext ⟨u, v⟩
      dsimp only [G]
      rw [mul_pow, sq_abs, Real.sq_sqrt (hk_nonneg u v)]
    rw [hG2_eq, integrable_prod_iff' hg2_aesm]
    refine ⟨Filter.Eventually.of_forall fun v ↦ ?_, ?_⟩
    · have hsym : (fun u ↦ g v ^ 2 * k u v) = fun u ↦ g v ^ 2 * k v u := funext fun u ↦ by
        simp [k, abs_sub_comm]
      rw [hsym]
      exact (hk_int_right v).const_mul (g v ^ 2)
    · have hg2 : Integrable (fun v ↦ M * g v ^ 2) μT :=
        ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg).const_mul M
      have hgm : AEStronglyMeasurable (fun v ↦ ∫ u, ‖g v ^ 2 * k u v‖ ∂μT) μT :=
        hg2_aesm.norm.prod_swap.integral_prod_right'
      refine hg2.mono' hgm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm : (fun u ↦ ‖g v ^ 2 * k u v‖) = fun u ↦ g v ^ 2 * k u v := by
        ext u
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hk_nonneg u v))]
      rw [hnorm, integral_const_mul]
      calc g v ^ 2 * ∫ u, k u v ∂μT ≤ g v ^ 2 * M :=
            mul_le_mul_of_nonneg_left (hk_bound_left v hv) (sq_nonneg _)
        _ = M * g v ^ 2 := mul_comm _ _
  have hF_lp : MemLp F 2 (μT.prod μT) := (memLp_two_iff_integrable_sq hF_meas).2 hF2_int
  have hG_lp : MemLp G 2 (μT.prod μT) := (memLp_two_iff_integrable_sq hG_meas).2 hG2_int
  have hFG_int : Integrable (fun p : ℝ × ℝ ↦ bifbmKernelBeta H K * (F p * G p)) (μT.prod μT) :=
    (hF_lp.integrable_mul hG_lp).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2) (μT.prod μT) :=
    ((hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)).mul
      (measurable_bifbmSingKernel H K).aestronglyMeasurable
  have hdom : ∀ᵐ p ∂(μT.prod μT),
      ‖f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2‖ ≤ bifbmKernelBeta H K * (F p * G p) := by
    refine Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hcond : u ≤ 0 ∨ v ≤ 0 ∨ u = v
    · simp only [bifbmSingKernel, hcond, ↓reduceIte, abs_zero, mul_zero]
      exact mul_nonneg hβ.le (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
    · push Not at hcond
      have hnot : ¬(u ≤ 0 ∨ v ≤ 0 ∨ u = v) := by
        rintro (h | h | h)
        · exact hcond.1.not_ge h
        · exact hcond.2.1.not_ge h
        · exact hcond.2.2 h
      have hker : bifbmSingKernel H K u v = bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2) := by
        dsimp only [bifbmSingKernel]
        rw [ite_eq_right hnot]
      change |f u| * |g v| * |bifbmSingKernel H K u v| ≤ _
      rw [hker, abs_mul, abs_of_pos hβ, abs_of_nonneg (hk_nonneg u v)]
      dsimp only [F, G]
      have hsq_eq : |f u| * |g v| * (bifbmKernelBeta H K * k u v) =
          bifbmKernelBeta H K * (|f u| * Real.sqrt (k u v) * (|g v| * Real.sqrt (k u v))) := by
        calc |f u| * |g v| * (bifbmKernelBeta H K * k u v)
            = |f u| * |g v| * (bifbmKernelBeta H K * (Real.sqrt (k u v) * Real.sqrt (k u v))) := by
              rw [Real.mul_self_sqrt (hk_nonneg u v)]
          _ = bifbmKernelBeta H K * (|f u| * Real.sqrt (k u v) * (|g v| * Real.sqrt (k u v))) := by
              ring
      exact hsq_eq.le
  have hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2)
      (μT.prod μT) := hFG_int.mono' hmeas hdom
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict (Ioc 0 T) (Ioc 0 T)]
  change ∫ p, ‖f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2‖ ∂(μT.prod μT) ≤ _
  have hF_lp2 : MemLp F (ENNReal.ofReal 2) (μT.prod μT) := by
    simpa only [ENNReal.ofReal_ofNat] using hF_lp
  have hG_lp2 : MemLp G (ENNReal.ofReal 2) (μT.prod μT) := by
    simpa only [ENNReal.ofReal_ofNat] using hG_lp
  have hcs : ∫ p, F p * G p ∂(μT.prod μT) ≤
      (∫ p, F p ^ 2 ∂(μT.prod μT)) ^ (1 / 2 : ℝ) *
        (∫ p, G p ^ 2 ∂(μT.prod μT)) ^ (1 / 2 : ℝ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      hF_lp2 hG_lp2
    simpa only [← Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] using h
  have hF2_le : ∫ p, F p ^ 2 ∂(μT.prod μT) ≤ M * ∫ u, f u ^ 2 ∂μT := by
    have hF2_eq : (fun p : ℝ × ℝ ↦ F p ^ 2) = fun p : ℝ × ℝ ↦ f p.1 ^ 2 * k p.1 p.2 := by
      ext ⟨u, v⟩
      dsimp only [F]
      rw [mul_pow, sq_abs, Real.sq_sqrt (hk_nonneg u v)]
    rw [hF2_eq, integral_prod _ (hF2_eq ▸ hF2_int)]
    simp_rw [integral_const_mul]
    calc ∫ u, f u ^ 2 * ∫ v, k u v ∂μT ∂μT
        ≤ ∫ u, M * f u ^ 2 ∂μT := by
          refine integral_mono_ae ?_ (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1
            hf).const_mul M) ?_
          · exact (hF2_eq ▸ hF2_int).integral_prod_left.congr (Filter.Eventually.of_forall fun u ↦
              integral_const_mul (f u ^ 2) (k u))
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [mul_comm M]
            exact mul_le_mul_of_nonneg_left (hk_bound_right u hu) (sq_nonneg _)
      _ = M * ∫ u, f u ^ 2 ∂μT := integral_const_mul _ _
  have hG2_le : ∫ p, G p ^ 2 ∂(μT.prod μT) ≤ M * ∫ v, g v ^ 2 ∂μT := by
    have hG2_eq : (fun p : ℝ × ℝ ↦ G p ^ 2) = fun p : ℝ × ℝ ↦ g p.2 ^ 2 * k p.1 p.2 := by
      ext ⟨u, v⟩
      dsimp only [G]
      rw [mul_pow, sq_abs, Real.sq_sqrt (hk_nonneg u v)]
    rw [hG2_eq, integral_prod_symm _ (hG2_eq ▸ hG2_int)]
    simp_rw [integral_const_mul]
    calc ∫ v, g v ^ 2 * ∫ u, k u v ∂μT ∂μT
        ≤ ∫ v, M * g v ^ 2 ∂μT := by
          refine integral_mono_ae ?_ (((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1
            hg).const_mul M) ?_
          · exact (hG2_eq ▸ hG2_int).integral_prod_right.congr
              (Filter.Eventually.of_forall fun v ↦ integral_const_mul (g v ^ 2) (fun u ↦ k u v))
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
            rw [mul_comm M]
            exact mul_le_mul_of_nonneg_left (hk_bound_left v hv) (sq_nonneg _)
      _ = M * ∫ v, g v ^ 2 ∂μT := integral_const_mul _ _
  calc ∫ p, ‖f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2‖ ∂(μT.prod μT)
      ≤ ∫ p, bifbmKernelBeta H K * (F p * G p) ∂(μT.prod μT) :=
        integral_mono_ae hint.norm hFG_int hdom
    _ = bifbmKernelBeta H K * ∫ p, F p * G p ∂(μT.prod μT) := integral_const_mul _ _
    _ ≤ bifbmKernelBeta H K * ((∫ p, F p ^ 2 ∂(μT.prod μT)) ^ (1 / 2 : ℝ) *
          (∫ p, G p ^ 2 ∂(μT.prod μT)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs hβ.le
    _ ≤ bifbmKernelBeta H K * ((M * ∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) *
          (M * ∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = bifbmKernelBeta H K * ((M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) *
          (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ)) := by
        rw [Real.mul_rpow hM (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.mul_rpow hM (integral_nonneg fun _ ↦ sq_nonneg _)]
        ring
    _ = 2 * bifbmKernelBeta H K * (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
          (∫ u, f u ^ 2 ∂μT) ^ (1 / 2 : ℝ) * (∫ v, g v ^ 2 ∂μT) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' hM (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        dsimp only [M]; ring

/-- Product integrability of `f u * g v * bifbmSecondDerivKernel H K u v` on `(0, T]^2` for any
`f, g ∈ L²((0, T])`. -/
theorem integrable_mul_bifbmSecondDerivKernel {H K T : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
  have hreg := (integrable_mul_bifbmRegKernel_and_bound hK1 hHK hT hf hg).1
  have hsing := (integrable_mul_bifbmSingKernel_and_bound hH hK hHK hT hf hg).1
  refine (hreg.add hsing).congr (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
  simp only [Pi.add_apply]
  rw [bifbmSecondDerivKernel_eq_add]
  ring

/-- Exact `L²((0, T])` bilinear operator-norm bound for `bifbmSecondDerivKernel`:
`|∫_{(0,T]^2} f(u) g(v) K_{H,K}(u, v) du dv| ≤ bifbmKernelNormBound H K T * ‖f‖₂ * ‖g‖₂`. -/
theorem abs_integral_Ioc_prod_mul_bifbmSecondDerivKernel_le {H K T : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    |∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T), f p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2| ≤
      bifbmKernelNormBound H K T *
        (∫ u in Ioc 0 T, f u ^ 2) ^ (1 / 2 : ℝ) *
        (∫ v in Ioc 0 T, g v ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨hreg_int, hreg_le⟩ := integrable_mul_bifbmRegKernel_and_bound hK1 hHK hT hf hg
  obtain ⟨hsing_int, hsing_le⟩ := integrable_mul_bifbmSingKernel_and_bound hH hK hHK hT hf hg
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict ((Ioc 0 T) ×ˢ (Ioc 0 T)) =
      (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2)
      ((volume : Measure (ℝ × ℝ)).restrict ((Ioc 0 T) ×ˢ (Ioc 0 T))) := by
    rw [hprod_eq]
    exact integrable_mul_bifbmSecondDerivKernel hH hK hK1 hHK hT hf hg
  calc |∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T), f p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2|
      ≤ ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T),
          ‖f p.1 * g p.2 * bifbmSecondDerivKernel H K p.1 p.2‖ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T),
          (‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖ +
            ‖f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2‖) := by
        refine integral_mono_ae hint_prod.norm ?_ (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
        · rw [hprod_eq]
          exact hreg_int.norm.add hsing_int.norm
        · simp only [Real.norm_eq_abs]
          rw [bifbmSecondDerivKernel_eq_add, mul_add]
          exact abs_add_le _ _
    _ = (∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T), ‖f p.1 * g p.2 * bifbmRegKernel H K p.1 p.2‖) +
          ∫ p in (Ioc 0 T) ×ˢ (Ioc 0 T), ‖f p.1 * g p.2 * bifbmSingKernel H K p.1 p.2‖ := by
        rw [hprod_eq]
        exact integral_add hreg_int.norm hsing_int.norm
    _ ≤ (|bifbmKernelAlpha H K| * 2 ^ (K - 2) * (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
          (∫ u in Ioc 0 T, f u ^ 2) ^ (1 / 2 : ℝ) * (∫ v in Ioc 0 T, g v ^ 2) ^ (1 / 2 : ℝ)) +
          (2 * bifbmKernelBeta H K * (T ^ (2 * H * K - 1) / (2 * H * K - 1)) *
            (∫ u in Ioc 0 T, f u ^ 2) ^ (1 / 2 : ℝ) * (∫ v in Ioc 0 T, g v ^ 2) ^ (1 / 2 : ℝ)) :=
        add_le_add hreg_le hsing_le
    _ = bifbmKernelNormBound H K T *
          (∫ u in Ioc 0 T, f u ^ 2) ^ (1 / 2 : ℝ) *
          (∫ v in Ioc 0 T, g v ^ 2) ^ (1 / 2 : ℝ) := by
        rw [bifbmKernelNormBound_def]
        ring

end L2Domination

/-! ### 3. Fundamental Theorem of Calculus rectangle identity -/

section FTCRectangle

private lemma rpow_neg_add_two_eq (K : ℝ) : (2 : ℝ) ^ (-K + 2) = 2 ^ (-K + 1) * 2 := by
  have h1 : (2 : ℝ) ^ (-K + 2) = 2 ^ ((-K + 1) + 1) := by ring_nf
  rw [h1, Real.rpow_add two_pos, Real.rpow_one]

private lemma rpow_neg_add_one_eq (K : ℝ) : (2 : ℝ) ^ (-K + 1) = 2 ^ (-K) * 2 := by
  rw [Real.rpow_add two_pos, Real.rpow_one]

private lemma integral_Ioc_prod_regTerm {H K s t : ℝ} (hH : 0 < H)
    (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K) (hs : 0 < s) (ht : 0 < t) :
    ∫ u in Ioc 0 s, ∫ v in Ioc 0 t,
      bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) =
      2 ^ (-K) * ((s ^ (2 * H) + t ^ (2 * H)) ^ K - s ^ (2 * H * K) - t ^ (2 * H * K)) := by
  have hH_gt : 1 / 2 < H := by nlinarith
  have h2H : 1 < 2 * H := by linarith
  have h2H_ne : 2 * H ≠ 0 := by linarith
  have h2HK : 1 < 2 * H * K := by linarith
  have h2HK_ne : 2 * H * K ≠ 0 := by linarith
  have hinner (u : ℝ) (hu : u ∈ Ioc 0 s) :
      ∫ v in Ioc 0 t,
        bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) =
        2 ^ (-K + 1) * H * K *
          (u ^ (2 * H - 1) * (u ^ (2 * H) + t ^ (2 * H)) ^ (K - 1) - u ^ (2 * H * K - 1)) := by
    have hu_pos : 0 < u := hu.1
    let F1 : ℝ → ℝ := fun v ↦
      2 ^ (-K + 1) * H * K * u ^ (2 * H - 1) * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 1)
    let f1 : ℝ → ℝ := fun v ↦
      bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1)
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) t, HasDerivAt F1 (f1 v) v := by
      intro v hv
      rw [uIcc_of_le ht.le] at hv
      have hu2H : 0 < u ^ (2 * H) := Real.rpow_pos_of_pos hu_pos _
      have hv2H : 0 ≤ v ^ (2 * H) := Real.rpow_nonneg hv.1 _
      have hsum : 0 < u ^ (2 * H) + v ^ (2 * H) := add_pos_of_pos_of_nonneg hu2H hv2H
      have hd1 : HasDerivAt (fun x : ℝ ↦ u ^ (2 * H) + x ^ (2 * H))
          (2 * H * v ^ (2 * H - 1)) v := by
        simpa using (Real.hasDerivAt_rpow_const (Or.inr h2H.le)).const_add (u ^ (2 * H))
      have hd2 : HasDerivAt (fun x : ℝ ↦ (u ^ (2 * H) + x ^ (2 * H)) ^ (K - 1))
          ((K - 1) * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) *
            (2 * H * v ^ (2 * H - 1))) v := by
        have houter : HasDerivAt (fun y : ℝ ↦ y ^ (K - 1))
            ((K - 1) * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2)) (u ^ (2 * H) + v ^ (2 * H)) := by
          simpa [show K - 1 - 1 = K - 2 by ring] using
            Real.hasDerivAt_rpow_const (x := u ^ (2 * H) + v ^ (2 * H)) (p := K - 1)
              (Or.inl hsum.ne')
        exact HasDerivAt.comp v houter hd1
      have hd3 := hd2.const_mul (2 ^ (-K + 1) * H * K * u ^ (2 * H - 1))
      convert hd3 using 1
      dsimp only [f1]
      rw [bifbmKernelAlpha_def, Real.mul_rpow hu_pos.le hv.1, rpow_neg_add_two_eq]
      ring
    have hcont : ContinuousOn f1 (uIcc (0 : ℝ) t) := by
      rw [uIcc_of_le ht.le]
      refine ((continuousOn_const.mul ?_).mul ?_)
      · refine ContinuousOn.rpow_const (continuousOn_const.add
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))) fun v hv ↦ Or.inl ?_
        have hu2H : 0 < u ^ (2 * H) := Real.rpow_pos_of_pos hu_pos _
        have hv2H : 0 ≤ v ^ (2 * H) := Real.rpow_nonneg hv.1 _
        exact (add_pos_of_pos_of_nonneg hu2H hv2H).ne'
      · exact (continuousOn_const.mul continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith)
    rw [← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F1]
    rw [Real.zero_rpow h2H_ne, add_zero, ← Real.rpow_mul hu_pos.le]
    have hpowu : u ^ (2 * H - 1) * u ^ (2 * H * (K - 1)) = u ^ (2 * H * K - 1) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; ring
    calc 2 ^ (-K + 1) * H * K * u ^ (2 * H - 1) * (u ^ (2 * H) + t ^ (2 * H)) ^ (K - 1) -
          2 ^ (-K + 1) * H * K * u ^ (2 * H - 1) * u ^ (2 * H * (K - 1))
        = 2 ^ (-K + 1) * H * K *
            (u ^ (2 * H - 1) * (u ^ (2 * H) + t ^ (2 * H)) ^ (K - 1) -
              u ^ (2 * H - 1) * u ^ (2 * H * (K - 1))) := by ring
      _ = 2 ^ (-K + 1) * H * K *
            (u ^ (2 * H - 1) * (u ^ (2 * H) + t ^ (2 * H)) ^ (K - 1) - u ^ (2 * H * K - 1)) := by
          rw [hpowu]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hs.le]
  let G1 : ℝ → ℝ := fun u ↦ 2 ^ (-K) * ((u ^ (2 * H) + t ^ (2 * H)) ^ K - u ^ (2 * H * K))
  let g1 : ℝ → ℝ := fun u ↦ 2 ^ (-K + 1) * H * K *
    (u ^ (2 * H - 1) * (u ^ (2 * H) + t ^ (2 * H)) ^ (K - 1) - u ^ (2 * H * K - 1))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt G1 (g1 u) u := by
    intro u hu
    rw [uIcc_of_le hs.le] at hu
    have ht2H : 0 < t ^ (2 * H) := Real.rpow_pos_of_pos ht _
    have hu2H : 0 ≤ u ^ (2 * H) := Real.rpow_nonneg hu.1 _
    have hsum : 0 < u ^ (2 * H) + t ^ (2 * H) := add_pos_of_nonneg_of_pos hu2H ht2H
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * H) + t ^ (2 * H))
        (2 * H * u ^ (2 * H - 1)) u := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inr h2H.le)).add_const (t ^ (2 * H))
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x ^ (2 * H) + t ^ (2 * H)) ^ K)
        (K * (u ^ (2 * H) + t ^ (2 * H)) ^ (K - 1) * (2 * H * u ^ (2 * H - 1))) u := by
      have houter : HasDerivAt (fun y : ℝ ↦ y ^ K)
          (K * (u ^ (2 * H) + t ^ (2 * H)) ^ (K - 1)) (u ^ (2 * H) + t ^ (2 * H)) :=
        Real.hasDerivAt_rpow_const (x := u ^ (2 * H) + t ^ (2 * H)) (p := K) (Or.inl hsum.ne')
      exact HasDerivAt.comp u houter hd1
    have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * H * K)) (2 * H * K * u ^ (2 * H * K - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inr h2HK.le)
    have hd4 := (hd2.sub hd3).const_mul (2 ^ (-K))
    convert hd4 using 1
    dsimp only [g1]
    rw [rpow_neg_add_one_eq]
    ring
  have hcont : ContinuousOn g1 (uIcc (0 : ℝ) s) := by
    rw [uIcc_of_le hs.le]
    refine ContinuousOn.const_mul (ContinuousOn.sub (ContinuousOn.mul ?_ ?_) ?_) _
    · exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
    · refine ContinuousOn.rpow_const
        ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).add continuousOn_const)
        fun u hu ↦ Or.inl ?_
      have ht2H : 0 < t ^ (2 * H) := Real.rpow_pos_of_pos ht _
      have hu2H : 0 ≤ u ^ (2 * H) := Real.rpow_nonneg hu.1 _
      exact (add_pos_of_nonneg_of_pos hu2H ht2H).ne'
    · exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [G1]
  rw [Real.zero_rpow h2H_ne, zero_add, Real.zero_rpow h2HK_ne, sub_zero,
    ← Real.rpow_mul ht.le]
  ring

private lemma integral_Ioc_prod_singTerm {H K s t : ℝ}
    (hHK : 1 / 2 < H * K) (hs : 0 < s) (ht : 0 < t) :
    ∫ u in Ioc 0 s, ∫ v in Ioc 0 t, bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2) =
      2 ^ (-K) * (s ^ (2 * H * K) + t ^ (2 * H * K) - |t - s| ^ (2 * H * K)) := by
  set a : ℝ := 2 * H * K
  have ha : 1 < a := by dsimp [a]; linarith
  have hr : -1 < a - 2 := by linarith
  have hβ : bifbmKernelBeta H K = 2 ^ (-K) * a * (a - 1) := by
    rw [bifbmKernelBeta_def, rpow_neg_add_one_eq]
    dsimp [a]; ring
  have hle (u : ℝ) (hu0 : 0 ≤ u) (hut : u ≤ t) :
      ∫ v in Ioc 0 t, bifbmKernelBeta H K * |u - v| ^ (a - 2) =
        2 ^ (-K) * a * (u ^ (a - 1) + (t - u) ^ (a - 1)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral_abs_sub_rpow_eq hr hu0 hut, sub_zero, hβ]
    have ha1 : a - 1 ≠ 0 := by linarith
    have hexp : (a - 2) + 1 = a - 1 := by ring
    rw [hexp]
    field_simp
  have hge (u : ℝ) (htu : t ≤ u) :
      ∫ v in Ioc 0 t, bifbmKernelBeta H K * |u - v| ^ (a - 2) =
        2 ^ (-K) * a * (u ^ (a - 1) - (u - t) ^ (a - 1)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
    have hcongr : ∫ v in (0 : ℝ)..t, |u - v| ^ (a - 2) = ∫ v in (0 : ℝ)..t, (u - v) ^ (a - 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.le]
      exact Filter.Eventually.of_forall fun v hv ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (hv.2.trans htu))]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (a - 2)) u,
      integral_rpow (Or.inl hr), hβ]
    have ha1 : a - 1 ≠ 0 := by linarith
    have hexp : (a - 2) + 1 = a - 1 := by ring
    rw [hexp, sub_zero]
    field_simp
  have ha_sub_neg1 : -1 < a - 1 := by linarith
  have hint_pos : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1)) volume 0 c := fun c ↦
    intervalIntegral.intervalIntegrable_rpow' ha_sub_neg1
  have hint_sub : ∀ c : ℝ,
      IntervalIntegrable (fun u : ℝ ↦ (t - u) ^ (a - 1)) volume 0 c := fun c ↦ by
    simpa using
      (intervalIntegral.intervalIntegrable_rpow'
        ha_sub_neg1 (a := t - 0) (b := t - c)).comp_sub_left t
  rcases le_or_gt s t with hst | hts
  · have hcongr : EqOn (fun u ↦ ∫ v in Ioc 0 t, bifbmKernelBeta H K * |u - v| ^ (a - 2))
        (fun u ↦ 2 ^ (-K) * a * (u ^ (a - 1) + (t - u) ^ (a - 1))) (Ioc 0 s) := fun u hu ↦
      hle u hu.1.le (hu.2.trans hst)
    have hsub_int : ∫ u in (0 : ℝ)..s, (t - u) ^ (a - 1) =
        (t ^ a - (t - s) ^ a) / a := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (a - 1)) t, sub_zero,
        integral_rpow (Or.inl ha_sub_neg1), show (a - 1) + 1 = a by ring]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_pos s) (hint_sub s),
      integral_rpow (Or.inl ha_sub_neg1), show (a - 1) + 1 = a by ring,
      Real.zero_rpow (by linarith : a ≠ 0), sub_zero, hsub_int,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    have ha_ne : a ≠ 0 := by linarith
    field_simp
    ring
  · rw [← Ioc_union_Ioc_eq_Ioc ht.le hts.le, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc]
    · have hcongr1 : EqOn (fun u ↦ ∫ v in Ioc 0 t, bifbmKernelBeta H K * |u - v| ^ (a - 2))
          (fun u ↦ 2 ^ (-K) * a * (u ^ (a - 1) + (t - u) ^ (a - 1))) (Ioc 0 t) := fun u hu ↦
        hle u hu.1.le hu.2
      have hcongr2 : EqOn (fun u ↦ ∫ v in Ioc 0 t, bifbmKernelBeta H K * |u - v| ^ (a - 2))
          (fun u ↦ 2 ^ (-K) * a * (u ^ (a - 1) - (u - t) ^ (a - 1))) (Ioc t s) := fun u hu ↦
        hge u hu.1.le
      have hint_ts : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1)) volume t s :=
        (hint_pos s).mono_set
          (by rw [uIcc_of_le hts.le, uIcc_of_le hs.le]; exact Icc_subset_Icc_left ht.le)
      have hsub_t : ∫ u in (0 : ℝ)..t, (t - u) ^ (a - 1) = t ^ a / a := by
        have hsub := TauCeti.integral_sub_rpow ha_sub_neg1 0 t
        simpa [show (a - 1) + 1 = a by ring] using hsub
      have hsub_ts : ∫ u in t..s, (u - t) ^ (a - 1) = (s - t) ^ a / a := by
        have hsub := TauCeti.integral_sub_const_rpow ha_sub_neg1 t s
        simpa [show (a - 1) + 1 = a by ring] using hsub
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr1,
        setIntegral_congr_fun measurableSet_Ioc hcongr2,
        ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le hts.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint_pos t) (hint_sub t),
        intervalIntegral.integral_sub hint_ts
          (TauCeti.intervalIntegrable_sub_const_rpow ha_sub_neg1 t t s),
        integral_rpow (Or.inl ha_sub_neg1), show (a - 1) + 1 = a by ring,
        Real.zero_rpow (by linarith : a ≠ 0), sub_zero, hsub_t,
        integral_rpow (Or.inl ha_sub_neg1), show (a - 1) + 1 = a by ring, hsub_ts,
        abs_of_neg (sub_neg.mpr hts), neg_sub]
      have ha_ne : a ≠ 0 := by linarith
      field_simp
      ring
    · refine ((ContinuousOn.const_mul ?_ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun u hu ↦ (hle u hu.1.le hu.2).symm) measurableSet_Ioc
      refine (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).add ?_
      exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith)
    · refine ((ContinuousOn.const_mul ?_ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun u hu ↦ (hge u hu.1.le).symm) measurableSet_Ioc
      refine (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).sub ?_
      exact (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by linarith)

/-- Off the diagonal, the product Lebesgue measure on `ℝ × ℝ` assigns full measure to `p.1 ≠ p.2`.
-/
theorem ae_ne_prod_volume (μ ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν] :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  exact Filter.Eventually.of_forall fun u ↦ by
    change ∀ᵐ y ∂ν, u ≠ y
    exact ae_iff.mpr (by
      have hs : {a : ℝ | ¬u ≠ a} = {u} := by ext a; simp [eq_comm]
      rw [hs, measure_singleton])

/-- Fundamental Theorem of Calculus rectangle identity for `bifbmSecondDerivKernel`:
for `0 < H`, `0 < K ≤ 1`, `1 / 2 < H * K`, and `0 ≤ s, t`,
`∫ p in (Ioc 0 s) ×ˢ (Ioc 0 t), bifbmSecondDerivKernel H K p.1 p.2 =
2 ^ (-K) * ((s ^ (2 * H) + t ^ (2 * H)) ^ K - |t - s| ^ (2 * H * K))`. -/
theorem integral_Ioc_prod_bifbmSecondDerivKernel {H K s t : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ p in (Ioc 0 s) ×ˢ (Ioc 0 t), bifbmSecondDerivKernel H K p.1 p.2 =
      2 ^ (-K) * ((s ^ (2 * H) + t ^ (2 * H)) ^ K - |t - s| ^ (2 * H * K)) := by
  have h2H_ne : 2 * H ≠ 0 := by linarith
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [Real.zero_rpow h2H_ne, abs_of_nonneg ht, ← Real.rpow_mul ht]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow h2H_ne, abs_of_nonneg hs, ← Real.rpow_mul hs]
  set T : ℝ := max s t
  have hT : 0 ≤ T := le_max_of_le_left hs
  have hT_fin : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have h1_lp : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 T)) := memLp_const 1
  have hreg_T := (integrable_mul_bifbmRegKernel_and_bound hK1 hHK hT h1_lp h1_lp).1
  have hsing_T := (integrable_mul_bifbmSingKernel_and_bound hH hK hHK hT h1_lp h1_lp).1
  have hsub : (Ioc 0 s) ×ˢ (Ioc 0 t) ⊆ (Ioc 0 T) ×ˢ (Ioc 0 T) :=
    Set.prod_mono (Ioc_subset_Ioc_right (le_max_left s t))
      (Ioc_subset_Ioc_right (le_max_right s t))
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict ((Ioc 0 s) ×ˢ (Ioc 0 t)) =
      (volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hdiag : ∀ᵐ p ∂((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))),
      p.1 ≠ p.2 := ae_ne_prod_volume _ _
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))),
      p ∈ (Ioc 0 s) ×ˢ (Ioc 0 t) := by
    rw [← hprod_eq]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hreg_int : Integrable (fun p : ℝ × ℝ ↦
      bifbmKernelAlpha H K * (p.1 ^ (2 * H) + p.2 ^ (2 * H)) ^ (K - 2) *
        (p.1 * p.2) ^ (2 * H - 1))
      ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) := by
    have hreg_on : Integrable (fun p : ℝ × ℝ ↦ bifbmRegKernel H K p.1 p.2)
        ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) := by
      have hT_on : IntegrableOn (fun p : ℝ × ℝ ↦ bifbmRegKernel H K p.1 p.2)
          ((Ioc 0 T) ×ˢ (Ioc 0 T)) := by
        rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
        simpa only [one_mul] using hreg_T
      rw [← hprod_eq]
      exact hT_on.mono_set hsub
    refine hreg_on.congr' (by fun_prop) ?_
    filter_upwards [hmem, hdiag] with ⟨u, v⟩ huv hne
    have hnot : ¬(u ≤ 0 ∨ v ≤ 0 ∨ u = v) := by
      rintro (h | h | h)
      · exact huv.1.1.not_ge h
      · exact huv.2.1.not_ge h
      · exact hne h
    have hker : bifbmRegKernel H K u v =
        bifbmKernelAlpha H K * (u ^ (2 * H) + v ^ (2 * H)) ^ (K - 2) * (u * v) ^ (2 * H - 1) := by
      dsimp only [bifbmRegKernel]
      rw [ite_eq_right hnot]
    rw [hker]
  have hsing_int : Integrable (fun p : ℝ × ℝ ↦
      bifbmKernelBeta H K * |p.1 - p.2| ^ (2 * H * K - 2))
      ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) := by
    have hsing_on : Integrable (fun p : ℝ × ℝ ↦ bifbmSingKernel H K p.1 p.2)
        ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) := by
      have hT_on : IntegrableOn (fun p : ℝ × ℝ ↦ bifbmSingKernel H K p.1 p.2)
          ((Ioc 0 T) ×ˢ (Ioc 0 T)) := by
        rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
        simpa only [one_mul] using hsing_T
      rw [← hprod_eq]
      exact hT_on.mono_set hsub
    have hsing_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        bifbmKernelBeta H K * |p.1 - p.2| ^ (2 * H * K - 2))
        ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) := by
      have hm : Measurable fun p : ℝ × ℝ ↦ bifbmKernelBeta H K * |p.1 - p.2| ^ (2 * H * K - 2) :=
        by fun_prop
      exact hm.aestronglyMeasurable
    refine hsing_on.congr' hsing_meas ?_
    filter_upwards [hmem, hdiag] with ⟨u, v⟩ huv hne
    have hnot : ¬(u ≤ 0 ∨ v ≤ 0 ∨ u = v) := by
      rintro (h | h | h)
      · exact huv.1.1.not_ge h
      · exact huv.2.1.not_ge h
      · exact hne h
    have hker : bifbmSingKernel H K u v = bifbmKernelBeta H K * |u - v| ^ (2 * H * K - 2) := by
      dsimp only [bifbmSingKernel]
      rw [ite_eq_right hnot]
    rw [hker]
  have hcongr_ker : ∫ p in (Ioc 0 s) ×ˢ (Ioc 0 t), bifbmSecondDerivKernel H K p.1 p.2 =
      ∫ p in (Ioc 0 s) ×ˢ (Ioc 0 t),
        (bifbmKernelAlpha H K * (p.1 ^ (2 * H) + p.2 ^ (2 * H)) ^ (K - 2) *
          (p.1 * p.2) ^ (2 * H - 1) +
        bifbmKernelBeta H K * |p.1 - p.2| ^ (2 * H * K - 2)) := by
    rw [hprod_eq]
    refine integral_congr_ae ?_
    filter_upwards [hmem, hdiag] with ⟨u, v⟩ huv hne
    exact bifbmSecondDerivKernel_of_pos huv.1.1 huv.2.1 hne
  rw [hcongr_ker, hprod_eq, integral_add hreg_int hsing_int, integral_prod _ hreg_int,
    integral_prod _ hsing_int, integral_Ioc_prod_regTerm hH hK1 hHK hs_pos ht_pos,
    integral_Ioc_prod_singTerm hHK hs_pos ht_pos]
  ring

end FTCRectangle

end ProbabilityTheory
