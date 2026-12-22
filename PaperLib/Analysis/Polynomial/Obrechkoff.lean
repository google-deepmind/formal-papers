module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Oberhettinger's Mellin-Logarithmic Integral and Obrechkoff's Sector Root Bound

This module establishes Oberhettinger's closed-form evaluation of the Mellin transform of
$t \mapsto \log|1 - e^{i\theta} t|$ on $(0, \infty)$ for $0 < s < 1$ and deduces Obrechkoff's
sector theorem bounding the number of complex roots of a real polynomial with nonnegative
coefficients in any closed Stolz sector $|\mathrm{arg}\,\zeta| \le \alpha$ under standard Lean
axioms.

## Main declarations

- `Complex.integrableOn_log_norm_one_sub_exp_mul_rpow`: Lebesgue integrability of
  $t \mapsto \log\|1 - e^{i\theta} t\| \cdot t^{-(s+1)}$ on $(0, \infty)$ for $0 < s < 1$.
- `Complex.mellin_log_norm_one_sub_exp_mul_of_mem_Icc`: Oberhettinger's Mellin-logarithmic
  identity on the fundamental interval $\theta \in [0, 2\pi]$.
- `Complex.mellin_log_norm_one_sub_exp_mul`: periodic Oberhettinger Mellin-logarithmic identity
  for all $\theta \in \mathbb{R}$.
- `Polynomial.card_roots_arg_eq_zero_of_nonneg_coeff`: absence of complex roots with
  $|\mathrm{arg}\,\zeta| \le 0$ for $f \in \mathbb{R}[X]$ with nonnegative coefficients and
  $f(0) \neq 0$.
- `Polynomial.card_roots_abs_arg_le_of_nonneg_coeff`: Obrechkoff's sector root bound
  $\#\{\zeta \in \mathcal{Z}(f) : |\mathrm{arg}\,\zeta| \le \alpha\} \le (2\alpha / \pi)\deg f$
  counted with multiplicity.
- `Polynomial.ncard_roots_abs_arg_le_of_nonneg_coeff`: distinct-root cardinality version of
  Obrechkoff's sector bound.
- `Polynomial.card_roots_abs_arg_eq_of_X_sq_add_one`: equality witness $f(X) = X^2 + 1$ at
  $\alpha = \pi / 2$.
- `Polynomial.exists_neg_coeff_violating_obrechkoff`: witness $f(X) = X - 1$ at $\alpha = 0$
  showing necessity of coefficient nonnegativity.

## References

* Marcus Michelen, Julian Sahasrabudhe, *Anti-concentration of random variables from zero-free
  regions*, arXiv:2102.07699 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open MeasureTheory Filter Set
open scoped Topology

section MellinLog

private lemma normSq_one_sub_exp_mul (θ t : ℝ) :
    normSq ((1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)) = 1 - 2 * t * Real.cos θ + t ^ 2 := by
  have hexp : exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm I (θ : ℂ), exp_mul_I, ofReal_cos, ofReal_sin]
  have hz : (1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ) =
      ((1 - Real.cos θ * t : ℝ) : ℂ) + ((-(Real.sin θ * t) : ℝ) : ℂ) * I := by
    rw [hexp]; push_cast; ring
  rw [hz, normSq_add_mul_I]
  calc
    (1 - Real.cos θ * t) ^ 2 + (-(Real.sin θ * t)) ^ 2
        = 1 - 2 * t * Real.cos θ + t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = 1 - 2 * t * Real.cos θ + t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma norm_one_sub_exp_mul_eq_sqrt (θ t : ℝ) :
    ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖ = √(1 - 2 * t * Real.cos θ + t ^ 2) := by
  rw [norm_def, normSq_one_sub_exp_mul]

private lemma normSq_one_add_exp_mul (α t : ℝ) :
    normSq ((1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)) = 1 + 2 * t * Real.cos α + t ^ 2 := by
  have h := normSq_one_sub_exp_mul (Real.pi + α) t
  have hexp : exp (I * ((Real.pi + α : ℝ) : ℂ)) = -exp (I * (α : ℂ)) := by
    push_cast; rw [mul_add, exp_add, mul_comm I (Real.pi : ℂ), exp_pi_mul_I]; ring
  have hcos : Real.cos (Real.pi + α) = -Real.cos α := by
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
  rw [hexp, hcos] at h
  convert h using 2 <;> ring

private lemma abs_sub_le_norm_one_sub_exp_mul (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |1 - t| ≤ ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖ := by
  rw [norm_one_sub_exp_mul_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by have := Real.cos_le_one θ; nlinarith)

private lemma norm_one_sub_exp_mul_le_add (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖ ≤ 1 + t := by
  rw [norm_one_sub_exp_mul_eq_sqrt, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + t)]
  exact Real.sqrt_le_sqrt (by have := Real.neg_one_le_cos θ; nlinarith)

private noncomputable def mellinLogMajorant (s : ℝ) : ℝ → ℝ :=
  (Ioc (0 : ℝ) (1 / 2)).indicator (fun t ↦ 2 * t ^ (-s)) +
    (Ioc (1 / 2 : ℝ) 2).indicator
      (fun t ↦ (2 : ℝ) ^ (s + 1) * (|Real.log (1 - t)| + Real.log 3)) +
    (Ioi (2 : ℝ)).indicator (fun t ↦ (2 / s) * (2 : ℝ) ^ (s / 2) * t ^ (-1 - s / 2))

private lemma integrable_mellinLogMajorant {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (mellinLogMajorant s) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-s)) (Ioc 0 (1 / 2)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
  have h2 : IntegrableOn
      (fun t : ℝ ↦ (2 : ℝ) ^ (s + 1) * (|Real.log (1 - t)| + Real.log 3))
      (Ioc (1 / 2) 2) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t)) volume (1 / 2) 2 := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := 1 / 2) (b := -1)).comp_sub_left 1
      norm_num at h
      exact h
    exact (hlog.norm.add intervalIntegrable_const).const_mul _
  have h3 : IntegrableOn
      (fun t : ℝ ↦ (2 / s) * (2 : ℝ) ^ (s / 2) * t ^ (-1 - s / 2)) (Ioi 2) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr h1).add
    ((integrable_indicator_iff measurableSet_Ioc).mpr h2) |>.add
    ((integrable_indicator_iff measurableSet_Ioi).mpr h3)

private lemma log_le_div_mul_rpow_of_one_le {x p : ℝ} (hx : 1 ≤ x) (hp : 0 < p) :
    Real.log x ≤ (1 / p) * x ^ p := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ p) ≤ x ^ p - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 p)
  rw [Real.log_rpow hx0] at h1
  calc
    Real.log x = (1 / p) * (p * Real.log x) := by field_simp
    _ ≤ (1 / p) * (x ^ p - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (1 / p) * x ^ p := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma norm_mellinLogIntegrand_le_majorant (θ : ℝ) {s t : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (ht1 : t ≠ 1) :
    ‖Real.log ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))‖ ≤
      mellinLogMajorant s t := by
  set u := ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖
  have hlo : |1 - t| ≤ u := abs_sub_le_norm_one_sub_exp_mul θ ht0.le
  have hhi : u ≤ 1 + t := norm_one_sub_exp_mul_le_add θ ht0.le
  have habs_pos : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr ht1.symm)
  have hu_pos : 0 < u := lt_of_lt_of_le habs_pos hlo
  have hrpow_pos : 0 < t ^ (-(s + 1)) := Real.rpow_pos_of_pos ht0 _
  have hi1_nn : 0 ≤ (Ioc (0 : ℝ) (1 / 2)).indicator (fun x ↦ 2 * x ^ (-s)) t :=
    indicator_nonneg (fun x hx ↦ by have := hx.1; positivity) t
  have hi2_nn : 0 ≤ (Ioc (1 / 2 : ℝ) 2).indicator
      (fun x ↦ (2 : ℝ) ^ (s + 1) * (|Real.log (1 - x)| + Real.log 3)) t :=
    indicator_nonneg (fun x _ ↦ mul_nonneg (by positivity)
      (add_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num)))) t
  have hi3_nn : 0 ≤ (Ioi (2 : ℝ)).indicator
      (fun x ↦ (2 / s) * (2 : ℝ) ^ (s / 2) * x ^ (-1 - s / 2)) t :=
    indicator_nonneg (fun x hx ↦ by
      have hx0 : 0 < x := lt_trans zero_lt_two hx
      positivity) t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hrpow_pos]
  by_cases h_half : t ≤ 1 / 2
  · have hmem : t ∈ Ioc (0 : ℝ) (1 / 2) := ⟨ht0, h_half⟩
    have hlog_hi : Real.log u ≤ 2 * t := by
      calc
        Real.log u ≤ Real.log (1 + t) := Real.log_le_log hu_pos hhi
        _ ≤ (1 + t) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        _ ≤ 2 * t := by linarith
    have hlog_lo : -(2 * t) ≤ Real.log u := by
      have h1mt : 0 < 1 - t := by linarith
      have hinv : (1 - t)⁻¹ ≤ 1 + 2 * t := by
        calc
          (1 - t)⁻¹ ≤ (1 + 2 * t) * (1 - t) * (1 - t)⁻¹ :=
            le_mul_of_one_le_left (inv_nonneg.mpr h1mt.le) (by nlinarith)
          _ = 1 + 2 * t := mul_inv_cancel_right₀ h1mt.ne' _
      have hneg_log : -Real.log (1 - t) ≤ 2 * t := by
        rw [← Real.log_inv]
        calc
          Real.log (1 - t)⁻¹ ≤ Real.log (1 + 2 * t) := Real.log_le_log (inv_pos.mpr h1mt) hinv
          _ ≤ (1 + 2 * t) - 1 := Real.log_le_sub_one_of_pos (by linarith)
          _ = 2 * t := by ring
      have hle : Real.log (1 - t) ≤ Real.log u :=
        Real.log_le_log h1mt (by simpa [abs_of_pos h1mt] using hlo)
      linarith
    have hbound : |Real.log u| * t ^ (-(s + 1)) ≤ 2 * t ^ (-s) := by
      calc
        |Real.log u| * t ^ (-(s + 1)) ≤ (2 * t) * t ^ (-(s + 1)) :=
          mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlog_lo, hlog_hi⟩) hrpow_pos.le
        _ = 2 * (t ^ (1 : ℝ) * t ^ (-(s + 1))) := by rw [Real.rpow_one]; ring
        _ = 2 * t ^ (-s) := by rw [← Real.rpow_add ht0]; congr 2; ring
    have hmaj : 2 * t ^ (-s) ≤ mellinLogMajorant s t := by
      dsimp [mellinLogMajorant]; rw [indicator_of_mem hmem]; linarith
    exact hbound.trans hmaj
  · push Not at h_half
    by_cases h_two : t ≤ 2
    · have hmem : t ∈ Ioc (1 / 2 : ℝ) 2 := ⟨h_half, h_two⟩
      have hlog_lo : Real.log (1 - t) ≤ Real.log u := by
        rw [← Real.log_abs]; exact Real.log_le_log habs_pos hlo
      have hlog_hi : Real.log u ≤ Real.log 3 := Real.log_le_log hu_pos (by linarith)
      have habs_log : |Real.log u| ≤ |Real.log (1 - t)| + Real.log 3 :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (1 - t)),
          Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)],
          by linarith [abs_nonneg (Real.log (1 - t))]⟩
      have hrpow_le : t ^ (-(s + 1)) ≤ (2 : ℝ) ^ (s + 1) := by
        calc
          t ^ (-(s + 1)) ≤ (1 / 2 : ℝ) ^ (-(s + 1)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h_half.le (by linarith)
          _ = (2 : ℝ) ^ (s + 1) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      have hbound : |Real.log u| * t ^ (-(s + 1)) ≤
          (2 : ℝ) ^ (s + 1) * (|Real.log (1 - t)| + Real.log 3) := by
        calc
          |Real.log u| * t ^ (-(s + 1))
              ≤ (|Real.log (1 - t)| + Real.log 3) * (2 : ℝ) ^ (s + 1) :=
            mul_le_mul habs_log hrpow_le hrpow_pos.le (by positivity)
          _ = (2 : ℝ) ^ (s + 1) * (|Real.log (1 - t)| + Real.log 3) := mul_comm _ _
      have hmaj : (2 : ℝ) ^ (s + 1) * (|Real.log (1 - t)| + Real.log 3) ≤
          mellinLogMajorant s t := by
        dsimp [mellinLogMajorant]; rw [indicator_of_mem hmem]; linarith
      exact hbound.trans hmaj
    · push Not at h_two
      have hmem : t ∈ Ioi (2 : ℝ) := h_two
      have hu1 : 1 ≤ u := by
        have : 1 ≤ |1 - t| := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        exact this.trans hlo
      have hlog_le : Real.log u ≤ (2 / s) * (2 * t) ^ (s / 2) := by
        calc
          Real.log u ≤ Real.log (2 * t) := Real.log_le_log hu_pos (by linarith)
          _ ≤ (1 / (s / 2)) * (2 * t) ^ (s / 2) :=
            log_le_div_mul_rpow_of_one_le (by linarith) (by linarith)
          _ = (2 / s) * (2 * t) ^ (s / 2) := by ring
      rw [abs_of_nonneg (Real.log_nonneg hu1)]
      have hbound : Real.log u * t ^ (-(s + 1)) ≤
          (2 / s) * (2 : ℝ) ^ (s / 2) * t ^ (-1 - s / 2) := by
        calc
          Real.log u * t ^ (-(s + 1)) ≤ ((2 / s) * (2 * t) ^ (s / 2)) * t ^ (-(s + 1)) :=
            mul_le_mul_of_nonneg_right hlog_le hrpow_pos.le
          _ = (2 / s) * (2 : ℝ) ^ (s / 2) * (t ^ (s / 2) * t ^ (-(s + 1))) := by
            rw [Real.mul_rpow (by norm_num) ht0.le]; ring
          _ = (2 / s) * (2 : ℝ) ^ (s / 2) * t ^ (-1 - s / 2) := by
            rw [← Real.rpow_add ht0]; congr 2; ring
      have hmaj : (2 / s) * (2 : ℝ) ^ (s / 2) * t ^ (-1 - s / 2) ≤ mellinLogMajorant s t := by
        dsimp [mellinLogMajorant]; rw [indicator_of_mem hmem]; linarith
      exact hbound.trans hmaj

private lemma measurable_mellinLogIntegrand (θ s : ℝ) :
    Measurable
      (fun t : ℝ ↦ Real.log ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))) := by
  have hcont : Continuous (fun t : ℝ ↦ ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖) := by fun_prop
  exact (Real.measurable_log.comp hcont.measurable).mul (measurable_id.pow_const _)

private lemma ae_ne_one : ∀ᵐ t : ℝ ∂volume, t ≠ 1 :=
  compl_mem_ae_iff.mpr (measure_singleton 1)

/-- Lebesgue integrability of the Mellin-logarithmic kernel
$t \mapsto \log\|1 - e^{i\theta} t\| \cdot t^{-(s+1)}$ on $(0, \infty)$ for every $\theta \in
\mathbb{R}$ and $0 < s < 1$. -/
theorem integrableOn_log_norm_one_sub_exp_mul_rpow (θ : ℝ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦
        Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  refine (integrable_mellinLogMajorant hs0 hs1).integrableOn.mono'
    (measurable_mellinLogIntegrand θ s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae ae_ne_one] with t ht ht1
  exact norm_mellinLogIntegrand_le_majorant θ hs0 ht ht1

private lemma cos_half_sq_mul_add_sq_le (α t : ℝ) :
    Real.cos (α / 2) ^ 2 * (1 + t) ^ 2 ≤ 1 + 2 * t * Real.cos α + t ^ 2 := by
  have hcos2 : Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (α / 2); ring_nf at this ⊢; exact this
  have hle : Real.cos (α / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one (α / 2)
  have hid : 1 + 2 * t * Real.cos α + t ^ 2 =
      (1 - Real.cos (α / 2) ^ 2) * (1 - t) ^ 2 + Real.cos (α / 2) ^ 2 * (1 + t) ^ 2 := by
    rw [hcos2]; ring
  rw [hid]
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - Real.cos (α / 2) ^ 2) (sq_nonneg (1 - t))]

private lemma cos_half_mul_one_add_le_norm_one_add_exp_mul {α : ℝ}
    (hα : |α| < Real.pi) {t : ℝ} (ht : 0 ≤ t) :
    Real.cos (α / 2) * (1 + t) ≤ ‖(1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)‖ := by
  have hcos_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hα).1], by linarith [(abs_lt.mp hα).2]⟩
  rw [norm_def, normSq_one_add_exp_mul,
    ← Real.sqrt_sq (mul_nonneg hcos_pos.le (by linarith)), mul_pow]
  exact Real.sqrt_le_sqrt (cos_half_sq_mul_add_sq_le α t)

private lemma hasDerivAt_quad (α t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + 2 * x * Real.cos α + x ^ 2) (2 * Real.cos α + 2 * t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x * Real.cos α) (0 + 2 * 1 * Real.cos α) t :=
    (hasDerivAt_const t 1).add (((hasDerivAt_id' t).const_mul 2).mul_const (Real.cos α))
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * t ^ (2 - 1)) t := by
    simpa using hasDerivAt_pow 2 t
  convert h1.add h2 using 1
  ring

private lemma mellin_ibp_of_abs_lt_pi {α s : ℝ} (hα : |α| < Real.pi)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Ioi (0 : ℝ),
      Real.log ‖(1 : ℂ) - exp (I * ((Real.pi + α : ℝ) : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))) =
    (1 / s) * ∫ t in Ioi (0 : ℝ),
      ((t + Real.cos α) / (1 + 2 * t * Real.cos α + t ^ 2)) * t ^ (-s) := by
  set q : ℝ → ℝ := fun t ↦ 1 + 2 * t * Real.cos α + t ^ 2
  have hc_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hα).1], by linarith [(abs_lt.mp hα).2]⟩
  have hq_pos : ∀ t : ℝ, 0 ≤ t → 0 < q t := fun t ht ↦
    lt_of_lt_of_le (by positivity) (cos_half_sq_mul_add_sq_le α t)
  set f1 : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log (q t) * t ^ (-(s + 1))
  set f2 : ℝ → ℝ := fun t ↦ (1 / s) * (((t + Real.cos α) / q t) * t ^ (-s))
  have hf1_eq : EqOn
      (fun t : ℝ ↦
        Real.log ‖(1 : ℂ) - exp (I * ((Real.pi + α : ℝ) : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1)))
      f1 (Ioi 0) := by
    intro t ht
    dsimp only [f1]
    have hcos : Real.cos (Real.pi + α) = -Real.cos α := by
      rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
    have hnorm : ‖(1 : ℂ) - exp (I * ((Real.pi + α : ℝ) : ℂ)) * (t : ℂ)‖ = √(q t) := by
      rw [norm_one_sub_exp_mul_eq_sqrt, hcos]; congr 1; dsimp [q]; ring
    rw [hnorm, Real.log_sqrt (hq_pos t ht.out.le).le]
    ring
  have hf1_int : IntegrableOn f1 (Ioi 0) volume :=
    (integrableOn_log_norm_one_sub_exp_mul_rpow (Real.pi + α) hs0 hs1).congr_fun hf1_eq
      measurableSet_Ioi
  have hf2_int : IntegrableOn f2 (Ioi 0) volume := by
    have hbeta : IntegrableOn
        (fun t : ℝ ↦ (Real.cos (α / 2) ^ 2)⁻¹ * (t ^ ((1 - s) - 1) / (t + 1)))
        (Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_div_add (1 - s) 1 (by linarith) (by linarith)
        zero_lt_one).const_mul _
    have hmeas : Measurable (fun t : ℝ ↦ ((t + Real.cos α) / q t) * t ^ (-s)) := by
      have hqm : Measurable q := by fun_prop
      exact ((measurable_id.add_const _).div hqm).mul (measurable_id.pow_const _)
    refine (hbeta.mono' hmeas.aestronglyMeasurable ?_).const_mul (1 / s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hrpow : 0 < t ^ (-s) := Real.rpow_pos_of_pos ht0 _
    have hnum : |t + Real.cos α| ≤ 1 + t :=
      abs_le.mpr ⟨by linarith [Real.neg_one_le_cos α], by linarith [Real.cos_le_one α]⟩
    have hden := cos_half_sq_mul_add_sq_le α t
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hq_pos t ht0.le), abs_of_pos hrpow]
    calc
      |t + Real.cos α| / q t * t ^ (-s)
          ≤ (1 + t) / (Real.cos (α / 2) ^ 2 * (1 + t) ^ 2) * t ^ (-s) := by gcongr
      _ = (Real.cos (α / 2) ^ 2)⁻¹ * (t ^ ((1 - s) - 1) / (t + 1)) := by
        have : (1 - s) - 1 = -s := by ring
        rw [this]; field_simp [ show 1 + t ≠ 0 by linarith, show Real.cos (α / 2) ^ 2 ≠ 0 by
          positivity]; ring
  set u : ℝ → ℝ := fun t ↦ -(1 / (2 * s)) * Real.log (q t) * t ^ (-s)
  have hu0 : u 0 = 0 := by simp [u, q]
  have hcont : ContinuousWithinAt u (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hu0]
    have hderiv0 : HasDerivAt (fun t : ℝ ↦ Real.log (q t)) (2 * Real.cos α) 0 := by
      have hqd := (hasDerivAt_quad α 0).log (by simp)
      convert hqd using 1; simp
    have hslope_gt :
        Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (q t)) (𝓝[>] 0) (𝓝 (2 * Real.cos α)) := by
      have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (q t)) (𝓝[≠] 0) (𝓝 (2 * Real.cos α)) := by
        simpa [q] using hderiv0.tendsto_slope_zero
      exact hsl.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have hrpow0 : Tendsto (fun t : ℝ ↦ t ^ (1 - s)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) (1 - s) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto
        (fun t : ℝ ↦ (-(1 / (2 * s))) * (t⁻¹ * Real.log (q t)) * t ^ (1 - s))
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := -(1 / (2 * s)))).mul hslope_gt).mul hrpow0
      rwa [mul_zero] at h
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    dsimp [u]
    have hpow : t ^ (1 - s) = t * t ^ (-s) := by
      have : 1 - s = 1 + (-s) := by ring
      rw [this, Real.rpow_add ht0, Real.rpow_one]
    rw [hpow]; field_simp [ht0.ne']
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (f1 t - f2 t) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hlogd : HasDerivAt (fun x ↦ Real.log (q x)) ((2 * Real.cos α + 2 * t) / q t) t :=
      (hasDerivAt_quad α t).log (hq_pos t ht0.le).ne'
    have hrpowd : HasDerivAt (fun x : ℝ ↦ x ^ (-s)) (-s * t ^ (-s - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    convert ((hlogd.const_mul (-(1 / (2 * s)))).mul hrpowd) using 1
    dsimp [f1, f2]
    have hexp_eq : -s - 1 = -(s + 1) := by ring
    rw [hexp_eq]; field_simp [hs0.ne', (hq_pos t ht0.le).ne']; ring
  have htend : Tendsto u atTop (𝓝 0) := by
    set C : ℝ := (1 / (2 * s)) * (2 * ((2 / s) * (2 : ℝ) ^ (s / 2)))
    have hzero : Tendsto (fun t : ℝ ↦ C * t ^ (-(s / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s / 2)).const_mul C
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ioi_mem_atTop (2 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith [ht.out]
    have hq1 : 1 ≤ q t := by
      have : (1 - t) ^ 2 ≤ q t := by dsimp [q]; have := Real.neg_one_le_cos α; nlinarith
      exact (by nlinarith [ht.out] : 1 ≤ (1 - t) ^ 2).trans this
    have hq_le : q t ≤ (2 * t) ^ 2 := by dsimp [q]; have := Real.cos_le_one α; nlinarith [ht.out]
    have hlog_le : Real.log (q t) ≤ 2 * ((2 / s) * (2 * t) ^ (s / 2)) := by
      calc
        Real.log (q t) ≤ Real.log ((2 * t) ^ 2) := Real.log_le_log (hq_pos t ht0.le) hq_le
        _ = 2 * Real.log (2 * t) := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ 2 * ((1 / (s / 2)) * (2 * t) ^ (s / 2)) := by
          gcongr; exact log_le_div_mul_rpow_of_one_le (by linarith [ht.out]) (by linarith)
        _ = 2 * ((2 / s) * (2 * t) ^ (s / 2)) := by ring
    have hrpow_pos : 0 < t ^ (-s) := Real.rpow_pos_of_pos ht0 _
    have hlog_nn : 0 ≤ Real.log (q t) := Real.log_nonneg hq1
    rw [Real.norm_eq_abs]
    dsimp [u, C]
    have habs_u : |-(1 / (2 * s)) * Real.log (q t) * t ^ (-s)| =
        (1 / (2 * s)) * Real.log (q t) * t ^ (-s) := by
      have hnn : 0 ≤ (1 / (2 * s)) * Real.log (q t) * t ^ (-s) := by positivity
      calc
        |-(1 / (2 * s)) * Real.log (q t) * t ^ (-s)|
            = |-((1 / (2 * s)) * Real.log (q t) * t ^ (-s))| := by ring_nf
        _ = (1 / (2 * s)) * Real.log (q t) * t ^ (-s) := by rw [abs_neg, abs_of_nonneg hnn]
    rw [habs_u]
    calc
      (1 / (2 * s)) * Real.log (q t) * t ^ (-s)
          ≤ (1 / (2 * s)) * (2 * ((2 / s) * (2 * t) ^ (s / 2))) * t ^ (-s) := by gcongr
      _ = (1 / (2 * s)) * (2 * ((2 / s) * (2 : ℝ) ^ (s / 2))) *
          (t ^ (s / 2) * t ^ (-s)) := by rw [Real.mul_rpow (by norm_num) ht0.le]; ring
      _ = (1 / (2 * s)) * (2 * ((2 / s) * (2 : ℝ) ^ (s / 2))) * t ^ (-(s / 2)) := by
        rw [← Real.rpow_add ht0]; congr 2; ring
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hf1_int.sub hf2_int) htend
  rw [hu0, sub_zero, integral_sub hf1_int hf2_int, sub_eq_zero] at hibp
  rw [setIntegral_congr_fun measurableSet_Ioi hf1_eq, hibp]
  dsimp [f2]; rw [integral_const_mul]

private noncomputable def mellinAuxKernel (s α t : ℝ) : ℂ :=
  (exp (I * (((1 - s) * α : ℝ) : ℂ)) * ((t ^ (-s) : ℝ) : ℂ)) /
    ((1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ))

private noncomputable def mellinAuxKernelDeriv (s α t : ℝ) : ℂ :=
  I * exp (I * (((1 - s) * α : ℝ) : ℂ)) *
    (((((1 - s) * t ^ (-s) : ℝ) : ℂ) -
        (s : ℂ) * exp (I * (α : ℂ)) * ((t ^ (1 - s) : ℝ) : ℂ)) /
      ((1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)) ^ 2)

private lemma integrableOn_mellinAuxKernel {α s : ℝ} (hα : |α| < Real.pi)
    (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (mellinAuxKernel s α) (Ioi 0) volume := by
  have hc_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hα).1], by linarith [(abs_lt.mp hα).2]⟩
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (Real.cos (α / 2))⁻¹ * (t ^ ((1 - s) - 1) / (t + 1))) (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_div_add (1 - s) 1 (by linarith) (by linarith)
      zero_lt_one).const_mul _
  have hmeas : Measurable (mellinAuxKernel s α) := by
    unfold mellinAuxKernel
    have hm1 : Measurable (fun t : ℝ ↦ ((t ^ (-s) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (measurable_id.pow_const _)
    exact (hm1.const_mul _).div (by fun_prop)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hden := cos_half_mul_one_add_le_norm_one_add_exp_mul hα ht0.le
  unfold mellinAuxKernel
  rw [norm_div, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  calc
    t ^ (-s) / ‖(1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)‖
        ≤ t ^ (-s) / (Real.cos (α / 2) * (1 + t)) := by gcongr
    _ = (Real.cos (α / 2))⁻¹ * (t ^ ((1 - s) - 1) / (t + 1)) := by
      have : (1 - s) - 1 = -s := by ring
      rw [this]; field_simp [hc_pos.ne', show 1 + t ≠ 0 by linarith]; ring

private lemma hasDerivAt_mellinAuxKernel_alpha {s α t : ℝ} (hα : |α| < Real.pi) (ht : 0 < t) :
    HasDerivAt (fun x ↦ mellinAuxKernel s x t) (mellinAuxKernelDeriv s α t) α := by
  have hc : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hα).1], by linarith [(abs_lt.mp hα).2]⟩
  have hz_pos : 0 < ‖(1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)‖ :=
    lt_of_lt_of_le (by positivity) (cos_half_mul_one_add_le_norm_one_add_exp_mul hα ht.le)
  have hz_ne : (1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ) ≠ 0 := norm_pos_iff.mp hz_pos
  have hd_arg1 : HasDerivAt (fun x : ℝ ↦ I * (((1 - s) * x : ℝ) : ℂ))
      (I * ((1 - s : ℝ) : ℂ)) α := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - s) * x) (1 - s) α := by
      simpa using (hasDerivAt_id α).const_mul (1 - s)
    simpa using h1.ofReal_comp.const_mul I
  have hd_num := hd_arg1.cexp.mul_const ((t ^ (-s) : ℝ) : ℂ)
  have hd_arg2 : HasDerivAt (fun x : ℝ ↦ I * (x : ℂ)) I α := by
    simpa using (hasDerivAt_id α).ofReal_comp.const_mul I
  have hd_den : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + exp (I * (x : ℂ)) * (t : ℂ))
      ((exp (I * (α : ℂ)) * I) * (t : ℂ)) α := by
    simpa using (hd_arg2.cexp.mul_const (t : ℂ)).const_add (1 : ℂ)
  unfold mellinAuxKernel mellinAuxKernelDeriv
  convert hd_num.div hd_den hz_ne using 1
  have htpow : ((t ^ (1 - s) : ℝ) : ℂ) = ((t ^ (-s) : ℝ) : ℂ) * (t : ℂ) := by
    have : 1 - s = (-s) + 1 := by ring
    rw [this, Real.rpow_add ht, Real.rpow_one, ofReal_mul]
  rw [htpow]; push_cast; ring

private lemma integral_mellinAuxKernel_deriv_zero {α₀ s : ℝ} (hα₀ : |α₀| < Real.pi)
    (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (fun α ↦ ∫ t in Ioi (0 : ℝ), mellinAuxKernel s α t) 0 α₀ := by
  set r : ℝ := (Real.pi - |α₀|) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  set β : ℝ := (Real.pi + |α₀|) / 2
  have hβ_lt : β < Real.pi := by dsimp [β]; linarith
  have hc₀ : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [β]; linarith [abs_nonneg α₀, Real.pi_pos], by linarith⟩
  have hball_abs :
      ∀ α ∈ Metric.ball α₀ r, |α| < Real.pi ∧ Real.cos (β / 2) ≤ Real.cos (α / 2) := by
    intro α hα
    rw [Metric.mem_ball, Real.dist_eq] at hα
    have habs_le : |α| ≤ β := by
      have := abs_sub_abs_le_abs_sub α α₀; dsimp [r, β] at hα ⊢; linarith
    refine ⟨lt_of_le_of_lt habs_le hβ_lt, ?_⟩
    have habs_div : |α / 2| = |α| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.cos_abs (α / 2), habs_div]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by linarith)
  set B : ℝ → ℝ := fun t ↦ (Real.cos (β / 2) ^ 2)⁻¹ * (t ^ ((1 - s) - 1) / (t + 1))
  have hB_int : IntegrableOn B (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_div_add (1 - s) 1 (by linarith) (by linarith)
      zero_lt_one).const_mul _
  have hmeas_F : ∀ᶠ α in 𝓝 α₀,
      AEStronglyMeasurable (mellinAuxKernel s α) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds α₀ hr] with α hα
    exact (integrableOn_mellinAuxKernel (hball_abs α hα).1 hs0 hs1).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (mellinAuxKernelDeriv s α₀) (volume.restrict (Ioi 0)) := by
    unfold mellinAuxKernelDeriv
    have hm1 := Complex.measurable_ofReal.comp ((measurable_id.pow_const (-s)).const_mul (1 - s))
    have hm2 := Complex.measurable_ofReal.comp (measurable_id.pow_const (1 - s))
    exact (((hm1.sub (hm2.const_mul _)).div (by fun_prop)).const_mul _).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α ∈ Metric.ball α₀ r, ‖mellinAuxKernelDeriv s α t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht α hα
    have ht0 : 0 < t := ht
    obtain ⟨hα_pi, hcos_le⟩ := hball_abs α hα
    have hden_le : Real.cos (β / 2) * (1 + t) ≤ ‖(1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)‖ :=
      (mul_le_mul_of_nonneg_right hcos_le (by linarith)).trans
        (cos_half_mul_one_add_le_norm_one_add_exp_mul hα_pi ht0.le)
    have hnum_le :
        ‖(((1 - s) * t ^ (-s) : ℝ) : ℂ) -
            (s : ℂ) * exp (I * (α : ℂ)) * ((t ^ (1 - s) : ℝ) : ℂ)‖ ≤
          t ^ (-s) * (1 + t) := by
      have hr2 : 0 < t ^ (1 - s) := Real.rpow_pos_of_pos ht0 _
      have htpow : t ^ (1 - s) = t ^ (-s) * t := by
        have : 1 - s = (-s) + 1 := by ring
        rw [this, Real.rpow_add ht0, Real.rpow_one]
      calc
        ‖(((1 - s) * t ^ (-s) : ℝ) : ℂ) -
            (s : ℂ) * exp (I * (α : ℂ)) * ((t ^ (1 - s) : ℝ) : ℂ)‖
            ≤ ‖(((1 - s) * t ^ (-s) : ℝ) : ℂ)‖ +
              ‖(s : ℂ) * exp (I * (α : ℂ)) * ((t ^ (1 - s) : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = (1 - s) * t ^ (-s) + s * t ^ (1 - s) := by
          have hr1 : 0 < t ^ (-s) := Real.rpow_pos_of_pos ht0 _
          rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul, norm_mul,
            norm_exp_I_mul_ofReal, mul_one, norm_real, norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hs0, abs_of_pos hr2]
        _ ≤ 1 * t ^ (-s) + 1 * (t ^ (-s) * t) := by
          have hr1 : 0 < t ^ (-s) := Real.rpow_pos_of_pos ht0 _
          rw [htpow]; gcongr; linarith
        _ = t ^ (-s) * (1 + t) := by ring
    unfold mellinAuxKernelDeriv
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_exp_I_mul_ofReal, one_mul, norm_div, norm_pow]
    calc
      ‖(((1 - s) * t ^ (-s) : ℝ) : ℂ) -
            (s : ℂ) * exp (I * (α : ℂ)) * ((t ^ (1 - s) : ℝ) : ℂ)‖ /
          ‖(1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)‖ ^ 2
          ≤ (t ^ (-s) * (1 + t)) / (Real.cos (β / 2) * (1 + t)) ^ 2 := by gcongr
      _ = B t := by
        dsimp [B]
        have : (1 - s) - 1 = -s := by ring
        rw [this]; field_simp [hc₀.ne', show 1 + t ≠ 0 by linarith]; ring
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ α ∈ Metric.ball α₀ r,
        HasDerivAt (fun x ↦ mellinAuxKernel s x t) (mellinAuxKernelDeriv s α t) α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht α hα
    exact hasDerivAt_mellinAuxKernel_alpha (hball_abs α hα).1 ht
  obtain ⟨hF'_int, hderiv_int⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds α₀ hr) hmeas_F
      (integrableOn_mellinAuxKernel hα₀ hs0 hs1) hmeas_F' hbound hB_int hdiff
  set F : ℝ → ℂ := fun t ↦ ((t ^ (1 - s) : ℝ) : ℂ) / ((1 : ℂ) + exp (I * (α₀ : ℂ)) * (t : ℂ))
  set F' : ℝ → ℂ := fun t ↦
    ((((1 - s) * t ^ (-s) : ℝ) : ℂ) -
        (s : ℂ) * exp (I * (α₀ : ℂ)) * ((t ^ (1 - s) : ℝ) : ℂ)) /
      ((1 : ℂ) + exp (I * (α₀ : ℂ)) * (t : ℂ)) ^ 2
  have hc_const : I * exp (I * (((1 - s) * α₀ : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero I_ne_zero (exp_ne_zero _)
  have hF'_int_on : IntegrableOn F' (Ioi 0) volume := by
    refine (hF'_int.const_mul (I * exp (I * (((1 - s) * α₀ : ℝ) : ℂ)))⁻¹).congr ?_
    filter_upwards with t
    exact inv_mul_cancel_left₀ hc_const (F' t)
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow (by linarith : 1 - s ≠ 0)]
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    have hc_num : ContinuousAt (fun t : ℝ ↦ ((t ^ (1 - s) : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const 0 (1 - s) (Or.inr (by linarith)))
    exact (hc_num.div (by fun_prop) (by simp)).continuousWithinAt
  have hc_α0 : 0 < Real.cos (α₀ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hα₀).1], by linarith [(abs_lt.mp hα₀).2]⟩
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hz_pos : 0 < ‖(1 : ℂ) + exp (I * (α₀ : ℂ)) * (t : ℂ)‖ :=
      lt_of_lt_of_le (by positivity) (cos_half_mul_one_add_le_norm_one_add_exp_mul hα₀ ht0.le)
    have hd1 := (Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht0.ne')).ofReal_comp
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + exp (I * (α₀ : ℂ)) * (x : ℂ))
        (exp (I * (α₀ : ℂ))) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_mul (exp (I * (α₀ : ℂ)))).const_add 1
    convert hd1.div hd2 (norm_pos_iff.mp hz_pos) using 1
    dsimp [F']
    have hexp_eq : (1 - s) - 1 = -s := by ring
    have htpow : ((t ^ (1 - s) : ℝ) : ℂ) = ((t ^ (-s) : ℝ) : ℂ) * (t : ℂ) := by
      have : 1 - s = (-s) + 1 := by ring
      rw [this, Real.rpow_add ht0, Real.rpow_one, ofReal_mul]
    rw [hexp_eq, htpow]; push_cast; ring
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ ↦ (Real.cos (α₀ / 2))⁻¹ * t ^ (-s)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hs0).const_mul (Real.cos (α₀ / 2))⁻¹
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    have ht0 : 0 < t := ht
    dsimp [F]
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hden := cos_half_mul_one_add_le_norm_one_add_exp_mul hα₀ ht0.le
    calc
      t ^ (1 - s) / ‖(1 : ℂ) + exp (I * (α₀ : ℂ)) * (t : ℂ)‖
          ≤ t ^ (1 - s) / (Real.cos (α₀ / 2) * t) := by gcongr; linarith
      _ = (Real.cos (α₀ / 2))⁻¹ * (t ^ (1 - s) * t⁻¹) := by field_simp [hc_α0.ne', ht0.ne']
      _ = (Real.cos (α₀ / 2))⁻¹ * t ^ (-s) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; congr 2; ring
  have hint_F' : ∫ t in Ioi (0 : ℝ), F' t = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int_on hF_tend, hF0, sub_zero]
  have hint_zero : ∫ t in Ioi (0 : ℝ), mellinAuxKernelDeriv s α₀ t = 0 := by
    change ∫ t in Ioi (0 : ℝ), (I * exp (I * (((1 - s) * α₀ : ℝ) : ℂ))) * F' t = 0
    rw [integral_const_mul, hint_F', mul_zero]
  rwa [hint_zero] at hderiv_int

private lemma integral_mellinAuxKernel_eq {α s : ℝ} (hα : |α| < Real.pi)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Ioi (0 : ℝ), mellinAuxKernel s α t) =
      ((Real.pi / Real.sin (Real.pi * s) : ℝ) : ℂ) := by
  set K : ℝ → ℂ := fun x ↦ ∫ t in Ioi (0 : ℝ), mellinAuxKernel s x t
  have hdiff : DifferentiableOn ℝ K (Ioo (-Real.pi) Real.pi) := fun x hx ↦
    (integral_mellinAuxKernel_deriv_zero (abs_lt.mpr hx) hs0 hs1).differentiableAt
      |>.differentiableWithinAt
  have hderiv0 : EqOn (deriv K) 0 (Ioo (-Real.pi) Real.pi) := fun x hx ↦
    (integral_mellinAuxKernel_deriv_zero (abs_lt.mpr hx) hs0 hs1).deriv
  have hconst : K α = K 0 :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo hdiff hderiv0
      (abs_lt.mp hα) ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  change K α = _
  rw [hconst]
  have hK0 : K 0 = ((∫ t in Ioi (0 : ℝ), t ^ ((1 - s) - 1) / (t + 1) : ℝ) : ℂ) := by
    dsimp [K]
    have htau :=
      TauCeti.integrableOn_rpow_div_add (1 - s) 1 (by linarith) (by linarith) zero_lt_one
    have hcongr :
        (∫ t in Ioi (0 : ℝ), mellinAuxKernel s 0 t) =
          ∫ t in Ioi (0 : ℝ), Complex.ofRealCLM (t ^ ((1 - s) - 1) / (t + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      unfold mellinAuxKernel
      have : (1 - s) - 1 = -s := by ring
      rw [this]; simp [add_comm (1 : ℂ), add_comm t 1]
    rw [hcongr]
    exact Complex.ofRealCLM.integral_comp_comm htau
  rw [hK0, TauCeti.integral_rpow_div_add (1 - s) 1 (by linarith) (by linarith) zero_lt_one]
  congr 1
  rw [Real.one_rpow, one_mul]
  have hsin : Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi * s) := by
    calc
      Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi - Real.pi * s) := by ring_nf
      _ = Real.sin (Real.pi * s) := Real.sin_pi_sub _
  rw [hsin]

private lemma mellin_log_of_mem_Ioo {θ s : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi))
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Ioi (0 : ℝ),
      Real.log ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))) =
    Real.pi / (s * Real.sin (Real.pi * s)) * Real.cos (s * (θ - Real.pi)) := by
  set α : ℝ := θ - Real.pi
  have hα : |α| < Real.pi :=
    abs_lt.mpr ⟨by dsimp [α]; linarith [hθ.1], by dsimp [α]; linarith [hθ.2]⟩
  have hθ_eq : θ = Real.pi + α := by dsimp [α]; ring
  rw [hθ_eq, mellin_ibp_of_abs_lt_pi hα hs0 hs1]
  have hre_eq : EqOn
      (fun t : ℝ ↦ ((t + Real.cos α) / (1 + 2 * t * Real.cos α + t ^ 2)) * t ^ (-s))
      (fun t : ℝ ↦ (exp (I * ((s * α : ℝ) : ℂ)) * mellinAuxKernel s α t).re) (Ioi 0) := by
    intro t _
    dsimp only
    unfold mellinAuxKernel
    have hexp : exp (I * ((s * α : ℝ) : ℂ)) * exp (I * (((1 - s) * α : ℝ) : ℂ)) =
        exp (I * (α : ℂ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [← mul_div_assoc, ← mul_assoc, hexp]
    set z : ℂ := (1 : ℂ) + exp (I * (α : ℂ)) * (t : ℂ)
    have hns : normSq z = 1 + 2 * t * Real.cos α + t ^ 2 := normSq_one_add_exp_mul α t
    have hw : exp (I * (α : ℂ)) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
      rw [mul_comm I (α : ℂ), exp_mul_I, ofReal_cos, ofReal_sin]
    have hz_form : z = ((1 + Real.cos α * t : ℝ) : ℂ) + ((Real.sin α * t : ℝ) : ℂ) * I := by
      dsimp [z]; rw [hw]; push_cast; ring
    have hprod_re : (exp (I * (α : ℂ)) * ((t ^ (-s) : ℝ) : ℂ) * (starRingEnd ℂ) z).re =
        (t + Real.cos α) * t ^ (-s) := by
      rw [hw, hz_form]
      simp only [map_add, map_mul, conj_ofReal, conj_I, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
      calc
        _ = (t * (Real.cos α ^ 2 + Real.sin α ^ 2) + Real.cos α) * t ^ (-s) := by ring
        _ = (t + Real.cos α) * t ^ (-s) := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hrhs : ((exp (I * (α : ℂ)) * ((t ^ (-s) : ℝ) : ℂ)) / z).re =
        ((t + Real.cos α) / (1 + 2 * t * Real.cos α + t ^ 2)) * t ^ (-s) := by
      rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_re, hprod_re, ofReal_re, ofReal_im,
        hns, mul_zero, sub_zero]
      ring
    exact hrhs.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hre_eq]
  have hint_c : IntegrableOn
      (fun t : ℝ ↦ exp (I * ((s * α : ℝ) : ℂ)) * mellinAuxKernel s α t) (Ioi 0) volume :=
    (integrableOn_mellinAuxKernel hα hs0 hs1).const_mul _
  have hre_comm :
      (∫ t in Ioi (0 : ℝ), (exp (I * ((s * α : ℝ) : ℂ)) * mellinAuxKernel s α t).re) =
        (∫ t in Ioi (0 : ℝ), exp (I * ((s * α : ℝ) : ℂ)) * mellinAuxKernel s α t).re :=
    Complex.reCLM.integral_comp_comm hint_c
  rw [hre_comm, integral_const_mul, integral_mellinAuxKernel_eq hα hs0 hs1]
  have hexp_s : exp (I * ((s * α : ℝ) : ℂ)) =
      (Real.cos (s * α) : ℂ) + (Real.sin (s * α) : ℂ) * I := by
    rw [mul_comm I, exp_mul_I, ofReal_cos, ofReal_sin]
  rw [hexp_s]
  simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im]
  have : α = Real.pi + α - Real.pi := by ring
  rw [this]; field_simp [hs0.ne']; ring

private lemma continuous_mellin_log {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Continuous (fun θ : ℝ ↦
      ∫ t in Ioi (0 : ℝ),
        Real.log ‖(1 : ℂ) - exp (I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))) := by
  refine continuous_of_dominated
    (fun θ ↦ (measurable_mellinLogIntegrand θ s).aestronglyMeasurable) ?_
    (integrable_mellinLogMajorant hs0 hs1).integrableOn ?_
  · intro θ
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae ae_ne_one] with t ht ht1
    exact norm_mellinLogIntegrand_le_majorant θ hs0 ht ht1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae ae_ne_one] with t ht ht1
    refine Continuous.mul ?_ continuous_const
    refine Continuous.log (by fun_prop) fun θ ↦ ?_
    have hpos : 0 < |1 - t| := abs_pos.mpr (sub_ne_zero.mpr ht1.symm)
    exact (lt_of_lt_of_le hpos (abs_sub_le_norm_one_sub_exp_mul θ ht.out.le)).ne'

/-- Oberhettinger's Mellin-logarithmic identity on the fundamental interval $\theta \in [0, 2\pi]$
for $0 < s < 1$. -/
theorem mellin_log_norm_one_sub_exp_mul_of_mem_Icc {θ s : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))) =
    Real.pi / (s * Real.sin (Real.pi * s)) * Real.cos (s * (θ - Real.pi)) := by
  have hcl : closure (Ioo (0 : ℝ) (2 * Real.pi)) = Icc 0 (2 * Real.pi) :=
    closure_Ioo (by linarith [Real.pi_pos])
  have heq : EqOn
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.log ‖(1 : ℂ) - exp (I * (x : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1)))
      (fun x : ℝ ↦ Real.pi / (s * Real.sin (Real.pi * s)) * Real.cos (s * (x - Real.pi)))
      (closure (Ioo 0 (2 * Real.pi))) :=
    Set.EqOn.closure (fun x hx ↦ mellin_log_of_mem_Ioo hx hs0 hs1)
      (continuous_mellin_log hs0 hs1) (by fun_prop)
  rw [hcl] at heq
  exact heq hθ

/-- Oberhettinger's Mellin-logarithmic identity for all $\theta \in \mathbb{R}$ and
$0 < s < 1$. -/
theorem mellin_log_norm_one_sub_exp_mul (θ : ℝ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)‖ * t ^ (-(s + 1))) =
    Real.pi / (s * Real.sin (Real.pi * s)) *
      Real.cos (s * (θ - Real.pi - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ))) := by
  set k : ℤ := ⌊θ / (2 * Real.pi)⌋
  set θ' : ℝ := θ - 2 * Real.pi * (k : ℝ)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hθ'_nonneg : 0 ≤ θ' := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
    dsimp [θ', k]; linarith
  have hθ'_lt : θ' < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    dsimp [θ', k]; linarith
  have hexp : exp (I * (θ : ℂ)) = exp (I * (θ' : ℂ)) := by
    have hθ_decomp : (θ : ℂ) = (θ' : ℂ) + (k : ℂ) * (2 * Real.pi : ℂ) := by
      dsimp [θ']; push_cast; ring
    rw [hθ_decomp, mul_add, exp_add]
    have hper : exp (I * ((k : ℂ) * (2 * Real.pi : ℂ))) = 1 := by
      have : I * ((k : ℂ) * (2 * Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * I) := by ring
      rw [this, exp_intCast_mul, exp_two_pi_mul_I, one_zpow]
    rw [hper, mul_one]
  simp_rw [hexp]
  rw [mellin_log_norm_one_sub_exp_mul_of_mem_Icc ⟨hθ'_nonneg, hθ'_lt.le⟩ hs0 hs1]
  dsimp [θ', k]; ring_nf

end MellinLog

end Complex

namespace Polynomial

open MeasureTheory Filter Set
open scoped Topology

section Obrechkoff

private lemma eval_pos_of_nonneg_coeff {f : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < f.eval t := by
  have hc0_ne : f.coeff 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero] at h0
  have hc0_pos : 0 < f.coeff 0 := lt_of_le_of_ne (hcoeff 0) hc0_ne.symm
  rw [eval_eq_sum_range]
  calc
    0 < f.coeff 0 * t ^ 0 := by simpa using hc0_pos
    _ ≤ ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * t ^ k :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (hcoeff k) (pow_nonneg ht k))
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))

private lemma eval_map_real_to_complex (f : ℝ[X]) (t : ℝ) :
    eval (t : ℂ) (f.map (algebraMap ℝ ℂ)) = Complex.ofReal (f.eval t) := by
  change (f.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ t) = algebraMap ℝ ℂ (f.eval t)
  exact eval_map_apply (algebraMap ℝ ℂ) t

private lemma norm_eval_map_complex_le {f : ℝ[X]} (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (z : ℂ) :
    ‖eval z (f.map (algebraMap ℝ ℂ))‖ ≤ f.eval ‖z‖ := by
  rw [eval_map, eval₂_eq_sum_range, eval_eq_sum_range]
  calc
    ‖∑ k ∈ Finset.range (f.natDegree + 1), algebraMap ℝ ℂ (f.coeff k) * z ^ k‖
        ≤ ∑ k ∈ Finset.range (f.natDegree + 1), ‖algebraMap ℝ ℂ (f.coeff k) * z ^ k‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * ‖z‖ ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hcoeff k), norm_pow]

/-- A polynomial $f \in \mathbb{R}[X]$ with nonnegative coefficients and $f(0) \neq 0$ has zero
complex roots satisfying $|\mathrm{arg}\,\zeta| \le 0$. -/
theorem card_roots_arg_eq_zero_of_nonneg_coeff {f : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0) :
    ((f.map (algebraMap ℝ ℂ)).roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ 0)).card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro ζ hζ harg
  have hroot : eval ζ (f.map (algebraMap ℝ ℂ)) = 0 := isRoot_of_mem_roots hζ
  have harg0 : Complex.arg ζ = 0 := abs_nonpos_iff.mp harg
  have hζ_eq : ζ = (‖ζ‖ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [harg0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
    exact h.symm
  rw [hζ_eq, eval_map_real_to_complex, Complex.ofReal_eq_zero] at hroot
  exact (eval_pos_of_nonneg_coeff hcoeff h0 (norm_nonneg ζ)).ne' hroot

private lemma root_ne_zero_and_pos_abs_arg {f : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0)
    {ζ : ℂ} (hζ : ζ ∈ (f.map (algebraMap ℝ ℂ)).roots) :
    ζ ≠ 0 ∧ 0 < |Complex.arg ζ| := by
  have hnil : (f.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ |Complex.arg z| ≤ 0) = 0 :=
    Multiset.card_eq_zero.mp (card_roots_arg_eq_zero_of_nonneg_coeff hcoeff h0)
  have hpos : 0 < |Complex.arg ζ| := not_le.mp fun hle ↦ by
    have hmem : ζ ∈ (f.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ |Complex.arg z| ≤ 0) :=
      Multiset.mem_filter.mpr ⟨hζ, hle⟩
    rw [hnil] at hmem
    exact Multiset.notMem_zero ζ hmem
  exact ⟨by rintro rfl; simp at hpos, hpos⟩

private lemma eval_map_eq_eval_zero_mul_prod {f : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0) (z : ℂ) :
    eval z (f.map (algebraMap ℝ ℂ)) =
      Complex.ofReal (f.eval 0) *
        ((f.map (algebraMap ℝ ℂ)).roots.map fun ζ : ℂ ↦ 1 - z * ζ⁻¹).prod := by
  set p : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have heval : ∀ w : ℂ, p.eval w =
      p.leadingCoeff *
        ((p.roots.map fun ζ : ℂ ↦ -ζ).prod * (p.roots.map fun ζ : ℂ ↦ 1 - w * ζ⁻¹).prod) := by
    intro w
    have h1 := congrArg (eval w) hfac.symm
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at h1
    have hmap : p.roots.map ((eval w) ∘ fun a : ℂ ↦ X - C a) =
        p.roots.map (fun ζ : ℂ ↦ (-ζ) * (1 - w * ζ⁻¹)) :=
      Multiset.map_congr rfl fun ζ hζ ↦ by
        have hζ0 : ζ ≠ 0 := (root_ne_zero_and_pos_abs_arg hcoeff h0 hζ).1
        simp only [Function.comp_apply, eval_sub, eval_X, eval_C]; field_simp [hζ0]; ring
    rw [h1, hmap, Multiset.prod_map_mul]
  have heval0 : p.eval 0 = p.leadingCoeff * (p.roots.map fun ζ : ℂ ↦ -ζ).prod := by
    have hprod1 : (p.roots.map fun ζ : ℂ ↦ (1 : ℂ) - 0 * ζ⁻¹).prod = 1 := by simp
    have h0' := heval 0
    rw [hprod1, mul_one] at h0'
    exact h0'
  have hp0 : p.eval 0 = Complex.ofReal (f.eval 0) := eval_map_real_to_complex f 0
  rw [heval z, ← mul_assoc, ← heval0, hp0]

private lemma integrableOn_Ioi_comp_div_rpow {g : ℝ → ℝ} {r s : ℝ}
    (hr : 0 < r)
    (hg : IntegrableOn (fun u : ℝ ↦ g u * u ^ (-(s + 1))) (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ g (t / r) * t ^ (-(s + 1))) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), g (t / r) * t ^ (-(s + 1))) =
        r ^ (-s) * ∫ u in Ioi (0 : ℝ), g u * u ^ (-(s + 1)) := by
  set h : ℝ → ℝ := fun u ↦ g u * u ^ (-(s + 1))
  have hh_ind : Integrable ((Ioi (0 : ℝ)).indicator h) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hind_eq : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ g (t / r) * t ^ (-(s + 1))) =
      fun t : ℝ ↦ r ^ (-(s + 1)) * (Ioi (0 : ℝ)).indicator h (t / r) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have htr : t / r ∈ Ioi (0 : ℝ) := div_pos ht hr
      simp only [indicator_of_mem ht, indicator_of_mem htr, h]
      have hpow : t ^ (-(s + 1)) = r ^ (-(s + 1)) * (t / r) ^ (-(s + 1)) := by
        rw [← Real.mul_rpow hr.le htr.out.le, mul_div_cancel₀ _ hr.ne']
      rw [hpow]; ring
    · have htr : t / r ∉ Ioi (0 : ℝ) := fun hpos ↦ ht ((div_pos_iff_of_pos_right hr).mp hpos)
      simp [indicator_of_notMem ht, indicator_of_notMem htr]
  have hint_scaled : IntegrableOn (fun t : ℝ ↦ g (t / r) * t ^ (-(s + 1))) (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi, hind_eq]
    exact (hh_ind.comp_div hr.ne').const_mul _
  refine ⟨hint_scaled, ?_⟩
  rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_const_mul,
    Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul, integral_indicator measurableSet_Ioi,
    ← mul_assoc]
  congr 1
  calc
    r ^ (-(s + 1)) * r = r ^ (-(s + 1)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = r ^ (-s) := by rw [← Real.rpow_add hr]; congr 1; ring

private lemma one_sub_exp_mul_inv_eq_polar {ζ : ℂ} (hζ : ζ ≠ 0) (φ t : ℝ) :
    (1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ) * ζ⁻¹ =
      (1 : ℂ) -
        Complex.exp (Complex.I * ((φ - Complex.arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) := by
  have hpolar : ζ = (‖ζ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) := by
    rw [mul_comm Complex.I]; exact (Complex.norm_mul_exp_arg_mul_I ζ).symm
  have hnorm_ne : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ)
  congr 1; rw [eq_comm]; apply mul_right_cancel₀ hζ
  rw [inv_mul_cancel_right₀ hζ]
  have hmul_rhs :
      Complex.exp (Complex.I * ((φ - Complex.arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) * ζ =
        Complex.exp (Complex.I * ((φ - Complex.arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) *
          ((‖ζ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ))) :=
    congrArg _ hpolar
  rw [hmul_rhs]
  have hexp : Complex.exp (Complex.I * ((φ - Complex.arg ζ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    Complex.exp (Complex.I * ((φ - Complex.arg ζ : ℝ) : ℂ)) * ((t / ‖ζ‖ : ℝ) : ℂ) *
        ((‖ζ‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ)))
        = (Complex.exp (Complex.I * ((φ - Complex.arg ζ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Complex.arg ζ : ℂ))) *
          (((t / ‖ζ‖ : ℝ) : ℂ) * (‖ζ‖ : ℂ)) := by ring
    _ = Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ) := by
      rw [hexp, Complex.ofReal_div, div_mul_cancel₀ _ hnorm_ne]

private lemma log_norm_one_sub_exp_neg (ψ u : ℝ) :
    Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) * (u : ℂ)‖ =
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)‖ := by
  rw [Complex.norm_one_sub_exp_mul_eq_sqrt, Complex.norm_one_sub_exp_mul_eq_sqrt, Real.cos_neg]

private lemma log_norm_one_sub_exp_abs (ψ u : ℝ) :
    Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((|ψ| : ℝ) : ℂ)) * (u : ℂ)‖ =
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)‖ := by
  rcases le_total 0 ψ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, log_norm_one_sub_exp_neg]

private noncomputable def rootMellinDiff (γ s : ℝ) (ζ : ℂ) : ℝ :=
  ∫ t in Ioi (0 : ℝ),
    (2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ -
        Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖ -
        Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖) *
      t ^ (-(s + 1))

private lemma rootMellinDiff_eq {ζ : ℂ} (hζ : ζ ≠ 0) (harg : 0 < |Complex.arg ζ|)
    {γ s : ℝ} (hγ0 : 0 < γ) (hγpi : γ < Real.pi) (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn
        (fun t : ℝ ↦
          (2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ -
              Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖ -
              Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖) *
            t ^ (-(s + 1)))
        (Ioi 0) volume ∧
      rootMellinDiff γ s ζ =
        ‖ζ‖ ^ (-s) * (Real.pi / (s * Real.sin (Real.pi * s))) *
          (2 * Real.cos (s * (|Complex.arg ζ| - Real.pi)) -
            Real.cos (s * (γ + |Complex.arg ζ| - Real.pi)) -
            Real.cos (s * (|γ - (|Complex.arg ζ|)| - Real.pi))) := by
  set θ : ℝ := |Complex.arg ζ|
  have hθ_le : θ ≤ Real.pi := Complex.abs_arg_le_pi ζ
  set L : ℝ → ℝ → ℝ := fun ψ u ↦
    Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)‖
  have h0_eq : ∀ t : ℝ, Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ = L (-Complex.arg ζ) (t / ‖ζ‖) := by
    intro t
    have h := one_sub_exp_mul_inv_eq_polar hζ 0 t
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_sub] at h
    rw [h]
  have h1_eq : ∀ t : ℝ,
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖ =
        L (γ - Complex.arg ζ) (t / ‖ζ‖) :=
    fun t ↦ congrArg (fun z : ℂ ↦ Real.log ‖z‖) (one_sub_exp_mul_inv_eq_polar hζ γ t)
  have h2_eq : ∀ t : ℝ,
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖ =
        L (-γ - Complex.arg ζ) (t / ‖ζ‖) :=
    fun t ↦ congrArg (fun z : ℂ ↦ Real.log ‖z‖) (one_sub_exp_mul_inv_eq_polar hζ (-γ) t)
  have hL_neg : ∀ ψ u : ℝ, L (-ψ) u = L ψ u := log_norm_one_sub_exp_neg
  have hL_abs : ∀ ψ u : ℝ, L |ψ| u = L ψ u := log_norm_one_sub_exp_abs
  have hsymm : ∀ u : ℝ,
      2 * L (-Complex.arg ζ) u - L (γ - Complex.arg ζ) u - L (-γ - Complex.arg ζ) u =
        2 * L θ u - L (γ + θ) u - L |γ - θ| u := by
    intro u
    have hL0 : L (-Complex.arg ζ) u = L θ u := by
      dsimp [θ]; rw [hL_neg, hL_abs]
    rw [hL0]
    rcases le_total 0 (Complex.arg ζ) with hnonneg | hnonpos
    · have hθ_val : θ = Complex.arg ζ := abs_of_nonneg hnonneg
      rw [← hθ_val]
      have hneg1 : L (-γ - θ) u = L (γ + θ) u := by
        have : -γ - θ = -(γ + θ) := by ring
        rw [this, hL_neg]
      rw [hneg1, ← hL_abs (γ - θ) u]; ring
    · have hθ_val : Complex.arg ζ = -θ := by dsimp [θ]; rw [abs_of_nonpos hnonpos]; ring
      rw [hθ_val]
      have heq1 : γ - -θ = γ + θ := by ring
      have heq2 : -γ - -θ = -(γ - θ) := by ring
      rw [heq1, heq2, hL_neg, ← hL_abs (γ - θ) u]
  set g : ℝ → ℝ := fun u ↦ 2 * L θ u - L (γ + θ) u - L |γ - θ| u
  have hi1 : IntegrableOn (fun u : ℝ ↦ 2 * (L θ u * u ^ (-(s + 1)))) (Ioi 0) volume :=
    (Complex.integrableOn_log_norm_one_sub_exp_mul_rpow θ hs0 hs1).const_mul 2
  have hi2 : IntegrableOn (fun u : ℝ ↦ L (γ + θ) u * u ^ (-(s + 1))) (Ioi 0) volume :=
    Complex.integrableOn_log_norm_one_sub_exp_mul_rpow (γ + θ) hs0 hs1
  have hi3 : IntegrableOn (fun u : ℝ ↦ L |γ - θ| u * u ^ (-(s + 1))) (Ioi 0) volume :=
    Complex.integrableOn_log_norm_one_sub_exp_mul_rpow |γ - θ| hs0 hs1
  have hg_int : IntegrableOn (fun u : ℝ ↦ g u * u ^ (-(s + 1))) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((hi1.sub hi2).sub hi3) (fun u _ ↦ by dsimp [g]; ring)
      measurableSet_Ioi
  obtain ⟨hint_t, hscale⟩ := integrableOn_Ioi_comp_div_rpow (norm_pos_iff.mpr hζ) hg_int
  have hfun_eq : (fun t : ℝ ↦
      (2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ -
          Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖ -
          Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖) *
        t ^ (-(s + 1))) = fun t : ℝ ↦ g (t / ‖ζ‖) * t ^ (-(s + 1)) := by
    ext t; rw [h0_eq, h1_eq, h2_eq, hsymm]
  rw [hfun_eq]
  refine ⟨hint_t, ?_⟩
  unfold rootMellinDiff
  rw [hfun_eq, hscale]
  have hg_split : (∫ u in Ioi (0 : ℝ), g u * u ^ (-(s + 1))) =
      2 * (∫ u in Ioi (0 : ℝ), L θ u * u ^ (-(s + 1))) -
        (∫ u in Ioi (0 : ℝ), L (γ + θ) u * u ^ (-(s + 1))) -
        (∫ u in Ioi (0 : ℝ), L |γ - θ| u * u ^ (-(s + 1))) := by
    have hi12 : IntegrableOn
        (fun u : ℝ ↦ 2 * (L θ u * u ^ (-(s + 1))) - L (γ + θ) u * u ^ (-(s + 1)))
        (Ioi 0) volume := hi1.sub hi2
    have hrew : (fun u : ℝ ↦ g u * u ^ (-(s + 1))) =
        fun u : ℝ ↦ (2 * (L θ u * u ^ (-(s + 1))) - L (γ + θ) u * u ^ (-(s + 1))) -
          L |γ - θ| u * u ^ (-(s + 1)) := by ext u; dsimp [g]; ring
    rw [hrew, integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
  rw [hg_split,
    Complex.mellin_log_norm_one_sub_exp_mul_of_mem_Icc ⟨harg.le, by linarith⟩ hs0 hs1,
    Complex.mellin_log_norm_one_sub_exp_mul_of_mem_Icc ⟨by linarith, by linarith⟩ hs0 hs1,
    Complex.mellin_log_norm_one_sub_exp_mul_of_mem_Icc ⟨abs_nonneg _, by
      rw [abs_le]; constructor <;> linarith⟩ hs0 hs1]
  ring

private lemma tendsto_one_sub_cos_div_sq (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (1 - Real.cos (s * c)) / s ^ 2) (𝓝[>] 0) (𝓝 (c ^ 2 / 2)) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (s * (c / 2))) (c / 2) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).mul_const (c / 2)).sin using 1
    simp
  have hsl0 : Tendsto (fun s : ℝ ↦ s⁻¹ * Real.sin (s * (c / 2))) (𝓝[≠] 0) (𝓝 (c / 2)) := by
    simpa using hd.tendsto_slope_zero
  have hsl : Tendsto (fun s : ℝ ↦ s⁻¹ * Real.sin (s * (c / 2))) (𝓝[>] 0) (𝓝 (c / 2)) :=
    hsl0.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
  have hsq : Tendsto (fun s : ℝ ↦ 2 * (s⁻¹ * Real.sin (s * (c / 2))) ^ 2)
      (𝓝[>] 0) (𝓝 (c ^ 2 / 2)) := by
    convert (hsl.pow 2).const_mul 2 using 2; ring
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs.out.ne'
  have hcos : 1 - Real.cos (s * c) = 2 * Real.sin (s * (c / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (s * (c / 2))
    have hsc : 2 * (s * (c / 2)) = s * c := by ring
    rw [hsc] at h1
    linarith [Real.cos_sq' (s * (c / 2))]
  rw [hcos]; field_simp [hs0]

private lemma tendsto_rootMellinDiff {ζ : ℂ} (hζ : ζ ≠ 0) (harg : 0 < |Complex.arg ζ|)
    {γ : ℝ} (hγ0 : 0 < γ) (hγpi : γ < Real.pi) :
    Tendsto (fun s : ℝ ↦ rootMellinDiff γ s ζ) (𝓝[>] 0)
      (𝓝 (γ ^ 2 - Real.pi * (γ - |Complex.arg ζ| + |γ - (|Complex.arg ζ|)|))) := by
  set θ : ℝ := |Complex.arg ζ|
  set A : ℝ := θ - Real.pi
  set B : ℝ := γ + θ - Real.pi
  set C : ℝ := |γ - θ| - Real.pi
  have hrpow : Tendsto (fun s : ℝ ↦ ‖ζ‖ ^ (-s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ ↦ ‖ζ‖ ^ (-s)) := by
      have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      fun_prop (disch := positivity)
    have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto
    rw [neg_zero, Real.rpow_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsin_slope : Tendsto (fun s : ℝ ↦ s⁻¹ * Real.sin (Real.pi * s)) (𝓝[>] 0) (𝓝 Real.pi) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s)) Real.pi 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul Real.pi).sin using 1
      simp
    have hsl0 : Tendsto (fun s : ℝ ↦ s⁻¹ * Real.sin (Real.pi * s)) (𝓝[≠] 0) (𝓝 Real.pi) := by
      simpa using hd.tendsto_slope_zero
    exact hsl0.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
  have hpref : Tendsto (fun s : ℝ ↦ Real.pi / (s⁻¹ * Real.sin (Real.pi * s)))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Real.pi)).div hsin_slope Real.pi_ne_zero
    rwa [div_self Real.pi_ne_zero] at h
  have htrig : Tendsto
      (fun s : ℝ ↦ (2 * Real.cos (s * A) - Real.cos (s * B) - Real.cos (s * C)) / s ^ 2)
      (𝓝[>] 0) (𝓝 (γ ^ 2 - Real.pi * (γ - θ + |γ - θ|))) := by
    have ht1 := ((tendsto_one_sub_cos_div_sq B).add (tendsto_one_sub_cos_div_sq C)).sub
      ((tendsto_one_sub_cos_div_sq A).const_mul 2)
    have hlim_eq : B ^ 2 / 2 + C ^ 2 / 2 - 2 * (A ^ 2 / 2) =
        γ ^ 2 - Real.pi * (γ - θ + |γ - θ|) := by
      dsimp [A, B, C]
      calc
        (γ + θ - Real.pi) ^ 2 / 2 + (|γ - θ| - Real.pi) ^ 2 / 2 -
            2 * ((θ - Real.pi) ^ 2 / 2)
            = ((γ + θ - Real.pi) ^ 2 + (|γ - θ| ^ 2 - 2 * Real.pi * |γ - θ| + Real.pi ^ 2) -
                2 * (θ - Real.pi) ^ 2) / 2 := by ring
        _ = ((γ + θ - Real.pi) ^ 2 + ((γ - θ) ^ 2 - 2 * Real.pi * |γ - θ| + Real.pi ^ 2) -
              2 * (θ - Real.pi) ^ 2) / 2 := by rw [sq_abs]
        _ = γ ^ 2 - Real.pi * (γ - θ + |γ - θ|) := by ring
    rw [hlim_eq] at ht1
    exact ht1.congr' (by filter_upwards [self_mem_nhdsWithin] with s _; ring)
  have hprod := (hrpow.mul hpref).mul htrig
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [(rootMellinDiff_eq hζ harg hγ0 hγpi hs.1 hs.2).2]
  have hs0 : s ≠ 0 := hs.1.ne'
  dsimp [A, B, C, θ]; field_simp [hs0]

private lemma integral_multiset_sum {α : Type*} (m : Multiset α) (g : α → ℝ → ℝ) {S : Set ℝ}
    (hg : ∀ a ∈ m, IntegrableOn (g a) S volume) :
    (∫ t in S, (m.map fun a ↦ g a t).sum) = (m.map fun a ↦ ∫ t in S, g a t).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := hg a (Multiset.mem_cons_self a m)
    have hm : ∀ b ∈ m, IntegrableOn (g b) S volume :=
      fun b hb ↦ hg b (Multiset.mem_cons_of_mem hb)
    have hm_sum : IntegrableOn (fun t ↦ (m.map fun b ↦ g b t).sum) S volume := by
      clear ha hg ih
      induction m using Multiset.induction_on with
      | empty => simp
      | cons b m' ihm =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        exact (hm b (Multiset.mem_cons_self b m')).add
          (ihm fun c hc ↦ hm c (Multiset.mem_cons_of_mem hc))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add ha hm_sum, ih hm]

private lemma sum_rootMellinDiff_nonneg {f : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0)
    {γ s : ℝ} (hγ0 : 0 < γ) (hγpi : γ < Real.pi) (hs0 : 0 < s) (hs1 : s < 1) :
    0 ≤ ((f.map (algebraMap ℝ ℂ)).roots.map fun ζ : ℂ ↦ rootMellinDiff γ s ζ).sum := by
  set p : ℂ[X] := f.map (algebraMap ℝ ℂ)
  set item : ℂ → ℝ → ℝ := fun ζ t ↦
    (2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ -
        Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖ -
        Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖) *
      t ^ (-(s + 1))
  have hitem_int : ∀ ζ ∈ p.roots, IntegrableOn (item ζ) (Ioi 0) volume := fun ζ hζ ↦ by
    obtain ⟨hζ0, harg⟩ := root_ne_zero_and_pos_abs_arg hcoeff h0 hζ
    exact (rootMellinDiff_eq hζ0 harg hγ0 hγpi hs0 hs1).1
  unfold rootMellinDiff
  rw [← integral_multiset_sum p.roots item hitem_int]
  set E : Set ℝ := (p.roots.toFinset.image (fun ζ : ℂ ↦ ‖ζ‖) : Set ℝ)
  have hae_E : ∀ᵐ t : ℝ ∂volume, t ∉ E :=
    compl_mem_ae_iff.mpr ((Finset.finite_toSet _).measure_zero volume)
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae_E] with t ht htE
  have ht0 : 0 < t := ht
  have hfac_ne : ∀ φ : ℝ, ∀ ζ ∈ p.roots,
      (1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ) * ζ⁻¹ ≠ 0 := by
    intro φ ζ hζ hzero
    have hζ0 : ζ ≠ 0 := (root_ne_zero_and_pos_abs_arg hcoeff h0 hζ).1
    have hz_eq : Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ) = ζ := by
      calc
        Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ)
            = Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ) * ζ⁻¹ * ζ :=
          (inv_mul_cancel_right₀ hζ0 _).symm
        _ = ζ := by rw [(sub_eq_zero.mp hzero).symm, one_mul]
    have hnorm_t : ‖ζ‖ = t := by
      rw [← hz_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht0]
    exact htE (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨ζ, Multiset.mem_toFinset.mpr hζ, hnorm_t⟩))
  have hlog_eval : ∀ φ : ℝ,
      Real.log ‖p.eval (Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ))‖ =
        Real.log |f.eval 0| +
          (p.roots.map fun ζ : ℂ ↦
            Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ) * ζ⁻¹‖).sum := by
    intro φ
    set z : ℂ := Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ)
    rw [eval_map_eq_eval_zero_mul_prod hcoeff h0 z, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Multiset.norm_prod_map]
    have hprod_ne : (p.roots.map fun ζ : ℂ ↦ ‖1 - z * ζ⁻¹‖).prod ≠ 0 :=
      (Multiset.prod_pos fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨ζ, hζ, rfl⟩
        exact norm_pos_iff.mpr (hfac_ne φ ζ hζ)).ne'
    rw [Real.log_mul (abs_ne_zero.mpr h0) hprod_ne, Real.log_multiset_prod, Multiset.map_map]
    · rfl
    · intro x hx; rcases Multiset.mem_map.mp hx with ⟨ζ, hζ, rfl⟩
      exact norm_ne_zero_iff.mpr (hfac_ne φ ζ hζ)
  have heval_pos : 0 < f.eval t := eval_pos_of_nonneg_coeff hcoeff h0 ht0.le
  have hnorm_zero : ‖p.eval (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (t : ℂ))‖ = f.eval t := by
    have hz0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (t : ℂ) = (t : ℂ) := by simp
    rw [hz0, eval_map_real_to_complex, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heval_pos]
  have hle_phi : ∀ φ : ℝ,
      Real.log ‖p.eval (Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ))‖ ≤
        Real.log ‖p.eval (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (t : ℂ))‖ := by
    intro φ
    have hz_norm : ‖Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ)‖ = t := by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht0]
    have hp_pos : 0 < ‖p.eval (Complex.exp (Complex.I * (φ : ℂ)) * (t : ℂ))‖ := by
      rw [eval_map_eq_eval_zero_mul_prod hcoeff h0, norm_mul, Multiset.norm_prod_map]
      refine mul_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr h0))
        (Multiset.prod_pos fun x hx ↦ ?_)
      rcases Multiset.mem_map.mp hx with ⟨ζ, hζ, rfl⟩
      exact norm_pos_iff.mpr (hfac_ne φ ζ hζ)
    refine Real.log_le_log hp_pos ?_
    rw [hnorm_zero]
    exact (norm_eval_map_complex_le hcoeff _).trans_eq (by rw [hz_norm])
  have hdiff_nonneg :
      0 ≤ 2 * Real.log ‖p.eval (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (t : ℂ))‖ -
        Real.log ‖p.eval (Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ))‖ -
        Real.log ‖p.eval (Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ))‖ := by
    linarith [hle_phi γ, hle_phi (-γ)]
  rw [hlog_eval 0, hlog_eval γ, hlog_eval (-γ)] at hdiff_nonneg
  have hz0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * (t : ℂ) = (t : ℂ) := by simp
  simp_rw [hz0] at hdiff_nonneg
  have hsmul : 2 * (p.roots.map fun ζ : ℂ ↦ Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖).sum =
      (p.roots.map fun ζ : ℂ ↦ 2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖).sum := by
    clear * -
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]
  have hcancel :
      2 * (Real.log |f.eval 0| +
          (p.roots.map fun ζ : ℂ ↦ Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖).sum) -
        (Real.log |f.eval 0| +
          (p.roots.map fun ζ : ℂ ↦
            Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖).sum) -
        (Real.log |f.eval 0| +
          (p.roots.map fun ζ : ℂ ↦
            Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖).sum) =
        (p.roots.map fun ζ : ℂ ↦
          2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ -
            Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖ -
            Real.log ‖(1 : ℂ) -
              Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖).sum := by
    rw [Multiset.sum_map_sub, Multiset.sum_map_sub, ← hsmul]; ring
  rw [hcancel] at hdiff_nonneg
  have hmul_sum : (p.roots.map fun ζ : ℂ ↦ item ζ t).sum =
      (p.roots.map fun ζ : ℂ ↦
        2 * Real.log ‖(1 : ℂ) - (t : ℂ) * ζ⁻¹‖ -
          Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (γ : ℂ)) * (t : ℂ) * ζ⁻¹‖ -
          Real.log ‖(1 : ℂ) -
            Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) * (t : ℂ) * ζ⁻¹‖).sum *
        t ^ (-(s + 1)) := by
    dsimp only [item]
    clear * -
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, ih]
  rw [hmul_sum]
  exact mul_nonneg hdiff_nonneg (Real.rpow_pos_of_pos ht0 _).le

/-- **Obrechkoff's sector theorem**: for any polynomial $f \in \mathbb{R}[X]$ with nonnegative
coefficients and $f(0) \neq 0$, and any $\alpha \ge 0$, the number of complex roots $\zeta$ of $f$
(counted with multiplicity) satisfying $|\mathrm{arg}\,\zeta| \le \alpha$ is at most
$(2\alpha / \pi)\deg f$. -/
theorem card_roots_abs_arg_le_of_nonneg_coeff {f : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    ((((f.map (algebraMap ℝ ℂ)).roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α)).card : ℕ) : ℝ) ≤
      2 * α / Real.pi * (f.natDegree : ℝ) := by
  set p : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hp_deg : p.natDegree = f.natDegree := f.natDegree_map (algebraMap ℝ ℂ)
  have hp_card : p.roots.card = f.natDegree := IsAlgClosed.card_roots_eq_natDegree.trans hp_deg
  by_cases hdeg : f.natDegree = 0
  · have hle : (p.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α)).card ≤ 0 :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by rw [hp_card, hdeg])
    simp [Nat.eq_zero_of_le_zero hle, hdeg]
  by_cases hα0 : α = 0
  · subst hα0; rw [card_roots_arg_eq_zero_of_nonneg_coeff hcoeff h0]; simp
  have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
  by_cases hα_big : Real.pi / 2 ≤ α
  · have hfilt_le :
        (((p.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α)).card : ℕ) : ℝ) ≤
          (f.natDegree : ℝ) := by
      exact_mod_cast (Multiset.card_le_card (Multiset.filter_le _ _)).trans hp_card.le
    have h1 : 1 ≤ 2 * α / Real.pi := by rw [one_le_div Real.pi_pos]; linarith
    calc
      (((p.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α)).card : ℕ) : ℝ)
          ≤ 1 * (f.natDegree : ℝ) := by simpa using hfilt_le
      _ ≤ 2 * α / Real.pi * (f.natDegree : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  push Not at hα_big
  set γ : ℝ := 2 * α
  have hγ0 : 0 < γ := by positivity
  have hγpi : γ < Real.pi := by dsimp [γ]; linarith
  set w : ℂ → ℝ := fun ζ ↦ Real.pi * (γ - |Complex.arg ζ| + |γ - (|Complex.arg ζ|)|)
  have htend_sum :
      Tendsto (fun s : ℝ ↦ (p.roots.map fun ζ : ℂ ↦ rootMellinDiff γ s ζ).sum)
        (𝓝[>] 0) (𝓝 ((p.roots.map fun ζ : ℂ ↦ γ ^ 2 - w ζ).sum)) := by
    have hmem : ∀ ζ ∈ p.roots,
        Tendsto (fun s : ℝ ↦ rootMellinDiff γ s ζ) (𝓝[>] 0) (𝓝 (γ ^ 2 - w ζ)) := fun ζ hζ ↦ by
      obtain ⟨hζ0, harg⟩ := root_ne_zero_and_pos_abs_arg hcoeff h0 hζ
      exact tendsto_rootMellinDiff hζ0 harg hγ0 hγpi
    suffices ∀ m : Multiset ℂ,
        (∀ ζ ∈ m, Tendsto (fun s : ℝ ↦ rootMellinDiff γ s ζ) (𝓝[>] 0) (𝓝 (γ ^ 2 - w ζ))) →
          Tendsto (fun s : ℝ ↦ (m.map fun ζ : ℂ ↦ rootMellinDiff γ s ζ).sum)
            (𝓝[>] 0) (𝓝 ((m.map fun ζ : ℂ ↦ γ ^ 2 - w ζ).sum)) from
      this p.roots hmem
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hm a (Multiset.mem_cons_self a m)).add
        (ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb))
  have hlim_nonneg : 0 ≤ (p.roots.map fun ζ : ℂ ↦ γ ^ 2 - w ζ).sum := by
    refine ge_of_tendsto htend_sum ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact sum_rootMellinDiff_nonneg hcoeff h0 hγ0 hγpi hs.1 hs.2
  rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hp_card]
    at hlim_nonneg
  have hw_sum_le : (p.roots.map w).sum ≤ (f.natDegree : ℝ) * γ ^ 2 := by linarith
  have hw_nonneg : ∀ ζ : ℂ, 0 ≤ w ζ := fun ζ ↦
    mul_nonneg Real.pi_pos.le (by linarith [neg_abs_le (γ - |Complex.arg ζ|)])
  set M := p.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α)
  obtain ⟨R, hMR⟩ :=
    Multiset.le_iff_exists_add.mp (Multiset.filter_le (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α) p.roots)
  have hR_nonneg : 0 ≤ (R.map w).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨ζ, _, rfl⟩; exact hw_nonneg ζ
  have hM_sum_le : (M.map w).sum ≤ (p.roots.map w).sum := by
    rw [hMR, Multiset.map_add, Multiset.sum_add]; linarith
  have hM_lower : (M.card : ℝ) * (2 * Real.pi * α) ≤ (M.map w).sum := by
    have hconst : (M.card : ℝ) * (2 * Real.pi * α) =
        (M.map fun _ : ℂ ↦ 2 * Real.pi * α).sum := by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    rw [hconst]
    refine Multiset.sum_map_le_sum_map _ _ fun ζ hζ ↦ ?_
    have harg_le : |Complex.arg ζ| ≤ α := (Multiset.mem_filter.mp hζ).2
    have hdiff_ge : α ≤ γ - |Complex.arg ζ| := by dsimp [γ]; linarith
    dsimp [w]
    rw [abs_of_nonneg (by linarith : 0 ≤ γ - |Complex.arg ζ|)]
    nlinarith [Real.pi_pos]
  have hmain_mul : (M.card : ℝ) * (2 * Real.pi * α) ≤ (f.natDegree : ℝ) * (2 * α) ^ 2 := by
    dsimp [γ] at hw_sum_le; linarith
  rw [← le_div_iff₀ (by positivity : 0 < 2 * Real.pi * α)] at hmain_mul
  refine hmain_mul.trans_eq ?_
  field_simp [Real.pi_ne_zero, hα_pos.ne']; ring

/-- Distinct-root set cardinality version of Obrechkoff's sector theorem: for
$f \in \mathbb{R}[X]$ with nonnegative coefficients and $f(0) \neq 0$, the number of distinct
complex roots $\zeta$ of $f$ satisfying $|\mathrm{arg}\,\zeta| \le \alpha$ is at most
$(2\alpha / \pi)\deg f$. -/
theorem ncard_roots_abs_arg_le_of_nonneg_coeff {f : ℝ[X]}
    (hcoeff : ∀ k : ℕ, 0 ≤ f.coeff k) (h0 : f.eval 0 ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    (({ζ : ℂ | Polynomial.eval ζ (f.map (algebraMap ℝ ℂ)) = 0 ∧ |Complex.arg ζ| ≤ α}.ncard :
        ℕ) : ℝ) ≤
      2 * α / Real.pi * (f.natDegree : ℝ) := by
  set p : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hf_ne : f ≠ 0 := fun hf0 ↦ h0 (by simp [hf0])
  have hp_ne : p ≠ 0 := Polynomial.map_ne_zero hf_ne
  set M := p.roots.filter (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ α)
  have hset : {ζ : ℂ | Polynomial.eval ζ p = 0 ∧ |Complex.arg ζ| ≤ α} =
      (M.toFinset : Set ℂ) := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, M, Multiset.mem_filter,
      mem_roots hp_ne, IsRoot.def]
  rw [hset, Set.ncard_coe_finset]
  have hle : (M.toFinset.card : ℝ) ≤ (M.card : ℝ) := by
    exact_mod_cast Multiset.toFinset_card_le M
  exact hle.trans (card_roots_abs_arg_le_of_nonneg_coeff hcoeff h0 hα)

/-- Equality holds in Obrechkoff's sector root bound for $f(X) = X^2 + 1 \in \mathbb{R}[X]$ at
half-angle $\alpha = \pi / 2$. -/
theorem card_roots_abs_arg_eq_of_X_sq_add_one :
    (((((Polynomial.X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.filter
      (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ Real.pi / 2)).card : ℕ) : ℝ) =
      2 * (Real.pi / 2) / Real.pi * ((Polynomial.X ^ 2 + 1 : ℝ[X]).natDegree : ℝ) := by
  have hmap : ((Polynomial.X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
      (X - C Complex.I) * (X - C (-Complex.I)) := by
    have hmul : (X - C Complex.I) * (X - C (-Complex.I)) = (X ^ 2 + 1 : ℂ[X]) := by
      rw [map_neg]
      calc
        (X - C Complex.I) * (X - -C Complex.I) = X ^ 2 - C Complex.I ^ 2 := by ring
        _ = X ^ 2 - C (Complex.I ^ 2) := by rw [← map_pow]
        _ = X ^ 2 + 1 := by simp [Complex.I_sq]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, hmul.symm]
  have hne : (X - C Complex.I) * (X - C (-Complex.I)) ≠ (0 : ℂ[X]) :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  rw [hmap, roots_mul hne, roots_X_sub_C, roots_X_sub_C]
  have hI : |Complex.arg Complex.I| ≤ Real.pi / 2 := by
    rw [Complex.arg_I, abs_of_pos (half_pos Real.pi_pos)]
  have hnI : |Complex.arg (-Complex.I)| ≤ Real.pi / 2 := by
    rw [Complex.arg_neg_I, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
  rw [Multiset.filter_add, Multiset.filter_singleton, Multiset.filter_singleton,
    ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hI),
    ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hnI)]
  have hdeg : (Polynomial.X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  rw [hdeg]
  simp only [Multiset.card_add, Multiset.card_singleton]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Coefficient nonnegativity is indispensable in Obrechkoff's sector theorem: $f(X) = X - 1$
satisfies $f(0) \neq 0$, yet has a positive real root at $1$ ($\mathrm{arg}\,1 = 0$), strictly
exceeding the bound $0$ at $\alpha = 0$. -/
theorem exists_neg_coeff_violating_obrechkoff :
    ∃ f : ℝ[X], f.eval 0 ≠ 0 ∧
      2 * (0 : ℝ) / Real.pi * (f.natDegree : ℝ) <
        ((((f.map (algebraMap ℝ ℂ)).roots.filter
          (fun ζ : ℂ ↦ |Complex.arg ζ| ≤ 0)).card : ℕ) : ℝ) := by
  refine ⟨Polynomial.X - 1, by simp, ?_⟩
  have hmap : ((Polynomial.X - 1 : ℝ[X]).map (algebraMap ℝ ℂ)) = X - C (1 : ℂ) := by simp
  have h1 : |Complex.arg (1 : ℂ)| ≤ 0 := by simp [Complex.arg_one]
  rw [hmap, roots_X_sub_C, Multiset.filter_singleton,
    ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1)]
  simp

end Obrechkoff

end Polynomial
