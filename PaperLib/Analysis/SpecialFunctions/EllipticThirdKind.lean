module

public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Parameter-Form Complete Elliptic Integral of the Third Kind & Transformations

This module develops the real- and complex-branch theory of the parameter-form complete elliptic
integral of the third kind
$$\Pi_{\mathrm{param}}(n, s) =
  \int_0^{\pi/2} \frac{\mathrm{d}\theta}{(1 - n\sin^2\theta)\sqrt{1 - s\sin^2\theta}}$$
for $n, s < 1$, together with its T-duality (parameter-reflection) transformation and the
split-interval and complex-branch reciprocal-modulus (Dehn-twist) identities for real moduli
$k > 1$.

## Main declarations & source correspondence

All public declarations correspond 1-to-1
:

* — `Real.ellipticPiParam`, `Real.ellipticPiParam_def`:
  definition and unfolding identity for $\Pi_{\mathrm{param}}(n, s)$.
* — `Real.continuous_ellipticPiParam_integrand`,
  `Real.intervalIntegrable_ellipticPiParam_integrand`, `Real.ellipticPiParam_zero_characteristic`,
  `Real.ellipticPiParam_eq_legendrePic`, `Real.ellipticPiParam_zero_param`,
  `Real.ellipticPiParam_pos`, `Real.ellipticPiParam_self`,
  `Real.intervalIntegrable_jacobiPi_integrand`, `Real.ellipticPiParam_eq_jacobi_integral`:
  regularity, special values, Legendre bridge, positivity, diagonal at $n = s$, and Jacobi form.
* — `Real.ellipticPiParam_tDuality`,
  `Real.ellipticPiParam_of_nonpos`: T-duality transformation for $n, s < 1$ ($n \neq s$) and
  Legendre evaluation for $s \le 0$.
* —
  `Real.intervalIntegrable_rpow_neg_half_zero_arcsin`,
  `Real.intervalIntegrable_rpow_neg_half_arcsin_pi_div_two`,
  `Real.intervalIntegrable_rpow_half_zero_arcsin`,
  `Real.intervalIntegrable_rpow_half_arcsin_pi_div_two`,
  `Real.intervalIntegrable_ellipticPi_zero_arcsin`,
  `Real.intervalIntegrable_ellipticPi_arcsin_pi_div_two`,
  `Real.integral_rpow_neg_half_zero_arcsin_eq_legendreK`,
  `Real.integral_rpow_neg_half_arcsin_pi_div_two_eq_legendreK`,
  `Real.integral_rpow_half_zero_arcsin_eq`, `Real.integral_rpow_half_arcsin_pi_div_two_eq`,
  `Real.integral_ellipticPi_zero_arcsin_eq`, `Real.integral_ellipticPi_arcsin_pi_div_two_eq`:
  subinterval integrability and split-interval reciprocal-modulus identities for $k > 1$.
* —
  `Real.integral_complex_branch_rpow_neg_half_eq`, `Real.integral_complex_branch_rpow_half_eq`,
  `Real.integral_complex_branch_ellipticPi_eq`, `Real.integral_cpow_neg_half_reciprocal`,
  `Real.integral_cpow_half_reciprocal`, `Real.integral_ellipticPi_cpow_reciprocal`: complex-branch
  and principal `Complex.cpow` reciprocal-modulus identities on $[0, \pi/2]$.
* — `Real.ellipticPiParam_half_neg_one_pos`,
  `Real.ellipticPiParam_three_fourths_zero`, `Real.ellipticPiParam_neg_one_self`,
  `Real.ellipticPiParam_tDuality_witness`, `Real.integral_rpow_neg_half_two_witness`,
  `Real.not_intervalIntegrable_ellipticPiParam_integrand_one_left`,
  `Real.not_intervalIntegrable_ellipticPiParam_integrand_one_right`: evaluations and sharpness.

## References

* NIST *Digital Library of Mathematical Functions*, §19.2, §19.6, §19.7.3–19.7.8,
  <https://dlmf.nist.gov/19>.
* P. F. Byrd and M. D. Friedman, *Handbook of Elliptic Integrals for Engineers and Scientists*,
  2nd ed., Springer, 1971.
* Artem Alexandrov, *Duck hunting with quantum mechanics*, arXiv:2608.00579 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Real

open Filter MeasureTheory intervalIntegral Set
open scoped Interval Topology

/-! ### Parameter-form complete elliptic integral of the third kind -/

/-- **Parameter-form complete elliptic integral of the third kind**,
`\Pi_{\mathrm{param}}(n, s) =`
`\int_0^{\pi/2} (1 - n \sin^2 \theta)^{-1} (1 - s \sin^2 \theta)^{-1/2} d\theta`,
convergent for all real characteristics `n < 1` and parameters `s < 1`. -/
def ellipticPiParam (n s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π / 2, (1 - n * sin θ ^ 2)⁻¹ * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)

/-- Definitional quarter-period integral formula for `ellipticPiParam n s`. -/
theorem ellipticPiParam_def (n s : ℝ) :
    ellipticPiParam n s =
      ∫ θ in (0 : ℝ)..π / 2, (1 - n * sin θ ^ 2)⁻¹ * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
  (rfl)

/-- For `n < 1` and `s < 1`, the integrand of `ellipticPiParam n s` is continuous on `ℝ`. -/
theorem continuous_ellipticPiParam_integrand {n s : ℝ} (hn : n < 1) (hs : s < 1) :
    Continuous fun θ : ℝ ↦
      (1 - n * sin θ ^ 2)⁻¹ * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
  ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).inv₀ fun θ ↦
    (TauCeti.one_sub_mul_sin_sq_pos hn θ).ne').mul
    (Continuous.rpow_const (by fun_prop) fun θ ↦
      Or.inl (TauCeti.one_sub_mul_sin_sq_pos hs θ).ne')

/-- For `n < 1` and `s < 1`, the integrand of `ellipticPiParam n s` is interval integrable on
every bounded real interval. -/
theorem intervalIntegrable_ellipticPiParam_integrand {n s : ℝ} (hn : n < 1) (hs : s < 1)
    (a b : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ (1 - n * sin θ ^ 2)⁻¹ * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume a b :=
  (continuous_ellipticPiParam_integrand hn hs).intervalIntegrable a b

/-- At zero characteristic `n = 0`, `ellipticPiParam 0 s = TauCeti.Real.ellipticKParam s`. -/
@[simp, grind =]
theorem ellipticPiParam_zero_characteristic (s : ℝ) :
    ellipticPiParam 0 s = TauCeti.Real.ellipticKParam s := by
  simp [ellipticPiParam_def, TauCeti.Real.ellipticKParam_def]

/-- On `0 ≤ s`, `ellipticPiParam n s` agrees with Legendre's complete elliptic integral
`TauCeti.Real.legendrePic √s n`. -/
theorem ellipticPiParam_eq_legendrePic {n s : ℝ} (hs : 0 ≤ s) :
    ellipticPiParam n s = TauCeti.Real.legendrePic √s n := by
  simp_rw [ellipticPiParam_def, TauCeti.Real.legendrePic_def, TauCeti.Real.legendrePi_def,
    sq_sqrt hs]

/-- At zero parameter `s = 0` and `n < 1`, `ellipticPiParam n 0 = π / (2 * √(1 - n))`. -/
theorem ellipticPiParam_zero_param {n : ℝ} (hn : n < 1) :
    ellipticPiParam n 0 = π / (2 * √(1 - n)) := by
  rw [ellipticPiParam_eq_legendrePic le_rfl, sqrt_zero,
    TauCeti.Real.legendrePic_zero_modulus hn]

/-- For `n < 1` and `s < 1`, `ellipticPiParam n s` is strictly positive. -/
theorem ellipticPiParam_pos {n s : ℝ} (hn : n < 1) (hs : s < 1) :
    0 < ellipticPiParam n s := by
  rw [ellipticPiParam_def]
  exact intervalIntegral.integral_pos pi_div_two_pos
    (continuous_ellipticPiParam_integrand hn hs).continuousOn
    (fun θ _ ↦ mul_nonneg (inv_nonneg.mpr (TauCeti.one_sub_mul_sin_sq_pos hn θ).le)
      (rpow_nonneg (TauCeti.one_sub_mul_sin_sq_pos hs θ).le _))
    ⟨0, left_mem_Icc.mpr pi_div_two_pos.le, by simp⟩

/-- Along the diagonal `n = s < 1`, `ellipticPiParam s s = ellipticEParam s / (1 - s)`. -/
theorem ellipticPiParam_self {s : ℝ} (hs : s < 1) :
    ellipticPiParam s s = TauCeti.Real.ellipticEParam s / (1 - s) := by
  have hcontE : Continuous fun θ : ℝ ↦ (1 - s * sin θ ^ 2) ^ (1 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt
      (fun θ : ℝ ↦ ((∫ φ in (0 : ℝ)..θ, (1 - s * sin φ ^ 2) ^ (1 / 2 : ℝ)) -
        s * sin θ * cos θ / √(1 - s * sin θ ^ 2)) / (1 - s))
      ((1 - s * sin θ ^ 2)⁻¹ * (1 - s * sin θ ^ 2) ^ (-1 / 2 : ℝ)) θ := by
    intro θ _
    have hΔ := TauCeti.one_sub_mul_sin_sq_pos hs θ
    have hr2 : √(1 - s * sin θ ^ 2) ^ 2 = 1 - s * sin θ ^ 2 := sq_sqrt hΔ.le
    have hI := integral_hasDerivAt_right (hcontE.intervalIntegrable 0 θ)
      (hcontE.stronglyMeasurableAtFilter _ _) hcontE.continuousAt
    have hD : HasDerivAt (fun x : ℝ ↦ 1 - s * sin x ^ 2) (-(s * (2 * sin θ * cos θ))) θ := by
      simpa using (((hasDerivAt_sin θ).pow 2).const_mul s).const_sub 1
    have hN : HasDerivAt (fun x : ℝ ↦ s * sin x * cos x)
        (s * cos θ * cos θ + s * sin θ * -sin θ) θ :=
      ((hasDerivAt_sin θ).const_mul s).mul (hasDerivAt_cos θ)
    refine ((hI.sub (hN.div (hD.sqrt hΔ.ne')
      (sqrt_pos.mpr hΔ).ne')).div_const (1 - s)).congr_deriv ?_
    rw [← sqrt_eq_rpow, ← inv_sqrt_eq_rpow]
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
    field_simp; grind [sin_sq_add_cos_sq]
  rw [ellipticPiParam_def, integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_ellipticPiParam_integrand hs hs 0 (π / 2))]
  simp [TauCeti.Real.ellipticEParam_def]

/-- For `n < 1` and `s < 1`, the Jacobi algebraic integrand of the third kind is interval
integrable on `0..1`. -/
theorem intervalIntegrable_jacobiPi_integrand {n s : ℝ} (hn : n < 1) (hs : s < 1) :
    IntervalIntegrable
      (fun t : ℝ ↦ 1 / ((1 - n * t ^ 2) * √(1 - t ^ 2) * √(1 - s * t ^ 2))) volume 0 1 := by
  have hsin := (TauCeti.intervalIntegrable_comp_sin_iff (E := ℝ) (a := 0) (b := π / 2)
    (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ (1 - n * t ^ 2)⁻¹ * (1 - s * t ^ 2) ^ (-1 / 2 : ℝ))).mp
      (intervalIntegrable_ellipticPiParam_integrand hn hs 0 (π / 2))
  simp only [sin_zero, sin_pi_div_two, smul_eq_mul] at hsin
  exact hsin.congr fun t _ ↦ by
    rw [← inv_sqrt_eq_rpow, ← inv_sqrt_eq_rpow, ← mul_inv, ← mul_inv, one_div]; ring_nf

/-- **Jacobi algebraic representation of `ellipticPiParam`**: for all `n, s : ℝ`,
`ellipticPiParam n s = ∫₀¹ ((1 - n t²) √(1 - t²) √(1 - s t²))⁻¹ dt`. -/
theorem ellipticPiParam_eq_jacobi_integral (n s : ℝ) :
    ellipticPiParam n s =
      ∫ t in (0 : ℝ)..1, 1 / ((1 - n * t ^ 2) * √(1 - t ^ 2) * √(1 - s * t ^ 2)) := by
  rw [ellipticPiParam_def, TauCeti.integral_comp_sin_eq_integral_rpow (E := ℝ) (a := 0)
    (b := π / 2) (by simp [pi_div_two_pos.le]) (abs_of_pos pi_div_two_pos).le
    (fun t : ℝ ↦ (1 - n * t ^ 2)⁻¹ * (1 - s * t ^ 2) ^ (-1 / 2 : ℝ)), sin_zero, sin_pi_div_two]
  simp only [smul_eq_mul]
  exact integral_congr fun t _ ↦ by
    rw [← inv_sqrt_eq_rpow, ← inv_sqrt_eq_rpow, ← mul_inv, ← mul_inv, one_div]; ring_nf

/-! ### T-duality (parameter-reflection) transformation -/

private lemma tDuality_denom_pos {s u : ℝ} (hs : s < 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < 1 - s + s * u ^ 2 := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  rcases le_or_gt 0 s with hs0 | hs0 <;> nlinarith [sq_nonneg u]

/-- **T-duality (parameter-reflection) transformation for `ellipticPiParam`** (DLMF §19.7.5 &
§19.7.8): for all `n < 1`, `s < 1`, and `n ≠ s`,
`ellipticPiParam n s = s / ((s - n) √(1 - s)) * ellipticKParam (-s / (1 - s)) +
  n / ((n - s) √(1 - s)) * ellipticPiParam ((n - s) / (1 - s)) (-s / (1 - s))`. -/
theorem ellipticPiParam_tDuality {n s : ℝ} (hn : n < 1) (hs : s < 1) (hns : n ≠ s) :
    ellipticPiParam n s =
      s / ((s - n) * √(1 - s)) * TauCeti.Real.ellipticKParam (-s / (1 - s)) +
        n / ((n - s) * √(1 - s)) * ellipticPiParam ((n - s) / (1 - s)) (-s / (1 - s)) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hs' : -s / (1 - s) < 1 := (div_lt_one h1s).mpr (by linarith)
  have hn' : (n - s) / (1 - s) < 1 := (div_lt_one h1s).mpr (by linarith)
  let f : ℝ → ℝ := fun u ↦ u / √(1 - s + s * u ^ 2)
  let f' : ℝ → ℝ := fun u ↦ (1 - s) / (1 - s + s * u ^ 2) ^ (3 / 2 : ℝ)
  let g : ℝ → ℝ := fun t ↦ 1 / ((1 - n * t ^ 2) * √(1 - t ^ 2) * √(1 - s * t ^ 2))
  have hf_cont : ContinuousOn f [[(0 : ℝ), 1]] := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_id.div (ContinuousOn.sqrt (by fun_prop)) fun u hu ↦
      (sqrt_pos.mpr (tDuality_denom_pos hs hu)).ne'
  have hf_deriv : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt f (f' u) u := fun u hu ↦ by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    have hD := tDuality_denom_pos hs (Ioo_subset_Icc_self hu)
    have hD_deriv : HasDerivAt (fun x : ℝ ↦ 1 - s + s * x ^ 2) (2 * s * u) u :=
      ((((hasDerivAt_id u).pow 2).const_mul s).const_add (1 - s)).congr_deriv (by simp; ring)
    refine ((hasDerivAt_id u).div (hD_deriv.sqrt hD.ne')
      (sqrt_pos.mpr hD).ne').congr_deriv ?_
    dsimp [f']
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hD, rpow_one, ← sqrt_eq_rpow]
    field_simp [(sqrt_pos.mpr hD).ne', hD.ne']; rw [sq_sqrt hD.le]; ring
  have hf_nonneg : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ f' u := fun u hu ↦ by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    exact div_nonneg h1s.le (rpow_nonneg (tDuality_denom_pos hs (Ioo_subset_Icc_self hu)).le _)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    hf_cont hf_deriv hf_nonneg
  rw [(show f 0 = 0 by simp [f]), (show f 1 = 1 by simp [f])] at hsub
  rw [ellipticPiParam_eq_jacobi_integral, ← hsub,
    TauCeti.Real.ellipticKParam_eq_jacobi_integral hs', ellipticPiParam_eq_jacobi_integral,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← integral_add ((TauCeti.Real.intervalIntegrable_jacobiK_integrand hs').const_mul _)
      ((intervalIntegrable_jacobiPi_integrand hn' hs').const_mul _)]
  refine integral_congr_uIoo fun u hu ↦ ?_
  rw [uIoo_of_le zero_le_one] at hu
  have hD := tDuality_denom_pos hs (Ioo_subset_Icc_self hu)
  have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hDs : 0 < 1 - (-s / (1 - s)) * u ^ 2 := by
    rw [show 1 - (-s / (1 - s)) * u ^ 2 = (1 - s + s * u ^ 2) / (1 - s) by field_simp; ring]
    exact div_pos hD h1s
  have hDn : 0 < 1 - (n - s) / (1 - s) * u ^ 2 := by
    have : (n - s) / (1 - s) * u ^ 2 < 1 := by
      nlinarith [hu.1, hu.2, mul_nonneg (sub_nonneg.mpr hn'.le) (sq_nonneg u)]
    linarith
  have hD_fac : 1 - s + s * u ^ 2 = (1 - s) * (1 - (-s / (1 - s)) * u ^ 2) := by
    field_simp; ring
  have hf_sq : f u ^ 2 = u ^ 2 / (1 - s + s * u ^ 2) := by dsimp [f]; rw [div_pow, sq_sqrt hD.le]
  have h1f : 1 - f u ^ 2 = (1 - s) * (1 - u ^ 2) / (1 - s + s * u ^ 2) := by
    rw [hf_sq, one_sub_div hD.ne']; congr 1; ring
  have hsf : 1 - s * f u ^ 2 = (1 - s) / (1 - s + s * u ^ 2) := by
    rw [hf_sq, ← mul_div_assoc, one_sub_div hD.ne']; congr 1; ring
  have hnf : 1 - n * f u ^ 2 =
      (1 - s) * (1 - (n - s) / (1 - s) * u ^ 2) / (1 - s + s * u ^ 2) := by
    rw [hf_sq, ← mul_div_assoc, one_sub_div hD.ne']; congr 1; field_simp; ring
  dsimp [g, f']
  rw [h1f, hsf, hnf, sqrt_div (mul_nonneg h1s.le hu1.le), sqrt_mul h1s.le, sqrt_div h1s.le,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hD, rpow_one, ← sqrt_eq_rpow,
    hD_fac, sqrt_mul h1s.le]
  have hrDs : √(1 - (-s / (1 - s)) * u ^ 2) ^ 2 = 1 - (-s / (1 - s)) * u ^ 2 := sq_sqrt hDs.le
  have hrDs_ne : √(1 - (-s / (1 - s)) * u ^ 2) ≠ 0 := (sqrt_pos.mpr hDs).ne'
  have hdD_eq : 1 - (-s / (1 - s)) * u ^ 2 = (1 - s + s * u ^ 2) / (1 - s) := by field_simp; ring
  have hdN_eq : 1 - (n - s) / (1 - s) * u ^ 2 = (1 - s - (n - s) * u ^ 2) / (1 - s) := by
    field_simp
  generalize √(1 - (-s / (1 - s)) * u ^ 2) = rD at *
  generalize 1 - (-s / (1 - s)) * u ^ 2 = dD, 1 - (n - s) / (1 - s) * u ^ 2 = dN at *
  field_simp [(sqrt_pos.mpr h1s).ne', hrDs_ne, (sqrt_pos.mpr hu1).ne',
    sub_ne_zero.mpr hns.symm, sub_ne_zero.mpr hns, h1s.ne', hDs.ne', hDn.ne']
  rw [hrDs, hdD_eq, hdN_eq]; field_simp [h1s.ne']; ring

/-- Nonpositive-parameter corollary of T-duality: for `n < 1`, `s ≤ 0`, and `n ≠ s`,
`ellipticPiParam n s` evaluates in terms of `TauCeti.Real.legendreK` and
`TauCeti.Real.legendrePic` at the real modulus `√(-s) / √(1 - s)`. -/
theorem ellipticPiParam_of_nonpos {n s : ℝ} (hn : n < 1) (hs : s ≤ 0) (hns : n ≠ s) :
    ellipticPiParam n s =
      s / ((s - n) * √(1 - s)) * TauCeti.Real.legendreK (√(-s) / √(1 - s)) +
        n / ((n - s) * √(1 - s)) *
          TauCeti.Real.legendrePic (√(-s) / √(1 - s)) ((n - s) / (1 - s)) := by
  have hs1 : s < 1 := hs.trans_lt zero_lt_one
  have hnonneg : 0 ≤ -s / (1 - s) := div_nonneg (neg_nonneg.mpr hs) (sub_pos.mpr hs1).le
  rw [ellipticPiParam_tDuality hn hs1 hns, TauCeti.Real.ellipticKParam_eq_legendreK hnonneg,
    ellipticPiParam_eq_legendrePic hnonneg, sqrt_div (neg_nonneg.mpr hs) (1 - s)]

/-! ### Reciprocal-modulus (Dehn twist) transformations for `k > 1` -/

private lemma inv_sq_lt_one_of_one_lt {k : ℝ} (hk : 1 < k) : (k⁻¹) ^ 2 < 1 := by
  rw [inv_pow, inv_lt_one_iff₀]; exact Or.inr (one_lt_pow₀ hk two_ne_zero)

private lemma comp_kappa_sq_lt_one_of_one_lt {k : ℝ} (hk : 1 < k) :
    (√(1 - k⁻¹ ^ 2)) ^ 2 < 1 := by
  rw [sq_sqrt (sub_nonneg.mpr (inv_sq_lt_one_of_one_lt hk).le)]
  linarith [inv_pos.mpr (sq_pos_of_pos (zero_lt_one.trans hk)), inv_pow k 2]

private lemma arcsin_inv_mem_Ioo {k : ℝ} (hk : 1 < k) : arcsin k⁻¹ ∈ Ioo 0 (π / 2) :=
  ⟨arcsin_pos.mpr (inv_pos.mpr (zero_lt_one.trans hk)),
    arcsin_lt_pi_div_two.mpr (inv_lt_one_of_one_lt₀ hk)⟩

private lemma arccos_comp_kappa_sin_deriv {k : ℝ} (hk : 1 < k) :
    let κ' := √(1 - k⁻¹ ^ 2)
    ContinuousOn (fun ψ : ℝ ↦ arccos (κ' * sin ψ)) [[(0 : ℝ), π / 2]] ∧
      (∀ ψ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)), HasDerivAt
        (fun ψ : ℝ ↦ arccos (κ' * sin ψ)) (-(κ' * cos ψ / √(1 - κ' ^ 2 * sin ψ ^ 2))) ψ) ∧
      (∀ ψ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)),
        -(κ' * cos ψ / √(1 - κ' ^ 2 * sin ψ ^ 2)) ≤ 0) := by
  intro κ'
  have hκsq := comp_kappa_sq_lt_one_of_one_lt hk
  have hκ0 : 0 < κ' := sqrt_pos.mpr (sub_pos.mpr (inv_sq_lt_one_of_one_lt hk))
  refine ⟨continuous_arccos.continuousOn.comp (by fun_prop) (mapsTo_image _ _), fun ψ _ ↦ ?_,
    fun ψ hψ ↦ ?_⟩
  · have hbd : (κ' * sin ψ) ^ 2 < 1 := by
      have := sin_sq_le_one ψ; rw [mul_pow]; nlinarith [sq_nonneg κ', sq_nonneg (sin ψ)]
    refine ((hasDerivAt_arccos (fun h ↦ by rw [h] at hbd; norm_num at hbd)
      (fun h ↦ by rw [h] at hbd; norm_num at hbd)).comp ψ
        ((hasDerivAt_sin ψ).const_mul κ')).congr_deriv ?_
    rw [mul_pow]; ring
  · rw [min_eq_left pi_div_two_pos.le, max_eq_right pi_div_two_pos.le] at hψ
    have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hκ0.le hcos.le)
      (sqrt_pos.mpr (TauCeti.one_sub_mul_sin_sq_pos hκsq ψ)).le)

private lemma arcsin_inv_sin_deriv {k : ℝ} (hk : 1 < k) :
    ContinuousOn (fun ψ : ℝ ↦ arcsin (k⁻¹ * sin ψ)) [[(0 : ℝ), π / 2]] ∧
      (∀ ψ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)), HasDerivAt
        (fun ψ : ℝ ↦ arcsin (k⁻¹ * sin ψ)) (k⁻¹ * cos ψ / √(1 - k⁻¹ ^ 2 * sin ψ ^ 2)) ψ) ∧
      (∀ ψ ∈ Ioo (min (0 : ℝ) (π / 2)) (max 0 (π / 2)),
        0 ≤ k⁻¹ * cos ψ / √(1 - k⁻¹ ^ 2 * sin ψ ^ 2)) := by
  have hksq := inv_sq_lt_one_of_one_lt hk
  refine ⟨continuous_arcsin.continuousOn.comp (by fun_prop) (mapsTo_image _ _), fun ψ _ ↦ ?_,
    fun ψ hψ ↦ ?_⟩
  · have hbd : (k⁻¹ * sin ψ) ^ 2 < 1 := by
      have := sin_sq_le_one ψ; rw [mul_pow]; nlinarith [sq_nonneg k⁻¹, sq_nonneg (sin ψ)]
    refine ((hasDerivAt_arcsin (fun h ↦ by rw [h] at hbd; norm_num at hbd)
      (fun h ↦ by rw [h] at hbd; norm_num at hbd)).comp ψ
        ((hasDerivAt_sin ψ).const_mul k⁻¹)).congr_deriv ?_
    rw [mul_pow]; ring
  · rw [min_eq_left pi_div_two_pos.le, max_eq_right pi_div_two_pos.le] at hψ
    have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
    exact div_nonneg (mul_nonneg (inv_pos.mpr (zero_lt_one.trans hk)).le hcos.le)
      (sqrt_pos.mpr (TauCeti.one_sub_mul_sin_sq_pos hksq ψ)).le

private lemma arccos_comp_kappa_endpoints {k : ℝ} (hk : 1 < k) :
    arccos (√(1 - k⁻¹ ^ 2) * sin 0) = π / 2 ∧
      arccos (√(1 - k⁻¹ ^ 2) * sin (π / 2)) = arcsin k⁻¹ :=
  ⟨by simp, by rw [sin_pi_div_two, mul_one, ← cos_arcsin, arccos_cos
    (arcsin_inv_mem_Ioo hk).1.le ((arcsin_inv_mem_Ioo hk).2.le.trans (by linarith [pi_pos]))]⟩

private lemma sin_arcsin_inv_mul_sin {k : ℝ} (hk : 1 < k) (ψ : ℝ) :
    sin (arcsin (k⁻¹ * sin ψ)) = k⁻¹ * sin ψ := by
  have hk1 : k⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hk).le
  refine sin_arcsin ?_ ?_ <;>
    nlinarith [neg_one_le_sin ψ, sin_le_one ψ, inv_pos.mpr (zero_lt_one.trans hk)]

private lemma cos_arccos_kappa_mul_sin (k ψ : ℝ) :
    cos (arccos (√(1 - k⁻¹ ^ 2) * sin ψ)) = √(1 - k⁻¹ ^ 2) * sin ψ := by
  have hκ0 : 0 ≤ √(1 - k⁻¹ ^ 2) := sqrt_nonneg _
  have hκ1 : √(1 - k⁻¹ ^ 2) ≤ 1 := by rw [sqrt_le_one]; linarith [sq_nonneg k⁻¹]
  refine cos_arccos ?_ ?_ <;> nlinarith [neg_one_le_sin ψ, sin_le_one ψ]

private lemma integrable_lower_iff {k : ℝ} (hk : 1 < k) (g : ℝ → ℝ) :
    IntervalIntegrable g volume 0 (arcsin k⁻¹) ↔ IntervalIntegrable
      (fun ψ : ℝ ↦ g (arcsin (k⁻¹ * sin ψ)) * (k⁻¹ * cos ψ / √(1 - k⁻¹ ^ 2 * sin ψ ^ 2)))
      volume 0 (π / 2) := by
  have ⟨hc, hd, hnn⟩ := arcsin_inv_sin_deriv hk
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) hc hd hnn
  simp only [sin_zero, mul_zero, arcsin_zero, sin_pi_div_two, mul_one,
    Function.comp_apply] at hiff
  exact hiff.symm

private lemma integral_lower_eq {k : ℝ} (hk : 1 < k) (g : ℝ → ℝ) :
    (∫ θ in (0 : ℝ)..arcsin k⁻¹, g θ) = ∫ ψ in (0 : ℝ)..π / 2,
      g (arcsin (k⁻¹ * sin ψ)) * (k⁻¹ * cos ψ / √(1 - k⁻¹ ^ 2 * sin ψ ^ 2)) := by
  have ⟨hc, hd, hnn⟩ := arcsin_inv_sin_deriv hk
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hc hd hnn
  simp only [sin_zero, mul_zero, arcsin_zero, sin_pi_div_two, mul_one,
    Function.comp_apply] at hsub
  exact hsub.symm

private lemma integrable_upper_iff {k : ℝ} (hk : 1 < k) (g : ℝ → ℝ) :
    IntervalIntegrable g volume (arcsin k⁻¹) (π / 2) ↔ IntervalIntegrable
      (fun ψ : ℝ ↦ g (arccos (√(1 - k⁻¹ ^ 2) * sin ψ)) *
        (√(1 - k⁻¹ ^ 2) * cos ψ / √(1 - √(1 - k⁻¹ ^ 2) ^ 2 * sin ψ ^ 2))) volume 0 (π / 2) := by
  have ⟨hc, hd, hnp⟩ := arccos_comp_kappa_sin_deriv hk
  have ⟨he0, he1⟩ := arccos_comp_kappa_endpoints hk
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (a := (0 : ℝ)) (b := π / 2) (g := g) hc hd hnp
  rw [he0, he1] at hiff
  refine IntervalIntegrable.symm_iff.trans (hiff.symm.trans ?_)
  simp only [Function.comp_apply, mul_neg]
  exact ⟨fun h ↦ by simpa only [Pi.neg_def, neg_neg] using h.neg,
    fun h ↦ by simpa only [Pi.neg_def] using h.neg⟩

private lemma integral_upper_eq {k : ℝ} (hk : 1 < k) (g : ℝ → ℝ) :
    (∫ θ in arcsin k⁻¹..π / 2, g θ) = ∫ ψ in (0 : ℝ)..π / 2,
      g (arccos (√(1 - k⁻¹ ^ 2) * sin ψ)) *
        (√(1 - k⁻¹ ^ 2) * cos ψ / √(1 - √(1 - k⁻¹ ^ 2) ^ 2 * sin ψ ^ 2)) := by
  have ⟨hc, hd, hnp⟩ := arccos_comp_kappa_sin_deriv hk
  have ⟨he0, he1⟩ := arccos_comp_kappa_endpoints hk
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := π / 2) (g := g) hc hd hnp
  rw [he0, he1] at hsub; apply neg_inj.mp
  rw [← integral_symm, ← hsub, ← intervalIntegral.integral_neg]
  simp only [Function.comp_apply, mul_neg]

private lemma lower_rpow_neg_half_eq {k ψ : ℝ} (hk : 1 < k) (hψ : ψ ∈ Ioo 0 (π / 2)) :
    (1 - k ^ 2 * sin (arcsin (k⁻¹ * sin ψ)) ^ 2) ^ (-1 / 2 : ℝ) *
        (k⁻¹ * cos ψ / √(1 - k⁻¹ ^ 2 * sin ψ ^ 2)) =
      k⁻¹ * (1 - k⁻¹ ^ 2 * sin ψ ^ 2) ^ (-1 / 2 : ℝ) := by
  have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
  have hrad := TauCeti.one_sub_mul_sin_sq_pos (inv_sq_lt_one_of_one_lt hk) ψ
  have hk0 : k ≠ 0 := (zero_lt_one.trans hk).ne'
  rw [sin_arcsin_inv_mul_sin hk ψ, show 1 - k ^ 2 * (k⁻¹ * sin ψ) ^ 2 = cos ψ ^ 2 by
    rw [mul_pow, inv_pow]; field_simp; rw [cos_sq'], ← inv_sqrt_eq_rpow, ← inv_sqrt_eq_rpow,
    sqrt_sq hcos.le]
  field_simp [hcos.ne', (sqrt_pos.mpr hrad).ne']

private lemma upper_rpow_neg_half_eq {k ψ : ℝ} (hk : 1 < k) (hψ : ψ ∈ Ioo 0 (π / 2)) :
    let κ' := √(1 - k⁻¹ ^ 2)
    (k ^ 2 * sin (arccos (κ' * sin ψ)) ^ 2 - 1) ^ (-1 / 2 : ℝ) *
        (κ' * cos ψ / √(1 - κ' ^ 2 * sin ψ ^ 2)) =
      k⁻¹ * (1 - κ' ^ 2 * sin ψ ^ 2) ^ (-1 / 2 : ℝ) := by
  intro κ'
  have hκ0 : 0 < κ' := sqrt_pos.mpr (sub_pos.mpr (inv_sq_lt_one_of_one_lt hk))
  have hκsq : κ' ^ 2 = 1 - k⁻¹ ^ 2 := sq_sqrt (sub_nonneg.mpr (inv_sq_lt_one_of_one_lt hk).le)
  have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
  have hrad := TauCeti.one_sub_mul_sin_sq_pos (comp_kappa_sq_lt_one_of_one_lt hk) ψ
  have hk0 : 0 < k := zero_lt_one.trans hk
  rw [show k ^ 2 * sin (arccos (κ' * sin ψ)) ^ 2 - 1 = (k * κ' * cos ψ) ^ 2 by
    rw [sin_sq, cos_arccos_kappa_mul_sin k ψ, mul_pow, mul_pow, mul_pow, hκsq, cos_sq']
    field_simp [hk0.ne']; ring, ← inv_sqrt_eq_rpow, ← inv_sqrt_eq_rpow,
    sqrt_sq (mul_nonneg (mul_nonneg hk0.le hκ0.le) hcos.le)]
  field_simp [hk0.ne', hκ0.ne', hcos.ne', (sqrt_pos.mpr hrad).ne']

private lemma upper_one_sub_sin_sq_eq {n k : ℝ} (hn : n < 1) (hk : 1 < k) (ψ : ℝ) :
    1 - n * sin (arccos (√(1 - k⁻¹ ^ 2) * sin ψ)) ^ 2 =
      (1 - n) * (1 - (-n * (k ^ 2 - 1) / ((1 - n) * k ^ 2)) * sin ψ ^ 2) := by
  rw [sin_sq, cos_arccos_kappa_mul_sin k ψ, mul_pow,
    sq_sqrt (sub_nonneg.mpr (inv_sq_lt_one_of_one_lt hk).le)]
  field_simp [(zero_lt_one.trans hk).ne', (sub_pos.mpr hn).ne']; ring

private lemma lower_ellipticPi_eq {n k ψ : ℝ} (hk : 1 < k) (hψ : ψ ∈ Ioo 0 (π / 2)) :
    (1 - n * sin (arcsin (k⁻¹ * sin ψ)) ^ 2)⁻¹ *
        (1 - k ^ 2 * sin (arcsin (k⁻¹ * sin ψ)) ^ 2) ^ (-1 / 2 : ℝ) *
        (k⁻¹ * cos ψ / √(1 - k⁻¹ ^ 2 * sin ψ ^ 2)) =
      k⁻¹ * ((1 - n / k ^ 2 * sin ψ ^ 2)⁻¹ * (1 - k⁻¹ ^ 2 * sin ψ ^ 2) ^ (-1 / 2 : ℝ)) := by
  rw [mul_assoc, lower_rpow_neg_half_eq hk hψ, sin_arcsin_inv_mul_sin hk ψ,
    show 1 - n * (k⁻¹ * sin ψ) ^ 2 = 1 - n / k ^ 2 * sin ψ ^ 2 by rw [mul_pow, inv_pow]; ring]
  ring

private lemma upper_ellipticPi_eq {n k ψ : ℝ} (hn : n < 1) (hk : 1 < k)
    (hψ : ψ ∈ Ioo 0 (π / 2)) :
    let κ' := √(1 - k⁻¹ ^ 2)
    (1 - n * sin (arccos (κ' * sin ψ)) ^ 2)⁻¹ *
        (k ^ 2 * sin (arccos (κ' * sin ψ)) ^ 2 - 1) ^ (-1 / 2 : ℝ) *
        (κ' * cos ψ / √(1 - κ' ^ 2 * sin ψ ^ 2)) =
      (k * (1 - n))⁻¹ * ((1 - (-n * (k ^ 2 - 1) / ((1 - n) * k ^ 2)) * sin ψ ^ 2)⁻¹ *
        (1 - κ' ^ 2 * sin ψ ^ 2) ^ (-1 / 2 : ℝ)) := by
  intro κ'
  rw [mul_assoc, upper_rpow_neg_half_eq hk hψ, upper_one_sub_sin_sq_eq hn hk ψ,
    mul_inv (1 - n), mul_inv k]
  ring

/-- For `k > 1`, `(1 - k² sin² θ)^(-1/2)` is interval integrable on `0..arcsin k⁻¹`. -/
theorem intervalIntegrable_rpow_neg_half_zero_arcsin {k : ℝ} (hk : 1 < k) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ))
      volume 0 (arcsin k⁻¹) := by
  rw [integrable_lower_iff hk]
  refine ((TauCeti.Real.intervalIntegrable_legendreF_integrand
    (inv_sq_lt_one_of_one_lt hk) 0 (π / 2)).const_mul k⁻¹).congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact (lower_rpow_neg_half_eq hk hψ).symm

/-- For `k > 1`, `(k² sin² θ - 1)^(-1/2)` is interval integrable on `arcsin k⁻¹..π / 2`. -/
theorem intervalIntegrable_rpow_neg_half_arcsin_pi_div_two {k : ℝ} (hk : 1 < k) :
    IntervalIntegrable (fun θ : ℝ ↦ (k ^ 2 * sin θ ^ 2 - 1) ^ (-1 / 2 : ℝ))
      volume (arcsin k⁻¹) (π / 2) := by
  rw [integrable_upper_iff hk]
  refine ((TauCeti.Real.intervalIntegrable_legendreF_integrand
    (comp_kappa_sq_lt_one_of_one_lt hk) 0 (π / 2)).const_mul k⁻¹).congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact (upper_rpow_neg_half_eq hk hψ).symm

/-- For every `k : ℝ`, `(1 - k² sin² θ)^(1/2)` is interval integrable on `0..arcsin k⁻¹`. -/
theorem intervalIntegrable_rpow_half_zero_arcsin (k : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - k ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ))
      volume 0 (arcsin k⁻¹) :=
  TauCeti.Real.intervalIntegrable_legendreE_integrand k 0 (arcsin k⁻¹)

/-- For every `k : ℝ`, `(k² sin² θ - 1)^(1/2)` is interval integrable on `arcsin k⁻¹..π / 2`. -/
theorem intervalIntegrable_rpow_half_arcsin_pi_div_two (k : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (k ^ 2 * sin θ ^ 2 - 1) ^ (1 / 2 : ℝ))
      volume (arcsin k⁻¹) (π / 2) :=
  (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).intervalIntegrable
    (arcsin k⁻¹) (π / 2)

/-- For `n < 1` and `k > 1`, the third-kind integrand `(1 - n sin² θ)⁻¹ (1 - k² sin² θ)^(-1/2)`
is interval integrable on `0..arcsin k⁻¹`. -/
theorem intervalIntegrable_ellipticPi_zero_arcsin {n k : ℝ} (hn : n < 1) (hk : 1 < k) :
    IntervalIntegrable
      (fun θ : ℝ ↦ (1 - n * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ))
      volume 0 (arcsin k⁻¹) := by
  have hn' : n / k ^ 2 < 1 := (div_lt_one (sq_pos_of_pos (zero_lt_one.trans hk))).mpr
    (hn.trans (one_lt_pow₀ hk two_ne_zero))
  rw [integrable_lower_iff hk]
  refine ((TauCeti.Real.intervalIntegrable_legendrePi_integrand
    (inv_sq_lt_one_of_one_lt hk) hn' 0 (π / 2)).const_mul k⁻¹).congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact (lower_ellipticPi_eq hk hψ).symm

/-- For `n < 1` and `k > 1`, the third-kind integrand `(1 - n sin² θ)⁻¹ (k² sin² θ - 1)^(-1/2)`
is interval integrable on `arcsin k⁻¹..π / 2`. -/
theorem intervalIntegrable_ellipticPi_arcsin_pi_div_two {n k : ℝ} (hn : n < 1) (hk : 1 < k) :
    IntervalIntegrable
      (fun θ : ℝ ↦ (1 - n * sin θ ^ 2)⁻¹ * (k ^ 2 * sin θ ^ 2 - 1) ^ (-1 / 2 : ℝ))
      volume (arcsin k⁻¹) (π / 2) := by
  have hn' : -n * (k ^ 2 - 1) / ((1 - n) * k ^ 2) < 1 := by
    rw [div_lt_one (mul_pos (sub_pos.mpr hn) (sq_pos_of_pos (zero_lt_one.trans hk)))]
    nlinarith [one_lt_pow₀ hk two_ne_zero]
  rw [integrable_upper_iff hk]
  refine ((TauCeti.Real.intervalIntegrable_legendrePi_integrand
    (comp_kappa_sq_lt_one_of_one_lt hk) hn' 0 (π / 2)).const_mul
      (k * (1 - n))⁻¹).congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact (upper_ellipticPi_eq hn hk hψ).symm

/-- **First-kind lower reciprocal-modulus transformation** for `k > 1`:
`∫₀^{arcsin k⁻¹} (1 - k² sin² θ)^(-1/2) dθ = K(k⁻¹) / k`. -/
theorem integral_rpow_neg_half_zero_arcsin_eq_legendreK {k : ℝ} (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..arcsin k⁻¹, (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
      TauCeti.Real.legendreK k⁻¹ / k := by
  rw [integral_lower_eq hk, div_eq_inv_mul _ k, TauCeti.Real.legendreK_def,
    TauCeti.Real.legendreF_def, ← intervalIntegral.integral_const_mul]
  refine integral_congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact lower_rpow_neg_half_eq hk hψ

/-- **First-kind upper reciprocal-modulus transformation** for `k > 1`:
`∫_{arcsin k⁻¹}^{π/2} (k² sin² θ - 1)^(-1/2) dθ = K(√(1 - k⁻²)) / k`. -/
theorem integral_rpow_neg_half_arcsin_pi_div_two_eq_legendreK {k : ℝ} (hk : 1 < k) :
    (∫ θ in arcsin k⁻¹..π / 2, (k ^ 2 * sin θ ^ 2 - 1) ^ (-1 / 2 : ℝ)) =
      TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k := by
  rw [integral_upper_eq hk, div_eq_inv_mul _ k, TauCeti.Real.legendreK_def,
    TauCeti.Real.legendreF_def, ← intervalIntegral.integral_const_mul]
  refine integral_congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact upper_rpow_neg_half_eq hk hψ

/-- **Second-kind lower reciprocal-modulus transformation** for `k > 1`:
`∫₀^{arcsin k⁻¹} (1 - k² sin² θ)^(1/2) dθ = k E(k⁻¹) - ((k² - 1) / k) K(k⁻¹)`. -/
theorem integral_rpow_half_zero_arcsin_eq {k : ℝ} (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..arcsin k⁻¹, (1 - k ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ)) =
      k * TauCeti.Real.legendreEc k⁻¹ - (k ^ 2 - 1) / k * TauCeti.Real.legendreK k⁻¹ := by
  have hksq := inv_sq_lt_one_of_one_lt hk
  have hE := TauCeti.Real.intervalIntegrable_legendreE_integrand k⁻¹ 0 (π / 2)
  have hK := TauCeti.Real.intervalIntegrable_legendreF_integrand hksq 0 (π / 2)
  rw [integral_lower_eq hk, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def,
    TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← integral_sub (hE.const_mul k) (hK.const_mul ((k ^ 2 - 1) / k))]
  refine integral_congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ
  have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
  have hrad := TauCeti.one_sub_mul_sin_sq_pos hksq ψ
  have hk0 : 0 < k := zero_lt_one.trans hk
  rw [sin_arcsin_inv_mul_sin hk ψ, show 1 - k ^ 2 * (k⁻¹ * sin ψ) ^ 2 = cos ψ ^ 2 by
    rw [mul_pow, inv_pow]; field_simp [hk0.ne']; rw [cos_sq'], ← sqrt_eq_rpow,
    ← sqrt_eq_rpow, ← inv_sqrt_eq_rpow, sqrt_sq hcos.le]
  set R := √(1 - k⁻¹ ^ 2 * sin ψ ^ 2)
  have hsq : R ^ 2 = 1 - k⁻¹ ^ 2 * sin ψ ^ 2 := sq_sqrt hrad.le
  field_simp [hk0.ne', (sqrt_pos.mpr hrad).ne']; rw [hsq, cos_sq']; field_simp [hk0.ne']; ring

/-- **Second-kind upper reciprocal-modulus transformation** for `k > 1`:
`∫_{arcsin k⁻¹}^{π/2} (k² sin² θ - 1)^(1/2) dθ =
  k (E(√(1 - k⁻²)) - K(√(1 - k⁻²)) / k²)`. -/
theorem integral_rpow_half_arcsin_pi_div_two_eq {k : ℝ} (hk : 1 < k) :
    (∫ θ in arcsin k⁻¹..π / 2, (k ^ 2 * sin θ ^ 2 - 1) ^ (1 / 2 : ℝ)) =
      k * (TauCeti.Real.legendreEc √(1 - k⁻¹ ^ 2) -
        TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k ^ 2) := by
  rw [integral_upper_eq hk]
  generalize hκdef : √(1 - k⁻¹ ^ 2) = κ'
  have hκsq_lt : κ' ^ 2 < 1 := by rw [← hκdef]; exact comp_kappa_sq_lt_one_of_one_lt hk
  have hE := TauCeti.Real.intervalIntegrable_legendreE_integrand κ' 0 (π / 2)
  have hK := TauCeti.Real.intervalIntegrable_legendreF_integrand hκsq_lt 0 (π / 2)
  rw [mul_sub, TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def,
    TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def,
    ← intervalIntegral.integral_const_mul k, ← intervalIntegral.integral_div (k ^ 2),
    ← intervalIntegral.integral_const_mul k,
    ← integral_sub (hE.const_mul k) ((hK.div_const (k ^ 2)).const_mul k)]
  refine integral_congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ
  have hκ0 : 0 < κ' := by
    rw [← hκdef]; exact sqrt_pos.mpr (sub_pos.mpr (inv_sq_lt_one_of_one_lt hk))
  have hκsq : κ' ^ 2 = 1 - k⁻¹ ^ 2 := by
    rw [← hκdef]; exact sq_sqrt (sub_nonneg.mpr (inv_sq_lt_one_of_one_lt hk).le)
  have hcos : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
  have hrad := TauCeti.one_sub_mul_sin_sq_pos hκsq_lt ψ
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hfac : k ^ 2 * sin (arccos (κ' * sin ψ)) ^ 2 - 1 = (k * κ' * cos ψ) ^ 2 := by
    rw [sin_sq, ← hκdef, cos_arccos_kappa_mul_sin k ψ, hκdef, mul_pow, mul_pow, mul_pow, hκsq,
      cos_sq']
    field_simp [hk0.ne']; ring
  rw [hfac, ← sqrt_eq_rpow, ← sqrt_eq_rpow, ← inv_sqrt_eq_rpow,
    sqrt_sq (mul_nonneg (mul_nonneg hk0.le hκ0.le) hcos.le)]
  set R := √(1 - κ' ^ 2 * sin ψ ^ 2)
  have hsq : R ^ 2 = 1 - κ' ^ 2 * sin ψ ^ 2 := sq_sqrt hrad.le
  field_simp [hk0.ne', (sqrt_pos.mpr hrad).ne']; rw [hsq, hκsq, cos_sq']
  field_simp [hk0.ne']; ring

/-- **Third-kind lower reciprocal-modulus transformation** for `k > 1`:
`∫₀^{arcsin k⁻¹} (1 - n sin² θ)⁻¹ (1 - k² sin² θ)^(-1/2) dθ = Π(k⁻¹, n / k²) / k`. -/
theorem integral_ellipticPi_zero_arcsin_eq (n : ℝ) {k : ℝ} (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..arcsin k⁻¹,
        (1 - n * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
      TauCeti.Real.legendrePic k⁻¹ (n / k ^ 2) / k := by
  rw [integral_lower_eq hk, div_eq_inv_mul _ k, TauCeti.Real.legendrePic_def,
    TauCeti.Real.legendrePi_def, ← intervalIntegral.integral_const_mul]
  refine integral_congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact lower_ellipticPi_eq hk hψ

/-- **Third-kind upper reciprocal-modulus transformation** for `n < 1` and `k > 1`:
`∫_{arcsin k⁻¹}^{π/2} (1 - n sin² θ)⁻¹ (k² sin² θ - 1)^(-1/2) dθ =
  Π(√(1 - k⁻²), -n (k² - 1) / ((1 - n) k²)) / (k (1 - n))`. -/
theorem integral_ellipticPi_arcsin_pi_div_two_eq {n k : ℝ} (hn : n < 1) (hk : 1 < k) :
    (∫ θ in arcsin k⁻¹..π / 2,
        (1 - n * sin θ ^ 2)⁻¹ * (k ^ 2 * sin θ ^ 2 - 1) ^ (-1 / 2 : ℝ)) =
      TauCeti.Real.legendrePic √(1 - k⁻¹ ^ 2) (-n * (k ^ 2 - 1) / ((1 - n) * k ^ 2)) /
        (k * (1 - n)) := by
  rw [integral_upper_eq hk, div_eq_inv_mul _ (k * (1 - n)), TauCeti.Real.legendrePic_def,
    TauCeti.Real.legendrePi_def, ← intervalIntegral.integral_const_mul]
  refine integral_congr_uIoo fun ψ hψ ↦ ?_
  rw [uIoo_of_le pi_div_two_pos.le] at hψ; exact upper_ellipticPi_eq hn hk hψ

/-! ### Complex-branch reciprocal-modulus identities -/

private lemma one_sub_sq_mul_sin_sq_pos_of_mem_Ioo {k θ : ℝ} (hk : 1 < k)
    (hθ : θ ∈ Ioo 0 (arcsin k⁻¹)) : 0 < 1 - k ^ 2 * sin θ ^ 2 := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hφ := arcsin_inv_mem_Ioo hk
  have hsin_lt : sin θ < k⁻¹ :=
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, pi_pos]) hφ.2.le hθ.2).trans_eq
      (sin_arcsin (by linarith [inv_pos.mpr hk0]) (inv_lt_one_of_one_lt₀ hk).le)
  have hsin_nn : 0 ≤ sin θ :=
    sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.le.trans (hφ.2.le.trans (by linarith [pi_pos])))
  have hmul := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hsin_lt) (sq_pos_of_pos hk0)
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hk0.ne')] at hmul; linarith

private lemma one_sub_sq_mul_sin_sq_neg_of_mem_Ioo {k θ : ℝ} (hk : 1 < k)
    (hθ : θ ∈ Ioo (arcsin k⁻¹) (π / 2)) : 1 - k ^ 2 * sin θ ^ 2 < 0 := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hsin_gt : k⁻¹ < sin θ := by
    calc k⁻¹ = sin (arcsin k⁻¹) :=
          (sin_arcsin (by linarith [inv_pos.mpr hk0]) (inv_lt_one_of_one_lt₀ hk).le).symm
      _ < sin θ := sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [(arcsin_inv_mem_Ioo hk).1, pi_pos]) hθ.2.le hθ.1
  have hmul := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [inv_pos.mpr hk0]) hsin_gt)
    (sq_pos_of_pos hk0)
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hk0.ne')] at hmul; linarith

private lemma integral_zero_pi_div_two_of_eqOn_Ioo {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Ioo 0 (π / 2))
    {f₀ f₁ : ℝ → ℝ} (hf₀ : IntervalIntegrable f₀ volume 0 φ₀)
    (hf₁ : IntervalIntegrable f₁ volume φ₀ (π / 2)) (c : ℂ) (F : ℝ → ℂ)
    (hF₀ : EqOn F (fun θ ↦ (f₀ θ : ℂ)) (Ioo 0 φ₀))
    (hF₁ : EqOn F (fun θ ↦ c * (f₁ θ : ℂ)) (Ioo φ₀ (π / 2))) :
    (∫ θ in (0 : ℝ)..π / 2, F θ) =
      ((∫ θ in (0 : ℝ)..φ₀, f₀ θ : ℝ) : ℂ) + c * ((∫ θ in φ₀..π / 2, f₁ θ : ℝ) : ℂ) := by
  have hint0 := IntervalIntegrable.congr_uIoo
    (⟨Complex.ofRealCLM.integrable_comp hf₀.1, Complex.ofRealCLM.integrable_comp hf₀.2⟩ :
      IntervalIntegrable (fun x : ℝ ↦ (f₀ x : ℂ)) volume 0 φ₀)
    (by rw [uIoo_of_le hφ₀.1.le]; exact hF₀.symm)
  have hint1 := IntervalIntegrable.congr_uIoo (IntervalIntegrable.const_mul
    (⟨Complex.ofRealCLM.integrable_comp hf₁.1, Complex.ofRealCLM.integrable_comp hf₁.2⟩ :
      IntervalIntegrable (fun x : ℝ ↦ (f₁ x : ℂ)) volume φ₀ (π / 2)) c)
    (by rw [uIoo_of_le hφ₀.2.le]; exact hF₁.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1]
  congr 1
  · rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr_uIoo (by rw [uIoo_of_le hφ₀.1.le]; exact hF₀)
  · rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_uIoo (by rw [uIoo_of_le hφ₀.2.le]; exact hF₁)

/-- **Complex-branch first-kind reciprocal-modulus identity** for `k > 1` and branch sign `σ`:
combining `(1 - k² sin² θ)^(-1/2)` on `[0, arcsin k⁻¹]` with `σ I (k² sin² θ - 1)^(-1/2)` on
`(arcsin k⁻¹, π/2]` yields `K(k⁻¹) / k + σ I K(√(1 - k⁻²)) / k`. -/
theorem integral_complex_branch_rpow_neg_half_eq {k : ℝ} (hk : 1 < k) (σ : ℝ) :
    (∫ θ in (0 : ℝ)..π / 2,
        if 0 ≤ 1 - k ^ 2 * sin θ ^ 2
        then (((1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
        else (σ : ℂ) * Complex.I * (((k ^ 2 * sin θ ^ 2 - 1) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) =
      ((TauCeti.Real.legendreK k⁻¹ / k : ℝ) : ℂ) +
        (σ : ℂ) * Complex.I * ((TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k : ℝ) : ℂ) := by
  rw [integral_zero_pi_div_two_of_eqOn_Ioo (arcsin_inv_mem_Ioo hk)
    (intervalIntegrable_rpow_neg_half_zero_arcsin hk)
    (intervalIntegrable_rpow_neg_half_arcsin_pi_div_two hk) ((σ : ℂ) * Complex.I) _
    (fun _ hθ ↦ ite_eq_left (one_sub_sq_mul_sin_sq_pos_of_mem_Ioo hk hθ).le)
    (fun _ hθ ↦ ite_eq_right (one_sub_sq_mul_sin_sq_neg_of_mem_Ioo hk hθ).not_ge),
    integral_rpow_neg_half_zero_arcsin_eq_legendreK hk,
    integral_rpow_neg_half_arcsin_pi_div_two_eq_legendreK hk]

/-- **Complex-branch second-kind reciprocal-modulus identity** for `k > 1` and branch sign `σ`:
combining `(1 - k² sin² θ)^(1/2)` on `[0, arcsin k⁻¹]` with `σ I (k² sin² θ - 1)^(1/2)` on
`(arcsin k⁻¹, π/2]` equals
`(k E(k⁻¹) - (k² - 1)/k K(k⁻¹)) + σ I k (E(√(1 - k⁻²)) - K(√(1 - k⁻²)) / k²)`. -/
theorem integral_complex_branch_rpow_half_eq {k : ℝ} (hk : 1 < k) (σ : ℝ) :
    (∫ θ in (0 : ℝ)..π / 2,
        if 0 ≤ 1 - k ^ 2 * sin θ ^ 2
        then (((1 - k ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
        else (σ : ℂ) * Complex.I * (((k ^ 2 * sin θ ^ 2 - 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      ((k * TauCeti.Real.legendreEc k⁻¹ -
          (k ^ 2 - 1) / k * TauCeti.Real.legendreK k⁻¹ : ℝ) : ℂ) +
        (σ : ℂ) * Complex.I *
          ((k * (TauCeti.Real.legendreEc √(1 - k⁻¹ ^ 2) -
            TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k ^ 2) : ℝ) : ℂ) := by
  rw [integral_zero_pi_div_two_of_eqOn_Ioo (arcsin_inv_mem_Ioo hk)
    (intervalIntegrable_rpow_half_zero_arcsin k)
    (intervalIntegrable_rpow_half_arcsin_pi_div_two k) ((σ : ℂ) * Complex.I) _
    (fun _ hθ ↦ ite_eq_left (one_sub_sq_mul_sin_sq_pos_of_mem_Ioo hk hθ).le)
    (fun _ hθ ↦ ite_eq_right (one_sub_sq_mul_sin_sq_neg_of_mem_Ioo hk hθ).not_ge),
    integral_rpow_half_zero_arcsin_eq hk, integral_rpow_half_arcsin_pi_div_two_eq hk]

/-- **Complex-branch third-kind reciprocal-modulus identity** for `n < 1`, `k > 1`, and branch
sign `σ`. -/
theorem integral_complex_branch_ellipticPi_eq {n k : ℝ} (hn : n < 1) (hk : 1 < k) (σ : ℝ) :
    (∫ θ in (0 : ℝ)..π / 2,
        ((1 - n * sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
          (if 0 ≤ 1 - k ^ 2 * sin θ ^ 2
           then (((1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
           else (σ : ℂ) * Complex.I * (((k ^ 2 * sin θ ^ 2 - 1) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) =
      ((TauCeti.Real.legendrePic k⁻¹ (n / k ^ 2) / k : ℝ) : ℂ) +
        (σ : ℂ) * Complex.I *
          ((TauCeti.Real.legendrePic √(1 - k⁻¹ ^ 2)
            (-n * (k ^ 2 - 1) / ((1 - n) * k ^ 2)) / (k * (1 - n)) : ℝ) : ℂ) := by
  rw [integral_zero_pi_div_two_of_eqOn_Ioo (arcsin_inv_mem_Ioo hk)
    (intervalIntegrable_ellipticPi_zero_arcsin hn hk)
    (intervalIntegrable_ellipticPi_arcsin_pi_div_two hn hk) ((σ : ℂ) * Complex.I) _
    (fun _ hθ ↦ by dsimp only; rw [ite_eq_left (one_sub_sq_mul_sin_sq_pos_of_mem_Ioo hk hθ).le,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul])
    (fun _ hθ ↦ by
      dsimp only; rw [ite_eq_right (one_sub_sq_mul_sin_sq_neg_of_mem_Ioo hk hθ).not_ge,
        ← Complex.ofReal_inv]; push_cast; ring),
    integral_ellipticPi_zero_arcsin_eq n hk, integral_ellipticPi_arcsin_pi_div_two_eq hn hk]

private lemma ofReal_cpow_of_neg {x : ℝ} (hx : x < 0) (r : ℝ) :
    ((x : ℂ) ^ (r : ℂ)) =
      Complex.exp (((π * r : ℝ) : ℂ) * Complex.I) * ((((-x) ^ r : ℝ) : ℂ)) := by
  rw [Complex.ofReal_cpow_of_nonpos hx.le, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow (neg_nonneg.mpr hx.le), mul_comm]; congr 2; push_cast; ring

private lemma ofReal_cpow_neg_half (x : ℝ) :
    ((x : ℂ) ^ (-1 / 2 : ℂ)) = if 0 ≤ x then (((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
      else ((-1 : ℝ) : ℂ) * Complex.I * ((((-x) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) := by
  rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl]
  split_ifs with hx
  · rw [← Complex.ofReal_cpow hx]
  · rw [ofReal_cpow_of_neg (not_le.mp hx) (-1 / 2),
      show π * (-1 / 2 : ℝ) = -(π / 2) by ring, Complex.exp_mul_I]; simp

private lemma ofReal_cpow_half (x : ℝ) :
    ((x : ℂ) ^ (1 / 2 : ℂ)) = if 0 ≤ x then (((x ^ (1 / 2 : ℝ) : ℝ) : ℂ))
      else ((1 : ℝ) : ℂ) * Complex.I * ((((-x) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
  split_ifs with hx
  · rw [← Complex.ofReal_cpow hx]
  · rw [ofReal_cpow_of_neg (not_le.mp hx) (1 / 2),
      show π * (1 / 2 : ℝ) = π / 2 by ring, Complex.exp_mul_I]; simp

/-- **Principal `Complex.cpow` first-kind reciprocal-modulus identity** for `k > 1`:
`∫₀^{π/2} (1 - k² sin² θ)^(-1/2) dθ = K(k⁻¹) / k - I K(√(1 - k⁻²)) / k`. -/
theorem integral_cpow_neg_half_reciprocal {k : ℝ} (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..π / 2, ((1 - k ^ 2 * sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) =
      ((TauCeti.Real.legendreK k⁻¹ / k : ℝ) : ℂ) -
        Complex.I * ((TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k : ℝ) : ℂ) := by
  refine (integral_congr fun θ _ ↦ by rw [ofReal_cpow_neg_half, neg_sub]).trans ?_
  rw [integral_complex_branch_rpow_neg_half_eq hk (-1)]; push_cast; ring

/-- **Principal `Complex.cpow` second-kind reciprocal-modulus identity** for `k > 1`:
`∫₀^{π/2} (1 - k² sin² θ)^(1/2) dθ =
  (k E(k⁻¹) - (k² - 1)/k K(k⁻¹)) + I k (E(√(1 - k⁻²)) - K(√(1 - k⁻²)) / k²)`. -/
theorem integral_cpow_half_reciprocal {k : ℝ} (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..π / 2, ((1 - k ^ 2 * sin θ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((k * TauCeti.Real.legendreEc k⁻¹ -
          (k ^ 2 - 1) / k * TauCeti.Real.legendreK k⁻¹ : ℝ) : ℂ) +
        Complex.I *
          ((k * (TauCeti.Real.legendreEc √(1 - k⁻¹ ^ 2) -
            TauCeti.Real.legendreK √(1 - k⁻¹ ^ 2) / k ^ 2) : ℝ) : ℂ) := by
  refine (integral_congr fun θ _ ↦ by rw [ofReal_cpow_half, neg_sub]).trans ?_
  rw [integral_complex_branch_rpow_half_eq hk 1]; push_cast; ring

/-- **Principal `Complex.cpow` third-kind reciprocal-modulus identity** (`n < 1`, `k > 1`). -/
theorem integral_ellipticPi_cpow_reciprocal {n k : ℝ} (hn : n < 1) (hk : 1 < k) :
    (∫ θ in (0 : ℝ)..π / 2,
        ((1 - n * sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
          ((1 - k ^ 2 * sin θ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) =
      ((TauCeti.Real.legendrePic k⁻¹ (n / k ^ 2) / k : ℝ) : ℂ) -
        Complex.I *
          ((TauCeti.Real.legendrePic √(1 - k⁻¹ ^ 2)
            (-n * (k ^ 2 - 1) / ((1 - n) * k ^ 2)) / (k * (1 - n)) : ℝ) : ℂ) := by
  refine (integral_congr fun θ _ ↦ by rw [ofReal_cpow_neg_half, neg_sub]).trans ?_
  rw [integral_complex_branch_ellipticPi_eq hn hk (-1)]; push_cast; ring

/-! ### Sharpness and concrete witnesses -/

/-- Concrete positivity witness: `0 < ellipticPiParam (1 / 2) (-1)`. -/
theorem ellipticPiParam_half_neg_one_pos : 0 < ellipticPiParam (1 / 2) (-1) :=
  ellipticPiParam_pos (by norm_num) (by norm_num)

/-- Concrete exact evaluation witness: `ellipticPiParam (3 / 4) 0 = π`. -/
theorem ellipticPiParam_three_fourths_zero : ellipticPiParam (3 / 4) 0 = π := by
  have hrt : √(1 - (3 / 4 : ℝ)) = 1 / 2 := by
    rw [show (1 - (3 / 4 : ℝ)) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [ellipticPiParam_zero_param (by norm_num), hrt]; ring

/-- Concrete diagonal (`n = s`) witness: `ellipticPiParam (-1) (-1) = ellipticEParam (-1) / 2`. -/
theorem ellipticPiParam_neg_one_self :
    ellipticPiParam (-1) (-1) = TauCeti.Real.ellipticEParam (-1) / 2 := by
  simpa [show (1 - (-1 : ℝ)) = 2 by norm_num] using
    ellipticPiParam_self (by norm_num : (-1 : ℝ) < 1)

/-- Concrete T-duality consistency witness at `(n, s) = (1 / 2, -1)`. -/
theorem ellipticPiParam_tDuality_witness :
    ellipticPiParam (1 / 2) (-1) =
      (1 / (3 / 2 * √2)) * TauCeti.Real.legendreK (1 / √2) +
        (1 / 2) / (3 / 2 * √2) * TauCeti.Real.legendrePic (1 / √2) (3 / 4) := by
  have h := ellipticPiParam_of_nonpos (n := 1 / 2) (s := -1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h; rw [h, one_div √2]; ring

/-- Concrete `k = 2` reciprocal-modulus witness splitting at `arcsin (1 / 2) = π / 6`. -/
theorem integral_rpow_neg_half_two_witness :
    (∫ θ in (0 : ℝ)..π / 6, (1 - 2 ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) =
        TauCeti.Real.legendreK (1 / 2) / 2 ∧
      (∫ θ in π / 6..π / 2, (2 ^ 2 * sin θ ^ 2 - 1) ^ (-1 / 2 : ℝ)) =
        TauCeti.Real.legendreK (√3 / 2) / 2 := by
  have harc : arcsin (2 : ℝ)⁻¹ = π / 6 := by
    rw [show (2 : ℝ)⁻¹ = sin (π / 6) by norm_num [sin_pi_div_six],
      arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  have hsqrt : √(1 - (2 : ℝ)⁻¹ ^ 2) = √3 / 2 := by
    rw [show (1 - (2 : ℝ)⁻¹ ^ 2 : ℝ) = 3 / 4 by norm_num, sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h1 := integral_rpow_neg_half_zero_arcsin_eq_legendreK (k := 2) (by norm_num)
  have h2 := integral_rpow_neg_half_arcsin_pi_div_two_eq_legendreK (k := 2) (by norm_num)
  rw [harc, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at h1; rw [harc, hsqrt] at h2; exact ⟨h1, h2⟩

private lemma not_intervalIntegrable_of_inv_le {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo 0 b, x⁻¹ ≤ f x) : ¬ IntervalIntegrable f volume 0 b := by
  intro h
  have hinv : ¬ IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 b := by
    rw [intervalIntegrable_inv_iff]; rintro (rfl | hmem); exacts [hb.ne rfl, hmem left_mem_uIcc]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at h
  exact hinv ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr
    (h.mono' (((continuousOn_id : ContinuousOn id (Ioo (0 : ℝ) b)).inv₀
      fun x hx ↦ hx.1.ne').aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1)]; exact hf x hx)))

/-- Boundary sharpness at `n = 1` (`s = 0`): the integrand of `ellipticPiParam 1 0` is not
interval integrable on `0..π / 2`. -/
theorem not_intervalIntegrable_ellipticPiParam_integrand_one_left :
    ¬ IntervalIntegrable
      (fun θ : ℝ ↦ (1 - 1 * sin θ ^ 2)⁻¹ * (1 - 0 * sin θ ^ 2) ^ (-1 / 2 : ℝ))
      volume 0 (π / 2) := by
  intro h
  have hsub : uIcc (π / 2 - 1) (π / 2) ⊆ uIcc 0 (π / 2) := by
    rw [uIcc_of_le (by linarith [pi_pos]), uIcc_of_le pi_div_two_pos.le]
    exact Icc_subset_Icc (by linarith [two_le_pi]) le_rfl
  have hcomp := ((h.mono_set hsub).comp_sub_left (π / 2)).symm
  simp only [sub_sub_cancel, sub_self] at hcomp
  refine not_intervalIntegrable_of_inv_le zero_lt_one (fun x hx ↦ ?_) hcomp
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [two_le_pi]))
  have hval : (1 - 1 * sin (π / 2 - x) ^ 2)⁻¹ * (1 - 0 * sin (π / 2 - x) ^ 2) ^ (-1 / 2 : ℝ) =
      (sin x ^ 2)⁻¹ := by simp [sin_pi_div_two_sub, cos_sq']
  rw [hval]
  exact inv_anti₀ (sq_pos_of_pos hsin) (by nlinarith [sin_le hx.1.le, hx.2, hsin])

/-- Boundary sharpness at `s = 1` (`n = 0`): the integrand of `ellipticPiParam 0 1` is not
interval integrable on `0..π / 2`. -/
theorem not_intervalIntegrable_ellipticPiParam_integrand_one_right :
    ¬ IntervalIntegrable
      (fun θ : ℝ ↦ (1 - 0 * sin θ ^ 2)⁻¹ * (1 - 1 * sin θ ^ 2) ^ (-1 / 2 : ℝ))
      volume 0 (π / 2) := by
  intro h
  have hcomp := (h.comp_sub_left (π / 2)).symm
  simp only [sub_self, sub_zero] at hcomp
  refine not_intervalIntegrable_of_inv_le pi_div_two_pos (fun x hx ↦ ?_) hcomp
  have hsin_pos : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  have hval : (1 - 0 * sin (π / 2 - x) ^ 2)⁻¹ * (1 - 1 * sin (π / 2 - x) ^ 2) ^ (-1 / 2 : ℝ) =
      (sin x)⁻¹ := by
    simp only [zero_mul, sub_zero, inv_one, one_mul, sin_pi_div_two_sub]
    rw [← sin_sq, ← inv_sqrt_eq_rpow, sqrt_sq hsin_pos.le]
  rw [hval]; exact inv_anti₀ hsin_pos (sin_le hx.1.le)

end Real
