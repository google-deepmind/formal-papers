module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Improper Triple-Bessel Integrals

Improper integral convergence and Gaussian regularization of the triple product of integer-order
Bessel functions of the first kind weighted by `r`,
$$\int_0^\infty r \, J_{\ell_1}(a_1 r) \, J_{\ell_2}(a_2 r) \, J_{\ell_3}(a_3 r) \, \mathrm{d}r,$$
for orders `l₁ l₂ l₃ : ℤ` and positive frequencies `a₁ a₂ a₃ : ℝ`:

1. **Cauchy/improper partial integrals and Gaussian regularization**: Since
   `J_ν(x) = O(x^{-1/2})`, the integrand has envelope `O(r^{-1/2})` and is not in `L¹((0, ∞))`.
   We define `Real.tripleBesselPartial` over `[0, R]`, the improper limit
   `Real.tripleBesselIntegral := Filter.limUnder Filter.atTop (Real.tripleBesselPartial ...)`,
   and the Gaussian-damped integral `Real.tripleBesselGaussian` (absolutely convergent on
   `(0, ∞)` for `0 < eps`).
2. **Nondegenerate convergence**: Using the large-argument Hankel asymptotic expansion (`N = 1`)
   together with product-to-sum expansion and integration by parts, the partial integrals converge
   whenever `0 < a₁`, `0 < a₂`, `0 < a₃`, and `a₁ + a₂ ≠ a₃`, `a₁ + a₃ ≠ a₂`, `a₂ + a₃ ≠ a₁`,
   under standard Lean axioms.

## Main declarations

* `Real.tripleBesselIntegrand`, `Real.intervalIntegrable_tripleBesselIntegrand`,
  `Real.tripleBesselPartial`, `Real.hasDerivAt_tripleBesselPartial`,
  `Real.continuous_tripleBesselPartial`, `Real.tripleBesselGaussian`,
  `Real.integrableOn_tripleBesselGaussian`, `Real.tripleBesselIntegral`.
* `Real.tendsto_tripleBesselPartial_of_nondegenerate`: improper integral convergence for positive
  non-collinear frequencies.

## References

* Djordje Bogdanović, Marija Dimitrijević Ćirić, Stefan Djordjević, Richard J. Szabo, *BV
  quantization of $ϕ^3$-theory on $λ$-Minkowski space: Tree-level correlation functions*,
  arXiv:2604.28114 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology

namespace Real

/-! ### Section 1: Definitions and basic integrability -/

/-- The radial triple-Bessel integrand
`r ↦ r * J_{l₁}(a₁ * r) * J_{l₂}(a₂ * r) * J_{l₃}(a₃ * r)`. -/
def tripleBesselIntegrand (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ r : ℝ) : ℝ :=
  r * besselJ l₁ (a₁ * r) * besselJ l₂ (a₂ * r) * besselJ l₃ (a₃ * r)

/-- Unfolding formula for `Real.tripleBesselIntegrand`. -/
theorem tripleBesselIntegrand_def (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ =
      fun r ↦ r * besselJ l₁ (a₁ * r) * besselJ l₂ (a₂ * r) * besselJ l₃ (a₃ * r) := by
  rfl

@[simp]
theorem tripleBesselIntegrand_apply (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ r : ℝ) :
    tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r =
      r * besselJ l₁ (a₁ * r) * besselJ l₂ (a₂ * r) * besselJ l₃ (a₃ * r) := by
  rfl

/-- Continuity of `Real.tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃` on `ℝ`. -/
@[fun_prop]
theorem continuous_tripleBesselIntegrand (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    Continuous (tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃) := by
  rw [tripleBesselIntegrand_def]
  exact (((continuous_id.mul ((continuous_besselJ_int l₁).comp
    (continuous_const.mul continuous_id))).mul
    ((continuous_besselJ_int l₂).comp (continuous_const.mul continuous_id))).mul
    ((continuous_besselJ_int l₃).comp (continuous_const.mul continuous_id)))

/-- `Real.tripleBesselIntegrand` is interval-integrable on every `[a, b]`. -/
theorem intervalIntegrable_tripleBesselIntegrand (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ a b : ℝ) :
    IntervalIntegrable (tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃) volume a b :=
  (continuous_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃).intervalIntegrable a b

/-- Partial integral `∫ r in (0 : ℝ)..R, tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r`. -/
def tripleBesselPartial (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r

/-- Unfolding formula for `Real.tripleBesselPartial`. -/
theorem tripleBesselPartial_def (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ R : ℝ) :
    tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R =
      ∫ r in (0 : ℝ)..R, tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r := by
  rfl

@[simp]
theorem tripleBesselPartial_zero (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ 0 = 0 := by
  rw [tripleBesselPartial_def, intervalIntegral.integral_same]

/-- Derivative of the partial integral `R ↦ tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R`. -/
theorem hasDerivAt_tripleBesselPartial (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ R : ℝ) :
    HasDerivAt (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃)
      (tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ R) R := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ 0 R)
    ((continuous_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃).stronglyMeasurableAtFilter volume (𝓝 R))
    (continuous_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃).continuousAt
  convert h using 1; rfl

/-- Continuity of `R ↦ tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R`. -/
@[fun_prop]
theorem continuous_tripleBesselPartial (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    Continuous (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) :=
  continuous_iff_continuousAt.mpr fun R ↦
    (hasDerivAt_tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R).continuousAt

/-- Gaussian-regularized triple-Bessel integral
`∫ r in Ioi (0 : ℝ), exp (-eps * r ^ 2) * tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r`. -/
def tripleBesselGaussian (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ eps : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), Real.exp (-eps * r ^ 2) * tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r

/-- Unfolding formula for `Real.tripleBesselGaussian`. -/
theorem tripleBesselGaussian_def (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ eps : ℝ) :
    tripleBesselGaussian l₁ l₂ l₃ a₁ a₂ a₃ eps =
      ∫ r in Ioi (0 : ℝ), Real.exp (-eps * r ^ 2) * tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r := by
  rfl

private lemma integrableOn_exp_neg_mul_sq_mul_self {eps : ℝ} (heps : 0 < eps) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-eps * r ^ 2) * r) (Ioi 0) := by
  set c : ℝ := max 1 (2 / eps)
  have hc1 : 1 ≤ c := le_max_left 1 (2 / eps)
  have hc2 : 2 / eps ≤ c := le_max_right 1 (2 / eps)
  have hc_pos : 0 < c := by linarith
  have hbase : IntegrableOn (fun r : ℝ ↦ c * Real.exp (-(eps / 2) * r ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < eps / 2)).const_mul c |>.integrableOn
  refine hbase.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hnorm : ‖Real.exp (-eps * r ^ 2) * r‖ = Real.exp (-eps * r ^ 2) * r :=
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hr.le)
  rw [hnorm]
  have hr2 : r ≤ r ^ 2 + 1 := by nlinarith
  have hquad : r ^ 2 + 1 ≤ c * ((eps / 2) * r ^ 2 + 1) := by
    have hinv : 2 / eps * (eps / 2) = 1 := by field_simp
    have hmul : 1 ≤ c * (eps / 2) := by
      have := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ eps / 2)
      rwa [hinv] at this
    nlinarith [sq_nonneg r]
  have hexp_le : Real.exp (-(eps / 2) * r ^ 2) * ((eps / 2) * r ^ 2 + 1) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    exact Real.add_one_le_exp ((eps / 2) * r ^ 2)
  have hsplit : Real.exp (-eps * r ^ 2) =
      Real.exp (-(eps / 2) * r ^ 2) * Real.exp (-(eps / 2) * r ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-eps * r ^ 2) * r
      ≤ Real.exp (-(eps / 2) * r ^ 2) * (Real.exp (-(eps / 2) * r ^ 2) * (r ^ 2 + 1)) := by
        rw [hsplit, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr2 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(eps / 2) * r ^ 2) * (c * (Real.exp (-(eps / 2) * r ^ 2) *
          ((eps / 2) * r ^ 2 + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc Real.exp (-(eps / 2) * r ^ 2) * (r ^ 2 + 1)
            ≤ Real.exp (-(eps / 2) * r ^ 2) * (c * ((eps / 2) * r ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le
          _ = c * (Real.exp (-(eps / 2) * r ^ 2) * ((eps / 2) * r ^ 2 + 1)) := by ring
    _ ≤ Real.exp (-(eps / 2) * r ^ 2) * (c * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hc_pos.le)
          (Real.exp_pos _).le
    _ = c * Real.exp (-(eps / 2) * r ^ 2) := by ring

/-- For every `0 < eps`, the Gaussian-damped triple-Bessel integrand is integrable on `(0, ∞)`. -/
theorem integrableOn_tripleBesselGaussian (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) {eps : ℝ}
    (heps : 0 < eps) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-eps * r ^ 2) * tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r)
      (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ Real.exp (-eps * r ^ 2) * tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      (continuous_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃)).aestronglyMeasurable
  refine (integrableOn_exp_neg_mul_sq_mul_self heps).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [tripleBesselIntegrand_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hr]
  have h1 := Real.abs_besselJ_int_le_one l₁ (a₁ * r)
  have h2 := Real.abs_besselJ_int_le_one l₂ (a₂ * r)
  have h3 := Real.abs_besselJ_int_le_one l₃ (a₃ * r)
  have h12 : |besselJ l₁ (a₁ * r)| * |besselJ l₂ (a₂ * r)| ≤ 1 := by
    simpa only [mul_one] using mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h123 : |besselJ l₁ (a₁ * r)| * |besselJ l₂ (a₂ * r)| * |besselJ l₃ (a₃ * r)| ≤ 1 := by
    simpa only [mul_one] using mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
  calc Real.exp (-eps * r ^ 2) *
        (r * |besselJ l₁ (a₁ * r)| * |besselJ l₂ (a₂ * r)| * |besselJ l₃ (a₃ * r)|)
      = Real.exp (-eps * r ^ 2) * r *
          (|besselJ l₁ (a₁ * r)| * |besselJ l₂ (a₂ * r)| * |besselJ l₃ (a₃ * r)|) := by ring
    _ ≤ Real.exp (-eps * r ^ 2) * r * 1 := by gcongr
    _ = Real.exp (-eps * r ^ 2) * r := mul_one _

/-- Improper triple-Bessel integral `lim_{R → ∞} ∫_0^R r J_{l₁}(a₁ r) J_{l₂}(a₂ r) J_{l₃}(a₃ r) dr`
defined via `Filter.limUnder Filter.atTop`. -/
def tripleBesselIntegral (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃)

/-- Unfolding formula for `Real.tripleBesselIntegral`. -/
theorem tripleBesselIntegral_def (l₁ l₂ l₃ : ℤ) (a₁ a₂ a₃ : ℝ) :
    tripleBesselIntegral l₁ l₂ l₃ a₁ a₂ a₃ =
      Filter.limUnder Filter.atTop (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) := by
  rfl

/-! ### Section 2: Convergence of the improper triple-Bessel integral -/

private lemma besselJ_int_natAbs (l : ℤ) (x : ℝ) :
    besselJ (l : ℝ) x =
      (if 0 ≤ l then (1 : ℝ) else (-1 : ℝ) ^ l.natAbs) * besselJ (l.natAbs : ℝ) x := by
  split_ifs with hl
  · conv_lhs => rw [← Int.natAbs_of_nonneg hl]
    rw [one_mul, Int.cast_natCast]
  · push Not at hl
    have hln : l = -(l.natAbs : ℤ) := by omega
    have hneg := Real.besselJ_neg_int (l.natAbs : ℤ) x
    rw [Int.cast_neg, Int.cast_natCast, zpow_natCast] at hneg
    conv_lhs => rw [hln, Int.cast_neg, Int.cast_natCast]
    exact hneg

private lemma exists_hankel_lead_error (l : ℤ) {a : ℝ} (ha : 0 < a) :
    ∃ c θ : ℝ, ∃ E ≥ 0, ∀ r : ℝ, max 1 a⁻¹ ≤ r →
      |besselJ (l : ℝ) (a * r) - c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| ≤
        E * r ^ (-(3 / 2 : ℝ)) ∧
      |besselJ (l : ℝ) (a * r)| ≤ (|c| + E) * r ^ (-(1 / 2 : ℝ)) := by
  set n : ℕ := l.natAbs
  set s : ℝ := if 0 ≤ l then 1 else (-1 : ℝ) ^ n
  have hn : -1 / 2 < (n : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  obtain ⟨C₀, hC₀, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le hn 1
  set c : ℝ := s * Real.sqrt (2 / (π * a))
  set θ : ℝ := (n : ℝ) * π / 2 + π / 4
  set E : ℝ := C₀ * a ^ (-(5 / 2 : ℝ)) +
    Real.sqrt (2 / (π * a)) * |Real.hankelCoeff n 1| * a⁻¹
  refine ⟨c, θ, E, by positivity, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left 1 a⁻¹).trans hr
  have hra1 : 1 ≤ a * r := by
    have hinv : a⁻¹ ≤ r := (le_max_right 1 a⁻¹).trans hr
    have := mul_le_mul_of_nonneg_left hinv ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at this
  have hr0 : 0 < r := by linarith
  have har0 : 0 < a * r := mul_pos ha hr0
  have h1 := hbd (a * r) hra1
  have hE1 : hankelEvenPoly (n : ℝ) 1 (a * r) = 1 := by
    simp [hankelEvenPoly_def, hankelCoeff_zero]
  have hO1 : hankelOddPoly (n : ℝ) 1 (a * r) = hankelCoeff (n : ℝ) 1 * (a * r)⁻¹ := by
    simp [hankelOddPoly_def]
  have hph : hankelPhase (n : ℝ) (a * r) = a * r - θ := by
    rw [hankelPhase_def]; dsimp only [θ]; ring
  have hsqrt : Real.sqrt (2 / (π * (a * r))) =
      Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / (π * (a * r)) = (2 / (π * a)) * r⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hr0.le, Real.sqrt_eq_rpow r]
  have hcos_eq : hankelCosApprox (n : ℝ) 1 (a * r) =
      Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ) -
        Real.sqrt (2 / (π * a)) * Real.hankelCoeff (n : ℝ) 1 * a⁻¹ *
          Real.sin (a * r - θ) * r ^ (-(3 / 2 : ℝ)) := by
    rw [hankelCosApprox_def, hE1, hO1, hph, hsqrt, mul_one]
    have hrpow : r ^ (-(1 / 2 : ℝ)) * (a * r)⁻¹ = a⁻¹ * r ^ (-(3 / 2 : ℝ)) := by
      rw [mul_inv, ← mul_assoc, mul_comm (r ^ (-(1 / 2 : ℝ))), mul_assoc]
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr0]
      norm_num
    linear_combination -Real.sqrt (2 / (π * a)) * Real.sin (a * r - θ) *
      Real.hankelCoeff (n : ℝ) 1 * hrpow
  have hs_abs : |s| = 1 := by
    dsimp only [s]
    split_ifs <;> simp
  have hsub : |besselJ (l : ℝ) (a * r) - c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| =
      |besselJ (n : ℝ) (a * r) -
        Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| := by
    rw [besselJ_int_natAbs l (a * r), show c = s * Real.sqrt (2 / (π * a)) from rfl]
    rw [show s * Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ) =
        s * (Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)) by ring,
      ← mul_sub, abs_mul, hs_abs, one_mul]
  have herr_le : |besselJ (l : ℝ) (a * r) - c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| ≤
      E * r ^ (-(3 / 2 : ℝ)) := by
    rw [hsub]
    have htri := abs_sub_le (besselJ (n : ℝ) (a * r)) (hankelCosApprox (n : ℝ) 1 (a * r))
      (Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ))
    have hdiff2 : |hankelCosApprox (n : ℝ) 1 (a * r) -
        Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| ≤
        Real.sqrt (2 / (π * a)) * |Real.hankelCoeff (n : ℝ) 1| * a⁻¹ * r ^ (-(3 / 2 : ℝ)) := by
      rw [hcos_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (inv_pos.mpr ha),
        abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
      have hsin : |Real.sin (a * r - θ)| ≤ 1 := Real.abs_sin_le_one _
      have hcoeff_nn : 0 ≤ Real.sqrt (2 / (π * a)) * |Real.hankelCoeff (n : ℝ) 1| * a⁻¹ := by
        positivity
      calc Real.sqrt (2 / (π * a)) * |Real.hankelCoeff (n : ℝ) 1| * a⁻¹ *
            |Real.sin (a * r - θ)| * r ^ (-(3 / 2 : ℝ))
          ≤ Real.sqrt (2 / (π * a)) * |Real.hankelCoeff (n : ℝ) 1| * a⁻¹ *
            1 * r ^ (-(3 / 2 : ℝ)) := by
            gcongr
        _ = Real.sqrt (2 / (π * a)) * |Real.hankelCoeff (n : ℝ) 1| * a⁻¹ *
            r ^ (-(3 / 2 : ℝ)) := by ring
    have hpow1 : C₀ * (a * r) ^ (-(5 / 2 : ℝ)) ≤
        C₀ * a ^ (-(5 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) := by
      rw [Real.mul_rpow ha.le hr0.le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have h1' : |besselJ (n : ℝ) (a * r) - hankelCosApprox (n : ℝ) 1 (a * r)| ≤
        C₀ * a ^ (-(5 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) := by
      refine h1.trans (le_of_eq_of_le ?_ hpow1)
      norm_num
    calc |besselJ (n : ℝ) (a * r) -
            Real.sqrt (2 / (π * a)) * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)|
        ≤ C₀ * a ^ (-(5 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) +
            Real.sqrt (2 / (π * a)) * |Real.hankelCoeff (n : ℝ) 1| * a⁻¹ *
              r ^ (-(3 / 2 : ℝ)) := htri.trans (add_le_add h1' hdiff2)
      _ = E * r ^ (-(3 / 2 : ℝ)) := by dsimp only [E]; ring
  refine ⟨herr_le, ?_⟩
  have hm_le : |c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| ≤ |c| * r ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    have hcos1 : |Real.cos (a * r - θ)| ≤ 1 := Real.abs_cos_le_one _
    calc |c| * r ^ (-(1 / 2 : ℝ)) * |Real.cos (a * r - θ)|
        ≤ |c| * r ^ (-(1 / 2 : ℝ)) * 1 := by gcongr
      _ = |c| * r ^ (-(1 / 2 : ℝ)) := by ring
  have he_le : E * r ^ (-(3 / 2 : ℝ)) ≤ E * r ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by positivity)
  have htri_b : |besselJ (l : ℝ) (a * r)| ≤
      |c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| +
        |besselJ (l : ℝ) (a * r) - c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| := by
    calc |besselJ (l : ℝ) (a * r)|
        = |c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ) +
            (besselJ (l : ℝ) (a * r) - c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ))| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
  calc |besselJ (l : ℝ) (a * r)|
      ≤ |c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| +
          |besselJ (l : ℝ) (a * r) - c * r ^ (-(1 / 2 : ℝ)) * Real.cos (a * r - θ)| := htri_b
    _ ≤ |c| * r ^ (-(1 / 2 : ℝ)) + E * r ^ (-(1 / 2 : ℝ)) :=
        add_le_add hm_le (herr_le.trans he_le)
    _ = (|c| + E) * r ^ (-(1 / 2 : ℝ)) := by ring

private lemma cos_mul_cos_mul_cos (u v w : ℝ) :
    4 * Real.cos u * Real.cos v * Real.cos w =
      Real.cos (u + v + w) + Real.cos (u + v - w) +
        Real.cos (u - v + w) + Real.cos (u - v - w) := by
  have h1 : 2 * Real.cos u * Real.cos v = Real.cos (u + v) + Real.cos (u - v) := by
    rw [Real.cos_add u v, Real.cos_sub u v]
    ring
  have h2 : 2 * Real.cos (u + v) * Real.cos w =
      Real.cos (u + v + w) + Real.cos (u + v - w) := by
    rw [Real.cos_add (u + v) w, Real.cos_sub (u + v) w]
    ring
  have h3 : 2 * Real.cos (u - v) * Real.cos w =
      Real.cos (u - v + w) + Real.cos (u - v - w) := by
    rw [Real.cos_add (u - v) w, Real.cos_sub (u - v) w]
    ring
  calc 4 * Real.cos u * Real.cos v * Real.cos w
      = (2 * Real.cos u * Real.cos v) * (2 * Real.cos w) := by ring
    _ = 2 * Real.cos (u + v) * Real.cos w + 2 * Real.cos (u - v) * Real.cos w := by
        rw [h1]; ring
    _ = Real.cos (u + v + w) + Real.cos (u + v - w) +
          Real.cos (u - v + w) + Real.cos (u - v - w) := by
        rw [h2, h3]; ring

private lemma tendsto_intervalIntegral_rpow_neg_half_mul_cos {ω φ R₀ : ℝ} (hω : ω ≠ 0)
    (hR₀ : 1 ≤ R₀) :
    ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ r in R₀..R, r ^ (-(1 / 2 : ℝ)) * Real.cos (ω * r - φ))
      atTop (𝓝 L) := by
  have hR₀_pos : 0 < R₀ := by linarith
  have hint_sin : IntegrableOn (fun r : ℝ ↦ r ^ (-(3 / 2 : ℝ)) * Real.sin (ω * r - φ))
      (Ioi R₀) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hR₀_pos).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : R₀ < r)
    have hr0 : 0 < r := lt_trans hR₀_pos hr
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hr0 _).le, Real.norm_eq_abs]
    calc r ^ (-(3 / 2 : ℝ)) * |Real.sin (ω * r - φ)|
        ≤ r ^ (-(3 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (Real.rpow_pos_of_pos hr0 _).le
      _ = r ^ (-(3 / 2 : ℝ)) := mul_one _
  set Lsin : ℝ := ∫ r in Ioi R₀, r ^ (-(3 / 2 : ℝ)) * Real.sin (ω * r - φ)
  refine ⟨-(R₀ ^ (-(1 / 2 : ℝ)) * (Real.sin (ω * R₀ - φ) / ω)) + (1 / (2 * ω)) * Lsin, ?_⟩
  have heq : ∀ᶠ R in atTop,
      (∫ r in R₀..R, r ^ (-(1 / 2 : ℝ)) * Real.cos (ω * r - φ)) =
        R ^ (-(1 / 2 : ℝ)) * (Real.sin (ω * R - φ) / ω) -
          R₀ ^ (-(1 / 2 : ℝ)) * (Real.sin (ω * R₀ - φ) / ω) +
          (1 / (2 * ω)) * ∫ r in R₀..R, r ^ (-(3 / 2 : ℝ)) * Real.sin (ω * r - φ) := by
    filter_upwards [eventually_ge_atTop R₀] with R (hR : R₀ ≤ R)
    have hu : ∀ r ∈ Set.uIcc R₀ R,
        HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) r := fun r hr ↦ by
      rw [Set.uIcc_of_le hR] at hr
      have hr0 : r ≠ 0 := by linarith [hr.1]
      convert Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hr0) using 1
      norm_num
    have hv : ∀ r ∈ Set.uIcc R₀ R,
        HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t - φ) / ω) (Real.cos (ω * r - φ)) r :=
      fun r _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ ω * t - φ) ω r := by
          simpa using ((hasDerivAt_id r).const_mul ω).sub_const φ
        have h2 := (h1.sin).div_const ω
        simpa [mul_div_cancel_right₀ _ hω] using h2
    have hu' : IntervalIntegrable (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        volume R₀ R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (by linarith [ht.1]))
    have hv' : IntervalIntegrable (fun t : ℝ ↦ Real.cos (ω * t - φ)) volume R₀ R :=
      (Continuous.intervalIntegrable (by fun_prop) R₀ R)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hmul : (∫ r in R₀..R, (-(1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) *
          (Real.sin (ω * r - φ) / ω)) =
        -(1 / (2 * ω)) * ∫ r in R₀..R, r ^ (-(3 / 2 : ℝ)) * Real.sin (ω * r - φ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      field_simp
    rw [hibp, hmul]
    ring
  have hbd_zero : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 2 : ℝ)) * (Real.sin (ω * R - φ) / ω))
      atTop (𝓝 0) := by
    have hlim_bd : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 2 : ℝ)) * |ω|⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul_const |ω|⁻¹
    refine squeeze_zero_norm' ?_ hlim_bd
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR0 _), abs_div]
    calc R ^ (-(1 / 2 : ℝ)) * (|Real.sin (ω * R - φ)| / |ω|)
        ≤ R ^ (-(1 / 2 : ℝ)) * (1 / |ω|) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = R ^ (-(1 / 2 : ℝ)) * |ω|⁻¹ := by ring
  have htail := intervalIntegral_tendsto_integral_Ioi R₀ hint_sin tendsto_id
  have hlim : Tendsto (fun R : ℝ ↦
      R ^ (-(1 / 2 : ℝ)) * (Real.sin (ω * R - φ) / ω) -
        R₀ ^ (-(1 / 2 : ℝ)) * (Real.sin (ω * R₀ - φ) / ω) +
        (1 / (2 * ω)) * ∫ r in R₀..R, r ^ (-(3 / 2 : ℝ)) * Real.sin (ω * r - φ))
      atTop (𝓝 (-(R₀ ^ (-(1 / 2 : ℝ)) * (Real.sin (ω * R₀ - φ) / ω)) +
        (1 / (2 * ω)) * Lsin)) := by
    simpa [zero_sub] using (hbd_zero.sub_const _).add (htail.const_mul (1 / (2 * ω)))
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Convergence of the improper triple-Bessel integral**: whenever `0 < a₁, a₂, a₃` and no
collinear equality `a₁ + a₂ = a₃`, `a₁ + a₃ = a₂`, `a₂ + a₃ = a₁` holds, the partial integrals
`tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R` converge as `R → ∞`. -/
theorem tendsto_tripleBesselPartial_of_nondegenerate (l₁ l₂ l₃ : ℤ)
    {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (h₁₂ : a₁ + a₂ ≠ a₃) (h₁₃ : a₁ + a₃ ≠ a₂) (h₂₃ : a₂ + a₃ ≠ a₁) :
    ∃ L : ℝ, Tendsto (tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃) atTop (𝓝 L) := by
  obtain ⟨c₁, θ₁, E₁, hE₁, hbd₁⟩ := exists_hankel_lead_error l₁ ha₁
  obtain ⟨c₂, θ₂, E₂, hE₂, hbd₂⟩ := exists_hankel_lead_error l₂ ha₂
  obtain ⟨c₃, θ₃, E₃, hE₃, hbd₃⟩ := exists_hankel_lead_error l₃ ha₃
  set R₀ : ℝ := max 1 (max a₁⁻¹ (max a₂⁻¹ a₃⁻¹))
  have hR₀_ge_one : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_1 : max 1 a₁⁻¹ ≤ R₀ :=
    max_le hR₀_ge_one ((le_max_left _ _).trans (le_max_right _ _))
  have hR₀_2 : max 1 a₂⁻¹ ≤ R₀ :=
    max_le hR₀_ge_one (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hR₀_3 : max 1 a₃⁻¹ ≤ R₀ :=
    max_le hR₀_ge_one (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  let M₁ : ℝ → ℝ := fun r ↦ c₁ * r ^ (-(1 / 2 : ℝ)) * Real.cos (a₁ * r - θ₁)
  let M₂ : ℝ → ℝ := fun r ↦ c₂ * r ^ (-(1 / 2 : ℝ)) * Real.cos (a₂ * r - θ₂)
  let M₃ : ℝ → ℝ := fun r ↦ c₃ * r ^ (-(1 / 2 : ℝ)) * Real.cos (a₃ * r - θ₃)
  let lead : ℝ → ℝ := fun r ↦ r * M₁ r * M₂ r * M₃ r
  let err : ℝ → ℝ := fun r ↦ tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ r - lead r
  set B₁ : ℝ := |c₁| + E₁
  set B₂ : ℝ := |c₂| + E₂
  set B₃ : ℝ := |c₃| + E₃
  set C_err : ℝ := E₁ * B₂ * B₃ + |c₁| * E₂ * B₃ + |c₁| * |c₂| * E₃
  have herr_int : IntegrableOn err (Ioi R₀) := by
    have hcont : ContinuousOn err (Ioi R₀) := by
      refine (continuous_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃).continuousOn.sub ?_
      have hhalf : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Ioi R₀) :=
        ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (lt_trans hR₀_pos hr).ne'
      have hm1 : ContinuousOn M₁ (Ioi R₀) :=
        (continuousOn_const.mul hhalf).mul ((Continuous.continuousOn (by fun_prop)))
      have hm2 : ContinuousOn M₂ (Ioi R₀) :=
        (continuousOn_const.mul hhalf).mul ((Continuous.continuousOn (by fun_prop)))
      have hm3 : ContinuousOn M₃ (Ioi R₀) :=
        (continuousOn_const.mul hhalf).mul ((Continuous.continuousOn (by fun_prop)))
      exact ((continuousOn_id.mul hm1).mul hm2).mul hm3
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hR₀_pos).const_mul
      C_err).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : R₀ < r)
    have hr0 : 0 < r := lt_trans hR₀_pos hr
    have h1 := hbd₁ r (hR₀_1.trans hr.le)
    have h2 := hbd₂ r (hR₀_2.trans hr.le)
    have h3 := hbd₃ r (hR₀_3.trans hr.le)
    have hm1_bd : |M₁ r| ≤ |c₁| * r ^ (-(1 / 2 : ℝ)) := by
      dsimp only [M₁]
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
      calc |c₁| * r ^ (-(1 / 2 : ℝ)) * |Real.cos (a₁ * r - θ₁)|
          ≤ |c₁| * r ^ (-(1 / 2 : ℝ)) * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = |c₁| * r ^ (-(1 / 2 : ℝ)) := mul_one _
    have hm2_bd : |M₂ r| ≤ |c₂| * r ^ (-(1 / 2 : ℝ)) := by
      dsimp only [M₂]
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
      calc |c₂| * r ^ (-(1 / 2 : ℝ)) * |Real.cos (a₂ * r - θ₂)|
          ≤ |c₂| * r ^ (-(1 / 2 : ℝ)) * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = |c₂| * r ^ (-(1 / 2 : ℝ)) := mul_one _
    have htele : besselJ l₁ (a₁ * r) * besselJ l₂ (a₂ * r) * besselJ l₃ (a₃ * r) -
        M₁ r * M₂ r * M₃ r =
        (besselJ l₁ (a₁ * r) - M₁ r) * (besselJ l₂ (a₂ * r) * besselJ l₃ (a₃ * r)) +
          M₁ r * ((besselJ l₂ (a₂ * r) - M₂ r) * besselJ l₃ (a₃ * r)) +
          M₁ r * M₂ r * (besselJ l₃ (a₃ * r) - M₃ r) := by ring
    have herr_eq : err r = r * (besselJ l₁ (a₁ * r) * besselJ l₂ (a₂ * r) *
        besselJ l₃ (a₃ * r) - M₁ r * M₂ r * M₃ r) := by
      dsimp only [err, lead]; rw [tripleBesselIntegrand_apply]; ring
    rw [Real.norm_eq_abs, herr_eq, abs_mul, abs_of_pos hr0, htele]
    have ht1 : |(besselJ l₁ (a₁ * r) - M₁ r) * (besselJ l₂ (a₂ * r) * besselJ l₃ (a₃ * r))| ≤
        (E₁ * B₂ * B₃) * r ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul]
      calc |besselJ l₁ (a₁ * r) - M₁ r| * (|besselJ l₂ (a₂ * r)| * |besselJ l₃ (a₃ * r)|)
          ≤ (E₁ * r ^ (-(3 / 2 : ℝ))) *
              ((B₂ * r ^ (-(1 / 2 : ℝ))) * (B₃ * r ^ (-(1 / 2 : ℝ)))) := by
            gcongr
            · exact h1.1
            · exact h2.2
            · exact h3.2
        _ = (E₁ * B₂ * B₃) * (r ^ (-(3 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) := by
            ring
        _ = (E₁ * B₂ * B₃) * r ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
    have ht2 : |M₁ r * ((besselJ l₂ (a₂ * r) - M₂ r) * besselJ l₃ (a₃ * r))| ≤
        (|c₁| * E₂ * B₃) * r ^ (-(5 / 2 : ℝ)) := by
      calc |M₁ r * ((besselJ l₂ (a₂ * r) - M₂ r) * besselJ l₃ (a₃ * r))|
          = |M₁ r| * (|besselJ l₂ (a₂ * r) - M₂ r| * |besselJ l₃ (a₃ * r)|) := by
            rw [abs_mul (M₁ r), abs_mul (besselJ l₂ (a₂ * r) - M₂ r)]
        _ ≤ (|c₁| * r ^ (-(1 / 2 : ℝ))) *
              ((E₂ * r ^ (-(3 / 2 : ℝ))) * (B₃ * r ^ (-(1 / 2 : ℝ)))) := by
            gcongr
            · exact h2.1
            · exact h3.2
        _ = (|c₁| * E₂ * B₃) * (r ^ (-(1 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) := by
            ring
        _ = (|c₁| * E₂ * B₃) * r ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
    have ht3 : |M₁ r * M₂ r * (besselJ l₃ (a₃ * r) - M₃ r)| ≤
        (|c₁| * |c₂| * E₃) * r ^ (-(5 / 2 : ℝ)) := by
      calc |M₁ r * M₂ r * (besselJ l₃ (a₃ * r) - M₃ r)|
          = |M₁ r| * |M₂ r| * |besselJ l₃ (a₃ * r) - M₃ r| := by
            rw [abs_mul, abs_mul]
        _ ≤ (|c₁| * r ^ (-(1 / 2 : ℝ))) * (|c₂| * r ^ (-(1 / 2 : ℝ))) *
              (E₃ * r ^ (-(3 / 2 : ℝ))) := by
            gcongr; exact h3.1
        _ = (|c₁| * |c₂| * E₃) *
              (r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ))) := by
            ring
        _ = (|c₁| * |c₂| * E₃) * r ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
    have hsum_bd := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      ht3)
    calc r * |((besselJ l₁ (a₁ * r) - M₁ r) * (besselJ l₂ (a₂ * r) * besselJ l₃ (a₃ * r)) +
            M₁ r * ((besselJ l₂ (a₂ * r) - M₂ r) * besselJ l₃ (a₃ * r)) +
            M₁ r * M₂ r * (besselJ l₃ (a₃ * r) - M₃ r))|
        ≤ r * (C_err * r ^ (-(5 / 2 : ℝ))) := by
          gcongr; simpa [C_err, add_mul] using hsum_bd
      _ = C_err * (r ^ (1 : ℝ) * r ^ (-(5 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = C_err * r ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hr0]; norm_num
  have hω₁ : a₁ + a₂ + a₃ ≠ 0 := by positivity
  have hω₂ : a₁ + a₂ - a₃ ≠ 0 := sub_ne_zero.mpr h₁₂
  have hω₃ : a₁ - a₂ + a₃ ≠ 0 := fun h ↦ h₁₃ (by linarith)
  have hω₄ : a₁ - a₂ - a₃ ≠ 0 := fun h ↦ h₂₃ (by linarith)
  obtain ⟨L₁, hL₁⟩ := tendsto_intervalIntegral_rpow_neg_half_mul_cos hω₁ hR₀_ge_one
    (φ := θ₁ + θ₂ + θ₃)
  obtain ⟨L₂, hL₂⟩ := tendsto_intervalIntegral_rpow_neg_half_mul_cos hω₂ hR₀_ge_one
    (φ := θ₁ + θ₂ - θ₃)
  obtain ⟨L₃, hL₃⟩ := tendsto_intervalIntegral_rpow_neg_half_mul_cos hω₃ hR₀_ge_one
    (φ := θ₁ - θ₂ + θ₃)
  obtain ⟨L₄, hL₄⟩ := tendsto_intervalIntegral_rpow_neg_half_mul_cos hω₄ hR₀_ge_one
    (φ := θ₁ - θ₂ - θ₃)
  set α : ℝ := c₁ * c₂ * c₃ / 4
  have hlead_eq : ∀ R : ℝ, R₀ ≤ R →
      (∫ r in R₀..R, lead r) = α * ((∫ r in R₀..R, r ^ (-(1 / 2 : ℝ)) *
          Real.cos ((a₁ + a₂ + a₃) * r - (θ₁ + θ₂ + θ₃))) +
        (∫ r in R₀..R, r ^ (-(1 / 2 : ℝ)) *
          Real.cos ((a₁ + a₂ - a₃) * r - (θ₁ + θ₂ - θ₃))) +
        (∫ r in R₀..R, r ^ (-(1 / 2 : ℝ)) *
          Real.cos ((a₁ - a₂ + a₃) * r - (θ₁ - θ₂ + θ₃))) +
        (∫ r in R₀..R, r ^ (-(1 / 2 : ℝ)) *
          Real.cos ((a₁ - a₂ - a₃) * r - (θ₁ - θ₂ - θ₃)))) := fun R hR ↦ by
    have hint_cos : ∀ ω φ : ℝ,
        IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ)) * Real.cos (ω * r - φ)) volume R₀ R :=
      fun ω φ ↦ ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hR]
        exact (ContinuousOn.rpow_const continuousOn_id fun r hr ↦ by
          simp only [id_eq]
          exact Or.inl (by linarith [hr.1])).mul (Continuous.continuousOn (by fun_prop)))
    rw [← intervalIntegral.integral_add (hint_cos _ _) (hint_cos _ _),
      ← intervalIntegral.integral_add ((hint_cos _ _).add (hint_cos _ _)) (hint_cos _ _),
      ← intervalIntegral.integral_add (((hint_cos _ _).add (hint_cos _ _)).add (hint_cos _ _))
        (hint_cos _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hR] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hrpow : r * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) =
        r ^ (-(1 / 2 : ℝ)) := by
      calc r * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
          = r ^ (1 : ℝ) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_one]
        _ = r ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
    dsimp only [lead, M₁, M₂, M₃, α]
    have hcos := cos_mul_cos_mul_cos (a₁ * r - θ₁) (a₂ * r - θ₂) (a₃ * r - θ₃)
    simp only [show a₁ * r - θ₁ + (a₂ * r - θ₂) + (a₃ * r - θ₃) =
        (a₁ + a₂ + a₃) * r - (θ₁ + θ₂ + θ₃) by ring,
      show a₁ * r - θ₁ + (a₂ * r - θ₂) - (a₃ * r - θ₃) =
        (a₁ + a₂ - a₃) * r - (θ₁ + θ₂ - θ₃) by ring,
      show a₁ * r - θ₁ - (a₂ * r - θ₂) + (a₃ * r - θ₃) =
        (a₁ - a₂ + a₃) * r - (θ₁ - θ₂ + θ₃) by ring,
      show a₁ * r - θ₁ - (a₂ * r - θ₂) - (a₃ * r - θ₃) =
        (a₁ - a₂ - a₃) * r - (θ₁ - θ₂ - θ₃) by ring] at hcos
    calc r * (c₁ * r ^ (-(1 / 2 : ℝ)) * Real.cos (a₁ * r - θ₁)) *
          (c₂ * r ^ (-(1 / 2 : ℝ)) * Real.cos (a₂ * r - θ₂)) *
          (c₃ * r ^ (-(1 / 2 : ℝ)) * Real.cos (a₃ * r - θ₃))
        = (c₁ * c₂ * c₃ / 4) * (r * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) *
            (4 * Real.cos (a₁ * r - θ₁) * Real.cos (a₂ * r - θ₂) * Real.cos (a₃ * r - θ₃)) := by
          ring
      _ = (c₁ * c₂ * c₃ / 4) * r ^ (-(1 / 2 : ℝ)) *
            (Real.cos ((a₁ + a₂ + a₃) * r - (θ₁ + θ₂ + θ₃)) +
              Real.cos ((a₁ + a₂ - a₃) * r - (θ₁ + θ₂ - θ₃)) +
              Real.cos ((a₁ - a₂ + a₃) * r - (θ₁ - θ₂ + θ₃)) +
              Real.cos ((a₁ - a₂ - a₃) * r - (θ₁ - θ₂ - θ₃))) := by
          rw [hrpow, hcos]
      _ = _ := by ring
  have hlead_lim : Tendsto (fun R : ℝ ↦ ∫ r in R₀..R, lead r) atTop
      (𝓝 (α * (L₁ + L₂ + L₃ + L₄))) := by
    have ht := (((hL₁.add hL₂).add hL₃).add hL₄).const_mul α
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    exact (hlead_eq R hR).symm
  have herr_lim := intervalIntegral_tendsto_integral_Ioi R₀ herr_int tendsto_id
  refine ⟨tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R₀ +
      (α * (L₁ + L₂ + L₃ + L₄) + ∫ r in Ioi R₀, err r), ?_⟩
  have hsplit : ∀ᶠ R in atTop,
      tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R =
        tripleBesselPartial l₁ l₂ l₃ a₁ a₂ a₃ R₀ +
          ((∫ r in R₀..R, lead r) + (∫ r in R₀..R, err r)) := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hi_lead : IntervalIntegrable lead volume R₀ R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      have hhalf : ContinuousOn (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) (Icc R₀ R) :=
        ContinuousOn.rpow_const continuousOn_id fun r hr ↦
          Or.inl (by linarith [hr.1])
      exact ((continuousOn_id.mul ((continuousOn_const.mul hhalf).mul
        (Continuous.continuousOn (by fun_prop)))).mul
        ((continuousOn_const.mul hhalf).mul (Continuous.continuousOn (by fun_prop)))).mul
        ((continuousOn_const.mul hhalf).mul (Continuous.continuousOn (by fun_prop)))
    have hi_err : IntervalIntegrable err volume R₀ R :=
      (intervalIntegrable_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ R₀ R).sub hi_lead
    rw [tripleBesselPartial_def, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ 0 R₀)
        (intervalIntegrable_tripleBesselIntegrand l₁ l₂ l₃ a₁ a₂ a₃ R₀ R),
      ← tripleBesselPartial_def, ← intervalIntegral.integral_add hi_lead hi_err]
    congr 2; ext r; dsimp only [err]; ring
  exact (tendsto_const_nhds.add (hlead_lim.add herr_lim)).congr' (hsplit.mono fun _ h ↦ h.symm)

end Real

end
