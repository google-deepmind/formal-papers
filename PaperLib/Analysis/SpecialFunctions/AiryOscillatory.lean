module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Oscillatory and Positive-Axis Ratio Asymptotics of the Airy Function

Large-argument oscillatory asymptotics on the negative real axis $(-\infty, 0)$ and large
positive-argument Macdonald ratio asymptotics on $(0, \infty)$ for `Real.airyAi`,
`deriv Real.airyAi`, and `Real.besselK`.

## Main declarations

* `Real.airyAiNegLeading`, `Real.derivAiryAiNegLeading`: leading oscillatory approximations to
  `Real.airyAi (-x)` and `deriv Real.airyAi (-x)` on `(0, ∞)`, with `_def` and `_zero` lemmas,
  amplitude envelope bounds, and the exact amplitude identity.
* `Real.exists_abs_airyAi_neg_sub_leading_le`: sharp $O(x^{-7/4})$ remainder bound for
  `Real.airyAi (-x) - airyAiNegLeading x` on $[1, \infty)$ (DLMF 9.7.9).
* `Real.exists_abs_deriv_airyAi_neg_sub_leading_le`: sharp $O(x^{-5/4})$ remainder bound for
  `deriv Real.airyAi (-x) - derivAiryAiNegLeading x` on $[1, \infty)$ (DLMF 9.7.10).
* `Real.exists_abs_deriv_airyAi_neg_div_sub_tan_le`,
  `Real.tendsto_deriv_airyAi_neg_div_airyAi_sub_tan`,
  `Real.tendsto_deriv_airyAi_neg_div_airyAi_sub_tan_comp`: tangent logarithmic-derivative
  asymptotics away from zeros of $\cos(\frac{2}{3} x^{3/2} - \frac{\pi}{4})$.
* `Real.tendsto_besselK_div_besselK_atTop`, `Real.deriv_airyAi_div_neg_sqrt_mul_airyAi`,
  `Real.tendsto_deriv_airyAi_div_mul_sqrt_atTop`: large-argument Macdonald ratio limit
  $K_{\nu_2}(x) / K_{\nu_1}(x) \to 1$ and the recessive Airy logarithmic-derivative limit
  $\mathrm{Ai}'(x) / (-\sqrt{x}\,\mathrm{Ai}(x)) \to 1$ as $x \to +\infty$.
* `Real.one_le_besselK_two_thirds_div_one_third`, `Real.neBot_atTop_inf_cos_ge`,
  `Real.airyAi_nonvanishing_nonneg_vs_oscillatory`: monotonicity and sharpness witnesses.

## References

* Artem Alexandrov, *Duck hunting with quantum mechanics*, arXiv:2608.00579 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real ContDiff

namespace Real

/-! ### Leading oscillatory approximations on the negative real axis -/

/-- Leading oscillatory asymptotic term
`π^(-1/2) * x^(-1/4) * cos (2/3 * x^(3/2) - π/4)` for `Real.airyAi (-x)` as `x → +∞`. -/
def airyAiNegLeading (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) *
    Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)

/-- Definitional unfolding of `Real.airyAiNegLeading`. -/
theorem airyAiNegLeading_def (x : ℝ) :
    airyAiNegLeading x =
      (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) *
        Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) := by rfl

/-- Anchor evaluation `airyAiNegLeading 0 = 0`. -/
@[simp, grind =]
theorem airyAiNegLeading_zero : airyAiNegLeading 0 = 0 := by
  rw [airyAiNegLeading_def, zero_rpow (by norm_num), mul_zero, zero_mul]

/-- Leading oscillatory asymptotic term
`π^(-1/2) * x^(1/4) * sin (2/3 * x^(3/2) - π/4)` for `deriv Real.airyAi (-x)` as `x → +∞`. -/
def derivAiryAiNegLeading (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ) *
    Real.sin (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)

/-- Definitional unfolding of `Real.derivAiryAiNegLeading`. -/
theorem derivAiryAiNegLeading_def (x : ℝ) :
    derivAiryAiNegLeading x =
      (Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ) *
        Real.sin (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) := by rfl

/-- Anchor evaluation `derivAiryAiNegLeading 0 = 0`. -/
@[simp, grind =]
theorem derivAiryAiNegLeading_zero : derivAiryAiNegLeading 0 = 0 := by
  rw [derivAiryAiNegLeading_def, zero_rpow (by norm_num), mul_zero, zero_mul]

/-- Amplitude envelope upper bound for `Real.airyAiNegLeading` on `[0, ∞)`. -/
theorem abs_airyAiNegLeading_le {x : ℝ} (hx : 0 ≤ x) :
    |airyAiNegLeading x| ≤ (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) := by
  rw [airyAiNegLeading_def, abs_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (rpow_nonneg hx _))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Amplitude envelope upper bound for `Real.derivAiryAiNegLeading` on `[0, ∞)`. -/
theorem abs_derivAiryAiNegLeading_le {x : ℝ} (hx : 0 ≤ x) :
    |derivAiryAiNegLeading x| ≤ (Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ) := by
  rw [derivAiryAiNegLeading_def, abs_mul,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (rpow_nonneg hx _))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Ratio of leading oscillatory approximations recovers `tan (2/3 * x^(3/2) - π/4)` away from
cosine zeros. -/
theorem derivAiryAiNegLeading_div_sqrt_mul {x : ℝ} (hx : 0 < x)
    (hcos : Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) ≠ 0) :
    derivAiryAiNegLeading x / (Real.sqrt x * airyAiNegLeading x) =
      Real.tan (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) := by
  rw [derivAiryAiNegLeading_def, airyAiNegLeading_def, Real.tan_eq_sin_div_cos]
  have hx14 : Real.sqrt x * x ^ (-1 / 4 : ℝ) = x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hx]; norm_num
  have hden : Real.sqrt x * ((Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) *
        Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)) =
      ((Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ)) *
        Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) := by
    rw [← hx14]; ring
  rw [hden, div_eq_div_iff (mul_ne_zero (mul_ne_zero
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)) (rpow_pos_of_pos hx _).ne') hcos) hcos]
  ring

/-- Amplitude phase-energy identity on `(0, ∞)`:
`√x * airyAiNegLeading x ^ 2 + derivAiryAiNegLeading x ^ 2 / √x = π⁻¹`. -/
theorem sqrt_mul_airyAiNegLeading_sq_add {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * airyAiNegLeading x ^ 2 + derivAiryAiNegLeading x ^ 2 / Real.sqrt x =
      Real.pi⁻¹ := by
  rw [airyAiNegLeading_def, derivAiryAiNegLeading_def]
  have hsq1 : Real.sqrt x * (x ^ (-1 / 4 : ℝ)) ^ 2 = 1 := by
    rw [Real.sqrt_eq_rpow, ← rpow_two, ← rpow_mul hx.le, ← rpow_add hx]; norm_num
  have hsq2 : (x ^ (1 / 4 : ℝ)) ^ 2 / Real.sqrt x = 1 := by
    rw [Real.sqrt_eq_rpow, ← rpow_two, ← rpow_mul hx.le, div_eq_mul_inv,
      ← rpow_neg hx.le, ← rpow_add hx]; norm_num
  have hpisq : ((Real.sqrt Real.pi)⁻¹) ^ 2 = Real.pi⁻¹ := by
    rw [inv_pow, Real.sq_sqrt Real.pi_pos.le]
  calc
    _ = ((Real.sqrt Real.pi)⁻¹) ^ 2 * ((Real.sqrt x * (x ^ (-1 / 4 : ℝ)) ^ 2) *
          Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) ^ 2 +
        ((x ^ (1 / 4 : ℝ)) ^ 2 / Real.sqrt x) *
          Real.sin (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) ^ 2) := by ring
    _ = Real.pi⁻¹ := by rw [hsq1, hsq2, hpisq, one_mul, one_mul, Real.cos_sq_add_sin_sq, mul_one]

/-! ### Quantitative negative-axis oscillatory asymptotics (DLMF 9.7.9 and 9.7.10) -/

private lemma exists_bound_rpow_of_Icc_Ici {f : ℝ → ℝ} {p : ℝ} (hp : p ≤ 0)
    (hf : ContinuousOn f (Set.Icc 1 2))
    (hlarge : ∃ C ≥ 0, ∀ x : ℝ, 2 ≤ x → |f x| ≤ C * x ^ p) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → |f x| ≤ C * x ^ p := by
  obtain ⟨C₂, _, hbd₂⟩ := hlarge
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hf.abs
  set C₁ : ℝ := |f x₀| * (2 : ℝ) ^ (-p)
  refine ⟨max C₁ C₂, le_trans (by positivity) (le_max_left _ _), fun x hx ↦ ?_⟩
  rcases le_or_gt x 2 with hx2 | hx2
  · calc
      |f x| ≤ |f x₀| := hx₀ ⟨hx, hx2⟩
      _ = C₁ * (2 : ℝ) ^ p := by
          dsimp only [C₁]; rw [mul_assoc, ← rpow_add two_pos, neg_add_cancel, rpow_zero, mul_one]
      _ ≤ max C₁ C₂ * x ^ p := mul_le_mul (le_max_left _ _)
          (rpow_le_rpow_of_nonpos (by linarith) hx2 hp) (by positivity) (by positivity)
  · exact (hbd₂ x hx2.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (by linarith) _))

private lemma one_le_hankel_arg {x : ℝ} (hx : 2 ≤ x) : 1 ≤ 2 / 3 * x ^ (3 / 2 : ℝ) := by
  have h2 := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)
  rw [rpow_one] at h2
  linarith [rpow_le_rpow (by norm_num) hx (by norm_num : (0 : ℝ) ≤ 3 / 2)]

private lemma hankel_arg_rpow {x : ℝ} (hx : 0 < x) (p : ℝ) :
    (2 / 3 * x ^ (3 / 2 : ℝ)) ^ p = (2 / 3 : ℝ) ^ p * x ^ (3 / 2 * p) := by
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hx.le]

private lemma rpow_div_three_mul_hankel_prefactor {x : ℝ} (hx : 0 < x) (q : ℝ) :
    x ^ q / 3 * Real.sqrt (2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ)))) =
      (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ (q - 3 / 4) := by
  have harg : 2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ))) = (3 * Real.pi⁻¹) * x ^ (-3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, rpow_neg hx.le]
    field_simp [Real.pi_ne_zero, (rpow_pos_of_pos hx (3 / 2)).ne']
  have h3 : Real.sqrt 3 / 3 = (Real.sqrt 3)⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    rw [Real.sq_sqrt (by norm_num)]
  rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_inv,
    Real.sqrt_eq_rpow (x ^ (-3 / 2 : ℝ)), ← rpow_mul hx.le,
    show (-3 / 2 : ℝ) * (1 / 2) = -3 / 4 by norm_num]
  calc
    _ = (Real.sqrt 3 / 3) * (Real.sqrt Real.pi)⁻¹ * (x ^ q * x ^ (-3 / 4 : ℝ)) := by ring
    _ = (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ (q - 3 / 4) := by
        rw [h3, ← rpow_add hx, show q + -3 / 4 = q - 3 / 4 by ring]

private lemma hankelCosApprox_pair_eq {x q ν₁ ν₂ : ℝ} (hx : 0 < x) :
    x ^ q / 3 * (hankelCosApprox ν₁ 1 (2 / 3 * x ^ (3 / 2 : ℝ)) +
        hankelCosApprox ν₂ 1 (2 / 3 * x ^ (3 / 2 : ℝ))) =
      (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ (q - 3 / 4) *
        ((Real.cos (hankelPhase ν₁ (2 / 3 * x ^ (3 / 2 : ℝ))) +
            Real.cos (hankelPhase ν₂ (2 / 3 * x ^ (3 / 2 : ℝ)))) -
          (Real.sin (hankelPhase ν₁ (2 / 3 * x ^ (3 / 2 : ℝ))) *
              (hankelCoeff ν₁ 1 * (2 / 3 * x ^ (3 / 2 : ℝ))⁻¹) +
            Real.sin (hankelPhase ν₂ (2 / 3 * x ^ (3 / 2 : ℝ))) *
              (hankelCoeff ν₂ 1 * (2 / 3 * x ^ (3 / 2 : ℝ))⁻¹))) := by
  have he (ν z : ℝ) : hankelEvenPoly ν 1 z = 1 := by
    rw [hankelEvenPoly_def, Finset.range_one, Finset.sum_singleton]; simp
  have ho (ν z : ℝ) : hankelOddPoly ν 1 z = hankelCoeff ν 1 * z⁻¹ := by
    rw [hankelOddPoly_def, Finset.range_one, Finset.sum_singleton]; simp
  rw [hankelCosApprox_def, hankelCosApprox_def, he, he, ho, ho, mul_one, mul_one,
    ← rpow_div_three_mul_hankel_prefactor hx q]
  ring

private lemma cos_add_pi_div_six_add_cos_sub_pi_div_six (θ : ℝ) :
    Real.cos (θ + Real.pi / 6) + Real.cos (θ - Real.pi / 6) = Real.sqrt 3 * Real.cos θ := by
  rw [Real.cos_add, Real.cos_sub, Real.cos_pi_div_six]; ring

private lemma abs_odd_hankel_pair_le {x p ν₁ ν₂ : ℝ} (hx : 0 < x) :
    let ζ : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
    |(Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ p *
        (Real.sin (hankelPhase ν₁ ζ) * (hankelCoeff ν₁ 1 * ζ⁻¹) +
          Real.sin (hankelPhase ν₂ ζ) * (hankelCoeff ν₂ 1 * ζ⁻¹))| ≤
      ((Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
        (|hankelCoeff ν₁ 1| + |hankelCoeff ν₂ 1|) * (3 / 2)) * x ^ (p - 3 / 2) := by
  intro ζ
  have hζ0 : 0 < ζ := by positivity
  have hζinv : ζ⁻¹ = (3 / 2) * x ^ (-3 / 2 : ℝ) := by
    rw [← rpow_neg_one, hankel_arg_rpow hx (-1)]; norm_num
  have hsin (θ ν : ℝ) : |Real.sin θ * (hankelCoeff ν 1 * ζ⁻¹)| ≤ |hankelCoeff ν 1| * ζ⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hζ0)]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have h1 : |Real.sin (hankelPhase ν₁ ζ) * (hankelCoeff ν₁ 1 * ζ⁻¹) +
      Real.sin (hankelPhase ν₂ ζ) * (hankelCoeff ν₂ 1 * ζ⁻¹)| ≤
      (|hankelCoeff ν₁ 1| + |hankelCoeff ν₂ 1|) * ζ⁻¹ := by
    linarith [abs_add_le (Real.sin (hankelPhase ν₁ ζ) * (hankelCoeff ν₁ 1 * ζ⁻¹))
        (Real.sin (hankelPhase ν₂ ζ) * (hankelCoeff ν₂ 1 * ζ⁻¹)),
      hsin (hankelPhase ν₁ ζ) ν₁, hsin (hankelPhase ν₂ ζ) ν₂]
  have hpow : x ^ p * x ^ (-3 / 2 : ℝ) = x ^ (p - 3 / 2) := by rw [← rpow_add hx]; congr 1; ring
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  rw [hζinv]
  linear_combination (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
    (|hankelCoeff ν₁ 1| + |hankelCoeff ν₂ 1|) * (3 / 2) * hpow

private lemma airyAi_neg_sub_leading_decomp {x : ℝ} (hx : 0 < x) :
    let ζ : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
    airyAi (-x) - airyAiNegLeading x =
      Real.sqrt x / 3 *
        ((besselJ (-1 / 3) ζ - hankelCosApprox (-1 / 3) 1 ζ) +
          (besselJ (1 / 3) ζ - hankelCosApprox (1 / 3) 1 ζ)) -
        (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) *
          (Real.sin (hankelPhase (-1 / 3) ζ) * (hankelCoeff (-1 / 3) 1 * ζ⁻¹) +
            Real.sin (hankelPhase (1 / 3) ζ) * (hankelCoeff (1 / 3) 1 * ζ⁻¹)) := by
  intro ζ
  have hAi : airyAi (-x) = Real.sqrt x / 3 * (besselJ (-1 / 3) ζ + besselJ (1 / 3) ζ) := by
    rw [airyAi_neg_eq_besselJ_re hx, show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, ← besselJ_eq_re, ← besselJ_eq_re]
  have hcos_sum : Real.cos (hankelPhase (-1 / 3) ζ) + Real.cos (hankelPhase (1 / 3) ζ) =
      Real.sqrt 3 * Real.cos (ζ - Real.pi / 4) := by
    rw [show hankelPhase (-1 / 3) ζ = (ζ - Real.pi / 4) + Real.pi / 6 by
        rw [hankelPhase_def]; ring,
      show hankelPhase (1 / 3) ζ = (ζ - Real.pi / 4) - Real.pi / 6 by
        rw [hankelPhase_def]; ring,
      cos_add_pi_div_six_add_cos_sub_pi_div_six]
  have hsq3 : (Real.sqrt 3)⁻¹ * Real.sqrt 3 = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hH := hankelCosApprox_pair_eq (q := 1 / 2) (ν₁ := -1 / 3) (ν₂ := 1 / 3) hx
  rw [← Real.sqrt_eq_rpow x, show (1 / 2 : ℝ) - 3 / 4 = -1 / 4 by norm_num] at hH
  dsimp only [ζ]; rw [hcos_sum] at hH
  have hH' : Real.sqrt x / 3 * (hankelCosApprox (-1 / 3) 1 ζ + hankelCosApprox (1 / 3) 1 ζ) =
      airyAiNegLeading x - (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) *
        (Real.sin (hankelPhase (-1 / 3) ζ) * (hankelCoeff (-1 / 3) 1 * ζ⁻¹) +
          Real.sin (hankelPhase (1 / 3) ζ) * (hankelCoeff (1 / 3) 1 * ζ⁻¹)) := by
    rw [hH, airyAiNegLeading_def]
    linear_combination
      (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) * Real.cos (ζ - Real.pi / 4) * hsq3
  linarith [hAi, hH']

/-- **Oscillatory large-argument asymptotic for `Real.airyAi (-x)` (DLMF 9.7.9)**:
there exists `C ≥ 0` such that for all `x ≥ 1`,
`|Ai(-x) - airyAiNegLeading x| ≤ C * x ^ (-7 / 4 : ℝ)`. -/
theorem exists_abs_airyAi_neg_sub_leading_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x → |airyAi (-x) - airyAiNegLeading x| ≤ C * x ^ (-7 / 4 : ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ airyAi (-x) - airyAiNegLeading x) (Set.Icc 1 2) :=
    (continuous_airyAi.comp continuous_neg).continuousOn.sub
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
        Or.inl (show x ≠ 0 by dsimp; linarith [hx.1]))).mul
        (Real.continuous_cos.comp ((continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).sub
            continuous_const)).continuousOn)
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselJ_sub_hankelCosApprox_le
    (by norm_num : (-1 / 2 : ℝ) < -1 / 3) 1
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_besselJ_sub_hankelCosApprox_le
    (by norm_num : (-1 / 2 : ℝ) < 1 / 3) 1
  refine exists_bound_rpow_of_Icc_Ici (by norm_num) hcont ?_
  set K_odd : ℝ := (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
    (|hankelCoeff (-1 / 3) 1| + |hankelCoeff (1 / 3) 1|) * (3 / 2)
  set K_hankel : ℝ := (C₁ + C₂) / 3 * (2 / 3 : ℝ) ^ (-5 / 2 : ℝ)
  refine ⟨K_hankel + K_odd, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set ζ : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  have hζ1 : 1 ≤ ζ := one_le_hankel_arg hx
  have hζpow : ζ ^ (-5 / 2 : ℝ) = (2 / 3 : ℝ) ^ (-5 / 2 : ℝ) * x ^ (-15 / 4 : ℝ) := by
    simpa [show (3 / 2 : ℝ) * (-5 / 2) = -15 / 4 by norm_num] using hankel_arg_rpow hx0 (-5 / 2)
  have h1 := hbd₁ ζ hζ1; have h2 := hbd₂ ζ hζ1
  simp only [Nat.cast_one, show -(2 * (1 : ℝ) + 1 / 2) = -5 / 2 by norm_num] at h1 h2
  have hpart1 : |Real.sqrt x / 3 * ((besselJ (-1 / 3) ζ - hankelCosApprox (-1 / 3) 1 ζ) +
        (besselJ (1 / 3) ζ - hankelCosApprox (1 / 3) 1 ζ))| ≤ K_hankel * x ^ (-7 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ Real.sqrt x / 3 * (C₁ * ζ ^ (-5 / 2 : ℝ) + C₂ * ζ ^ (-5 / 2 : ℝ)) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = K_hankel * (Real.sqrt x * x ^ (-15 / 4 : ℝ)) := by
          dsimp only [K_hankel]; rw [hζpow]; ring
      _ ≤ K_hankel * x ^ (-7 / 4 : ℝ) := by
          gcongr
          rw [Real.sqrt_eq_rpow, ← rpow_add hx0, show (1 / 2 : ℝ) + -15 / 4 = -13 / 4 by norm_num]
          exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpart2 := abs_odd_hankel_pair_le (x := x) (p := -1 / 4) (ν₁ := -1 / 3) (ν₂ := 1 / 3) hx0
  rw [show (-1 / 4 : ℝ) - 3 / 2 = -7 / 4 by norm_num] at hpart2
  rw [airyAi_neg_sub_leading_decomp hx0]
  exact (abs_sub _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

private lemma deriv_airyAi_neg_eq_besselJ {x : ℝ} (hx : 0 < x) :
    deriv airyAi (-x) =
      x / 3 * (besselJ (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) +
          besselJ (4 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) -
        (3 * Real.sqrt x)⁻¹ * besselJ (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
  set ζ : ℝ → ℝ := fun t ↦ 2 / 3 * t ^ (3 / 2 : ℝ)
  have hζ_pos : 0 < ζ x := by dsimp [ζ]; positivity
  have hx_sq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hζ_eq : ζ x = 2 / 3 * (x * Real.sqrt x) := by
    dsimp [ζ]
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one]
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt t / 3) (1 / (6 * Real.sqrt x)) x := by
    refine (((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ Real.sqrt_eq_rpow t)).div_const 3).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hx.le, ← Real.sqrt_eq_rpow]; ring
  have hζ_deriv : HasDerivAt ζ (Real.sqrt x) x := by
    refine ((hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
      (Or.inl hx.ne')).const_mul (2 / 3)).congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]; ring
  have hJneg : HasDerivAt (fun t ↦ besselJ (-1 / 3) (ζ t))
      (((-1 / 3 : ℝ) / ζ x * besselJ (-1 / 3) (ζ x) - besselJ (2 / 3) (ζ x)) * Real.sqrt x) x :=
    ((hasDerivAt_besselJ (-1 / 3) hζ_pos).comp x hζ_deriv).congr_deriv
      (by rw [show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num])
  have hJpos : HasDerivAt (fun t ↦ besselJ (1 / 3) (ζ t))
      (((1 / 3 : ℝ) / ζ x * besselJ (1 / 3) (ζ x) - besselJ (4 / 3) (ζ x)) * Real.sqrt x) x :=
    ((hasDerivAt_besselJ (1 / 3) hζ_pos).comp x hζ_deriv).congr_deriv
      (by rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num])
  have hg_deriv : HasDerivAt (fun t ↦ Real.sqrt t / 3 * (besselJ (-1 / 3) (ζ t) +
        besselJ (1 / 3) (ζ t)))
      ((3 * Real.sqrt x)⁻¹ * besselJ (1 / 3) (ζ x) -
        x / 3 * (besselJ (2 / 3) (ζ x) + besselJ (4 / 3) (ζ x))) x := by
    refine (hsqrt_deriv.mul (hJneg.add hJpos)).congr_deriv ?_
    simp only [Pi.add_apply]
    have hc1 :
        1 / (6 * Real.sqrt x) + Real.sqrt x / 3 * ((-1 / 3 : ℝ) / ζ x) * Real.sqrt x = 0 := by
      rw [hζ_eq]; field_simp [hx.ne', hx_sq]; rw [Real.sq_sqrt hx.le]; ring
    have hc2 : 1 / (6 * Real.sqrt x) + Real.sqrt x / 3 * ((1 / 3 : ℝ) / ζ x) * Real.sqrt x =
        (3 * Real.sqrt x)⁻¹ := by
      rw [hζ_eq]; field_simp [hx.ne', hx_sq]; rw [Real.sq_sqrt hx.le]; ring
    have hxsq : Real.sqrt x / 3 * Real.sqrt x = x / 3 := by
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx.le]
    linear_combination besselJ (-1 / 3) (ζ x) * hc1 +
      besselJ (1 / 3) (ζ x) * hc2 - (besselJ (2 / 3) (ζ x) + besselJ (4 / 3) (ζ x)) * hxsq
  have hairyd : HasDerivAt (fun t : ℝ ↦ airyAi (-t)) (-deriv airyAi (-x)) x := by
    simpa [Function.comp_def] using
      ((differentiable_airyAi (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
  have hev : (fun t : ℝ ↦ airyAi (-t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ Real.sqrt t / 3 * (besselJ (-1 / 3) (ζ t) + besselJ (1 / 3) (ζ t)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [airyAi_neg_eq_besselJ_re ht, show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, ← besselJ_eq_re, ← besselJ_eq_re]
  linarith [(hairyd.congr_of_eventuallyEq hev.symm).unique hg_deriv]

private lemma deriv_airyAi_neg_sub_leading_decomp {x : ℝ} (hx : 0 < x) :
    let ζ : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
    deriv airyAi (-x) - derivAiryAiNegLeading x =
      x / 3 *
          ((besselJ (2 / 3) ζ - hankelCosApprox (2 / 3) 1 ζ) +
            (besselJ (4 / 3) ζ - hankelCosApprox (4 / 3) 1 ζ)) -
        (3 * Real.sqrt x)⁻¹ * besselJ (1 / 3) ζ -
        (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ) *
          (Real.sin (hankelPhase (2 / 3) ζ) * (hankelCoeff (2 / 3) 1 * ζ⁻¹) +
            Real.sin (hankelPhase (4 / 3) ζ) * (hankelCoeff (4 / 3) 1 * ζ⁻¹)) := by
  intro ζ
  have hcos_sum : Real.cos (hankelPhase (2 / 3) ζ) + Real.cos (hankelPhase (4 / 3) ζ) =
      Real.sqrt 3 * Real.sin (ζ - Real.pi / 4) := by
    rw [show hankelPhase (2 / 3) ζ = (ζ - Real.pi / 4 - Real.pi / 2) + Real.pi / 6 by
        rw [hankelPhase_def]; ring,
      show hankelPhase (4 / 3) ζ = (ζ - Real.pi / 4 - Real.pi / 2) - Real.pi / 6 by
        rw [hankelPhase_def]; ring,
      cos_add_pi_div_six_add_cos_sub_pi_div_six, Real.cos_sub_pi_div_two]
  have hsq3 : (Real.sqrt 3)⁻¹ * Real.sqrt 3 = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hH := hankelCosApprox_pair_eq (q := 1) (ν₁ := 2 / 3) (ν₂ := 4 / 3) hx
  rw [rpow_one, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hH
  dsimp only [ζ]; rw [hcos_sum] at hH
  have hH' : x / 3 * (hankelCosApprox (2 / 3) 1 ζ + hankelCosApprox (4 / 3) 1 ζ) =
      derivAiryAiNegLeading x - (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ) *
        (Real.sin (hankelPhase (2 / 3) ζ) * (hankelCoeff (2 / 3) 1 * ζ⁻¹) +
          Real.sin (hankelPhase (4 / 3) ζ) * (hankelCoeff (4 / 3) 1 * ζ⁻¹)) := by
    rw [hH, derivAiryAiNegLeading_def]
    linear_combination (Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ) * Real.sin (ζ - Real.pi / 4) * hsq3
  linarith [deriv_airyAi_neg_eq_besselJ hx, hH']

/-- **Oscillatory large-argument asymptotic for `deriv Real.airyAi (-x)` (DLMF 9.7.10)**:
there exists `C ≥ 0` such that for all `x ≥ 1`,
`|Ai'(-x) - derivAiryAiNegLeading x| ≤ C * x ^ (-5 / 4 : ℝ)`. -/
theorem exists_abs_deriv_airyAi_neg_sub_leading_le :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |deriv airyAi (-x) - derivAiryAiNegLeading x| ≤ C * x ^ (-5 / 4 : ℝ) := by
  have hcont_deriv : Continuous (deriv airyAi) := by
    simpa only [iteratedDeriv_one] using contDiff_airyAi.continuous_iteratedDeriv 1 (by simp)
  have hcont :
      ContinuousOn (fun x : ℝ ↦ deriv airyAi (-x) - derivAiryAiNegLeading x) (Set.Icc 1 2) :=
    (hcont_deriv.comp continuous_neg).continuousOn.sub
      ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).mul
        (Real.continuous_sin.comp ((continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).sub
            continuous_const))).continuousOn
  obtain ⟨C₀, hC₀, hbd₀⟩ :=
    exists_abs_besselJ_le_rpow_neg_half_of_hankel (by norm_num : (-1 / 2 : ℝ) < 1 / 3)
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselJ_sub_hankelCosApprox_le
    (by norm_num : (-1 / 2 : ℝ) < 2 / 3) 1
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_besselJ_sub_hankelCosApprox_le
    (by norm_num : (-1 / 2 : ℝ) < 4 / 3) 1
  refine exists_bound_rpow_of_Icc_Ici (by norm_num) hcont ?_
  set K_hankel : ℝ := (C₁ + C₂) / 3 * (2 / 3 : ℝ) ^ (-5 / 2 : ℝ)
  set K_j : ℝ := C₀ / 3 * (2 / 3 : ℝ) ^ (-1 / 2 : ℝ)
  set K_odd : ℝ := (Real.sqrt 3)⁻¹ * (Real.sqrt Real.pi)⁻¹ *
    (|hankelCoeff (2 / 3) 1| + |hankelCoeff (4 / 3) 1|) * (3 / 2)
  refine ⟨K_hankel + K_j + K_odd, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set ζ : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  have hζ1 : 1 ≤ ζ := one_le_hankel_arg hx
  have hζpow52 : ζ ^ (-5 / 2 : ℝ) = (2 / 3 : ℝ) ^ (-5 / 2 : ℝ) * x ^ (-15 / 4 : ℝ) := by
    simpa [show (3 / 2 : ℝ) * (-5 / 2) = -15 / 4 by norm_num] using hankel_arg_rpow hx0 (-5 / 2)
  have hζpow12 : ζ ^ (-1 / 2 : ℝ) = (2 / 3 : ℝ) ^ (-1 / 2 : ℝ) * x ^ (-3 / 4 : ℝ) := by
    simpa [show (3 / 2 : ℝ) * (-1 / 2) = -3 / 4 by norm_num] using hankel_arg_rpow hx0 (-1 / 2)
  have h1 := hbd₁ ζ hζ1; have h2 := hbd₂ ζ hζ1; have h0 := hbd₀ ζ hζ1
  simp only [Nat.cast_one, show -(2 * (1 : ℝ) + 1 / 2) = -5 / 2 by norm_num] at h1 h2
  have hpart1 : |x / 3 * ((besselJ (2 / 3) ζ - hankelCosApprox (2 / 3) 1 ζ) +
        (besselJ (4 / 3) ζ - hankelCosApprox (4 / 3) 1 ζ))| ≤ K_hankel * x ^ (-5 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ x / 3 * (C₁ * ζ ^ (-5 / 2 : ℝ) + C₂ * ζ ^ (-5 / 2 : ℝ)) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = K_hankel * (x * x ^ (-15 / 4 : ℝ)) := by dsimp only [K_hankel]; rw [hζpow52]; ring
      _ ≤ K_hankel * x ^ (-5 / 4 : ℝ) := by
          gcongr; nth_rw 1 [← rpow_one x]
          rw [← rpow_add hx0, show (1 : ℝ) + -15 / 4 = -11 / 4 by norm_num]
          exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpart2 : |(3 * Real.sqrt x)⁻¹ * besselJ (1 / 3) ζ| ≤ K_j * x ^ (-5 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (3 * Real.sqrt x)⁻¹ * (C₀ * ζ ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = K_j * ((Real.sqrt x)⁻¹ * x ^ (-3 / 4 : ℝ)) := by
          dsimp only [K_j]; rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num, hζpow12, mul_inv]; ring
      _ = K_j * x ^ (-5 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← rpow_neg hx0.le, ← rpow_add hx0]; norm_num
  have hpart3 := abs_odd_hankel_pair_le (x := x) (p := 1 / 4) (ν₁ := 2 / 3) (ν₂ := 4 / 3) hx0
  rw [show (1 / 4 : ℝ) - 3 / 2 = -5 / 4 by norm_num] at hpart3
  rw [deriv_airyAi_neg_sub_leading_decomp hx0]
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    ((add_le_add (add_le_add hpart1 hpart2) hpart3).trans_eq (by dsimp only [K_odd]; ring))

/-! ### Tangent logarithmic-derivative asymptotic away from cosine zeros -/

/-- **Quantitative tangent logarithmic-derivative bound on `(-∞, 0)`**:
there exist `K > 0` and `C ≥ 0` such that whenever `δ > 0`, `x ≥ 1`,
`|cos (2/3 * x^(3/2) - π/4)| ≥ δ`, and `δ * x^(3/2) ≥ K`, we have `Ai(-x) ≠ 0` and
`|Ai'(-x) / (√x * Ai(-x)) - tan (2/3 * x^(3/2) - π/4)| ≤ C / (δ^2 * x^(3/2))`. -/
theorem exists_abs_deriv_airyAi_neg_div_sub_tan_le :
    ∃ K > 0, ∃ C ≥ 0, ∀ δ : ℝ, 0 < δ → ∀ x : ℝ, 1 ≤ x →
      δ ≤ |Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)| →
      K ≤ δ * x ^ (3 / 2 : ℝ) →
      airyAi (-x) ≠ 0 ∧
        |deriv airyAi (-x) / (Real.sqrt x * airyAi (-x)) -
          Real.tan (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)| ≤
          C / (δ ^ 2 * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_airyAi_neg_sub_leading_le
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_deriv_airyAi_neg_sub_leading_le
  refine ⟨2 * C₁ * Real.sqrt Real.pi + 1, by positivity,
    2 * Real.sqrt Real.pi * (C₁ + C₂), by positivity, fun δ hδ x hx hcos hK ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hx32_pos : 0 < x ^ (3 / 2 : ℝ) := rpow_pos_of_pos hx0 _
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcos_ne : Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4) ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hcos; linarith
  have hEA := hbd₁ x hx; have hEB := hbd₂ x hx
  have hA_lo : (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) * δ ≤ |airyAiNegLeading x| := by
    rw [airyAiNegLeading_def, abs_mul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hsqpi.le) (rpow_nonneg hx0.le _))]
    exact mul_le_mul_of_nonneg_left hcos (by positivity)
  have hEA_half : C₁ * x ^ (-7 / 4 : ℝ) ≤ (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) * (δ / 2) := by
    have hdiv : C₁ * (x ^ (3 / 2 : ℝ))⁻¹ ≤ (Real.sqrt Real.pi)⁻¹ * (δ / 2) := by
      rw [mul_inv_le_iff₀ hx32_pos, show (Real.sqrt Real.pi)⁻¹ * (δ / 2) * x ^ (3 / 2 : ℝ) =
        (δ * x ^ (3 / 2 : ℝ)) / (2 * Real.sqrt Real.pi) by ring, le_div_iff₀ (by positivity)]
      linarith
    have hx74 : C₁ * x ^ (-7 / 4 : ℝ) = x ^ (-1 / 4 : ℝ) * (C₁ * (x ^ (3 / 2 : ℝ))⁻¹) := by
      rw [show x ^ (-7 / 4 : ℝ) = x ^ (-1 / 4 : ℝ) * (x ^ (3 / 2 : ℝ))⁻¹ by
        rw [← rpow_neg hx0.le, ← rpow_add hx0]; norm_num]; ring
    rw [hx74]
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)
  have hAi_lo : (Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) * (δ / 2) ≤ |airyAi (-x)| := by
    have hsub := abs_sub_abs_le_abs_sub (airyAiNegLeading x) (airyAi (-x))
    rw [abs_sub_comm] at hsub; linarith
  have hAi_ne : airyAi (-x) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hAi_lo)
  have hA_ne : airyAiNegLeading x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hA_lo)
  have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  refine ⟨hAi_ne, ?_⟩
  rw [← derivAiryAiNegLeading_div_sqrt_mul hx0 hcos_ne,
    show deriv airyAi (-x) / (Real.sqrt x * airyAi (-x)) -
        derivAiryAiNegLeading x / (Real.sqrt x * airyAiNegLeading x) =
      ((deriv airyAi (-x) - derivAiryAiNegLeading x) * airyAiNegLeading x -
          derivAiryAiNegLeading x * (airyAi (-x) - airyAiNegLeading x)) /
        (Real.sqrt x * airyAi (-x) * airyAiNegLeading x) by
      field_simp [hsqrt_ne, hAi_ne, hA_ne]; ring, abs_div]
  have hnum : |(deriv airyAi (-x) - derivAiryAiNegLeading x) * airyAiNegLeading x -
        derivAiryAiNegLeading x * (airyAi (-x) - airyAiNegLeading x)| ≤
      (Real.sqrt Real.pi)⁻¹ * (C₁ + C₂) * x ^ (-3 / 2 : ℝ) := by
    have he1 : x ^ (-5 / 4 : ℝ) * x ^ (-1 / 4 : ℝ) = x ^ (-3 / 2 : ℝ) := by
      rw [← rpow_add hx0]; norm_num
    have he2 : x ^ (1 / 4 : ℝ) * x ^ (-7 / 4 : ℝ) = x ^ (-3 / 2 : ℝ) := by
      rw [← rpow_add hx0]; norm_num
    calc
      _ ≤ |deriv airyAi (-x) - derivAiryAiNegLeading x| * |airyAiNegLeading x| +
            |derivAiryAiNegLeading x| * |airyAi (-x) - airyAiNegLeading x| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (C₂ * x ^ (-5 / 4 : ℝ)) * ((Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ)) +
            ((Real.sqrt Real.pi)⁻¹ * x ^ (1 / 4 : ℝ)) * (C₁ * x ^ (-7 / 4 : ℝ)) :=
          add_le_add
            (mul_le_mul hEB (abs_airyAiNegLeading_le hx0.le) (abs_nonneg _) (by positivity))
            (mul_le_mul (abs_derivAiryAiNegLeading_le hx0.le) hEA (abs_nonneg _) (by positivity))
      _ = _ := by
          linear_combination (Real.sqrt Real.pi)⁻¹ * C₂ * he1 + (Real.sqrt Real.pi)⁻¹ * C₁ * he2
  have hden : ((Real.sqrt Real.pi)⁻¹ ^ 2 / 2) * δ ^ 2 ≤
      |Real.sqrt x * airyAi (-x) * airyAiNegLeading x| := by
    have he3 : Real.sqrt x * x ^ (-1 / 4 : ℝ) * x ^ (-1 / 4 : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← rpow_add hx0, ← rpow_add hx0]; norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
    calc _ = (Real.sqrt x * ((Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) * (δ / 2))) *
            ((Real.sqrt Real.pi)⁻¹ * x ^ (-1 / 4 : ℝ) * δ) := by
          linear_combination ((Real.sqrt Real.pi)⁻¹) ^ 2 * (δ ^ 2 / 2) * he3.symm
      _ ≤ _ := by gcongr
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
  rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, rpow_neg hx0.le]
  field_simp [hsqpi.ne', hδ.ne', hx32_pos.ne']

/-- **Filter-form tangent logarithmic-derivative asymptotic for `Real.airyAi` on `(-∞, 0)`**:
for every `δ > 0`, along `atTop ⊓ 𝓟 {x | δ ≤ |cos (2/3 * x^(3/2) - π/4)|}`,
`Ai'(-x) / (√x * Ai(-x)) - tan (2/3 * x^(3/2) - π/4) → 0`. -/
theorem tendsto_deriv_airyAi_neg_div_airyAi_sub_tan {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto
      (fun x : ℝ ↦
        deriv airyAi (-x) / (Real.sqrt x * airyAi (-x)) -
          Real.tan (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4))
      (atTop ⊓ 𝓟 {x : ℝ | δ ≤ |Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)|})
      (𝓝 0) := by
  obtain ⟨K, _, C, _, hbd⟩ := exists_abs_deriv_airyAi_neg_div_sub_tan_le
  have hlim : Tendsto (fun x : ℝ ↦ C / (δ ^ 2 * x ^ (3 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop (sq_pos_of_pos hδ0))
  refine squeeze_zero_norm' ?_ (hlim.mono_left inf_le_left)
  have hev_top : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ K ≤ δ * x ^ (3 / 2 : ℝ) :=
    (eventually_ge_atTop (1 : ℝ)).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop
        hδ0).eventually_ge_atTop K)
  filter_upwards [mem_inf_of_left hev_top, mem_inf_of_right (mem_principal_self _)]
    with x ⟨hx1, hxK⟩ hxcos
  simpa [Real.norm_eq_abs] using (hbd δ hδ0 x hx1 hxcos hxK).2

/-- **Sequence/filter composition form of the tangent logarithmic-derivative asymptotic**:
along any filter `l` on `α : Type*` and map `x : α → ℝ` with `x → +∞` and
`|cos (2/3 * (x a)^(3/2) - π/4)| ≥ δ` eventually along `l`,
`Ai'(-(x a)) / (√(x a) * Ai(-(x a))) - tan (2/3 * (x a)^(3/2) - π/4) → 0`. -/
theorem tendsto_deriv_airyAi_neg_div_airyAi_sub_tan_comp {α : Type*} {l : Filter α}
    {x : α → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hx : Tendsto x l atTop)
    (hcos : ∀ᶠ a in l, δ ≤ |Real.cos (2 / 3 * (x a) ^ (3 / 2 : ℝ) - Real.pi / 4)|) :
    Tendsto
      (fun a ↦
        deriv airyAi (-(x a)) / (Real.sqrt (x a) * airyAi (-(x a))) -
          Real.tan (2 / 3 * (x a) ^ (3 / 2 : ℝ) - Real.pi / 4))
      l (𝓝 0) :=
  (tendsto_deriv_airyAi_neg_div_airyAi_sub_tan hδ0).comp
    (tendsto_inf.mpr ⟨hx, tendsto_principal.mpr hcos⟩)

/-! ### Large positive-argument Macdonald ratio and recessive Airy ratio asymptotics -/

/-- Order monotonicity in ratio form: `1 ≤ K_ν(x) / K_μ(x)` for `0 < x` and `0 ≤ μ ≤ ν`. -/
theorem one_le_besselK_div_besselK_of_le {μ ν x : ℝ} (hx : 0 < x) (hμ : 0 ≤ μ) (hμν : μ ≤ ν) :
    1 ≤ besselK ν x / besselK μ x :=
  (one_le_div (besselK_pos μ hx)).mpr (besselK_mono_left hx hμ hμν)

private lemma one_lt_cosh_of_pos {t : ℝ} (ht : 0 < t) : 1 < Real.cosh t := by
  have hexp : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hid : Real.cosh t - 1 = (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp [(Real.exp_pos t).ne']; ring
  linarith [show 0 < (Real.exp t - 1) ^ 2 / (2 * Real.exp t) by positivity]

private lemma cosh_le_cosh_of_nonneg {δ t : ℝ} (hδ : 0 ≤ δ) (hδt : δ ≤ t) :
    Real.cosh δ ≤ Real.cosh t := by
  have hdiff : Real.cosh t - Real.cosh δ =
      (Real.exp t - Real.exp δ) * (1 - Real.exp (-(t + δ))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq, sub_mul, mul_sub, mul_one, mul_sub, mul_one,
      show Real.exp t * Real.exp (-(t + δ)) = Real.exp (-δ) by rw [← Real.exp_add]; congr 1; ring,
      show Real.exp δ * Real.exp (-(t + δ)) = Real.exp (-t) by rw [← Real.exp_add]; congr 1; ring]
    ring
  linarith [hdiff, mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hδt))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (show -(t + δ) ≤ 0 by linarith)))]

private lemma integrableOn_besselK_diff {ν₁ ν₂ x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) *
      (Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t))) (Ioi 0) :=
  ((integrableOn_exp_neg_mul_cosh_mul_cosh ν₂ hx).sub
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν₁ hx)).congr_fun
    (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi

private lemma setIntegral_besselK_mul_le {s : Set ℝ} {ν y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c)
    (hs : s ⊆ Ioi 0) :
    ∫ t in s, c * (Real.exp (-y * Real.cosh t) * Real.cosh (ν * t)) ≤ c * besselK ν y := by
  rw [integral_const_mul, besselK_def]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hy)
    (ae_of_all _ fun t ↦ (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le)
    (Eventually.of_forall hs)) hc

private lemma besselK_diff_Ioc_le {ν₁ ν₂ x δ ε : ℝ} (hx : 0 < x) (hν : ν₁ ≤ ν₂) (hε : 0 < ε)
    (hδ_exp : Real.exp ((ν₂ - ν₁) * δ) - 1 ≤ ε / 2) :
    ∫ t in Ioc (0 : ℝ) δ, Real.exp (-x * Real.cosh t) *
        (Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t)) ≤ (ε / 2) * besselK ν₁ x := by
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ (ε / 2) * (Real.exp (-x * Real.cosh t) * Real.cosh (ν₁ * t))) (Ioc 0 δ) :=
    ((integrableOn_exp_neg_mul_cosh_mul_cosh ν₁ hx).mono_set Ioc_subset_Ioi_self).const_mul _
  refine (setIntegral_mono_on ((integrableOn_besselK_diff hx).mono_set Ioc_subset_Ioi_self)
      hrhs_int measurableSet_Ioc fun t ht ↦ ?_).trans
    (setIntegral_besselK_mul_le hx (half_pos hε).le Ioc_subset_Ioi_self)
  have hcosh_le : Real.cosh (ν₂ * t) ≤ Real.exp ((ν₂ - ν₁) * t) * Real.cosh (ν₁ * t) := by
    have hexp_neg : Real.exp (-(ν₂ * t)) ≤ Real.exp ((ν₂ - 2 * ν₁) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have hid : Real.exp ((ν₂ - ν₁) * t) * Real.cosh (ν₁ * t) =
        (Real.exp (ν₂ * t) + Real.exp ((ν₂ - 2 * ν₁) * t)) / 2 := by
      rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring_nf
    rw [hid, Real.cosh_eq]; linarith
  have hexp_dt : Real.exp ((ν₂ - ν₁) * t) ≤ Real.exp ((ν₂ - ν₁) * δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))
  have hstep : Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t) ≤ (ε / 2) * Real.cosh (ν₁ * t) :=
    calc
      Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t)
        ≤ (Real.exp ((ν₂ - ν₁) * t) - 1) * Real.cosh (ν₁ * t) := by linarith
      _ ≤ (Real.exp ((ν₂ - ν₁) * δ) - 1) * Real.cosh (ν₁ * t) := by gcongr
      _ ≤ (ε / 2) * Real.cosh (ν₁ * t) := by gcongr
  exact (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le).trans_eq (by ring)

private lemma besselK_diff_Ioi_le {ν₁ ν₂ x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) :
    ∫ t in Ioi δ, Real.exp (-x * Real.cosh t) *
        (Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t)) ≤
      Real.exp (-(x - 1) * Real.cosh δ) * besselK ν₂ 1 := by
  have hx0 : 0 < x := by linarith
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x - 1) * Real.cosh δ) *
      (Real.exp (-1 * Real.cosh t) * Real.cosh (ν₂ * t))) (Ioi δ) :=
    ((integrableOn_exp_neg_mul_cosh_mul_cosh ν₂ zero_lt_one).mono_set
      (Ioi_subset_Ioi hδ.le)).const_mul _
  refine (setIntegral_mono_on ((integrableOn_besselK_diff hx0).mono_set (Ioi_subset_Ioi hδ.le))
      hrhs_int measurableSet_Ioi fun t (ht : δ < t) ↦ ?_).trans
    (setIntegral_besselK_mul_le zero_lt_one (Real.exp_pos _).le (Ioi_subset_Ioi hδ.le))
  have hcosh_ge : Real.cosh δ ≤ Real.cosh t := cosh_le_cosh_of_nonneg hδ.le ht.le
  have hexp_le : Real.exp (-x * Real.cosh t) ≤
      Real.exp (-(x - 1) * Real.cosh δ) * Real.exp (-1 * Real.cosh t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hsub_le : Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t) ≤ Real.cosh (ν₂ * t) := by
    linarith [Real.cosh_pos (ν₁ * t)]
  exact (mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right hexp_le (Real.cosh_pos _).le).trans_eq (by ring))

private lemma tendsto_besselK_div_besselK_atTop_of_le {ν₁ ν₂ : ℝ} (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) :
    Tendsto (fun x : ℝ ↦ besselK ν₂ x / besselK ν₁ x) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min 1 (Real.log (1 + ε / 2) / (ν₂ - ν₁ + 1))
  have hlog : 0 < Real.log (1 + ε / 2) := Real.log_pos (by linarith)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hlog (by linarith))
  have hδ_exp : Real.exp ((ν₂ - ν₁) * δ) - 1 ≤ ε / 2 := by
    have hdiv : (ν₂ - ν₁) * (Real.log (1 + ε / 2) / (ν₂ - ν₁ + 1)) ≤ Real.log (1 + ε / 2) := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have h1 : (ν₂ - ν₁) * δ ≤ Real.log (1 + ε / 2) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans hdiv
    linarith [Real.exp_le_exp.mpr h1, Real.exp_log (by linarith : 0 < 1 + ε / 2)]
  set η : ℝ := Real.cosh δ - 1
  have hη : 0 < η := sub_pos.mpr (one_lt_cosh_of_pos hδ)
  set C_tail : ℝ := besselK ν₂ 1 * Real.exp (1 + Real.cosh δ)
  have hK₂_pos : 0 < besselK ν₂ 1 := besselK_pos ν₂ zero_lt_one
  have hC_tail : 0 ≤ C_tail := mul_nonneg hK₂_pos.le (Real.exp_pos _).le
  have hdecay : Tendsto (fun x : ℝ ↦ C_tail * (x * Real.exp (-η * x))) atTop (𝓝 0) := by
    have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hη)).const_mul (C_tail * η⁻¹)
    rw [mul_zero] at hcomp
    refine hcomp.congr' (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, id_eq, pow_one]; field_simp [hη.ne']
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hdecay) (ε / 2) (half_pos hε)
  refine ⟨max 2 X₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hK₁_pos : 0 < besselK ν₁ x := besselK_pos ν₁ hx0
  have hlo : 1 ≤ besselK ν₂ x / besselK ν₁ x := one_le_besselK_div_besselK_of_le hx0 hν₁ hν
  have hsplit : besselK ν₂ x - besselK ν₁ x =
      (∫ t in Ioc (0 : ℝ) δ, Real.exp (-x * Real.cosh t) *
          (Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t))) +
        ∫ t in Ioi δ, Real.exp (-x * Real.cosh t) *
          (Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t)) := by
    have hdiff_eq : besselK ν₂ x - besselK ν₁ x = ∫ t in Ioi (0 : ℝ),
        Real.exp (-x * Real.cosh t) * (Real.cosh (ν₂ * t) - Real.cosh (ν₁ * t)) := by
      rw [besselK_def, besselK_def, ← integral_sub (integrableOn_exp_neg_mul_cosh_mul_cosh ν₂ hx0)
        (integrableOn_exp_neg_mul_cosh_mul_cosh ν₁ hx0)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hdiff_eq, ← Ioc_union_Ioi_eq_Ioi hδ.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((integrableOn_besselK_diff hx0).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_besselK_diff hx0).mono_set (Ioi_subset_Ioi hδ.le))]
  have htail_div : Real.exp (-(x - 1) * Real.cosh δ) * besselK ν₂ 1 / besselK ν₁ x < ε / 2 := by
    have hK_inv : (besselK ν₁ x)⁻¹ ≤ Real.sqrt x * Real.exp (x + 1) := by
      refine (inv_anti₀ (by positivity)
        (exp_neg_add_one_div_sqrt_le_besselK ν₁ (by linarith : 1 ≤ x))).trans_eq ?_
      rw [inv_div, Real.exp_neg, div_inv_eq_mul, mul_comm]
    have hsqrt_le : Real.sqrt x ≤ x := by rw [Real.sqrt_le_left hx0.le]; nlinarith
    have hexp_comb : Real.exp (-(x - 1) * Real.cosh δ) * Real.exp (x + 1) =
        Real.exp (1 + Real.cosh δ) * Real.exp (-η * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [η]; ring
    have hX := hX₀ x ((le_max_right _ _).trans hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_tail (by positivity))] at hX
    calc
      _ ≤ (Real.exp (-(x - 1) * Real.cosh δ) * besselK ν₂ 1) *
            (Real.sqrt x * Real.exp (x + 1)) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hK_inv (mul_nonneg (Real.exp_pos _).le hK₂_pos.le)
      _ = C_tail * (Real.sqrt x * Real.exp (-η * x)) := by
          dsimp only [C_tail]
          rw [mul_comm (Real.exp _), mul_assoc, mul_left_comm (Real.exp _), hexp_comb]; ring
      _ ≤ C_tail * (x * Real.exp (-η * x)) := by gcongr
      _ < ε / 2 := hX
  have hnear := (div_le_iff₀ hK₁_pos).mpr (besselK_diff_Ioc_le hx0 hν hε hδ_exp)
  have htail := (div_le_div_of_nonneg_right
    (besselK_diff_Ioi_le (ν₁ := ν₁) hx2 hδ) hK₁_pos.le).trans_lt htail_div
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo),
    show besselK ν₂ x / besselK ν₁ x - 1 = (besselK ν₂ x - besselK ν₁ x) / besselK ν₁ x by
      field_simp [hK₁_pos.ne'], hsplit, add_div]
  linarith

/-- **Large-argument Macdonald ratio asymptotic**: for all real orders `ν₁ ν₂ : ℝ`,
`K_{ν₂}(x) / K_{ν₁}(x) → 1` as `x → +∞`. -/
theorem tendsto_besselK_div_besselK_atTop (ν₁ ν₂ : ℝ) :
    Tendsto (fun x : ℝ ↦ besselK ν₂ x / besselK ν₁ x) atTop (𝓝 1) := by
  have habs (ν x : ℝ) : besselK |ν| x = besselK ν x := by
    rcases le_or_gt 0 ν with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, besselK_neg_left]
  rw [show (fun x : ℝ ↦ besselK ν₂ x / besselK ν₁ x) =
      fun x : ℝ ↦ besselK |ν₂| x / besselK |ν₁| x by ext x; rw [habs ν₁, habs ν₂]]
  rcases le_or_gt |ν₁| |ν₂| with hle | hgt
  · exact tendsto_besselK_div_besselK_atTop_of_le (abs_nonneg ν₁) hle
  · have hinv := (tendsto_besselK_div_besselK_atTop_of_le (abs_nonneg ν₂) hgt.le).inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr' (Eventually.of_forall fun x ↦ by rw [inv_div])

/-- Exact Macdonald ratio identity on `(0, ∞)`:
`Ai'(x) / (-√x * Ai(x)) = K_{2/3}(2/3 x^(3/2)) / K_{1/3}(2/3 x^(3/2))`. -/
theorem deriv_airyAi_div_neg_sqrt_mul_airyAi {x : ℝ} (hx : 0 < x) :
    deriv airyAi x / (-(Real.sqrt x) * airyAi x) =
      besselK (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) / besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
  rw [deriv_airyAi_eq_besselK hx, airyAi_eq_besselK hx, Real.sqrt_div hx.le]
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hden : -(Real.sqrt x) * (1 / Real.pi * (Real.sqrt x / Real.sqrt 3) *
        besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) =
      -(x / (Real.pi * Real.sqrt 3)) * besselK (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) := by
    field_simp [Real.pi_ne_zero, hsq3]; rw [Real.sq_sqrt hx.le]; ring
  rw [hden]
  exact mul_div_mul_left _ _
    (neg_ne_zero.mpr (div_ne_zero hx.ne' (mul_ne_zero Real.pi_ne_zero hsq3)))

/-- **Recessive branch logarithmic-derivative asymptotic for `Real.airyAi` on `(0, ∞)`**:
`deriv Real.airyAi x / (-(Real.sqrt x) * Real.airyAi x) → 1` as `x → +∞`. -/
theorem tendsto_deriv_airyAi_div_mul_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ deriv airyAi x / (-(Real.sqrt x) * airyAi x)) atTop (𝓝 1) := by
  have harg : Tendsto (fun x : ℝ ↦ 2 / 3 * x ^ (3 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2 / 3)
  refine ((tendsto_besselK_div_besselK_atTop (1 / 3) (2 / 3)).comp harg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (deriv_airyAi_div_neg_sqrt_mul_airyAi hx).symm

/-! ### Sharpness, monotonicity, and concrete oscillation witnesses -/

/-- Monotonicity of the Macdonald order ratio `1 ≤ K_{2/3}(x) / K_{1/3}(x)` for `0 < x`. -/
theorem one_le_besselK_two_thirds_div_one_third {x : ℝ} (hx : 0 < x) :
    1 ≤ besselK (2 / 3) x / besselK (1 / 3) x :=
  one_le_besselK_div_besselK_of_le hx (by norm_num) (by norm_num)

/-- Lower bound `1 ≤ Ai'(x) / (-√x * Ai(x))` for every `0 < x`. -/
theorem one_le_deriv_airyAi_div_neg_sqrt_mul_airyAi {x : ℝ} (hx : 0 < x) :
    1 ≤ deriv airyAi x / (-(Real.sqrt x) * airyAi x) := by
  rw [deriv_airyAi_div_neg_sqrt_mul_airyAi hx]
  exact one_le_besselK_two_thirds_div_one_third (by positivity)

private lemma exists_gt_cos_phase_eq {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) :
    ∃ y > M, ∃ k : ℕ,
      2 / 3 * y ^ (3 / 2 : ℝ) - Real.pi / 4 = c * Real.pi + (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / 3 * M ^ (3 / 2 : ℝ))
  have hk_le : (k : ℝ) ≤ 2 * (k : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
  set θ : ℝ := c * Real.pi + (k : ℝ) * (2 * Real.pi) + Real.pi / 4
  set y : ℝ := (3 / 2 * θ) ^ (2 / 3 : ℝ)
  have hy0 : 0 < y := rpow_pos_of_pos (by positivity) _
  have hy32 : y ^ (3 / 2 : ℝ) = 3 / 2 * θ := by
    dsimp only [y]; rw [← rpow_mul (by positivity)]; norm_num
  have hlt : M ^ (3 / 2 : ℝ) < y ^ (3 / 2 : ℝ) := by
    rw [hy32]; dsimp only [θ]; linarith [Real.pi_pos, mul_nonneg hc Real.pi_pos.le]
  have hyM : M < y := by
    have := rpow_lt_rpow (rpow_nonneg hM _) hlt (by norm_num : (0 : ℝ) < 2 / 3)
    rwa [← rpow_mul hM, ← rpow_mul hy0.le,
      show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, rpow_one, rpow_one] at this
  exact ⟨y, hyM, k, by rw [hy32]; dsimp only [θ]; ring⟩

/-- Non-vacuity witness for `tendsto_deriv_airyAi_neg_div_airyAi_sub_tan`: whenever `δ ≤ 1`, the
restricted filter `atTop ⊓ 𝓟 {x | δ ≤ |cos (2/3 * x^(3/2) - π/4)|}` is nontrivial (`NeBot`). -/
theorem neBot_atTop_inf_cos_ge {δ : ℝ} (hδ : δ ≤ 1) :
    NeBot (atTop ⊓ 𝓟 {x : ℝ | δ ≤ |Real.cos (2 / 3 * x ^ (3 / 2 : ℝ) - Real.pi / 4)|}) := by
  rw [inf_principal_neBot_iff]
  intro S hS
  obtain ⟨B, hB⟩ := mem_atTop_sets.mp hS
  obtain ⟨x, hxB, _, hkeq⟩ := exists_gt_cos_phase_eq (le_max_right B 0) (le_refl (0 : ℝ))
  refine ⟨x, ⟨hB x ((le_max_left B 0).trans hxB.le), ?_⟩⟩
  rw [mem_ofPred_eq, hkeq, zero_mul, Real.cos_add_nat_mul_two_pi, Real.cos_zero, abs_one]
  exact hδ

/-- Arbitrarily far negative oscillatory sign-change witness: for every `R : ℝ`, there exist
`x₁ < R` with `0 < Ai(x₁)` and `x₂ < R` with `Ai(x₂) < 0`. -/
theorem exists_airyAi_pos_and_neg_lt (R : ℝ) :
    (∃ x < R, 0 < airyAi x) ∧ (∃ x < R, airyAi x < 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_airyAi_neg_sub_leading_le
  set M : ℝ := max 1 (max (-R) ((C * Real.sqrt Real.pi + 1) ^ (2 / 3 : ℝ)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMR : -R ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hrem_lt : ∀ y > M, C * y ^ (-7 / 4 : ℝ) < (Real.sqrt Real.pi)⁻¹ * y ^ (-1 / 4 : ℝ) := by
    intro y hyM
    have hy0 : 0 < y := by linarith
    have hy_gt : C * Real.sqrt Real.pi + 1 < y ^ (3 / 2 : ℝ) := by
      have h1 := rpow_lt_rpow (by positivity)
        (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hyM)
        (by norm_num : (0 : ℝ) < 3 / 2)
      rwa [← rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, rpow_one] at h1
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hmul : C * (y ^ (3 / 2 : ℝ))⁻¹ < (Real.sqrt Real.pi)⁻¹ := by
      rw [mul_inv_lt_iff₀ (rpow_pos_of_pos hy0 _), lt_inv_mul_iff₀ hpi]; linarith
    rw [show y ^ (-7 / 4 : ℝ) = y ^ (-1 / 4 : ℝ) * (y ^ (3 / 2 : ℝ))⁻¹ by
      rw [← rpow_neg hy0.le, ← rpow_add hy0]; norm_num, mul_left_comm]
    exact (mul_lt_mul_of_pos_left hmul (rpow_pos_of_pos hy0 _)).trans_eq (mul_comm _ _)
  obtain ⟨y₁, hy₁M, _, hy₁eq⟩ := exists_gt_cos_phase_eq (by positivity : 0 ≤ M) le_rfl
  obtain ⟨y₂, hy₂M, _, hy₂eq⟩ := exists_gt_cos_phase_eq (by positivity : 0 ≤ M) zero_le_one
  have hlead1 : airyAiNegLeading y₁ = (Real.sqrt Real.pi)⁻¹ * y₁ ^ (-1 / 4 : ℝ) := by
    rw [airyAiNegLeading_def, hy₁eq, zero_mul, Real.cos_add_nat_mul_two_pi,
      Real.cos_zero, mul_one]
  have hlead2 : airyAiNegLeading y₂ = -((Real.sqrt Real.pi)⁻¹ * y₂ ^ (-1 / 4 : ℝ)) := by
    rw [airyAiNegLeading_def, hy₂eq, one_mul, Real.cos_add_nat_mul_two_pi, Real.cos_pi]; ring
  exact ⟨⟨-y₁, by linarith,
      by linarith [(abs_lt.mp ((hbd y₁ (by linarith)).trans_lt (hrem_lt y₁ hy₁M))).1]⟩,
    ⟨-y₂, by linarith,
      by linarith [(abs_lt.mp ((hbd y₂ (by linarith)).trans_lt (hrem_lt y₂ hy₂M))).2]⟩⟩

/-- Combined non-vanishing and oscillatory dichotomy for `Real.airyAi`:
`Ai(x) > 0` for all `x ≥ 0`, `Ai` has a negative zero (from `AiryAsymptotics`), and `Ai` changes
sign infinitely often as `x → -∞`. -/
theorem airyAi_nonvanishing_nonneg_vs_oscillatory :
    (∀ x : ℝ, 0 ≤ x → 0 < airyAi x) ∧
      (∃ x < 0, airyAi x = 0) ∧
      (∀ R : ℝ, (∃ x < R, 0 < airyAi x) ∧ (∃ x < R, airyAi x < 0)) :=
  ⟨fun _ hx ↦ airyAi_pos_of_nonneg hx, exists_airyAi_neg_zero_and_pos_zero.1,
    exists_airyAi_pos_and_neg_lt⟩

end Real

end
