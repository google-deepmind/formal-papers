module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Hankel's Keyhole Contour Integral for the Reciprocal Gamma Function

This module formalizes Hankel's keyhole contour integral around $(-\infty, 0]$ for $1 / \Gamma(z)$,
its exponential truncation remainder, and the Selberg–Delange singularity expansion.

## Main declarations

- `Complex.hankelLowerRayIntegrand`, `Complex.hankelCircleIntegrand`,
  `Complex.hankelUpperRayIntegrand`, `Complex.hankelTruncIntegral`, `Complex.hankelIntegral`:
  branch integrands and truncated/improper Hankel contour integrals.
- `Complex.integrableOn_exp_neg_mul_cpow_Ici`, `Complex.hankelTruncIntegral_eq_sin_add_circle`,
  `Complex.hankelIntegral_eq_sin_add_circle`, `Complex.tendsto_hankelTruncIntegral_atTop`:
  branch-jump sine representation and improper truncation limit.
- `Complex.differentiable_hankelIntegral`, `Complex.hankelIntegral_eq_of_pos`,
  `Complex.hankelIntegral_eq_inv_Gamma`, `Complex.exists_norm_inv_Gamma_sub_hankelTruncIntegral_le`:
  entirety, radius invariance, `hankelIntegral r z = (Gamma z)⁻¹`, and $O(e^{-M / 2})$ remainder.
- `Complex.hankelSingularityIntegral`, `Complex.hankelSingularityIntegral_sub_one_pow`,
  `Complex.exists_norm_hankelSingularityIntegral_sub_sum_le`: shifted singularity integral and
  asymptotic $(\log x)^{z - 1 - k}$ expansion.

## References

* Robert Reynolds, Allan Stauffer, *A Method for Evaluating Definite Integrals in terms of
  Special Functions with Examples*, arXiv:1906.04927 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Complex

/-! ### Hankel keyhole contour integrands and integrals -/

/-- Lower-ray integrand $K_{-}(z; t) = e^{-t} t^{-z} e^{i \pi z}$ on a Hankel keyhole contour. -/
noncomputable def hankelLowerRayIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  Real.exp (-t) * (t : ℂ) ^ (-z) * exp (I * π * z)

/-- Arc integrand $K_{\circ}(r, z; \theta) = i r^{1 - z} e^{r e^{i\theta}} e^{i(1 - z)\theta}$. -/
noncomputable def hankelCircleIntegrand (r : ℝ) (z : ℂ) (θ : ℝ) : ℂ :=
  I * (r : ℂ) ^ (1 - z) * exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)

/-- Upper-ray integrand $K_{+}(z; t) = -e^{-t} t^{-z} e^{-i \pi z}$ on a Hankel keyhole contour. -/
noncomputable def hankelUpperRayIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  -(Real.exp (-t) * (t : ℂ) ^ (-z) * exp (-(I * π * z)))

/-- Truncated Hankel contour integral $I_{\mathcal{H}}(r, M; z)$ of radius $r$ and cutoff $M$. -/
noncomputable def hankelTruncIntegral (r M : ℝ) (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ((∫ t in r..M, hankelLowerRayIntegrand z t) +
    (∫ θ in -π..π, hankelCircleIntegrand r z θ) + (∫ t in r..M, hankelUpperRayIntegrand z t))

/-- Full improper Hankel keyhole contour integral $I_{\mathcal{H}}(r; z)$ of loop radius $r$. -/
noncomputable def hankelIntegral (r : ℝ) (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ((∫ t in Set.Ici r, hankelLowerRayIntegrand z t) +
    (∫ θ in -π..π, hankelCircleIntegrand r z θ) + (∫ t in Set.Ici r, hankelUpperRayIntegrand z t))

/-- Explicit formula for `Complex.hankelLowerRayIntegrand`. -/
lemma hankelLowerRayIntegrand_def (z : ℂ) (t : ℝ) :
    hankelLowerRayIntegrand z t = Real.exp (-t) * (t : ℂ) ^ (-z) * exp (I * π * z) := by rfl

/-- Explicit formula for `Complex.hankelCircleIntegrand`. -/
lemma hankelCircleIntegrand_def (r : ℝ) (z : ℂ) (θ : ℝ) :
    hankelCircleIntegrand r z θ =
      I * (r : ℂ) ^ (1 - z) * exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ) := by rfl

/-- Explicit formula for `Complex.hankelUpperRayIntegrand`. -/
lemma hankelUpperRayIntegrand_def (z : ℂ) (t : ℝ) :
    hankelUpperRayIntegrand z t = -(Real.exp (-t) * (t : ℂ) ^ (-z) * exp (-(I * π * z))) := by rfl

/-- Explicit formula for `Complex.hankelTruncIntegral`. -/
lemma hankelTruncIntegral_def (r M : ℝ) (z : ℂ) :
    hankelTruncIntegral r M z = (2 * π * I)⁻¹ * ((∫ t in r..M, hankelLowerRayIntegrand z t) +
      (∫ θ in -π..π, hankelCircleIntegrand r z θ) +
        ∫ t in r..M, hankelUpperRayIntegrand z t) := by rfl

/-- Explicit formula for `Complex.hankelIntegral`. -/
lemma hankelIntegral_def (r : ℝ) (z : ℂ) :
    hankelIntegral r z = (2 * π * I)⁻¹ * ((∫ t in Set.Ici r, hankelLowerRayIntegrand z t) +
      (∫ θ in -π..π, hankelCircleIntegrand r z θ) +
      (∫ t in Set.Ici r, hankelUpperRayIntegrand z t)) := by rfl

/-- At $z = 0$, the lower-ray Hankel integrand reduces to $e^{-t}$. -/
@[simp, grind =] lemma hankelLowerRayIntegrand_zero_left (t : ℝ) :
    hankelLowerRayIntegrand 0 t = Real.exp (-t) := by simp [hankelLowerRayIntegrand]

/-- At $z = 0$, the upper-ray Hankel integrand reduces to $-e^{-t}$. -/
@[simp, grind =] lemma hankelUpperRayIntegrand_zero_left (t : ℝ) :
    hankelUpperRayIntegrand 0 t = -(Real.exp (-t) : ℂ) := by simp [hankelUpperRayIntegrand]

/-- At $\theta = 0$, the circular Hankel integrand reduces to $i r^{1 - z} e^r$. -/
@[simp, grind =] lemma hankelCircleIntegrand_zero_right (r : ℝ) (z : ℂ) :
    hankelCircleIntegrand r z 0 = I * (r : ℂ) ^ (1 - z) * exp r := by simp [hankelCircleIntegrand]

/-! ### Branch-jump sine representation and improper limit -/

private lemma exp_I_mul_sub_exp_neg_I_mul (w : ℂ) :
    exp (I * w) - exp (-(I * w)) = 2 * I * sin w := by
  rw [Complex.sin, show -w * I = -(I * w) by ring, show w * I = I * w by ring]
  linear_combination -(exp (-(I * w)) - exp (I * w)) * I_mul_I

private lemma hankelLowerRayIntegrand_add_upper (z : ℂ) (t : ℝ) :
    hankelLowerRayIntegrand z t + hankelUpperRayIntegrand z t =
      2 * I * sin (π * z) * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) := by
  rw [hankelLowerRayIntegrand, hankelUpperRayIntegrand, mul_assoc I, ← sub_eq_add_neg, ← mul_sub,
    exp_I_mul_sub_exp_neg_I_mul]; ring

private lemma continuousOn_exp_neg_mul_cpow_Ici {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) (Set.Ici r) :=
  (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
    (continuous_ofReal.continuousOn.cpow_const fun _ ht ↦ ofReal_mem_slitPlane.mpr (hr.trans_le ht))

private lemma integrableOn_exp_neg_mul_rpow_Ici {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ s) (Set.Ici r) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <| integrable_of_isBigO_exp_neg one_half_pos
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hr.trans_le ht).ne'))
    (Real.Gamma_integrand_isLittleO s).isBigO

/-- For $r > 0$ and $z \in \mathbb{C}$, $t \mapsto e^{-t} t^{-z}$ is integrable on $[r, \infty)$. -/
theorem integrableOn_exp_neg_mul_cpow_Ici {r : ℝ} (hr : 0 < r) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) (Set.Ici r) := by
  have hmeas : AEStronglyMeasurable _ (volume.restrict (Set.Ici r)) :=
    (continuousOn_exp_neg_mul_cpow_Ici hr z).aestronglyMeasurable measurableSet_Ici
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  refine (integrableOn_exp_neg_mul_rpow_Ici hr (-z.re)).congr_fun (fun t ht ↦ ?_) measurableSet_Ici
  dsimp only; rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-t)).le,
    norm_cpow_eq_rpow_re_of_pos (hr.trans_le ht), neg_re]

private lemma branch_jump_algebra (r : ℝ) (z A B : ℂ) :
    (2 * (π : ℂ) * I)⁻¹ * (2 * I * sin (π * z) * A + I * (r : ℂ) ^ (1 - z) * B) =
      sin (π * z) / π * A + (r : ℂ) ^ (1 - z) / (2 * π) * B := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero; field_simp

private lemma hankelCircleIntegrand_integral (r : ℝ) (z : ℂ) :
    (∫ θ in -π..π, hankelCircleIntegrand r z θ) = I * (r : ℂ) ^ (1 - z) *
      ∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [hankelCircleIntegrand]; ring

/-- Branch-jump sine representation for `hankelTruncIntegral` ($0 < r \le M$). -/
theorem hankelTruncIntegral_eq_sin_add_circle {r M : ℝ} (hr : 0 < r) (hrM : r ≤ M) (z : ℂ) :
    hankelTruncIntegral r M z =
      sin (π * z) / π * (∫ t in r..M, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) +
        (r : ℂ) ^ (1 - z) / (2 * π) *
          (∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) (uIcc r M) :=
    uIcc_of_le hrM ▸ (continuousOn_exp_neg_mul_cpow_Ici hr z).mono Icc_subset_Ici_self
  have h1 : IntervalIntegrable (hankelLowerRayIntegrand z) volume r M :=
    (hcont.mul continuousOn_const).intervalIntegrable
  have h2 : IntervalIntegrable (hankelUpperRayIntegrand z) volume r M :=
    (hcont.mul continuousOn_const).neg.intervalIntegrable
  rw [hankelTruncIntegral, add_right_comm, ← intervalIntegral.integral_add h1 h2]
  simp_rw [hankelLowerRayIntegrand_add_upper, intervalIntegral.integral_const_mul,
    hankelCircleIntegrand_integral]
  exact branch_jump_algebra r z _ _

/-- Branch-jump sine representation for `hankelIntegral` ($r > 0$, $z \in \mathbb{C}$). -/
theorem hankelIntegral_eq_sin_add_circle {r : ℝ} (hr : 0 < r) (z : ℂ) :
    hankelIntegral r z =
      sin (π * z) / π * (∫ t in Set.Ici r, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) +
        (r : ℂ) ^ (1 - z) / (2 * π) *
          (∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) := by
  have hint := integrableOn_exp_neg_mul_cpow_Ici hr z
  have h1 : IntegrableOn (hankelLowerRayIntegrand z) (Set.Ici r) := hint.mul_const _
  have h2 : IntegrableOn (hankelUpperRayIntegrand z) (Set.Ici r) := (hint.mul_const _).neg
  rw [hankelIntegral, add_right_comm, ← integral_add h1 h2]
  simp_rw [hankelLowerRayIntegrand_add_upper, integral_const_mul, hankelCircleIntegrand_integral]
  exact branch_jump_algebra r z _ _

/-- As $M \to \infty$, `hankelTruncIntegral r M z` tends to `hankelIntegral r z` for $r > 0$. -/
theorem tendsto_hankelTruncIntegral_atTop {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Tendsto (fun M ↦ hankelTruncIntegral r M z) atTop (𝓝 (hankelIntegral r z)) := by
  rw [hankelIntegral_eq_sin_add_circle hr z, integral_Ici_eq_integral_Ioi]
  have hint := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_mul_cpow_Ici hr z)
  refine (((intervalIntegral_tendsto_integral_Ioi r hint tendsto_id).const_mul _).add_const
    _).congr' ?_
  filter_upwards [eventually_ge_atTop r] with M hM
  exact (hankelTruncIntegral_eq_sin_add_circle hr hM z).symm

/-! ### Entirety in `z` and loop-radius invariance -/

private lemma norm_exp_mul_exp_I_le {r θ : ℝ} (hθ : θ ∈ Ι (-π) π) (w : ℂ) :
    ‖exp ((r : ℂ) * exp (I * θ)) * exp (I * w * θ)‖ ≤ Real.exp (|r| + ‖w‖ * π) := by
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ
  rw [norm_mul, norm_exp, norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr (add_le_add ((re_le_norm _).trans ?_) ((re_le_norm _).trans ?_))
  · rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hθ.1.le, hθ.2⟩) (norm_nonneg w)

private lemma differentiable_hankelRayIntegral {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ t in Set.Ici r, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) := by
  intro z₀
  let A : ℝ := |z₀.re| + 1
  let F : ℂ → ℝ → ℂ := fun z t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ -(Real.log t : ℂ) * F z t
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-t) * (|Real.log r| + t) * (t ^ (-A) + t ^ A)
  have hb_int : IntegrableOn bound (Set.Ici r) := by
    refine IntegrableOn.congr_fun
      (((((integrableOn_exp_neg_mul_rpow_Ici hr (-A)).const_mul |Real.log r|).add
        ((integrableOn_exp_neg_mul_rpow_Ici hr A).const_mul |Real.log r|)).add
        (integrableOn_exp_neg_mul_rpow_Ici hr (1 - A))).add
        (integrableOn_exp_neg_mul_rpow_Ici hr (1 + A))) (fun t ht ↦ ?_) measurableSet_Ici
    have ht_pos : 0 < t := hr.trans_le ht
    have hp1 : t * t ^ (-A) = t ^ (1 - A) := by
      rw [sub_eq_add_neg, Real.rpow_add ht_pos 1 (-A), Real.rpow_one]
    have hp2 : t * t ^ A = t ^ (1 + A) := by rw [Real.rpow_add ht_pos 1 A, Real.rpow_one]
    dsimp only [bound, Pi.add_apply]; linear_combination -Real.exp (-t) * hp1 - Real.exp (-t) * hp2
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ici r)) :=
    (((continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun _ ht ↦ (hr.trans_le ht).ne')).neg).mul
      (continuousOn_exp_neg_mul_cpow_Ici hr z₀)).aestronglyMeasurable measurableSet_Ici
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦
      (continuousOn_exp_neg_mul_cpow_Ici hr z).aestronglyMeasurable measurableSet_Ici)
    (integrableOn_exp_neg_mul_cpow_Ici hr z₀) hF'_meas ?_ hb_int ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht z hz
    have ht_pos : 0 < t := hr.trans_le ht
    have hz_dist : |z.re - z₀.re| ≤ 1 := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by simpa [sub_re] using abs_re_le_norm (z - z₀)
      exact h1.trans (dist_eq_norm z z₀ ▸ (Metric.mem_ball.mp hz).le)
    have hlog : |Real.log t| ≤ |Real.log r| + t := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have hlt := Real.log_nonpos ht_pos.le ht1
        have hlrt := Real.log_le_log hr ht
        rw [abs_of_nonpos hlt, abs_of_nonpos (hlrt.trans hlt)]; linarith
      · rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
        linarith [Real.log_le_sub_one_of_pos ht_pos, abs_nonneg (Real.log r)]
    have hrpow : t ^ (-z.re) ≤ t ^ (-A) + t ^ A := by
      rcases le_or_gt t 1 with ht1 | ht1
      · refine le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 ?_)
          (Real.rpow_nonneg ht_pos.le A)
        dsimp only [A]; linarith [abs_le.mp hz_dist, le_abs_self z₀.re, neg_le_abs z₀.re]
      · refine le_add_of_nonneg_of_le (Real.rpow_nonneg ht_pos.le (-A))
          (Real.rpow_le_rpow_of_exponent_le ht1.le ?_)
        dsimp only [A]; linarith [abs_le.mp hz_dist, le_abs_self z₀.re, neg_le_abs z₀.re]
    dsimp only [F', F, bound]
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos (-t)).le, norm_cpow_eq_rpow_re_of_pos ht_pos, neg_re,
      show |Real.log t| * (Real.exp (-t) * t ^ (-z.re)) =
        Real.exp (-t) * |Real.log t| * t ^ (-z.re) by ring]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht z _
    have ht_pos : 0 < t := hr.trans_le ht
    have hd1 := (hasStrictDerivAt_const_cpow
      (Or.inl (ofReal_ne_zero.mpr ht_pos.ne'))).hasDerivAt.comp z (hasDerivAt_neg z)
    rw [← ofReal_log ht_pos.le] at hd1
    exact (hd1.const_mul (Real.exp (-t) : ℂ)).congr_deriv (by dsimp only [F', F]; ring)

private lemma differentiable_hankelCircleFactor (r : ℝ) : Differentiable ℂ
    (fun z : ℂ ↦ ∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z θ ↦ exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  let F' : ℂ → ℝ → ℂ := fun z θ ↦ (-I * θ) * F z θ
  let B : ℝ := π * Real.exp (|r| + (‖1 - z₀‖ + 1) * π)
  have hcontF : ∀ z : ℂ, Continuous (F z) := fun _ ↦ by dsimp only [F]; fun_prop
  have hcontF' : Continuous (F' z₀) := by dsimp only [F', F]; fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (hcontF z).aestronglyMeasurable)
    ((hcontF z₀).intervalIntegrable (-π) π) hcontF'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2.differentiableAt
  · refine Eventually.of_forall fun θ hθ z hz ↦ ?_
    have hθ_abs : |θ| ≤ π := by
      have hθ' := hθ; rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ'
      exact abs_le.mpr ⟨hθ'.1.le, hθ'.2⟩
    have hz_norm : ‖1 - z‖ ≤ ‖1 - z₀‖ + 1 := by
      have hsub := norm_sub_le (1 - z₀) (z - z₀)
      rw [show (1 - z₀) - (z - z₀) = 1 - z by ring] at hsub
      linarith [dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hz]
    have hF_le : ‖F z θ‖ ≤ Real.exp (|r| + (‖1 - z₀‖ + 1) * π) :=
      (norm_exp_mul_exp_I_le hθ (1 - z)).trans (Real.exp_le_exp.mpr (by gcongr))
    dsimp only [F', B]
    rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs]; gcongr
  · refine Eventually.of_forall fun θ _ z _ ↦ ?_
    have hd_lin : HasDerivAt (fun w : ℂ ↦ I * (1 - w) * (θ : ℂ)) (-I * θ) z := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).const_mul I).mul_const (θ : ℂ)
    exact ((hd_lin.cexp).const_mul _).congr_deriv (by dsimp only [F', F]; ring)

/-- For every fixed loop radius $r > 0$, `hankelIntegral r` is entire on $\mathbb{C}$. -/
theorem differentiable_hankelIntegral {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (hankelIntegral r) := by
  rw [funext (hankelIntegral_eq_sin_add_circle hr)]
  exact (((differentiable_id.const_mul (π : ℂ)).csin.div_const (π : ℂ)).mul
    (differentiable_hankelRayIntegral hr)).add
    ((((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hr.ne'))).div_const (2 * π) |>.mul
      (differentiable_hankelCircleFactor r))

private lemma integral_Ioc_add_Ici {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ici a)) :
    (∫ t in a..b, g t) + (∫ t in Set.Ici b, g t) = ∫ t in Set.Ici a, g t := by
  have hg_ioi : IntegrableOn g (Set.Ioi a) := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg
  rw [intervalIntegral.integral_of_le hab, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi,
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_ioi.mono_set Ioc_subset_Ioi_self) (hg_ioi.mono_set (Ioi_subset_Ioi hab)),
    Ioc_union_Ioi_eq_Ioi hab]

private lemma hasDerivAt_hankelRayIntegral_radius {r₀ : ℝ} (hr₀ : 0 < r₀) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ ∫ t in Set.Ici r, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z))
      (-((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z))) r₀ := by
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)
  let a : ℝ := r₀ / 2
  have har₀ : a < r₀ := half_lt_self hr₀
  have hg_int : IntegrableOn g (Set.Ici a) := integrableOn_exp_neg_mul_cpow_Ici (half_pos hr₀) z
  have hg_ioi : IntegrableOn g (Set.Ioi a) := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg_int
  have hcont_at : ContinuousAt g r₀ :=
    (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.mul
      ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hr₀)).comp continuous_ofReal.continuousAt)
  have hd_int : HasDerivAt (fun r : ℝ ↦ ∫ t in a..r, g t) (g r₀) r₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le har₀.le).mpr
        (hg_ioi.mono_set Ioc_subset_Ioi_self))
      ⟨Set.Ioi a, Ioi_mem_nhds har₀, hg_ioi.aestronglyMeasurable⟩ hcont_at
  refine (hd_int.const_sub (∫ t in Set.Ici a, g t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds har₀] with r hr
  exact eq_sub_iff_add_eq'.mpr (integral_Ioc_add_Ici hr.le hg_int)

private lemma hasDerivAt_hankelCircle_radius {r₀ : ℝ} (hr₀ : 0 < r₀) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (1 - z) / (2 * π) *
        ∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ))
      (sin (π * z) / π * ((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z))) r₀ := by
  let Φ : ℝ → ℝ → ℂ := fun r θ ↦
    (r : ℂ) ^ (1 - z) * exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  let Φ' : ℝ → ℝ → ℂ := fun r θ ↦ ((1 - z) * (r : ℂ) ^ (-z) + (r : ℂ) ^ (1 - z) * exp (I * θ)) *
    exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  suffices HasDerivAt (fun r : ℝ ↦ (2 * (π : ℂ))⁻¹ * ∫ θ in -π..π, Φ r θ)
      (sin (π * z) / π * ((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z))) r₀ from
    this.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      dsimp only [Φ]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring)
  let s : Set ℝ := Set.Icc (r₀ / 2) (2 * r₀)
  have hs_nhds : s ∈ 𝓝 r₀ := Icc_mem_nhds (half_lt_self hr₀) (by linarith : r₀ < 2 * r₀)
  have hΦ_cont : ∀ r > 0, Continuous (Φ r) := fun _ _ ↦ by dsimp only [Φ]; fun_prop
  have hΦ'_cont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ‖Φ' p.1 p.2‖) (s ×ˢ uIcc (-π) π) := by
    have h_slit : ∀ p ∈ s ×ˢ uIcc (-π) π, (p.1 : ℂ) ∈ slitPlane := fun p hp ↦
      ofReal_mem_slitPlane.mpr ((half_pos hr₀).trans_le hp.1.1)
    have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (s ×ˢ uIcc (-π) π) :=
      (continuous_ofReal.comp continuous_fst).continuousOn
    exact ContinuousOn.norm ((((continuousOn_const.mul (hcp.cpow_const h_slit)).add
      ((hcp.cpow_const h_slit).mul (by fun_prop))).mul (by fun_prop)).mul (by fun_prop))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image hΦ'_cont_prod
  have hΦ_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (Φ r) (volume.restrict (Ι (-π) π)) := by
    filter_upwards [Ioi_mem_nhds hr₀] with r hr; exact (hΦ_cont r hr).aestronglyMeasurable
  have hΦ'_cont_r₀ : Continuous (Φ' r₀) := by dsimp only [Φ']; fun_prop
  let Ψ : ℝ → ℂ := fun θ ↦
    -I * (r₀ : ℂ) ^ (-z) * (exp ((r₀ : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ))
  have hdΨ : ∀ θ : ℝ, HasDerivAt Ψ (Φ' r₀ θ) θ := fun θ ↦ by
    have hd_e1 := ((((hasDerivAt_id (θ : ℂ)).const_mul I).comp_ofReal.congr_deriv
      (mul_one I)).cexp.const_mul (r₀ : ℂ)).cexp
    have hd_e2 := (((hasDerivAt_id (θ : ℂ)).const_mul (I * (1 - z))).comp_ofReal.congr_deriv
      (mul_one _)).cexp
    have hr₀_cpow : (r₀ : ℂ) ^ (-z) * (r₀ : ℂ) = (r₀ : ℂ) ^ (1 - z) := by
      nth_rw 2 [← cpow_one (r₀ : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hr₀.ne')]; congr 1; ring
    refine ((hd_e1.mul hd_e2).const_mul (-I * (r₀ : ℂ) ^ (-z))).congr_deriv ?_
    dsimp only [Φ', id_eq]; rw [← hr₀_cpow]
    linear_combination -((r₀ : ℂ) ^ (-z) * ((r₀ : ℂ) * exp (I * θ) + (1 - z)) *
      exp ((r₀ : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) * I_mul_I
  have hFTC : (∫ θ in -π..π, Φ' r₀ θ) = Ψ π - Ψ (-π) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hdΨ θ)
      (hΦ'_cont_r₀.intervalIntegrable (-π) π)
  have hexp_pi : exp (I * π) = -1 := by rw [mul_comm, exp_pi_mul_I]
  have hΨ_diff : (2 * (π : ℂ))⁻¹ * (Ψ π - Ψ (-π)) =
      sin (π * z) / π * ((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z)) := by
    dsimp only [Ψ]
    have hexp_neg_pi : exp (I * (-π : ℝ)) = -1 := by
      rw [ofReal_neg, mul_neg, exp_neg, hexp_pi, inv_neg, inv_one]
    have he1 : exp (I * (1 - z) * π) = -exp (-(I * (π * z))) := by
      rw [show I * (1 - z) * π = I * π + -(I * (π * z)) by ring, exp_add, hexp_pi, neg_one_mul]
    have he2 : exp (I * (1 - z) * (-π : ℝ)) = -exp (I * (π * z)) := by
      rw [ofReal_neg, show I * (1 - z) * -(π : ℂ) = -(I * π) + I * (π * z) by ring, exp_add,
        exp_neg, hexp_pi, inv_neg, inv_one, neg_one_mul]
    rw [hexp_pi, hexp_neg_pi, he1, he2, mul_neg_one, ← ofReal_neg, ← ofReal_exp,
      show -I * (r₀ : ℂ) ^ (-z) * ((Real.exp (-r₀) : ℂ) * -exp (-(I * (π * z)))) -
          -I * (r₀ : ℂ) ^ (-z) * ((Real.exp (-r₀) : ℂ) * -exp (I * (π * z))) =
        -I * (r₀ : ℂ) ^ (-z) * (Real.exp (-r₀) : ℂ) *
          (exp (I * (π * z)) - exp (-(I * (π * z)))) by ring, exp_I_mul_sub_exp_neg_I_mul]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; field_simp; rw [I_sq]; ring
  rw [← hΨ_diff, ← hFTC]
  refine HasDerivAt.const_mul (2 * (π : ℂ))⁻¹
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
      hs_nhds hΦ_meas ((hΦ_cont r₀ hr₀).intervalIntegrable (-π) π) hΦ'_cont_r₀.aestronglyMeasurable
      (Eventually.of_forall fun θ hθ r hr ↦ hB ⟨(r, θ), ⟨hr, uIoc_subset_uIcc hθ⟩, rfl⟩)
      intervalIntegrable_const ?_).2
  refine Eventually.of_forall fun θ _ r hr ↦ ?_
  have hd1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - z)) ((1 - z) * (r : ℂ) ^ (-z)) r := by
    have ht := (hasDerivAt_id (r : ℂ)).cpow_const (c := 1 - z)
      (ofReal_mem_slitPlane.mpr ((half_pos hr₀).trans_le hr.1))
    rw [show (1 - z) - 1 = -z by ring, mul_one] at ht; exact ht.comp_ofReal
  have hd2 : HasDerivAt (fun u : ℝ ↦ exp ((u : ℂ) * exp (I * θ)))
      (exp ((r : ℂ) * exp (I * θ)) * exp (I * θ)) r := by
    simpa [one_mul] using (((hasDerivAt_id (r : ℂ)).mul_const (exp (I * θ))).cexp).comp_ofReal
  exact ((hd1.mul hd2).mul_const _).congr_deriv (by dsimp only [Φ']; ring)

/-- The improper Hankel contour integral $I_{\mathcal{H}}(r; z)$ is independent of $r > 0$. -/
theorem hankelIntegral_eq_of_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (z : ℂ) :
    hankelIntegral r₁ z = hankelIntegral r₂ z := by
  have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u : ℝ ↦ hankelIntegral u z) 0 r := fun r hr ↦ by
    have hd_sum := ((hasDerivAt_hankelRayIntegral_radius hr z).const_mul (sin (π * z) / π)).add
      (hasDerivAt_hankelCircle_radius hr z)
    rw [mul_neg, neg_add_cancel] at hd_sum
    exact hd_sum.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with u hu; exact hankelIntegral_eq_sin_add_circle hu z)
  refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ioi (0 : ℝ))
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr ↦ ?_) hr₁ hr₂
  rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hr) (hd r hr).differentiableAt,
    (hd r hr).hasFDerivAt.fderiv]; ext; simp

/-! ### Hankel's contour formula for the reciprocal Gamma function -/

private lemma norm_circle_factor_le {r B : ℝ} (hr : 0 < r) (z : ℂ) {f : ℝ → ℂ}
    (hf : ∀ θ ∈ Ι (-π) π, ‖f θ‖ ≤ B) :
    ‖(r : ℂ) ^ (1 - z) / (2 * π) * ∫ θ in -π..π, f θ‖ ≤ r ^ (1 - z).re * B := by
  have hint : ‖∫ θ in -π..π, f θ‖ ≤ B * (2 * π) :=
    (intervalIntegral.norm_integral_le_of_norm_le_const hf).trans_eq
      (by rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ π - -π)]; ring)
  rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hr, norm_mul, norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp)

private lemma sin_pi_div_pi_mul_Gamma_one_sub_eq_inv_Gamma {z : ℂ} (hz : z.re < 1) :
    sin (π * z) / π * Gamma (1 - z) = (Gamma z)⁻¹ := by
  by_cases hneg : ∃ n : ℕ, z = -(n : ℂ)
  · rcases hneg with ⟨n, rfl⟩
    rw [Gamma_neg_nat_eq_zero, inv_zero, mul_neg, sin_neg, mul_comm (π : ℂ), sin_nat_mul_pi,
      neg_zero, zero_div, zero_mul]
  · push Not at hneg
    have hGamma_ne : Gamma z ≠ 0 := Gamma_ne_zero hneg
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin_ne : sin (π * z) ≠ 0 := fun hsin ↦ by
      rcases (mul_comm (π : ℂ) z ▸ hsin : sin (z * π) = 0) |> sin_eq_zero_iff.mp with ⟨k, hk⟩
      have hzk : z = (k : ℂ) := mul_right_cancel₀ hpi hk
      have hk_int : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by simpa [hzk] using hz)
      exact hneg (-k).toNat (by rw [hzk]; exact_mod_cast (show -((-k).toNat : ℤ) = k by omega).symm)
    rw [show sin (π * z) / π * Gamma (1 - z) =
        (Gamma z * Gamma (1 - z) * sin (π * z)) / (π * Gamma z) by field_simp,
      (eq_div_iff hsin_ne).mp (Gamma_mul_Gamma_one_sub z)]; field_simp

private lemma hankelIntegral_eq_inv_Gamma_of_re_lt_one {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z.re < 1) : hankelIntegral r z = (Gamma z)⁻¹ := by
  have h1z : 0 < (1 - z).re := by rw [sub_re, one_re]; linarith
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)
  have hg_eq : g = fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ ((1 - z) - 1) := by
    ext t; dsimp only [g]; rw [show (1 - z) - 1 = -z by ring]
  have hg_int : IntegrableOn g (Set.Ioi 0) := hg_eq ▸ GammaIntegral_convergent h1z
  have hray_lim : Tendsto (fun ε : ℝ ↦ ∫ t in Set.Ici ε, g t) (𝓝[>] 0) (𝓝 (Gamma (1 - z))) := by
    rw [Gamma_eq_integral h1z, GammaIntegral, ← hg_eq]
    have h_ind : (fun ε : ℝ ↦ ∫ t in Set.Ici ε, g t) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), (Set.Ici ε).indicator g t := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hε)]
    refine Tendsto.congr' h_ind.symm
      (tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self g t)
        hg_int.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with ε hε
    exact (indicator_of_mem hε.le g).symm
  have hcirc_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ (1 - z) / (2 * π) *
      ∫ θ in -π..π, exp ((ε : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) (𝓝[>] 0) (𝓝 0) := by
    have hrpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (1 - z).re) (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot h1z)).congr'
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hε, mul_comm])
    refine squeeze_zero_norm' ?_ (by simpa using hrpow_lim.mul_const (Real.exp (1 + ‖1 - z‖ * π)))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact norm_circle_factor_le hε.1 z fun θ hθ ↦ (norm_exp_mul_exp_I_le hθ (1 - z)).trans
      (Real.exp_le_exp.mpr (by rw [abs_of_pos hε.1]; linarith [hε.2]))
  have h_comb := (hray_lim.const_mul (sin (π * z) / π)).add hcirc_lim
  rw [add_zero] at h_comb
  rw [tendsto_nhds_unique
    ((tendsto_const_nhds (x := hankelIntegral r z)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact hankelIntegral_eq_of_pos hr hε z))
    (h_comb.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hankelIntegral_eq_sin_add_circle hε z).symm))]
  exact sin_pi_div_pi_mul_Gamma_one_sub_eq_inv_Gamma hz

/-- Hankel's formula: for $r > 0$ and $z \in \mathbb{C}$, `hankelIntegral r z = (Gamma z)⁻¹`. -/
theorem hankelIntegral_eq_inv_Gamma {r : ℝ} (hr : 0 < r) (z : ℂ) :
    hankelIntegral r z = (Gamma z)⁻¹ := by
  refine ((differentiable_hankelIntegral hr).differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (mem_univ (0 : ℂ)) ?_ (mem_univ z)
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
    (by simp : (0 : ℂ).re < 1)] with w hw
  exact hankelIntegral_eq_inv_Gamma_of_re_lt_one hr hw

/-- At $z = 0$, the Hankel contour integral vanishes for every loop radius $r > 0$. -/
theorem hankelIntegral_zero_right {r : ℝ} (hr : 0 < r) : hankelIntegral r 0 = 0 := by
  rw [hankelIntegral_eq_inv_Gamma hr, Gamma_zero, inv_zero]

/-- At $z = 1$, the Hankel contour integral evaluates to $1$ for every loop radius $r > 0$. -/
theorem hankelIntegral_one_right {r : ℝ} (hr : 0 < r) : hankelIntegral r 1 = 1 := by
  rw [hankelIntegral_eq_inv_Gamma hr, Gamma_one, inv_one]

/-- At nonpositive integers $z = -n$, the Hankel contour integral vanishes for all $r > 0$. -/
theorem hankelIntegral_neg_nat {r : ℝ} (hr : 0 < r) (n : ℕ) : hankelIntegral r (-n) = 0 := by
  rw [hankelIntegral_eq_inv_Gamma hr, Gamma_neg_nat_eq_zero, inv_zero]

/-- At $z = 1 / 2$, the Hankel contour integral evaluates to $1 / \sqrt{\pi}$ for all $r > 0$. -/
theorem hankelIntegral_one_half {r : ℝ} (hr : 0 < r) :
    hankelIntegral r (1 / 2) = (Real.sqrt π : ℂ)⁻¹ := by
  rw [hankelIntegral_eq_inv_Gamma hr, Gamma_one_half_eq, Real.sqrt_eq_rpow,
    ofReal_cpow Real.pi_pos.le]; push_cast; rfl

/-! ### Quantitative exponential remainder for the truncated Hankel integral -/

private lemma norm_sin_le_exp_norm (w : ℂ) : ‖sin w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  have h1 : ‖exp (-w * I)‖ ≤ Real.exp ‖w‖ :=
    norm_exp (-w * I) ▸ Real.exp_le_exp.mpr ((re_le_norm _).trans (by simp))
  have h2 : ‖exp (w * I)‖ ≤ Real.exp ‖w‖ :=
    norm_exp (w * I) ▸ Real.exp_le_exp.mpr ((re_le_norm _).trans (by simp))
  linarith [norm_sub_le (exp (-w * I)) (exp (w * I))]

/-- Quantitative remainder: for $B \ge 0$, there exists $C > 0$ such that for $|z| \le B$ and
$0 < r \le M$ with $M \ge 1$, $|\Gamma(z)^{-1} - I_{\mathcal{H}}(r, M; z)| \le C e^{-M / 2}$. -/
theorem exists_norm_inv_Gamma_sub_hankelTruncIntegral_le (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ z : ℂ, ‖z‖ ≤ B → ∀ r M : ℝ, 0 < r → r ≤ M → 1 ≤ M →
      ‖(Gamma z)⁻¹ - hankelTruncIntegral r M z‖ ≤ C * Real.exp (-M / 2) := by
  have hB1 : 0 < B + 1 := by linarith
  let C : ℝ := Real.exp (π * B) / π * ((2 : ℝ) ^ (B + 1) * Real.Gamma (B + 1))
  have hG : 0 < Real.Gamma (B + 1) := Real.Gamma_pos_of_pos hB1
  refine ⟨C, by dsimp only [C]; positivity, fun z hz r M hr hrM hM1 ↦ ?_⟩
  have hdiff_eq : (Gamma z)⁻¹ - hankelTruncIntegral r M z =
      sin (π * z) / π * ∫ t in Set.Ici M, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z) := by
    rw [← hankelIntegral_eq_inv_Gamma hr z, hankelIntegral_eq_sin_add_circle hr z,
      hankelTruncIntegral_eq_sin_add_circle hr hrM z]
    linear_combination sin (π * z) / π * sub_eq_of_eq_add'
      (integral_Ioc_add_Ici hrM (integrableOn_exp_neg_mul_cpow_Ici hr z)).symm
  rw [hdiff_eq, norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
  have hsin_le : ‖sin (π * z)‖ ≤ Real.exp (π * B) :=
    (norm_sin_le_exp_norm (π * z)).trans (Real.exp_le_exp.mpr (by
      rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left hz Real.pi_pos.le))
  have hdom_int : IntegrableOn (fun t : ℝ ↦ t ^ B * Real.exp (-(1 / 2 * t))) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := B) (b := 1 / 2)
      (by linarith : -1 < B) zero_lt_one one_half_pos
  have htail_le : ‖∫ t in Set.Ici M, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)‖ ≤
      Real.exp (-M / 2) * ((2 : ℝ) ^ (B + 1) * Real.Gamma (B + 1)) := by
    refine (norm_integral_le_of_norm_le ((hdom_int.mono_set
      (Ici_subset_Ioi.mpr (zero_lt_one.trans_le hM1))).const_mul (Real.exp (-M / 2))) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht1 : 1 ≤ t := hM1.trans ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-t)).le,
        norm_cpow_eq_rpow_re_of_pos ht_pos, neg_re]
      have hexp_le : Real.exp (-t) ≤ Real.exp (-M / 2) * Real.exp (-(1 / 2 * t)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [mem_Ici.mp ht])
      have hrpow_le : t ^ (-z.re) ≤ t ^ B :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [abs_re_le_norm z, neg_le_abs z.re])
      exact (mul_le_mul hexp_le hrpow_le (Real.rpow_nonneg ht_pos.le _) (by positivity)).trans_eq
        (by ring)
    · rw [integral_const_mul, show (2 : ℝ) ^ (B + 1) * Real.Gamma (B + 1) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ B * Real.exp (-(1 / 2 * t)) from Eq.symm (by
          simpa [add_sub_cancel_right, show (1 : ℝ) / (1 / 2) = 2 by norm_num] using
            Real.integral_rpow_mul_exp_neg_mul_Ioi hB1 one_half_pos)]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom_int ?_
        (Eventually.of_forall fun t (ht : t ∈ Set.Ici M) ↦ (zero_lt_one.trans_le hM1).trans_le ht))
        (Real.exp_pos _).le
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.le B) (Real.exp_pos _).le
  exact (mul_le_mul (div_le_div_of_nonneg_right hsin_le Real.pi_pos.le) htail_le
    (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [C]; ring)

/-! ### Selberg–Delange singularity expansion along a truncated Hankel loop -/

/-- Shifted truncated Hankel integral $\mathcal{J}_\rho(H, z; x)$ with $r_x = (\log x)^{-1}$. -/
noncomputable def hankelSingularityIntegral (ρ : ℝ) (H : ℂ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  let r_x : ℝ := (Real.log x)⁻¹
  sin (π * z) / π * (∫ u in r_x..ρ, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))) +
    (r_x : ℂ) ^ (1 - z) / (2 * π) * (∫ θ in -π..π,
      H (1 + (r_x : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r_x : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ))

/-- Explicit formula for `Complex.hankelSingularityIntegral`. -/
lemma hankelSingularityIntegral_def (ρ : ℝ) (H : ℂ → ℂ) (z : ℂ) (x : ℝ) :
    hankelSingularityIntegral ρ H z x = sin (π * z) / π *
        (∫ u in (Real.log x)⁻¹..ρ, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))) +
      (((Real.log x)⁻¹ : ℝ) : ℂ) ^ (1 - z) / (2 * π) * (∫ θ in -π..π,
        H (1 + (((Real.log x)⁻¹ : ℝ) : ℂ) * exp (I * θ)) *
          (x : ℂ) ^ ((((Real.log x)⁻¹ : ℝ) : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) := by rfl

/-- For the zero function $H = 0$, `Complex.hankelSingularityIntegral` vanishes identically. -/
@[simp, grind =] lemma hankelSingularityIntegral_zero (ρ : ℝ) (z : ℂ) (x : ℝ) :
    hankelSingularityIntegral ρ 0 z x = 0 := by simp [hankelSingularityIntegral_def]

private lemma ofReal_inv_cpow_of_pos {L : ℝ} (hL : 0 < L) (w : ℂ) :
    (((L⁻¹ : ℝ) : ℂ)) ^ w = (L : ℂ) ^ (-w) := by
  have hLi : 0 < L⁻¹ := inv_pos.mpr hL
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hLi.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hL.ne'), ← ofReal_log hLi.le, ← ofReal_log hL.le,
    Real.log_inv, ofReal_neg]; congr 1; ring

private lemma ofReal_cpow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = exp ((Real.log x : ℂ) * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]

private lemma sin_pi_mul_sub_nat (z : ℂ) (k : ℕ) :
    sin (π * (z - k)) = (-1 : ℂ) ^ k * sin (π * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (π : ℂ) * (z - (k + 1 : ℕ)) = π * (z - k) + -(π : ℂ) by push_cast; ring,
      sin_add, cos_neg, sin_neg, cos_pi, sin_pi, ih, pow_succ]; ring

private lemma log_bounds_of_exp_div_lt {ρ x : ℝ} (hρ : 0 < ρ) (hx : Real.exp (1 / ρ) < x) :
    0 < x ∧ 0 < Real.log x ∧ (Real.log x)⁻¹ ≤ ρ ∧ 1 ≤ ρ * Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hL_gt : 1 / ρ < Real.log x := by
    rwa [← Real.log_exp (1 / ρ), Real.log_lt_log_iff (Real.exp_pos _) hx0]
  have hL_pos : 0 < Real.log x := (one_div_pos.mpr hρ).trans hL_gt
  refine ⟨hx0, hL_pos, ?_, by linarith [(div_lt_iff₀' hρ).mp hL_gt]⟩
  rw [inv_le_comm₀ hL_pos hρ]; exact one_div ρ ▸ hL_gt.le

/-- Monomial rescaling for `hankelSingularityIntegral` ($\rho > 0$, $x > e^{1 / \rho}$):
integrating $(s - 1)^k$ gives $(\log x)^{z - 1 - k} I_{\mathcal{H}}(1, \rho \log x; z - k)$. -/
theorem hankelSingularityIntegral_sub_one_pow {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (z : ℂ) {x : ℝ}
    (hx : Real.exp (1 / ρ) < x) :
    hankelSingularityIntegral ρ (fun s ↦ (s - 1) ^ k) z x =
      (Real.log x : ℂ) ^ (z - 1 - k) * hankelTruncIntegral 1 (ρ * Real.log x) (z - k) := by
  obtain ⟨hx0, hL_pos, hrx_le, h1ρL⟩ := log_bounds_of_exp_div_lt hρ hx
  rw [hankelSingularityIntegral_def, hankelTruncIntegral_eq_sin_add_circle zero_lt_one h1ρL (z - k),
    mul_add]
  set L : ℝ := Real.log x with hL_def
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hLc_ne : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL_ne
  congr 1
  · have h_sub := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(z - k))) hL_ne (a := L⁻¹) (b := ρ)
    rw [mul_inv_cancel₀ hL_ne, mul_comm L ρ, real_smul] at h_sub
    have hL_comb : (L : ℂ) ^ (z - k) * (((L⁻¹ : ℝ) : ℂ)) = (L : ℂ) ^ (z - 1 - k) := by
      rw [ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ hLc_ne]; congr 1; ring
    have h_rhs : (L : ℂ) ^ (z - 1 - k) * (sin (π * (z - k)) / π *
        ∫ t in (1 : ℝ)..(ρ * L), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(z - k))) =
        sin (π * z) / π * (((-1 : ℂ) ^ k * (L : ℂ) ^ (z - k)) *
          ∫ u in L⁻¹..ρ, (Real.exp (-(L * u)) : ℂ) * ((L * u : ℝ) : ℂ) ^ (-(z - k))) := by
      rw [← hL_comb, sin_pi_mul_sub_nat]
      linear_combination -((-1 : ℂ) ^ k * sin (π * z) / π * (L : ℂ) ^ (z - k)) * h_sub
    rw [h_rhs, ← intervalIntegral.integral_const_mul ((-1 : ℂ) ^ k * (L : ℂ) ^ (z - k))]; congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hrx_le] at hu
    have hu_pos : 0 < u := (inv_pos.mpr hL_pos).trans_le hu.1
    have hpow_u : ((1 - (u : ℂ)) - 1) ^ k * (u : ℂ) ^ (-z) =
        (-1 : ℂ) ^ k * (u : ℂ) ^ (-(z - k)) := by
      rw [show (1 - (u : ℂ)) - 1 = (-1 : ℂ) * (u : ℂ) by ring, mul_pow, mul_assoc,
        ← cpow_natCast (u : ℂ) k, ← cpow_add _ _ (ofReal_ne_zero.mpr hu_pos.ne')]; congr 2; ring
    have hx_u : (x : ℂ) ^ (-(u : ℂ)) = (Real.exp (-(L * u)) : ℂ) := by
      rw [ofReal_cpow_eq_exp_mul_log hx0, ← hL_def, ofReal_exp, ofReal_neg, ofReal_mul]; ring_nf
    have hL_cancel : (L : ℂ) ^ (z - k) * (L : ℂ) ^ (-(z - k)) = 1 := by
      rw [← cpow_add _ _ hLc_ne, add_neg_cancel, cpow_zero]
    rw [hpow_u, hx_u, ofReal_mul, ofReal_mul_cpow hL_pos.le]
    linear_combination (-1 : ℂ) ^ k * (u : ℂ) ^ (-(z - k)) * (Real.exp (-(L * u)) : ℂ) *
      hL_cancel.symm
  · have hL_pow : (((L⁻¹ : ℝ) : ℂ)) ^ (1 - z) * (((L⁻¹ : ℝ) : ℂ)) ^ k = (L : ℂ) ^ (z - 1 - k) := by
      rw [← cpow_natCast (((L⁻¹ : ℝ) : ℂ)) k, ofReal_inv_cpow_of_pos hL_pos,
        ofReal_inv_cpow_of_pos hL_pos, ← cpow_add _ _ hLc_ne]; congr 1; ring
    rw [ofReal_one, one_cpow, ← hL_pow, show (((L⁻¹ : ℝ) : ℂ)) ^ (1 - z) * (((L⁻¹ : ℝ) : ℂ)) ^ k *
        (1 / (2 * (π : ℂ)) * ∫ θ in -π..π, exp (1 * exp (I * θ)) * exp (I * (1 - (z - k)) * θ)) =
      (((L⁻¹ : ℝ) : ℂ)) ^ (1 - z) / (2 * π) * ((((L⁻¹ : ℝ) : ℂ)) ^ k *
        ∫ θ in -π..π, exp (1 * exp (I * θ)) * exp (I * (1 - (z - k)) * θ)) by ring,
      ← intervalIntegral.integral_const_mul ((((L⁻¹ : ℝ) : ℂ)) ^ k)]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hx_θ : (x : ℂ) ^ ((((L⁻¹ : ℝ) : ℂ)) * exp (I * θ)) = exp (1 * exp (I * θ)) := by
      rw [ofReal_cpow_eq_exp_mul_log hx0, ← hL_def, ← mul_assoc, ← ofReal_mul,
        mul_inv_cancel₀ hL_ne, ofReal_one]
    have hexp_k : exp (I * θ) ^ k * exp (I * (1 - z) * θ) = exp (I * (1 - (z - k)) * θ) := by
      rw [← exp_natCast_mul, ← exp_add]; congr 1; ring
    rw [add_sub_cancel_left, mul_pow, hx_θ]
    linear_combination ((((L⁻¹ : ℝ) : ℂ)) ^ k * exp (1 * exp (I * θ))) * hexp_k

private lemma exists_taylor_remainder_closedBall {ρ : ℝ} (hρ : 0 < ρ) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 1 ρ)) (N : ℕ) :
    ∃ R : ℂ → ℂ, ContinuousOn R (Metric.closedBall 1 ρ) ∧
      (∀ s : ℂ, H s =
        (∑ k ∈ Finset.range (N + 1), iteratedDeriv k H 1 / k.factorial * (s - 1) ^ k) + R s) ∧
      ∃ M₀ ≥ 0, ∀ s ∈ Metric.closedBall (1 : ℂ) ρ, ‖R s‖ ≤ M₀ * ‖s - 1‖ ^ (N + 1) := by
  let g : ℂ → ℂ := fun w ↦ H (1 + w)
  have hg0 : AnalyticAt ℂ g 0 :=
    (hH (1 + 0) (by simpa using Metric.mem_closedBall_self (x := (1 : ℂ)) hρ.le)).comp (by fun_prop)
  obtain ⟨F, hF0, hF_eq⟩ := hg0.exists_eq_sum_add_pow_mul (N + 1)
  let P : ℂ → ℂ := fun s ↦ ∑ k ∈ Finset.range (N + 1), iteratedDeriv k H 1 / k.factorial * (s - 1)^k
  let R : ℂ → ℂ := fun s ↦ (s - 1) ^ (N + 1) * F (s - 1)
  have hH_decomp : ∀ s : ℂ, H s = P s + R s := fun s ↦ by
    have h := hF_eq (s - 1); dsimp only [g] at h; rw [add_sub_cancel] at h; rw [h]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show iteratedDeriv k g 0 = iteratedDeriv k H 1 by
      simpa [g] using congr_fun (iteratedDeriv_comp_const_add k H 1) 0, smul_eq_mul]; ring
  have hR_eq_sub : R = fun s ↦ H s - P s := funext fun s ↦ by rw [hH_decomp s, add_sub_cancel_left]
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  have hF_cont : ContinuousOn F (Metric.closedBall 0 ρ) := fun w hw ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hw0 : w = 0
    · exact hw0 ▸ hF0.continuousAt
    · have hw1 : (1 : ℂ) + w ∈ Metric.closedBall 1 ρ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hR_at : ContinuousAt (fun u : ℂ ↦ R (1 + u)) w := hR_eq_sub ▸
        ((hH (1 + w) hw1).continuousAt.sub (hP_cont.continuousAt (x := 1 + w))).comp
          (continuous_const.add continuous_id).continuousAt
      refine (hR_at.div (continuousAt_id.pow (N + 1)) (pow_ne_zero (N + 1) hw0)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
      dsimp only [Pi.div_apply, Pi.pow_apply, id_eq, R]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero (N + 1) hu)]
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) ρ).bddAbove_image hF_cont.norm
  refine ⟨R, hR_eq_sub ▸ hH.continuousOn.sub hP_cont.continuousOn, hH_decomp, max 0 B₀,
    le_max_left 0 B₀, fun s hs ↦ ?_⟩
  have hFs := (hB₀ ⟨s - 1, by simpa [Metric.mem_closedBall, dist_eq_norm] using hs, rfl⟩).trans
    (le_max_right 0 B₀)
  dsimp only [R]; rw [norm_mul, norm_pow]; nlinarith [pow_nonneg (norm_nonneg (s - 1)) (N + 1)]

private lemma intervalIntegrable_singularity {ρ x : ℝ} (hρ : 0 < ρ) (hx : Real.exp (1 / ρ) < x)
    {H : ℂ → ℂ} (hH : ContinuousOn H (Metric.closedBall 1 ρ)) (z : ℂ) :
    IntervalIntegrable (fun u : ℝ ↦ H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))
        volume (Real.log x)⁻¹ ρ ∧
      IntervalIntegrable (fun θ : ℝ ↦ H (1 + (((Real.log x)⁻¹ : ℝ) : ℂ) * exp (I * θ)) *
        (x : ℂ) ^ ((((Real.log x)⁻¹ : ℝ) : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ))
        volume (-π) π := by
  obtain ⟨hx0, hL_pos, hrx_le, -⟩ := log_bounds_of_exp_div_lt hρ hx
  have hrx_pos : 0 < (Real.log x)⁻¹ := inv_pos.mpr hL_pos
  refine ⟨ContinuousOn.intervalIntegrable ?_, ?_⟩
  · rw [uIcc_of_le hrx_le]
    have hmap : Set.MapsTo (fun u : ℝ ↦ (1 : ℂ) - u) (Set.Icc (Real.log x)⁻¹ ρ)
        (Metric.closedBall 1 ρ) := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_real,
        Real.norm_eq_abs, abs_of_pos (hrx_pos.trans_le hu.1)]; exact hu.2
    exact ((hH.comp (by fun_prop) hmap).mul (continuous_ofReal.continuousOn.cpow_const fun _ hu ↦
      ofReal_mem_slitPlane.mpr (hrx_pos.trans_le hu.1))).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx0.ne'))).continuousOn
  · have hmap : Set.MapsTo (fun θ : ℝ ↦ (1 : ℂ) + (((Real.log x)⁻¹ : ℝ) : ℂ) * exp (I * θ))
        (uIcc (-π) π) (Metric.closedBall 1 ρ) := fun _ _ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_of_nonneg hrx_pos.le, mul_comm I, norm_exp_ofReal_mul_I, mul_one]; exact hrx_le
    exact (((hH.comp (by fun_prop) hmap).mul (Continuous.const_cpow (by fun_prop)
      (Or.inl (ofReal_ne_zero.mpr hx0.ne'))).continuousOn).mul (by fun_prop)).intervalIntegrable

private lemma hankelSingularityIntegral_add {ρ : ℝ} (hρ : 0 < ρ) {H₁ H₂ : ℂ → ℂ}
    (h₁ : ContinuousOn H₁ (Metric.closedBall 1 ρ)) (h₂ : ContinuousOn H₂ (Metric.closedBall 1 ρ))
    (z : ℂ) {x : ℝ} (hx : Real.exp (1 / ρ) < x) :
    hankelSingularityIntegral ρ (fun s ↦ H₁ s + H₂ s) z x =
      hankelSingularityIntegral ρ H₁ z x + hankelSingularityIntegral ρ H₂ z x := by
  rw [hankelSingularityIntegral_def, hankelSingularityIntegral_def, hankelSingularityIntegral_def]
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_singularity hρ hx h₁ z).1
      (intervalIntegrable_singularity hρ hx h₂ z).1,
    intervalIntegral.integral_add (intervalIntegrable_singularity hρ hx h₁ z).2
      (intervalIntegrable_singularity hρ hx h₂ z).2]; ring

private lemma hankelSingularityIntegral_sum_add {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (a : ℕ → ℂ)
    {R : ℂ → ℂ} (hR : ContinuousOn R (Metric.closedBall 1 ρ)) (z : ℂ) {x : ℝ}
    (hx : Real.exp (1 / ρ) < x) :
    hankelSingularityIntegral ρ (fun s ↦ (∑ k ∈ Finset.range n, a k * (s - 1) ^ k) + R s) z x =
      (∑ k ∈ Finset.range n, a k * hankelSingularityIntegral ρ (fun s ↦ (s - 1) ^ k) z x) +
        hankelSingularityIntegral ρ R z x := by
  rw [hankelSingularityIntegral_add hρ (by fun_prop) hR z hx]; congr 1
  induction n with
  | zero => simp_rw [Finset.sum_range_zero]; exact hankelSingularityIntegral_zero ρ z x
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [hankelSingularityIntegral_add hρ (by fun_prop) (by fun_prop) z hx, ih]; congr 1
    rw [hankelSingularityIntegral_def, hankelSingularityIntegral_def]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma norm_hankelSingularityIntegral_remainder_le {ρ M₀ : ℝ} {N : ℕ} (hρ : 0 < ρ)
    (hM₀ : 0 ≤ M₀) {R : ℂ → ℂ}
    (hR_bound : ∀ s ∈ Metric.closedBall (1 : ℂ) ρ, ‖R s‖ ≤ M₀ * ‖s - 1‖ ^ (N + 1))
    (z : ℂ) {x : ℝ} (hx : max 2 (Real.exp (2 / ρ)) ≤ x) :
    ‖hankelSingularityIntegral ρ R z x‖ ≤
      M₀ * (‖sin (π * z)‖ / π *
          (∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ ((N : ℝ) + 1 - z.re)) +
        Real.exp (1 + ‖1 - z‖ * π)) * (Real.log x) ^ (z.re - N - 2) := by
  have hx_gt : Real.exp (1 / ρ) < x := (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right one_lt_two hρ)).trans_le ((le_max_right _ _).trans hx)
  obtain ⟨hx0, hL_pos, hrx_le, h1ρL⟩ := log_bounds_of_exp_div_lt hρ hx_gt
  set L : ℝ := Real.log x with hL_def
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hrx_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
  set s_exp : ℝ := (N : ℝ) + 1 - z.re
  rw [hankelSingularityIntegral_def]
  refine (norm_add_le _ _).trans ((add_le_add
    (b := M₀ * (‖sin (π * z)‖ / π * ∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ s_exp) *
      L ^ (z.re - N - 2))
    (d := M₀ * Real.exp (1 + ‖1 - z‖ * π) * L ^ (z.re - N - 2)) ?_ ?_).trans_eq (by ring))
  · rw [norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le,
      show M₀ * (‖sin (π * z)‖ / π * ∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ s_exp) *
          L ^ (z.re - N - 2) = ‖sin (π * z)‖ / π *
          (M₀ * (∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ s_exp) * L ^ (z.re - N - 2)) by ring]
    refine mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le hrx_le
      (g := fun u ↦ M₀ * (Real.exp (-(L * u)) * u ^ s_exp))
      (Eventually.of_forall fun u hu ↦ ?_) ?_).trans ?_)
      (div_nonneg (norm_nonneg _) Real.pi_pos.le)
    · have hu_pos : 0 < u := hrx_pos.trans hu.1
      have hRu : ‖R (1 - u)‖ ≤ M₀ * u ^ (N + 1) := by
        simpa [sub_sub_cancel_left, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hu_pos] using
          hR_bound (1 - u) (by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
            norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]; exact hu.2)
      have hxu : ‖(x : ℂ) ^ (-(u : ℂ))‖ = Real.exp (-(L * u)) := by
        rw [ofReal_cpow_eq_exp_mul_log hx0, ← hL_def, norm_exp,
          show (L : ℂ) * -(u : ℂ) = ↑(-(L * u)) by push_cast; ring, ofReal_re]
      have hu_pow : (u ^ (N + 1) : ℝ) * u ^ (-z.re) = u ^ s_exp := by
        rw [← Real.rpow_natCast u (N + 1), ← Real.rpow_add hu_pos]; dsimp only [s_exp]
        push_cast; ring_nf
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu_pos, neg_re, hxu]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRu (Real.rpow_nonneg hu_pos.le _))
        (Real.exp_pos _).le).trans_eq (by rw [← hu_pow]; ring)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrx_le]
      exact (ContinuousOn.integrableOn_Icc (continuousOn_const.mul
        ((Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_id.rpow_const fun _ hu ↦ Or.inl (hrx_pos.trans_le hu.1).ne')))).mono_set
        Ioc_subset_Icc_self
    · rw [intervalIntegral.integral_const_mul]
      have h_sub := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ Real.exp (-t) * t ^ s_exp) hL_ne (a := L⁻¹) (b := ρ)
      rw [mul_inv_cancel₀ hL_ne, mul_comm L ρ, smul_eq_mul] at h_sub
      have h_eq : (∫ u in L⁻¹..ρ, Real.exp (-(L * u)) * u ^ s_exp) =
          L ^ (z.re - N - 2) * ∫ t in (1 : ℝ)..(ρ * L), Real.exp (-t) * t ^ s_exp := by
        trans L ^ (-s_exp) * ∫ u in L⁻¹..ρ, Real.exp (-(L * u)) * (L * u) ^ s_exp
        · rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le hrx_le] at hu
          have hL0 : L ^ (-s_exp) * L ^ s_exp = 1 := by
            rw [← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero]
          rw [Real.mul_rpow hL_pos.le (hrx_pos.trans_le hu.1).le]
          linear_combination -(Real.exp (-(L * u)) * u ^ s_exp) * hL0
        · rw [h_sub, ← mul_assoc]; congr 1
          rw [← Real.rpow_neg_one L, ← Real.rpow_add hL_pos]; dsimp only [s_exp]; congr 1; ring
      have h_le_tail : (∫ t in (1 : ℝ)..(ρ * L), Real.exp (-t) * t ^ s_exp) ≤
          ∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ s_exp := by
        rw [intervalIntegral.integral_of_le h1ρL]
        refine setIntegral_mono_set (integrableOn_exp_neg_mul_rpow_Ici zero_lt_one s_exp) ?_
          (Eventually.of_forall fun _ (ht : _ ∈ Set.Ioc 1 (ρ * L)) ↦ ht.1.le)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_le_one.trans ht) _)
      rw [h_eq]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h_le_tail (Real.rpow_nonneg hL_pos.le _)) hM₀).trans_eq (by ring)
  · refine (norm_circle_factor_le hrx_pos z (B := M₀ * (L⁻¹) ^ (N + 1) * Real.exp (1 + ‖1 - z‖ * π))
      fun θ hθ ↦ ?_).trans_eq ?_
    · have hnorm_sub : ‖(1 : ℂ) + (((L⁻¹ : ℝ) : ℂ)) * exp (I * θ) - 1‖ = L⁻¹ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hrx_pos.le,
          mul_comm I, norm_exp_ofReal_mul_I, mul_one]
      have hRθ : ‖R (1 + (((L⁻¹ : ℝ) : ℂ)) * exp (I * θ))‖ ≤ M₀ * (L⁻¹) ^ (N + 1) :=
        (hR_bound _ (by rw [Metric.mem_closedBall, dist_eq_norm, hnorm_sub]; exact hrx_le)).trans_eq
          (by rw [hnorm_sub])
      have hxθ :
          (x : ℂ) ^ ((((L⁻¹ : ℝ) : ℂ)) * exp (I * θ)) = exp (((1 : ℝ) : ℂ) * exp (I * θ)) := by
        rw [ofReal_cpow_eq_exp_mul_log hx0, ← hL_def, ← mul_assoc, ← ofReal_mul,
          mul_inv_cancel₀ hL_ne]
      have hexpθ : ‖exp (((1 : ℝ) : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)‖ ≤
          Real.exp (1 + ‖1 - z‖ * π) := by
        simpa only [abs_one] using norm_exp_mul_exp_I_le (r := 1) hθ (1 - z)
      rw [mul_assoc, norm_mul, hxθ]
      exact (mul_le_mul hRθ hexpθ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · have hL_rpow : (L⁻¹) ^ (1 - z).re * (L⁻¹) ^ (N + 1) = L ^ (z.re - N - 2) := by
        rw [sub_re, one_re, Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le, inv_pow,
          ← Real.rpow_natCast L (N + 1), ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
        congr 1; push_cast; ring
      linear_combination M₀ * Real.exp (1 + ‖1 - z‖ * π) * hL_rpow

/-- Selberg–Delange singularity expansion: if $\rho > 0$ and $H$ is analytic on a neighborhood of
$\overline{B}(1, \rho)$, then for $z \in \mathbb{C}$ and $N \in \mathbb{N}$ there exists $C > 0$
such that for all $x \ge \max(2, e^{2 / \rho})$, $\mathcal{J}_\rho(H, z; x)$ is approximated by
$(\log x)^{z - 1} \sum_{k=0}^N \frac{H^{(k)}(1)}{k!\,\Gamma(z - k)} (\log x)^{-k}$ within
$C (\log x)^{\mathrm{Re}(z) - N - 2}$. -/
theorem exists_norm_hankelSingularityIntegral_sub_sum_le {ρ : ℝ} (hρ : 0 < ρ) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 1 ρ)) (z : ℂ) (N : ℕ) :
    ∃ C > 0, ∀ x : ℝ, max 2 (Real.exp (2 / ρ)) ≤ x →
      ‖hankelSingularityIntegral ρ H z x - (Real.log x : ℂ) ^ (z - 1) *
          ∑ k ∈ Finset.range (N + 1),
            iteratedDeriv k H 1 / (k.factorial * Gamma (z - k)) * ((Real.log x : ℂ) ^ k)⁻¹‖ ≤
        C * (Real.log x) ^ (z.re - N - 2) := by
  obtain ⟨R, hR_cont, hH_decomp, M₀, hM₀, hR_bound⟩ := exists_taylor_remainder_closedBall hρ hH N
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_norm_inv_Gamma_sub_hankelTruncIntegral_le (‖z‖ + N) (by positivity)
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k H 1 / k.factorial
  let C_poly : ℝ := ∑ k ∈ Finset.range (N + 1),
    ‖a k‖ * C₁ * (((N + 1 - k).factorial : ℝ) / (ρ / 2) ^ (N + 1 - k))
  let C_rem : ℝ := M₀ * (‖sin (π * z)‖ / π *
    (∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ ((N : ℝ) + 1 - z.re)) + Real.exp (1 + ‖1 - z‖ * π))
  have hC_poly_nonneg : 0 ≤ C_poly := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC_rem_nonneg : 0 ≤ C_rem := by
    have hint_nonneg : 0 ≤ ∫ t in Set.Ici (1 : ℝ), Real.exp (-t) * t ^ ((N : ℝ) + 1 - z.re) :=
      setIntegral_nonneg measurableSet_Ici fun t ht ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_le_one.trans ht) _)
    dsimp only [C_rem]; positivity
  refine ⟨C_poly + C_rem + 1, by linarith, fun x hx ↦ ?_⟩
  have hx_gt : Real.exp (1 / ρ) < x := (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right one_lt_two hρ)).trans_le ((le_max_right _ _).trans hx)
  obtain ⟨-, hL_pos, -, h1ρL⟩ := log_bounds_of_exp_div_lt hρ hx_gt
  have h_rem_le := norm_hankelSingularityIntegral_remainder_le hρ hM₀ hR_bound z hx
  set L : ℝ := Real.log x
  have hLc_ne : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL_pos.ne'
  conv_lhs => rw [show hankelSingularityIntegral ρ H z x = _ from
    funext hH_decomp ▸ hankelSingularityIntegral_sum_add hρ (N + 1) a hR_cont z hx_gt]
  rw [Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  have h_poly_le : ‖∑ k ∈ Finset.range (N + 1),
      (a k * hankelSingularityIntegral ρ (fun s ↦ (s - 1) ^ k) z x - (L : ℂ) ^ (z - 1) *
        (iteratedDeriv k H 1 / (k.factorial * Gamma (z - k)) * ((L : ℂ) ^ k)⁻¹))‖ ≤
      C_poly * L ^ (z.re - N - 2) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hL_pow : (L : ℂ) ^ (z - 1) * ((L : ℂ) ^ k)⁻¹ = (L : ℂ) ^ (z - 1 - k) := by
      rw [← cpow_natCast (L : ℂ) k, ← cpow_neg, ← cpow_add _ _ hLc_ne]; congr 1
    have hterm_eq : a k * hankelSingularityIntegral ρ (fun s ↦ (s - 1) ^ k) z x -
        (L : ℂ) ^ (z - 1) *
          (iteratedDeriv k H 1 / (k.factorial * Gamma (z - k)) * ((L : ℂ) ^ k)⁻¹) =
        a k * (L : ℂ) ^ (z - 1 - k) *
          (hankelTruncIntegral 1 (ρ * L) (z - k) - (Gamma (z - k))⁻¹) := by
      rw [hankelSingularityIntegral_sub_one_pow hρ k z hx_gt, div_mul_eq_div_div,
        div_eq_mul_inv _ (Gamma (z - k))]; dsimp only [a]
      linear_combination -(iteratedDeriv k H 1 / k.factorial * (Gamma (z - k))⁻¹) * hL_pow
    rw [hterm_eq]
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hzk_norm : ‖z - k‖ ≤ ‖z‖ + N :=
      (norm_sub_le z (k : ℂ)).trans (norm_natCast k ▸ add_le_add_right (Nat.cast_le.mpr hk_le) ‖z‖)
    have htrunc_k : ‖hankelTruncIntegral 1 (ρ * L) (z - k) - (Gamma (z - k))⁻¹‖ ≤
        C₁ * Real.exp (-(ρ * L) / 2) := by
      rw [norm_sub_rev]; exact hC₁ (z - k) hzk_norm 1 (ρ * L) zero_lt_one h1ρL h1ρL
    let m : ℕ := N + 1 - k
    have hexp_decay : L ^ m * Real.exp (-(ρ * L) / 2) ≤ (m.factorial : ℝ) / (ρ / 2) ^ m := by
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)).mp
        (mul_pow (ρ / 2) L m ▸ Real.pow_div_factorial_le_exp (ρ / 2 * L) (by positivity) m)
      rw [show -(ρ * L) / 2 = -(ρ / 2 * L) by ring, Real.exp_neg,
        le_div_iff₀ (by positivity : 0 < (ρ / 2) ^ m), mul_right_comm, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hL_split : L ^ (z.re - 1 - k) = L ^ (z.re - N - 2) * L ^ m := by
      rw [← Real.rpow_natCast L m, ← Real.rpow_add hL_pos]; congr 1
      rw [Nat.cast_sub (by omega : k ≤ N + 1)]; push_cast; ring
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hL_pos,
      show (z - 1 - (k : ℂ)).re = z.re - 1 - k by simp, hL_split]
    calc ‖a k‖ * (L ^ (z.re - N - 2) * L ^ m) *
          ‖hankelTruncIntegral 1 (ρ * L) (z - k) - (Gamma (z - k))⁻¹‖
      _ ≤ ‖a k‖ * (L ^ (z.re - N - 2) * L ^ m) * (C₁ * Real.exp (-(ρ * L) / 2)) := by gcongr
      _ = ‖a k‖ * C₁ * (L ^ m * Real.exp (-(ρ * L) / 2)) * L ^ (z.re - N - 2) := by ring
      _ ≤ ‖a k‖ * C₁ * ((m.factorial : ℝ) / (ρ / 2) ^ m) * L ^ (z.re - N - 2) := by gcongr
  have hL_nonneg : 0 ≤ L ^ (z.re - N - 2) := Real.rpow_nonneg hL_pos.le _
  exact (norm_add_le _ _).trans (by dsimp only [C_rem]; nlinarith [add_le_add h_poly_le h_rem_le])

end Complex
