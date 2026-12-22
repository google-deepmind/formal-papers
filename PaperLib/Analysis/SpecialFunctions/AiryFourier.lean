module

public import PaperLib.Analysis.SpecialFunctions.Airy

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral

/-!
# Real-Axis Fourier Airy and Full-Line Fresnel Integrals

This module establishes the improper real-axis Fourier integral representations of `Real.airyAi`
and the improper full-line complex Fresnel integrals on `ℝ`, proving convergence over asymmetric
truncations `(-R.1)..R.2` along `atTop ×ˢ atTop` as well as symmetric truncations `(-R)..R`
along `atTop`.

## Main declarations

* `Real.tendsto_intervalIntegral_exp_I_airyPhase`,
  `Real.tendsto_intervalIntegral_exp_neg_I_airyPhase`,
  `Real.tendsto_symm_intervalIntegral_exp_I_airyPhase`,
  `Real.tendsto_symm_intervalIntegral_exp_neg_I_airyPhase`: improper complex-exponential Fourier
  representations of `2 * Real.pi * Real.airyAi x` on `ℝ`.
* `Real.tendsto_intervalIntegral_cos_airyPhase`,
  `Real.tendsto_symm_intervalIntegral_cos_airyPhase`: improper real cosine Fourier representation
  `∫ t in (-R)..R, Real.cos (t ^ 3 / 3 + x * t) → 2 * Real.pi * Real.airyAi x`.
* `Real.not_integrable_exp_I_airyPhase`,
  `Real.tendsto_symm_intervalIntegral_exp_I_airyPhase_zero`: non-integrability of the unit-modulus
  cubic phase exponential on `ℝ` and explicit origin evaluation via `Real.Gamma (2 / 3)`.
* `Complex.tendsto_intervalIntegral_exp_I_half_sq`,
  `Complex.tendsto_intervalIntegral_exp_neg_I_half_sq`,
  `Complex.tendsto_symm_intervalIntegral_exp_I_half_sq`,
  `Complex.tendsto_symm_intervalIntegral_exp_neg_I_half_sq`: full-line improper complex Fresnel
  integrals `∫ v in (-R.1)..R.2, Complex.exp (±Complex.I * (v : ℂ) ^ 2 / 2)` converging to
  `Real.sqrt (2 * Real.pi) * Complex.exp (±Complex.I * (Real.pi / 4))`.

## References

* J. R. Ockendon, H. Ockendon, R. H. Tew, D. P. Hewett, A. Gibbs, *A caustic terminating at an
  inflection point*, arXiv:2310.13406 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Real-Axis Improper Fourier Representations of `Real.airyAi` -/

private lemma norm_exp_I_airyPhase_add_mul_I (x u y : ℝ) :
    ‖Complex.exp (Complex.I * (((u : ℂ) + (y : ℂ) * Complex.I) ^ 3 / 3 +
        (x : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))‖ =
      Real.exp (-y * u ^ 2 + y ^ 3 / 3 - x * y) := by
  rw [Complex.norm_exp]
  congr 1
  have h : Complex.I * (((u : ℂ) + (y : ℂ) * Complex.I) ^ 3 / 3 +
        (x : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)) =
      ((-y * u ^ 2 + y ^ 3 / 3 - x * y : ℝ) : ℂ) +
        ((u ^ 3 / 3 - u * y ^ 2 + x * u : ℝ) : ℂ) * Complex.I := by
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
      norm_num
    push_cast
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three, hI4]
    ring
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma norm_integral_exp_I_airyPhase_vertical_le (x : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ‖∫ y in (0 : ℝ)..1, Complex.exp (Complex.I * (((u : ℂ) + (y : ℂ) * Complex.I) ^ 3 / 3 +
        (x : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      Real.exp (1 / 3 + |x|) / u ^ 2 := by
  have hbd : ∀ y ∈ Ioc (0 : ℝ) 1,
      ‖Complex.exp (Complex.I * (((u : ℂ) + (y : ℂ) * Complex.I) ^ 3 / 3 +
          (x : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
        Real.exp (1 / 3 + |x|) * Real.exp (-u ^ 2 * y) := by
    intro y hy
    rw [norm_exp_I_airyPhase_add_mul_I, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy0 : 0 ≤ y := hy.1.le
    have hy1 : y ≤ 1 := hy.2
    have hy3 : y ^ 3 / 3 ≤ 1 / 3 := by
      have : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
      linarith
    have hxy : -x * y ≤ |x| := by
      calc
        -x * y ≤ |-x * y| := le_abs_self _
        _ = |x| * y := by rw [abs_mul, abs_neg, abs_of_nonneg hy0]
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg x)
        _ = |x| := mul_one _
    linarith
  have hmaj_int : IntervalIntegrable (fun y : ℝ ↦ Real.exp (1 / 3 + |x|) * Real.exp (-u ^ 2 * y))
      volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Real.exp (1 / 3 + |x|) * Real.exp (-u ^ 2 * y)).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hbd) hmaj_int
  have hval : ∫ y in (0 : ℝ)..1, Real.exp (-u ^ 2 * y) = (1 - Real.exp (-u ^ 2)) / u ^ 2 := by
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-u ^ 2 * t) / u ^ 2) (Real.exp (-u ^ 2 * y)) y := by
      intro y _
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-u ^ 2 * t))
          (Real.exp (-u ^ 2 * y) * (-u ^ 2)) y :=
        ((hasDerivAt_id y).const_mul (-u ^ 2)).exp.congr_deriv (by simp)
      refine (hexp.neg.div_const (u ^ 2)).congr_deriv ?_
      field_simp [hu2]
    have hint : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-u ^ 2 * y)) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-u ^ 2 * y)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_one, mul_zero,
      Real.exp_zero]
    ring
  rw [intervalIntegral.integral_const_mul, hval] at hle
  refine hle.trans ?_
  have hle1 : (1 - Real.exp (-u ^ 2)) / u ^ 2 ≤ 1 / u ^ 2 :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-u ^ 2)]) (sq_nonneg u)
  calc
    Real.exp (1 / 3 + |x|) * ((1 - Real.exp (-u ^ 2)) / u ^ 2)
        ≤ Real.exp (1 / 3 + |x|) * (1 / u ^ 2) :=
      mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
    _ = Real.exp (1 / 3 + |x|) / u ^ 2 := by ring

private lemma tendsto_vertical_airyPhase_atTop (x : ℝ) :
    Tendsto
      (fun u : ℝ ↦ ∫ y in (0 : ℝ)..1,
        Complex.exp (Complex.I * (((u : ℂ) + (y : ℂ) * Complex.I) ^ 3 / 3 +
          (x : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I))))
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun u : ℝ ↦ Real.exp (1 / 3 + |x|) / u ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact norm_integral_exp_I_airyPhase_vertical_le x hu.ne'

private lemma tendsto_vertical_airyPhase_neg_atTop (x : ℝ) :
    Tendsto
      (fun u : ℝ ↦ ∫ y in (0 : ℝ)..1,
        Complex.exp (Complex.I * ((((-u : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ 3 / 3 +
          (x : ℂ) * (((-u : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun u : ℝ ↦ Real.exp (1 / 3 + |x|) / u ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hle := norm_integral_exp_I_airyPhase_vertical_le x (neg_ne_zero.mpr hu.ne')
  simpa [neg_sq] using hle

/-- **Improper complex-exponential Fourier representation of `Real.airyAi`**: for every `x : ℝ`,
the truncated integral `∫ t in (-R.1)..R.2, exp (I * (t ^ 3 / 3 + x * t))` converges to
`2 * π * Ai(x)` as `(R.1, R.2) → (+∞, +∞)`. -/
theorem tendsto_intervalIntegral_exp_I_airyPhase (x : ℝ) :
    Tendsto
      (fun R : ℝ × ℝ ↦
        ∫ t in (-R.1)..R.2, Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ))))
      (atTop ×ˢ atTop) (𝓝 ((2 * Real.pi * airyAi x : ℝ) : ℂ)) := by
  let f : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (w ^ 3 / 3 + (x : ℂ) * w))
  have hf_diff : Differentiable ℂ f := by
    dsimp only [f]
    fun_prop
  have hrect (R : ℝ × ℝ) :
      ∫ t in (-R.1)..R.2, f (t : ℂ) =
        (∫ t in (-R.1)..R.2, f ((t : ℂ) + Complex.I)) -
          Complex.I * (∫ y in (0 : ℝ)..1, f ((R.2 : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (0 : ℝ)..1, f (((-R.1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((-R.1 : ℝ) : ℂ)
      ((R.2 : ℂ) + Complex.I) hf_diff.differentiableOn
    simp only [Complex.ofReal_neg, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, Complex.add_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.I_im, zero_add, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul,
      smul_eq_mul] at h ⊢
    linear_combination h
  have hg_int : Integrable (fun t : ℝ ↦ f ((t : ℂ) + Complex.I)) := by
    have hcont : Continuous (fun t : ℝ ↦ f ((t : ℂ) + Complex.I)) := by
      dsimp only [f]
      fun_prop
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (Real.exp (1 / 3 - x))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hnorm := norm_exp_I_airyPhase_add_mul_I x t 1
    simp only [Complex.ofReal_one, one_mul, mul_one, one_pow] at hnorm
    dsimp only [f]
    rw [hnorm, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by ring_nf; rfl))
  have hcontour : ∫ t : ℝ, f ((t : ℂ) + Complex.I) = ((2 * Real.pi * airyAi x : ℝ) : ℂ) := by
    have hc := ProbabilityTheory.airyContour_ofReal_eq_airyAi (by norm_num : (0 : ℝ) < 1) x
    rw [ProbabilityTheory.airyContour_def] at hc
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have heq := congrArg ((2 * Real.pi : ℂ) * ·) hc
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at heq
    have hint_eq : (∫ t : ℝ, Complex.exp (Complex.I * (((t : ℂ) + Complex.I * (1 : ℝ)) ^ 3 / 3 +
        (x : ℂ) * ((t : ℂ) + Complex.I * (1 : ℝ))))) = ∫ t : ℝ, f ((t : ℂ) + Complex.I) := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [f, Complex.ofReal_one, mul_one]
    rw [hint_eq] at heq
    push_cast
    exact heq
  have htop :
      Tendsto (fun R : ℝ × ℝ ↦ ∫ t in (-R.1)..R.2, f ((t : ℂ) + Complex.I))
        (atTop ×ˢ atTop) (𝓝 ((2 * Real.pi * airyAi x : ℝ) : ℂ)) := by
    rw [← hcontour]
    exact intervalIntegral_tendsto_integral hg_int (tendsto_neg_atTop_atBot.comp tendsto_fst)
      tendsto_snd
  have hv2 :
      Tendsto (fun R : ℝ × ℝ ↦ Complex.I *
          ∫ y in (0 : ℝ)..1, f ((R.2 : ℂ) + (y : ℂ) * Complex.I))
        (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ((tendsto_vertical_airyPhase_atTop x).comp tendsto_snd).const_mul Complex.I
  have hv1 :
      Tendsto (fun R : ℝ × ℝ ↦ Complex.I *
          ∫ y in (0 : ℝ)..1, f (((-R.1 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ((tendsto_vertical_airyPhase_neg_atTop x).comp tendsto_fst).const_mul Complex.I
  have hlim :
      Tendsto
        (fun R : ℝ × ℝ ↦
          (∫ t in (-R.1)..R.2, f ((t : ℂ) + Complex.I)) -
            Complex.I * (∫ y in (0 : ℝ)..1, f ((R.2 : ℂ) + (y : ℂ) * Complex.I)) +
            Complex.I * (∫ y in (0 : ℝ)..1, f (((-R.1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        (atTop ×ˢ atTop) (𝓝 ((2 * Real.pi * airyAi x : ℝ) : ℂ)) := by
    simpa using (htop.sub hv2).add hv1
  exact hlim.congr fun R ↦ (hrect R).symm

/-- **Conjugate improper Fourier representation of `Real.airyAi`**: for every `x : ℝ`,
`∫ t in (-R.1)..R.2, exp (-I * (t ^ 3 / 3 + x * t))` converges to `2 * π * Ai(x)` as
`(R.1, R.2) → (+∞, +∞)`. -/
theorem tendsto_intervalIntegral_exp_neg_I_airyPhase (x : ℝ) :
    Tendsto
      (fun R : ℝ × ℝ ↦
        ∫ t in (-R.1)..R.2, Complex.exp (-Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ))))
      (atTop ×ˢ atTop) (𝓝 ((2 * Real.pi * airyAi x : ℝ) : ℂ)) := by
  have hconj := (continuous_star.tendsto _).comp (tendsto_intervalIntegral_exp_I_airyPhase x)
  change Tendsto (fun R : ℝ × ℝ ↦ starRingEnd ℂ (∫ t in (-R.1)..R.2,
      Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ)))))
    (atTop ×ˢ atTop) (𝓝 (starRingEnd ℂ ((2 * Real.pi * airyAi x : ℝ) : ℂ))) at hconj
  rw [Complex.conj_ofReal] at hconj
  refine hconj.congr fun R ↦ ?_
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← Complex.exp_conj]
  simp only [map_mul, map_add, map_div₀, map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal]

/-- Symmetric-truncation complex-exponential Fourier representation of `Real.airyAi`:
`∫ t in (-R)..R, exp (I * (t ^ 3 / 3 + x * t)) → 2 * π * Ai(x)` as `R → +∞`. -/
theorem tendsto_symm_intervalIntegral_exp_I_airyPhase (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦
        ∫ t in (-R)..R, Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ))))
      atTop (𝓝 ((2 * Real.pi * airyAi x : ℝ) : ℂ)) :=
  (tendsto_intervalIntegral_exp_I_airyPhase x).comp (tendsto_id.prodMk tendsto_id)

/-- Symmetric-truncation conjugate complex-exponential Fourier representation of `Real.airyAi`:
`∫ t in (-R)..R, exp (-I * (t ^ 3 / 3 + x * t)) → 2 * π * Ai(x)` as `R → +∞`. -/
theorem tendsto_symm_intervalIntegral_exp_neg_I_airyPhase (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦
        ∫ t in (-R)..R, Complex.exp (-Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ))))
      atTop (𝓝 ((2 * Real.pi * airyAi x : ℝ) : ℂ)) :=
  (tendsto_intervalIntegral_exp_neg_I_airyPhase x).comp (tendsto_id.prodMk tendsto_id)

/-- **Asymmetric real cosine improper integral for `Real.airyAi`**: for every `x : ℝ`,
`∫ t in (-R.1)..R.2, cos (t ^ 3 / 3 + x * t)` converges to `2 * π * Ai(x)` as
`(R.1, R.2) → (+∞, +∞)`. -/
theorem tendsto_intervalIntegral_cos_airyPhase (x : ℝ) :
    Tendsto (fun R : ℝ × ℝ ↦ ∫ t in (-R.1)..R.2, cos (t ^ 3 / 3 + x * t))
      (atTop ×ˢ atTop) (𝓝 (2 * Real.pi * airyAi x)) := by
  have hre := (Complex.continuous_re.tendsto _).comp (tendsto_intervalIntegral_exp_I_airyPhase x)
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun R ↦ ?_
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ))))
      volume (-R.1) R.2 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ)))).intervalIntegrable _ _
  dsimp only [Function.comp_apply]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ)))).re = _
  rw [show Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ)) =
      ((t ^ 3 / 3 + x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]

/-- **Classical real cosine improper integral for `Real.airyAi`**: for every `x : ℝ`,
`∫ t in (-R)..R, cos (t ^ 3 / 3 + x * t) → 2 * π * Ai(x)` as `R → +∞`. -/
theorem tendsto_symm_intervalIntegral_cos_airyPhase (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, cos (t ^ 3 / 3 + x * t))
      atTop (𝓝 (2 * Real.pi * airyAi x)) :=
  (tendsto_intervalIntegral_cos_airyPhase x).comp (tendsto_id.prodMk tendsto_id)

/-- The unit-modulus integrand `t ↦ exp (I * (t ^ 3 / 3 + x * t))` is not Lebesgue integrable on
`ℝ`, showing that the Fourier integral representation of `Real.airyAi` holds strictly as an
improper integral. -/
theorem not_integrable_exp_I_airyPhase (x : ℝ) :
    ¬ Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ)))) := by
  intro h
  have hnorm : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
    refine h.norm.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show Complex.I * ((t : ℂ) ^ 3 / 3 + (x : ℂ) * (t : ℂ)) =
        Complex.I * ((t ^ 3 / 3 + x * t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp hnorm
  exact hfin.measure_univ_lt_top.ne Real.volume_univ

/-- Explicit evaluation of the improper Airy Fourier integral at `x = 0`:
`∫ t in (-R)..R, exp (I * t ^ 3 / 3) → 2 * π * 3 ^ (-2 / 3) / Γ(2 / 3)` as `R → +∞`. -/
theorem tendsto_symm_intervalIntegral_exp_I_airyPhase_zero :
    Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, Complex.exp (Complex.I * ((t : ℂ) ^ 3 / 3)))
      atTop (𝓝 ((2 * Real.pi * (3 : ℝ) ^ (-2 / 3 : ℝ) / Gamma (2 / 3) : ℝ) : ℂ)) := by
  have h0 := tendsto_symm_intervalIntegral_exp_I_airyPhase 0
  rw [airyAi_zero, ← mul_div_assoc] at h0
  simpa using h0

end Real

namespace Complex

/-! ### Full-Line Improper Complex Fresnel Integrals -/

private lemma fresnel_halfLine_const_eq :
    (Real.sqrt 2 : ℂ) * ((Real.fresnelCosTail 0 : ℂ) + I * (Real.fresnelSinTail 0 : ℂ)) =
      (Real.sqrt (Real.pi / 2) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, mul_comm I ((Real.pi / 4 : ℝ) : ℂ),
    exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private lemma tendsto_Ioi_intervalIntegral_exp_I_half_sq :
    Tendsto (fun b : ℝ ↦ ∫ v in (0 : ℝ)..b, exp (I * (v : ℂ) ^ 2 / 2))
      atTop (𝓝 ((Real.sqrt (Real.pi / 2) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
  have hscale : Tendsto (fun b : ℝ ↦ b / Real.sqrt 2) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.mpr (by norm_num))
  have hlim := ((Real.tendsto_intervalIntegral_exp_I_sq_atTop 0).comp hscale).const_mul
    (Real.sqrt 2 : ℂ)
  rw [fresnel_halfLine_const_eq] at hlim
  refine hlim.congr fun b ↦ ?_
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun v : ℝ ↦ exp (I * (v : ℂ) ^ 2 / 2)) (a := (0 : ℝ)) (b := b / Real.sqrt 2) hsq2
  rw [mul_zero, mul_div_cancel₀ _ hsq2] at hsub
  have heq : (∫ y in (0 : ℝ)..(b / Real.sqrt 2),
      exp (I * ((Real.sqrt 2 * y : ℝ) : ℂ) ^ 2 / 2)) =
      ∫ y in (0 : ℝ)..(b / Real.sqrt 2), exp (I * (y : ℂ) ^ 2) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 2
    rw [ofReal_mul, mul_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  rw [heq] at hsub
  have hsmul := congrArg (Real.sqrt 2 • ·) hsub
  rw [smul_inv_smul₀ hsq2, real_smul] at hsmul
  exact hsmul

/-- **Full-line improper complex Fresnel integral (`+i` phase)**:
`∫ v in (-R.1)..R.2, exp (I * v ^ 2 / 2)` converges to `√(2 * π) * exp (I * π / 4)` as
`(R.1, R.2) → (+∞, +∞)`. -/
theorem tendsto_intervalIntegral_exp_I_half_sq :
    Tendsto (fun R : ℝ × ℝ ↦ ∫ v in (-R.1)..R.2, exp (I * (v : ℂ) ^ 2 / 2))
      (atTop ×ˢ atTop)
      (𝓝 ((Real.sqrt (2 * Real.pi) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
  let L : ℂ := (Real.sqrt (Real.pi / 2) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))
  have h1 : Tendsto (fun R : ℝ × ℝ ↦ ∫ v in (0 : ℝ)..R.1, exp (I * (v : ℂ) ^ 2 / 2))
      (atTop ×ˢ atTop) (𝓝 L) :=
    tendsto_Ioi_intervalIntegral_exp_I_half_sq.comp tendsto_fst
  have h2 : Tendsto (fun R : ℝ × ℝ ↦ ∫ v in (0 : ℝ)..R.2, exp (I * (v : ℂ) ^ 2 / 2))
      (atTop ×ˢ atTop) (𝓝 L) :=
    tendsto_Ioi_intervalIntegral_exp_I_half_sq.comp tendsto_snd
  have hsum := h1.add h2
  have hL : L + L = (Real.sqrt (2 * Real.pi) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    have hsqrt : 2 * Real.sqrt (Real.pi / 2) = Real.sqrt (2 * Real.pi) := by
      calc
        2 * Real.sqrt (Real.pi / 2)
            = Real.sqrt (2 ^ 2) * Real.sqrt (Real.pi / 2) := by
          rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (Real.pi / 2)) := by
          rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (2 * Real.pi) := by
          congr 1; ring
    dsimp only [L]
    rw [← two_mul, ← mul_assoc, ← ofReal_ofNat, ← ofReal_mul, hsqrt]
  rw [hL] at hsum
  refine hsum.congr fun R ↦ ?_
  have hint1 : IntervalIntegrable (fun v : ℝ ↦ exp (I * (v : ℂ) ^ 2 / 2)) volume (-R.1) 0 :=
    (by fun_prop : Continuous fun v : ℝ ↦ exp (I * (v : ℂ) ^ 2 / 2)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun v : ℝ ↦ exp (I * (v : ℂ) ^ 2 / 2)) volume 0 R.2 :=
    (by fun_prop : Continuous fun v : ℝ ↦ exp (I * (v : ℂ) ^ 2 / 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R.1)
    (fun v : ℝ ↦ exp (I * (v : ℂ) ^ 2 / 2))
  rw [neg_zero] at hneg
  refine (intervalIntegral.integral_congr fun v _ ↦ ?_).trans hneg
  simp only [ofReal_neg, neg_sq]

/-- **Full-line improper complex Fresnel integral (`-i` phase)**:
`∫ v in (-R.1)..R.2, exp (-I * v ^ 2 / 2)` converges to `√(2 * π) * exp (-I * π / 4)` as
`(R.1, R.2) → (+∞, +∞)`. -/
theorem tendsto_intervalIntegral_exp_neg_I_half_sq :
    Tendsto (fun R : ℝ × ℝ ↦ ∫ v in (-R.1)..R.2, exp (-I * (v : ℂ) ^ 2 / 2))
      (atTop ×ˢ atTop)
      (𝓝 ((Real.sqrt (2 * Real.pi) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)))) := by
  have hconj := (continuous_star.tendsto _).comp tendsto_intervalIntegral_exp_I_half_sq
  change Tendsto (fun R : ℝ × ℝ ↦ starRingEnd ℂ (∫ v in (-R.1)..R.2, exp (I * (v : ℂ) ^ 2 / 2)))
    (atTop ×ˢ atTop)
    (𝓝 (starRingEnd ℂ ((Real.sqrt (2 * Real.pi) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))))
    at hconj
  rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_I, conj_ofReal] at hconj
  refine hconj.congr fun R ↦ ?_
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [← exp_conj]
  simp only [map_div₀, map_mul, map_pow, map_ofNat, conj_I, conj_ofReal]

/-- Symmetric-truncation full-line improper complex Fresnel integral (`+i` phase):
`∫ v in (-R)..R, exp (I * v ^ 2 / 2) → √(2 * π) * exp (I * π / 4)` as `R → +∞`. -/
theorem tendsto_symm_intervalIntegral_exp_I_half_sq :
    Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, exp (I * (v : ℂ) ^ 2 / 2))
      atTop (𝓝 ((Real.sqrt (2 * Real.pi) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ)))) :=
  tendsto_intervalIntegral_exp_I_half_sq.comp (tendsto_id.prodMk tendsto_id)

/-- Symmetric-truncation full-line improper complex Fresnel integral (`-i` phase):
`∫ v in (-R)..R, exp (-I * v ^ 2 / 2) → √(2 * π) * exp (-I * π / 4)` as `R → +∞`. -/
theorem tendsto_symm_intervalIntegral_exp_neg_I_half_sq :
    Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, exp (-I * (v : ℂ) ^ 2 / 2))
      atTop (𝓝 ((Real.sqrt (2 * Real.pi) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ)))) :=
  tendsto_intervalIntegral_exp_neg_I_half_sq.comp (tendsto_id.prodMk tendsto_id)

end Complex
