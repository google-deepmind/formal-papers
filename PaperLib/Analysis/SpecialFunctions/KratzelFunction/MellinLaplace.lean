module

public import PaperLib.Analysis.SpecialFunctions.KratzelFunction.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Macdonald Bessel Bridge, Derivative Recurrence, and Mellin–Laplace Calculus for Krätzel's Function

Analytic calculus of the real Krätzel function `Real.kratzel` (`Z_ρ^ν(x)`), connecting `Z_1^ν(x)`
to Macdonald's modified Bessel function `Real.besselK`, establishing differentiation under the
integral sign on `(0, ∞)`, proving the sharp Fubini–Tonelli Mellin transform identity (including
necessary and sufficient convergence conditions), and evaluating Stacy's stretched-exponential
Laplace integral in terms of `Real.kratzel`.

## Main declarations

* `Real.kratzel_one_left`: Macdonald Bessel specialization
  `Real.kratzel 1 ν x = 2 * x ^ (ν / 2) * Real.besselK ν (2 * √x)` for `0 < x`.
* `Real.hasDerivAt_kratzel`, `Real.deriv_kratzel`, `Real.continuousOn_kratzel_Ioi`:
  differentiability, order-lowering derivative formula `d/dx Z_ρ^ν(x) = -Z_ρ^{ν - 1}(x)`, and
  continuity on `(0, ∞)` whenever `0 < ρ ∨ ν < 0`.
* `Real.integrableOn_rpow_mul_kratzel_iff`, `Real.integral_Ioi_rpow_mul_kratzel`,
  `Real.integral_Ioi_rpow_mul_kratzel_div`: sharp Mellin strip characterization
  (`0 < s ∧ 0 < (ν + s) / ρ`) and Gamma-product evaluation of the Mellin transform of
  `Real.kratzel`.
* `Real.integrableOn_rpow_mul_exp_neg_rpow_sub_mul`,
  `Real.integral_Ioi_rpow_mul_exp_neg_rpow_sub_mul`, `Real.integral_Ioi_stacy_laplace_nat`:
  integrability and Krätzel closed form for the Laplace integral of stretched-exponential / Stacy
  generalized Gamma kernels `x^(p - 1) * exp (-((β * x)^c) - t * x)`.

## References

* Pavlina K. Jordanova, Mladen Savov, Assen Tchorbadjieff, Milan Stehlík, *Mixed Poisson process
  with Stacy mixing variable -- Working version*, arXiv:2303.10226 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Real

/-! ### Macdonald Bessel specialization (`ρ = 1`) -/

/-- Macdonald Bessel bridge: for `0 < x` and `ν : ℝ`,
`Real.kratzel 1 ν x = 2 * x ^ (ν / 2) * Real.besselK ν (2 * √x)`. -/
theorem kratzel_one_left {ν x : ℝ} (hx : 0 < x) :
    kratzel 1 ν x = 2 * x ^ (ν / 2) * besselK ν (2 * √x) := by
  have hsx : 0 < √x := sqrt_pos.mpr hx
  have h2sx : 0 < 2 * √x := by positivity
  rw [besselK_eq_basset_integral ν h2sx, kratzel_def]
  have hsub := integral_comp_mul_left_Ioi'
    (fun y : ℝ ↦ y ^ (ν - 1) * exp (-(y ^ (1 : ℝ) + x / y))) 0 hsx
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← hsub]
  have hcongr : ∫ u in Ioi (0 : ℝ),
        (√x * u) ^ (ν - 1) * exp (-((√x * u) ^ (1 : ℝ) + x / (√x * u))) =
      (√x) ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), u ^ (ν - 1) * exp (-(2 * √x / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [mul_rpow hsx.le hu.le, rpow_one, mul_assoc]
    congr 2
    have hdiv : x / (√x * u) = √x * u⁻¹ := by
      field_simp [hsx.ne', hu.ne']
      rw [sq_sqrt hx.le]
    rw [hdiv]
    congr 1
    ring
  have hpow : √x * (√x) ^ (ν - 1) = x ^ (ν / 2) := by
    calc √x * (√x) ^ (ν - 1)
        = (√x) ^ (1 : ℝ) * (√x) ^ (ν - 1) := by rw [rpow_one]
      _ = (√x) ^ ν := by rw [← rpow_add hsx, add_sub_cancel]
      _ = x ^ (ν / 2) := by
        rw [sqrt_eq_rpow, ← rpow_mul hx.le]
        congr 1
        ring
  rw [hcongr, ← mul_assoc, hpow]
  ring

/-! ### Differentiation and continuity of `Real.kratzel` on `(0, ∞)` -/

/-- Differentiation under the integral sign: for `0 < x` and `0 < ρ ∨ ν < 0`,
`Real.kratzel ρ ν` has derivative `-Real.kratzel ρ (ν - 1) x` at `x`. -/
theorem hasDerivAt_kratzel {ρ ν x : ℝ} (hx : 0 < x) (h : 0 < ρ ∨ ν < 0) :
    HasDerivAt (kratzel ρ ν) (-kratzel ρ (ν - 1) x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have h' : 0 < ρ ∨ ν - 1 < 0 := h.imp_right fun hν ↦ by linarith
  let F : ℝ → ℝ → ℝ := fun z y ↦ y ^ (ν - 1) * exp (-(y ^ ρ + z / y))
  let F' : ℝ → ℝ → ℝ := fun z y ↦ -(y ^ (ν - 1 - 1) * exp (-(y ^ ρ + z / y)))
  let bound : ℝ → ℝ := fun y ↦ y ^ (ν - 1 - 1) * exp (-(y ^ ρ + (x / 2) / y))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (kratzelIntegrable_def ρ (ν - 1) (x / 2)).mp ((kratzelIntegrable_iff_of_pos hx2).mpr h')
  have hF_meas : ∀ z : ℝ, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    fun z ↦ (by fun_prop : Measurable (F z)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable (F' x)).aestronglyMeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall hF_meas)
    ((kratzelIntegrable_def ρ ν x).mp ((kratzelIntegrable_iff_of_pos hx).mpr h))
    hF'_meas
    ?_ hb_int ?_).2
  · have hfun : (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), F z y) = kratzel ρ ν :=
      funext fun z ↦ (kratzel_def ρ ν z).symm
    rw [hfun] at hd
    refine hd.congr_deriv ?_
    dsimp only [F']
    rw [integral_neg, ← kratzel_def]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) z (hz : x / 2 < z)
    dsimp only [F', bound]
    rw [norm_eq_abs, abs_neg, abs_of_pos (mul_pos (rpow_pos_of_pos hy _) (exp_pos _))]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_pos_of_pos hy _).le
    have hdiv : (x / 2) / y ≤ z / y := div_le_div_of_nonneg_right hz.le hy.le
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) z _
    dsimp only [F, F']
    have hlin : HasDerivAt (fun w : ℝ ↦ -(y ^ ρ + w / y)) (-y⁻¹) z := by
      have h1 : HasDerivAt (fun w : ℝ ↦ w / y) (1 / y) z := (hasDerivAt_id z).div_const y
      exact (h1.const_add (y ^ ρ)).neg.congr_deriv (by rw [one_div])
    refine (hlin.exp.const_mul (y ^ (ν - 1))).congr_deriv ?_
    have hy_pow : y ^ (ν - 1) * y⁻¹ = y ^ (ν - 1 - 1) := by
      rw [← rpow_neg_one, ← rpow_add hy, ← sub_eq_add_neg]
    linear_combination -exp (-(y ^ ρ + z / y)) * hy_pow

/-- Derivative formula `deriv (Real.kratzel ρ ν) x = -Real.kratzel ρ (ν - 1) x` for `0 < x` and
`0 < ρ ∨ ν < 0`. -/
theorem deriv_kratzel {ρ ν x : ℝ} (hx : 0 < x) (h : 0 < ρ ∨ ν < 0) :
    deriv (kratzel ρ ν) x = -kratzel ρ (ν - 1) x :=
  (hasDerivAt_kratzel hx h).deriv

/-- For `0 < ρ ∨ ν < 0`, `Real.kratzel ρ ν` is continuous on `(0, ∞)`. -/
theorem continuousOn_kratzel_Ioi {ρ ν : ℝ} (h : 0 < ρ ∨ ν < 0) :
    ContinuousOn (kratzel ρ ν) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_kratzel hx h).continuousAt.continuousWithinAt

/-! ### Sharp Mellin transform of `Real.kratzel` -/

private lemma integrableOn_Ioi_rpow_mul_exp_neg_iff {a : ℝ} :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * exp (-u)) (Ioi 0) ↔ 0 < a := by
  refine ⟨fun hint ↦ ?_, fun ha ↦ by simpa [mul_comm] using GammaIntegral_convergent ha⟩
  by_contra! ha
  have hIoo : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * exp (-u)) (Ioo 0 1) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hpow : IntegrableOn (fun u : ℝ ↦ exp (-1) * u ^ (a - 1)) (Ioo 0 1) := by
    refine hIoo.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
    rw [norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (rpow_pos_of_pos hu0 _))]
    have hexp : exp (-1) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
    calc exp (-1) * u ^ (a - 1)
        ≤ exp (-u) * u ^ (a - 1) := mul_le_mul_of_nonneg_right hexp (rpow_pos_of_pos hu0 _).le
      _ = u ^ (a - 1) * exp (-u) := mul_comm _ _
  have hpow' : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1)) (Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn]
    simpa [inv_mul_cancel_left₀ (exp_pos (-1)).ne'] using hpow.const_mul (exp (-1))⁻¹
  have hgt : -1 < a - 1 := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hpow'
  linarith

private lemma integrableOn_Ioi_rpow_mul_exp_neg_div_iff {s y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * exp (-(x / y))) (Ioi 0) ↔ 0 < s := by
  have hcomp :=
    integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ x ^ (s - 1) * exp (-(x / y))) 0 hy
  rw [mul_zero] at hcomp
  rw [← hcomp]
  have hcongr : IntegrableOn (fun u : ℝ ↦ (y * u) ^ (s - 1) * exp (-(y * u / y))) (Ioi 0) ↔
      IntegrableOn (fun u : ℝ ↦ y ^ (s - 1) * (u ^ (s - 1) * exp (-u))) (Ioi 0) := by
    refine integrableOn_congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    rw [mul_rpow hy.le hu.le, mul_div_cancel_left₀ u hy.ne', mul_assoc]
  rw [hcongr, IntegrableOn, integrable_const_mul_iff (rpow_pos_of_pos hy (s - 1)).ne'.isUnit,
    ← IntegrableOn, integrableOn_Ioi_rpow_mul_exp_neg_iff]

private lemma integral_Ioi_rpow_mul_exp_neg_div {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * exp (-(x / y)) = y ^ s * Gamma s := by
  have hsub := integral_comp_mul_left_Ioi' (fun x : ℝ ↦ x ^ (s - 1) * exp (-(x / y))) 0 hy
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← hsub]
  have hcongr : ∫ u in Ioi (0 : ℝ), (y * u) ^ (s - 1) * exp (-(y * u / y)) =
      y ^ (s - 1) * ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [mul_rpow hy.le hu.le, mul_div_cancel_left₀ u hy.ne']
    ring
  rw [hcongr, ← Gamma_eq_integral hs, ← mul_assoc,
    show y * y ^ (s - 1) = y ^ (1 : ℝ) * y ^ (s - 1) by rw [rpow_one],
    ← rpow_add hy, add_sub_cancel]

private lemma integrableOn_Ioi_rpow_mul_exp_neg_rpow_iff {ρ q : ℝ} (hρ : ρ ≠ 0) :
    IntegrableOn (fun y : ℝ ↦ y ^ (q - 1) * exp (-y ^ ρ)) (Ioi 0) ↔ 0 < q / ρ := by
  rw [← integrableOn_Ioi_comp_rpow_iff' _ (one_div_ne_zero hρ)]
  have hcongr : IntegrableOn
        (fun v : ℝ ↦ v ^ (1 / ρ - 1) • ((v ^ (1 / ρ)) ^ (q - 1) * exp (-((v ^ (1 / ρ)) ^ ρ))))
        (Ioi 0) ↔
      IntegrableOn (fun v : ℝ ↦ v ^ (q / ρ - 1) * exp (-v)) (Ioi 0) := by
    refine integrableOn_congr_fun (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, ← rpow_mul hv.le (1 / ρ) ρ, one_div_mul_cancel hρ, rpow_one, ← mul_assoc,
      ← rpow_mul hv.le, ← rpow_add hv]
    congr 2
    field_simp [hρ]
    ring
  rw [hcongr, integrableOn_Ioi_rpow_mul_exp_neg_iff]

private lemma integrable_mellin_kratzel_prod_iff {ρ ν s : ℝ} (hρ : ρ ≠ 0) :
    Integrable
      (Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (y ^ (ν - 1) * exp (-(y ^ ρ + x / y))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) ↔
      0 < s ∧ 0 < (ν + s) / ρ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℝ :=
    Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (y ^ (ν - 1) * exp (-(y ^ ρ + x / y)))
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
    (by fun_prop : Measurable K).aestronglyMeasurable
  rw [integrable_prod_iff' hK_meas]
  have hslice : ∀ y : ℝ, 0 < y →
      (Integrable (fun x : ℝ ↦ K (x, y)) μ ↔ 0 < s) := by
    intro y hy
    have hcy : y ^ (ν - 1) * exp (-y ^ ρ) ≠ 0 :=
      (mul_pos (rpow_pos_of_pos hy _) (exp_pos _)).ne'
    have heq : EqOn (fun x : ℝ ↦ K (x, y))
        (fun x : ℝ ↦ (y ^ (ν - 1) * exp (-y ^ ρ)) * (x ^ (s - 1) * exp (-(x / y)))) (Ioi 0) := by
      intro x _
      dsimp only [K, Function.uncurry_apply_pair]
      rw [neg_add, exp_add]
      ring
    rw [← IntegrableOn, integrableOn_congr_fun heq measurableSet_Ioi, IntegrableOn,
      integrable_const_mul_iff hcy.isUnit, ← IntegrableOn,
      integrableOn_Ioi_rpow_mul_exp_neg_div_iff hy]
  refine ⟨fun ⟨hae, hint⟩ ↦ ?_, fun ⟨hs, hνs⟩ ↦ ?_⟩
  · have hmem : ∀ᵐ y ∂μ, y ∈ Ioi (0 : ℝ) ∧ Integrable (fun x : ℝ ↦ K (x, y)) μ :=
      (ae_restrict_mem measurableSet_Ioi).and hae
    have hμ_ne : μ ≠ 0 := by
      intro h0
      have h12 : μ (Ioo 1 2) = 0 := by simp [h0]
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left (fun _ (hx : _ ∈ Ioo (1 : ℝ) 2) ↦ zero_lt_one.trans hx.1),
        Real.volume_Ioo] at h12
      norm_num at h12
    obtain ⟨y₀, hy₀, hy₀_int⟩ := (ae_neBot.mpr hμ_ne).nonempty_of_mem hmem
    have hs : 0 < s := (hslice y₀ hy₀).mp hy₀_int
    refine ⟨hs, ?_⟩
    have hint_on : IntegrableOn (fun y : ℝ ↦ ∫ x in Ioi (0 : ℝ), ‖K (x, y)‖) (Ioi 0) := hint
    have houter : IntegrableOn
        (fun y : ℝ ↦ Gamma s * (y ^ (ν + s - 1) * exp (-y ^ ρ))) (Ioi 0) := by
      refine hint_on.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
      dsimp only
      have dinner : (∫ x in Ioi (0 : ℝ), ‖K (x, y)‖) =
          (y ^ (ν - 1) * exp (-y ^ ρ)) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * exp (-(x / y)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        dsimp only [K, Function.uncurry_apply_pair]
        rw [norm_eq_abs,
          abs_of_pos (mul_pos (rpow_pos_of_pos hx _) (mul_pos (rpow_pos_of_pos hy _) (exp_pos _))),
          neg_add, exp_add]
        ring
      rw [dinner, integral_Ioi_rpow_mul_exp_neg_div hs hy]
      have hyp : y ^ (ν - 1) * y ^ s = y ^ (ν + s - 1) := by
        rw [← rpow_add hy]
        congr 1
        ring
      linear_combination Gamma s * exp (-y ^ ρ) * hyp
    rw [IntegrableOn, integrable_const_mul_iff (Gamma_pos_of_pos hs).ne'.isUnit, ← IntegrableOn,
      integrableOn_Ioi_rpow_mul_exp_neg_rpow_iff hρ] at houter
    exact houter
  · refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (hslice y hy).mpr hs
    · have houter : IntegrableOn
          (fun y : ℝ ↦ Gamma s * (y ^ (ν + s - 1) * exp (-y ^ ρ))) (Ioi 0) :=
        ((integrableOn_Ioi_rpow_mul_exp_neg_rpow_iff hρ).mpr hνs).const_mul (Gamma s)
      refine houter.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
      have dinner : (∫ x in Ioi (0 : ℝ), ‖K (x, y)‖) =
          (y ^ (ν - 1) * exp (-y ^ ρ)) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * exp (-(x / y)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        dsimp only [K, Function.uncurry_apply_pair]
        rw [norm_eq_abs,
          abs_of_pos (mul_pos (rpow_pos_of_pos hx _) (mul_pos (rpow_pos_of_pos hy _) (exp_pos _))),
          neg_add, exp_add]
        ring
      rw [dinner, integral_Ioi_rpow_mul_exp_neg_div hs hy]
      have hyp : y ^ (ν - 1) * y ^ s = y ^ (ν + s - 1) := by
        rw [← rpow_add hy]
        congr 1
        ring
      linear_combination -Gamma s * exp (-y ^ ρ) * hyp

/-- Exact Mellin integrability characterization: for `ρ ≠ 0` and `0 < ρ ∨ ν < 0`,
`x ↦ x ^ (s - 1) * Real.kratzel ρ ν x` is integrable on `(0, ∞)` if and only if
`0 < s ∧ 0 < (ν + s) / ρ`. -/
@[simp]
theorem integrableOn_rpow_mul_kratzel_iff {ρ ν s : ℝ} (hρ : ρ ≠ 0) (h : 0 < ρ ∨ ν < 0) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * kratzel ρ ν x) (Ioi 0) ↔
      0 < s ∧ 0 < (ν + s) / ρ := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℝ :=
    Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (y ^ (ν - 1) * exp (-(y ^ ρ + x / y)))
  rw [← integrable_mellin_kratzel_prod_iff (ν := ν) (s := s) hρ,
    integrable_prod_iff (by fun_prop : Measurable K).aestronglyMeasurable]
  have hae : ∀ᵐ x ∂μ, Integrable (fun y : ℝ ↦ K (x, y)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (((kratzelIntegrable_def ρ ν x).mp ((kratzelIntegrable_iff_of_pos hx).mpr h)).const_mul
      (x ^ (s - 1)))
  rw [and_iff_right hae]
  refine integrableOn_congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only [K, Function.uncurry_apply_pair]
  rw [kratzel_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  exact (Real.norm_of_nonneg
    (mul_pos (rpow_pos_of_pos hx _) (mul_pos (rpow_pos_of_pos hy _) (exp_pos _))).le).symm

/-- Mellin transform of the real Krätzel function: for `ρ ≠ 0`, `0 < s`, and `0 < (ν + s) / ρ`,
`∫ x in Ioi 0, x ^ (s - 1) * Real.kratzel ρ ν x = |ρ|⁻¹ * Real.Gamma s * Real.Gamma ((ν + s) / ρ)`.
-/
theorem integral_Ioi_rpow_mul_kratzel {ρ ν s : ℝ} (hρ : ρ ≠ 0) (hs : 0 < s)
    (hνs : 0 < (ν + s) / ρ) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * kratzel ρ ν x =
      |ρ|⁻¹ * Gamma s * Gamma ((ν + s) / ρ) := by
  have hprod := (integrable_mellin_kratzel_prod_iff (ρ := ρ) (ν := ν) (s := s) hρ).mpr ⟨hs, hνs⟩
  have hswap := integral_integral_swap hprod
  have hlhs : (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        x ^ (s - 1) * (y ^ (ν - 1) * exp (-(y ^ ρ + x / y)))) =
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * kratzel ρ ν x :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [integral_const_mul, kratzel_def]
  have hrhs : (∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        x ^ (s - 1) * (y ^ (ν - 1) * exp (-(y ^ ρ + x / y)))) =
      Gamma s * kratzel ρ (ν + s) 0 := by
    rw [kratzel_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have dinner : (∫ x in Ioi (0 : ℝ), x ^ (s - 1) * (y ^ (ν - 1) * exp (-(y ^ ρ + x / y)))) =
        (y ^ (ν - 1) * exp (-y ^ ρ)) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * exp (-(x / y)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [neg_add, exp_add]
      ring
    rw [dinner, integral_Ioi_rpow_mul_exp_neg_div hs hy, zero_div, add_zero]
    have hyp : y ^ (ν - 1) * y ^ s = y ^ (ν + s - 1) := by
      rw [← rpow_add hy]
      congr 1
      ring
    linear_combination Gamma s * exp (-y ^ ρ) * hyp
  have hmul : 0 < ρ * (ν + s) := by
    rcases div_pos_iff.mp hνs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos h2 h1
    · exact mul_pos_of_neg_of_neg h2 h1
  rw [hlhs, hrhs, kratzel_zero hmul] at hswap
  rw [hswap]
  ring

/-- Scaled Mellin transform of `Real.kratzel`: for `ρ ≠ 0`, `0 < β`, `0 < s`, and
`0 < (ν + s) / ρ`,
`∫ t in Ioi 0, t ^ (s - 1) * Real.kratzel ρ ν (t / β) =
  β ^ s * |ρ|⁻¹ * Real.Gamma s * Real.Gamma ((ν + s) / ρ)`. -/
theorem integral_Ioi_rpow_mul_kratzel_div {ρ ν s β : ℝ} (hρ : ρ ≠ 0) (hβ : 0 < β) (hs : 0 < s)
    (hνs : 0 < (ν + s) / ρ) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * kratzel ρ ν (t / β) =
      β ^ s * |ρ|⁻¹ * Gamma s * Gamma ((ν + s) / ρ) := by
  have hsub := integral_comp_mul_left_Ioi' (fun t : ℝ ↦ t ^ (s - 1) * kratzel ρ ν (t / β)) 0 hβ
  rw [mul_zero, smul_eq_mul] at hsub
  rw [← hsub]
  have hcongr : ∫ x in Ioi (0 : ℝ), (β * x) ^ (s - 1) * kratzel ρ ν (β * x / β) =
      β ^ (s - 1) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * kratzel ρ ν x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [mul_rpow hβ.le hx.le, mul_div_cancel_left₀ x hβ.ne', mul_assoc]
  rw [hcongr, integral_Ioi_rpow_mul_kratzel hρ hs hνs, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show β * β ^ (s - 1) = β ^ (1 : ℝ) * β ^ (s - 1) by rw [rpow_one],
    ← rpow_add hβ, add_sub_cancel]

/-! ### Stretched-exponential / Stacy Laplace integral via `Real.kratzel` -/

/-- Integrability of Stacy's stretched-exponential Laplace integrand
`x ↦ x ^ (p - 1) * exp (-((β * x) ^ c) - t * x)` on `(0, ∞)` when `0 < β`, `c ≠ 0`, `0 < t`, and
`c < 0 ∨ 0 < p`. -/
theorem integrableOn_rpow_mul_exp_neg_rpow_sub_mul {β c p t : ℝ} (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) (hp : c < 0 ∨ 0 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * exp (-((β * x) ^ c) - t * x)) (Ioi 0) := by
  have htβ : 0 < t / β := div_pos ht hβ
  have hdom : 0 < -c ∨ -p < 0 := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · exact Or.inl (neg_pos.mpr hc_neg)
    · exact Or.inr (neg_lt_zero.mpr (hp.resolve_left (not_lt_of_gt hc_pos)))
  have hinv := (kratzelIntegrable_iff_inv (-c) (-p) (t / β)).mp
    ((kratzelIntegrable_iff_of_pos htβ).mpr hdom)
  rw [← mul_zero β, ← integrableOn_Ioi_comp_mul_left_iff _ 0 hβ] at hinv
  have hscaled : IntegrableOn
      (fun x : ℝ ↦ β ^ (p - 1) * (x ^ (p - 1) * exp (-((β * x) ^ c) - t * x))) (Ioi 0) := by
    refine hinv.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [neg_neg, neg_neg, mul_rpow hβ.le hx.le, mul_assoc]
    congr 2
    congr 1
    field_simp [hβ.ne']
    ring
  rw [IntegrableOn]
  simpa [inv_mul_cancel_left₀ (rpow_pos_of_pos hβ (p - 1)).ne'] using
    hscaled.const_mul (β ^ (p - 1))⁻¹

/-- Stretched-exponential Laplace integral identity: for `0 < β`, `c ≠ 0`, `0 < t`, and
`c < 0 ∨ 0 < p`,
`∫ x in Ioi 0, x ^ (p - 1) * exp (-((β * x) ^ c) - t * x) =
  β ^ (-p) * Real.kratzel (-c) (-p) (t / β)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_rpow_sub_mul {β c p t : ℝ} (hβ : 0 < β) (hc : c ≠ 0)
    (ht : 0 < t) (hp : c < 0 ∨ 0 < p) :
    ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * exp (-((β * x) ^ c) - t * x) =
      β ^ (-p) * kratzel (-c) (-p) (t / β) := by
  have htβ : 0 < t / β := div_pos ht hβ
  have hdom : 0 < -c ∨ -p < 0 := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · exact Or.inl (neg_pos.mpr hc_neg)
    · exact Or.inr (neg_lt_zero.mpr (hp.resolve_left (not_lt_of_gt hc_pos)))
  let g : ℝ → ℝ := fun u ↦ u ^ (-(-p) - 1) * exp (-(u ^ (-(-c)) + u * (t / β)))
  have hg_int : IntegrableOn g (Ioi 0) :=
    (kratzelIntegrable_iff_inv (-c) (-p) (t / β)).mp ((kratzelIntegrable_iff_of_pos htβ).mpr hdom)
  have hx_int : IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * exp (-((β * x) ^ c) - t * x)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow_sub_mul hβ hc ht hp
  have himg_Ioi : (fun x : ℝ ↦ β * x) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hux⟩ ↦ hux ▸ mul_pos hβ hx,
      fun hu ↦ ⟨β⁻¹ * u, mul_pos (inv_pos.mpr hβ) hu, mul_inv_cancel_left₀ hβ.ne' u⟩⟩
  have himg_Ici : (fun x : ℝ ↦ β * x) '' Ici (0 : ℝ) = Ici 0 := by
    ext u
    simp only [mem_image, mem_Ici]
    exact ⟨fun ⟨x, hx, hux⟩ ↦ hux ▸ mul_nonneg hβ.le hx,
      fun hu ↦ ⟨β⁻¹ * u, mul_nonneg (inv_pos.mpr hβ).le hu, mul_inv_cancel_left₀ hβ.ne' u⟩⟩
  have hg_cont : ContinuousOn g ((fun x : ℝ ↦ β * x) '' Ioi 0) := by
    rw [himg_Ioi]
    refine ContinuousOn.mul
      (continuousOn_of_forall_continuousAt fun u (hu : 0 < u) ↦
        continuousAt_rpow_const _ _ (Or.inl hu.ne')) ?_
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (ContinuousOn.add
      (continuousOn_of_forall_continuousAt fun u (hu : 0 < u) ↦
        continuousAt_rpow_const _ _ (Or.inl hu.ne'))
      (continuous_id.mul continuous_const).continuousOn))
  have hg1 : IntegrableOn g ((fun x : ℝ ↦ β * x) '' Ici 0) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hg_int
  have hcomp_eq : EqOn (fun x : ℝ ↦ (g ∘ fun y ↦ β * y) x * β)
      (fun x : ℝ ↦ β ^ p * (x ^ (p - 1) * exp (-((β * x) ^ c) - t * x))) (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only [Function.comp_apply, g]
    have hpow : (β * x) ^ (-(-p) - 1) * β = β ^ p * x ^ (p - 1) := by
      rw [neg_neg, mul_rpow hβ.le hx.le]
      have hb : β ^ (p - 1) * β = β ^ p := by
        calc β ^ (p - 1) * β
            = β ^ (p - 1) * β ^ (1 : ℝ) := by rw [rpow_one]
          _ = β ^ p := by rw [← rpow_add hβ, sub_add_cancel]
      linear_combination x ^ (p - 1) * hb
    have hexp : exp (-((β * x) ^ (-(-c)) + β * x * (t / β))) = exp (-((β * x) ^ c) - t * x) := by
      rw [neg_neg]
      congr 1
      field_simp [hβ.ne']
      ring
    rw [hexp]
    linear_combination exp (-((β * x) ^ c) - t * x) * hpow
  have hg2 : IntegrableOn (fun x : ℝ ↦ (g ∘ fun y ↦ β * y) x * β) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hmul : IntegrableOn
        (fun x : ℝ ↦ β ^ p * (x ^ (p - 1) * exp (-((β * x) ^ c) - t * x))) (Ioi 0) :=
      hx_int.const_mul (β ^ p)
    exact hmul.congr_fun (fun x hx ↦ (hcomp_eq hx).symm) measurableSet_Ioi
  have hchg := integral_comp_mul_deriv_Ioi (f := fun x ↦ β * x) (f' := fun _ ↦ β) (g := g) (a := 0)
    (by fun_prop) (Tendsto.const_mul_atTop hβ tendsto_id)
    (fun x _ ↦ (((hasDerivAt_id x).const_mul β).congr_deriv (mul_one β)).hasDerivWithinAt)
    hg_cont hg1 hg2
  rw [mul_zero, ← kratzel_eq_integral_inv (-c) (-p) (t / β),
    setIntegral_congr_fun measurableSet_Ioi hcomp_eq, integral_const_mul] at hchg
  have hbp : β ^ (-p) * β ^ p = 1 := by
    rw [← rpow_add hβ, neg_add_cancel, rpow_zero]
  rw [← hchg, ← mul_assoc, hbp, one_mul]

/-- Stretched-exponential Laplace integral at `p = c * α + n`: for `0 < α`, `0 < β`, `c ≠ 0`,
`n : ℕ`, and `0 < t`,
`∫ x in Ioi 0, x ^ (c * α + n - 1) * exp (-((β * x) ^ c) - t * x) =
  β ^ (-(c * α + n)) * Real.kratzel (-c) (-c * α - n) (t / β)`. -/
theorem integral_Ioi_stacy_laplace_nat {α β c t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : c ≠ 0)
    (n : ℕ) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), x ^ (c * α + (n : ℝ) - 1) * exp (-((β * x) ^ c) - t * x) =
      β ^ (-(c * α + (n : ℝ))) * kratzel (-c) (-c * α - (n : ℝ)) (t / β) := by
  have hp : c < 0 ∨ 0 < c * α + (n : ℝ) := by
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · exact Or.inl hc_neg
    · have hca : 0 < c * α := mul_pos hc_pos hα
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact Or.inr (by linarith)
  rw [integral_Ioi_rpow_mul_exp_neg_rpow_sub_mul hβ hc ht hp,
    show -(c * α + (n : ℝ)) = -c * α - (n : ℝ) by ring]

end Real

end
