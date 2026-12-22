module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Batir's Bounds for Euler's Gamma Function

This module formalizes Batir's (2008) continuous upper and lower bounds for `Real.Gamma (x + 1)`
under standard Lean axioms, together with a boundary sharpness witness showing that the lower
constant `√(2 * e)` fails on `(-1 / 2, 0)`.

Using Legendre's duplication formula `Real.Gamma_mul_Gamma_add_half` and Binet's first integral
representation `Real.log_Gamma_eq_binetMu`, `Real.log (Real.Gamma (x + 1))` differs from
`Real.log (2 * Real.pi) / 2 + u * Real.log u - u` (for `u = x + 1 / 2 > 0`) by
`-(Real.binetMu u - Real.binetMu (2 * u))`. Change of variables expresses
`binetMu u - binetMu (2 * u)` as a Laplace integral with strictly positive kernel difference on
`(0, ∞)`, yielding strict positivity for `u > 0` (`Gamma_lt_batir`) and strict anti-monotonicity
in `u`. Evaluating at `u = 1 / 2` gives `batir_le_Gamma` for `0 ≤ x`, while evaluating at
`u = 1 / 4` gives the witness `exists_Gamma_lt_batir` on `(-1 / 2, 0)`.

## Main declarations

* `Real.Gamma_lt_batir`: strict upper bound
  `Gamma (x + 1) < √(2 * π) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2)` for `-1 / 2 < x`.
* `Real.Gamma_le_batir`: non-strict upper bound
  `Gamma (x + 1) ≤ √(2 * π) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2)` for `-1 / 2 < x`.
* `Real.batir_le_Gamma`: sharp lower bound
  `√(2 * exp 1) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2) ≤ Gamma (x + 1)` for `0 ≤ x`.
* `Real.exists_Gamma_lt_batir`: boundary witness on `(-1 / 2, 0)` where `Gamma (x + 1)` drops
  strictly below `√(2 * exp 1) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2)`.

## References

* Mohamed Jebalia, Abderrazek Karoui, *A Stable Jacobi polynomials based least squares
  regression estimator associated with an ANOVA decomposition model*, arXiv:2208.02891 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set

namespace Real

private theorem two_mul_lt_exp_sub_exp_neg {y : ℝ} (hy : 0 < y) :
    2 * y < exp y - exp (-y) := by
  let f : ℝ → ℝ := fun u ↦ exp u - exp (-u) - 2 * u
  have hf_cont : ContinuousOn f (Ici 0) := by
    dsimp only [f]
    fun_prop
  have hf_deriv : ∀ u ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f (exp u + exp (-u) - 2) (interior (Ici (0 : ℝ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ exp t) (exp u) u := hasDerivAt_exp u
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-t)) (-exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    exact (((h1.sub h2).sub h3).congr_deriv (by ring)).hasDerivWithinAt
  have hf_pos : ∀ u ∈ interior (Ici (0 : ℝ)), 0 < exp u + exp (-u) - 2 := by
    intro u hu
    rw [interior_Ici] at hu
    have he : 1 < exp u := one_lt_exp_iff.mpr hu
    have hmul : exp u * exp (-u) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have hid : exp u * (exp u + exp (-u) - 2) = (exp u - 1) ^ 2 := by
      linear_combination hmul
    have hprod : 0 < exp u * (exp u + exp (-u) - 2) := by
      rw [hid]
      exact sq_pos_of_pos (sub_pos.mpr he)
    exact pos_of_mul_pos_right hprod (exp_pos u).le
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hf_cont hf_deriv hf_pos
  have hlt := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy.le) hy
  simp only [f, neg_zero, exp_zero, sub_self, mul_zero] at hlt
  linarith

private theorem batirKernelDiff_eq {t : ℝ} (ht : 0 < t) :
    binetKernel t - binetKernel (t / 2) / 2 =
      (exp (t / 2) - exp (-(t / 2)) - t) / (t ^ 2 * (exp (t / 2) - exp (-(t / 2)))) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have he_gt : 1 < exp (t / 2) := one_lt_exp_iff.mpr ht2
  have he_lt : exp (-(t / 2)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht2)
  have het : exp t - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr ht)).ne'
  have het2 : exp (t / 2) - 1 ≠ 0 := (sub_pos.mpr he_gt).ne'
  have hsinh : exp (t / 2) - exp (-(t / 2)) ≠ 0 := (sub_pos.mpr (he_lt.trans he_gt)).ne'
  have hexp_sq : exp t = exp (t / 2) ^ 2 := by
    rw [← exp_natCast_mul]
    congr 1
    ring
  rw [hexp_sq] at het
  rw [binetKernel_def, binetKernel_def, hexp_sq]
  rw [exp_neg] at hsinh ⊢
  have he_ne : exp (t / 2) ≠ 0 := (exp_pos _).ne'
  field_simp [ht.ne', het, het2, hsinh, he_ne]
  ring

private theorem batirKernelDiff_pos {t : ℝ} (ht : 0 < t) :
    0 < binetKernel t - binetKernel (t / 2) / 2 := by
  rw [batirKernelDiff_eq ht]
  have hlt := two_mul_lt_exp_sub_exp_neg (half_pos ht)
  have hnum : 0 < exp (t / 2) - exp (-(t / 2)) - t := by linarith
  have hden : 0 < exp (t / 2) - exp (-(t / 2)) := by linarith
  positivity

private theorem integrableOn_exp_neg_mul_Ioi {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ exp (-u * t)) (Ioi 0) := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0

private theorem integrableOn_binetKernel_half_mul_exp {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ binetKernel (t / 2) * exp (-u * t)) (Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ ↦ binetKernel (t / 2) * exp (-u * t)) := by
    rw [show binetKernel = fun s ↦ (1 / 2 - 1 / s + 1 / (exp s - 1)) / s from
      funext binetKernel_def]
    fun_prop
  refine ((integrableOn_exp_neg_mul_Ioi hu).const_mul (1 / 12 : ℝ)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have ht2 : 0 < t / 2 := half_pos ht
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (binetKernel_pos ht2) (exp_pos _))]
  exact mul_le_mul_of_nonneg_right (binetKernel_le ht2) (exp_nonneg _)

private theorem binetMu_two_mul_eq (u : ℝ) :
    binetMu (2 * u) = (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), binetKernel (t / 2) * exp (-u * t) := by
  let g : ℝ → ℝ := fun s ↦ binetKernel s * exp (-(2 * u) * s)
  have hcomp := integral_comp_mul_left_Ioi g 0 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [mul_zero, smul_eq_mul, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hcomp
  have hcongr : ∫ t in Ioi (0 : ℝ), g (1 / 2 * t) =
      ∫ t in Ioi (0 : ℝ), binetKernel (t / 2) * exp (-u * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hcongr] at hcomp
  have hmu : binetMu (2 * u) = ∫ s in Ioi (0 : ℝ), g s := binetMu_def (2 * u)
  linarith

private theorem integrableOn_batirKernelDiff_mul_exp {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ (binetKernel t - binetKernel (t / 2) / 2) * exp (-u * t))
      (Ioi 0) := by
  have h1 := integrableOn_binetKernel_mul_exp hu
  have h2 := (integrableOn_binetKernel_half_mul_exp hu).const_mul (1 / 2 : ℝ)
  refine (h1.sub h2).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi

private theorem binetMu_sub_two_mul_eq {u : ℝ} (hu : 0 < u) :
    binetMu u - binetMu (2 * u) =
      ∫ t in Ioi (0 : ℝ), (binetKernel t - binetKernel (t / 2) / 2) * exp (-u * t) := by
  have h1 := integrableOn_binetKernel_mul_exp hu
  have h2 := (integrableOn_binetKernel_half_mul_exp hu).const_mul (1 / 2 : ℝ)
  rw [binetMu_def u, binetMu_two_mul_eq u, ← integral_const_mul, ← integral_sub h1 h2]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private theorem setIntegral_Ioi_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support f ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne'
    rw [hsupp, volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
  · exact hint

private theorem binetMu_sub_two_mul_pos {u : ℝ} (hu : 0 < u) :
    0 < binetMu u - binetMu (2 * u) := by
  rw [binetMu_sub_two_mul_eq hu]
  exact setIntegral_Ioi_pos (integrableOn_batirKernelDiff_mul_exp hu) fun t ht ↦
    mul_pos (batirKernelDiff_pos ht) (exp_pos _)

private theorem binetMu_sub_two_mul_lt {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (h : u₁ < u₂) :
    binetMu u₂ - binetMu (2 * u₂) < binetMu u₁ - binetMu (2 * u₁) := by
  have hu₂ : 0 < u₂ := hu₁.trans h
  have h1 := integrableOn_batirKernelDiff_mul_exp hu₁
  have h2 := integrableOn_batirKernelDiff_mul_exp hu₂
  have hdiff : (binetMu u₁ - binetMu (2 * u₁)) - (binetMu u₂ - binetMu (2 * u₂)) =
      ∫ t in Ioi (0 : ℝ),
        (binetKernel t - binetKernel (t / 2) / 2) * (exp (-u₁ * t) - exp (-u₂ * t)) := by
    rw [binetMu_sub_two_mul_eq hu₁, binetMu_sub_two_mul_eq hu₂, ← integral_sub h1 h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hint : IntegrableOn
      (fun t : ℝ ↦ (binetKernel t - binetKernel (t / 2) / 2) * (exp (-u₁ * t) - exp (-u₂ * t)))
      (Ioi 0) :=
    (h1.sub h2).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hpos : 0 < (binetMu u₁ - binetMu (2 * u₁)) - (binetMu u₂ - binetMu (2 * u₂)) := by
    rw [hdiff]
    refine setIntegral_Ioi_pos hint fun t (ht : 0 < t) ↦ ?_
    have hexp : exp (-u₂ * t) < exp (-u₁ * t) := exp_lt_exp.mpr (by nlinarith)
    exact mul_pos (batirKernelDiff_pos ht) (sub_pos.mpr hexp)
  linarith

private theorem log_Gamma_add_half_eq {u : ℝ} (hu : 0 < u) :
    log (Gamma (u + 1 / 2)) =
      log (2 * Real.pi) / 2 + u * log u - u - (binetMu u - binetMu (2 * u)) := by
  have hu2 : 0 < 2 * u := by positivity
  have hu_half : 0 < u + 1 / 2 := by positivity
  have hdup := congrArg log (Gamma_mul_Gamma_add_half u)
  rw [log_mul (Gamma_pos_of_pos hu).ne' (Gamma_pos_of_pos hu_half).ne',
    log_mul (mul_pos (Gamma_pos_of_pos hu2) (rpow_pos_of_pos two_pos _)).ne'
      (sqrt_pos.mpr pi_pos).ne',
    log_mul (Gamma_pos_of_pos hu2).ne' (rpow_pos_of_pos two_pos _).ne',
    log_rpow zero_lt_two, log_sqrt pi_pos.le,
    log_Gamma_eq_binetMu hu2, log_Gamma_eq_binetMu hu] at hdup
  have hlog2u : log (2 * u) = log 2 + log u := log_mul two_ne_zero hu.ne'
  have hlog2pi : log (2 * Real.pi) = log 2 + log Real.pi := log_mul two_ne_zero pi_ne_zero
  rw [hlog2u] at hdup
  rw [hlog2pi] at hdup ⊢
  linarith

private theorem binetMu_half_sub_one_eq :
    binetMu (1 / 2) - binetMu 1 = log (Real.pi / exp 1) / 2 := by
  have h := log_Gamma_add_half_eq (u := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    Gamma_one, log_one] at h
  have hlog_half : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
  have hlog2pi : log (2 * Real.pi) = log 2 + log Real.pi := log_mul two_ne_zero pi_ne_zero
  have hlog_div : log (Real.pi / exp 1) = log Real.pi - 1 := by
    rw [log_div pi_ne_zero (exp_pos 1).ne', log_exp]
  rw [hlog_half, hlog2pi] at h
  rw [hlog_div]
  linarith

private theorem exp_batir_rpow_eq {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    exp (log c / 2 + u * log u - u) = √c * (u / exp 1) ^ u := by
  have h1 : exp (log c / 2) = √c := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hc]
    congr 1
    ring
  have h2 : exp (u * log u - u) = (u / exp 1) ^ u := by
    rw [rpow_def_of_pos (div_pos hu (exp_pos 1)), log_div hu.ne' (exp_pos 1).ne', log_exp]
    congr 1
    ring
  rw [show log c / 2 + u * log u - u = log c / 2 + (u * log u - u) by ring, exp_add, h1, h2]

/-- **Batir's strict upper bound** for Euler's Gamma function (`-1 / 2 < x`):
`Gamma (x + 1) < √(2 * π) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2)`. -/
theorem Gamma_lt_batir {x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    Gamma (x + 1) < √(2 * Real.pi) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2) := by
  have hu : 0 < x + 1 / 2 := by linarith
  have hx1 : x + 1 = x + 1 / 2 + 1 / 2 := by ring
  have hlog : log (Gamma (x + 1)) <
      log (2 * Real.pi) / 2 + (x + 1 / 2) * log (x + 1 / 2) - (x + 1 / 2) := by
    rw [hx1, log_Gamma_add_half_eq hu]
    linarith [binetMu_sub_two_mul_pos hu]
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_log (Gamma_pos_of_pos (by linarith)), exp_batir_rpow_eq (by positivity) hu] at hexp

/-- **Batir's upper bound** for Euler's Gamma function (`-1 / 2 < x`):
`Gamma (x + 1) ≤ √(2 * π) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2)`. -/
theorem Gamma_le_batir {x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    Gamma (x + 1) ≤ √(2 * Real.pi) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2) :=
  (Gamma_lt_batir hx).le

/-- **Batir's lower bound** for Euler's Gamma function (`0 ≤ x`):
`√(2 * exp 1) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2) ≤ Gamma (x + 1)`. -/
theorem batir_le_Gamma {x : ℝ} (hx : 0 ≤ x) :
    √(2 * exp 1) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2) ≤ Gamma (x + 1) := by
  have hu : 0 < x + 1 / 2 := by linarith
  have hu_ge : 1 / 2 ≤ x + 1 / 2 := by linarith
  have hx1 : x + 1 = x + 1 / 2 + 1 / 2 := by ring
  have hmu_le : binetMu (x + 1 / 2) - binetMu (2 * (x + 1 / 2)) ≤ binetMu (1 / 2) - binetMu 1 := by
    rcases eq_or_lt_of_le hu_ge with h_eq | h_lt
    · rw [← h_eq, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    · have h := (binetMu_sub_two_mul_lt (by norm_num) h_lt).le
      rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  rw [binetMu_half_sub_one_eq] at hmu_le
  have hlog2pi : log (2 * Real.pi) = log 2 + log Real.pi := log_mul two_ne_zero pi_ne_zero
  have hlog_div : log (Real.pi / exp 1) = log Real.pi - 1 := by
    rw [log_div pi_ne_zero (exp_pos 1).ne', log_exp]
  have hlog2e : log (2 * exp 1) = log 2 + 1 := by
    rw [log_mul two_ne_zero (exp_pos 1).ne', log_exp]
  have hlog : log (2 * exp 1) / 2 + (x + 1 / 2) * log (x + 1 / 2) - (x + 1 / 2) ≤
      log (Gamma (x + 1)) := by
    rw [hx1, log_Gamma_add_half_eq hu]
    rw [hlog2pi]
    rw [hlog_div] at hmu_le
    rw [hlog2e]
    linarith
  have hexp := exp_le_exp.mpr hlog
  rwa [exp_batir_rpow_eq (by positivity) hu, exp_log (Gamma_pos_of_pos (by linarith))] at hexp

/-- Boundary sharpness witness on `(-1 / 2, 0)` showing that Batir's lower constant `√(2 * exp 1)`
fails below `0`: at `x = -1 / 4`,
`Gamma (x + 1) < √(2 * exp 1) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2)`. -/
theorem exists_Gamma_lt_batir :
    ∃ x ∈ Set.Ioo (-(1 / 2 : ℝ)) 0,
      Gamma (x + 1) < √(2 * exp 1) * ((x + 1 / 2) / exp 1) ^ (x + 1 / 2) := by
  refine ⟨-(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
  have hlt := binetMu_sub_two_mul_lt (u₁ := 1 / 4) (u₂ := 1 / 2) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    binetMu_half_sub_one_eq] at hlt
  have hG := log_Gamma_add_half_eq (u := 1 / 4) (by norm_num)
  rw [show (1 / 4 : ℝ) + 1 / 2 = -(1 / 4 : ℝ) + 1 by norm_num,
    show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hG
  have hlog2pi : log (2 * Real.pi) = log 2 + log Real.pi := log_mul two_ne_zero pi_ne_zero
  have hlog_div : log (Real.pi / exp 1) = log Real.pi - 1 := by
    rw [log_div pi_ne_zero (exp_pos 1).ne', log_exp]
  have hlog2e : log (2 * exp 1) = log 2 + 1 := by
    rw [log_mul two_ne_zero (exp_pos 1).ne', log_exp]
  have hlog : log (Gamma (-(1 / 4 : ℝ) + 1)) <
      log (2 * exp 1) / 2 + (-(1 / 4 : ℝ) + 1 / 2) * log (-(1 / 4 : ℝ) + 1 / 2) -
        (-(1 / 4 : ℝ) + 1 / 2) := by
    rw [hG, hlog2pi, hlog2e]
    rw [hlog_div] at hlt
    norm_num at hlt ⊢
    linarith
  have hexp := exp_lt_exp.mpr hlog
  rwa [exp_log (Gamma_pos_of_pos (by norm_num)),
    exp_batir_rpow_eq (by positivity) (by norm_num : (0 : ℝ) < -(1 / 4 : ℝ) + 1 / 2)] at hexp

end Real
