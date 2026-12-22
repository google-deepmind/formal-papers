/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior Riesz–Kernel Convolution Decay and Integrability

Let `E` be a finite-dimensional real normed space of dimension `N = Module.finrank ℝ E` equipped
with its Borel `σ`-algebra and an additive Haar measure `μ`. For `0 < α < N`, `σ > N - α`, and
`lam > 0`, this module establishes global integrability, uniform unit-ball upper bounds, and the
uniform exterior convolution decay estimates for the Riesz kernel `‖x - y‖ ^ (-α)` convolved
against the regularized polynomial weight `(lam + ‖y‖ ^ 2) ^ (-σ / 2)`:

1. **Integrability of regularized quadratic weights and Riesz convolutions**:
   `MeasureTheory.integrable_lam_add_norm_sq_rpow`,
   `MeasureTheory.integrable_lam_add_norm_sq_rpow_iff`,
   `MeasureTheory.integrable_one_add_norm_sq_rpow`, and global integrability
   `MeasureTheory.integrable_norm_sub_rpow_mul_add_norm_sq_rpow` for all `σ > N - α` (including the
   critical value `σ = N`), together with strict positivity
   `MeasureTheory.integral_norm_sub_rpow_mul_add_norm_sq_rpow_pos`.
2. **Uniform unit-ball bound**:
   `MeasureTheory.exists_norm_le_one_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le` gives a uniform
   constant `C > 0` bounding `∫ y, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤ C` for all
   `1 ≤ lam` and `‖x‖ ≤ 1`.
3. **Uniform exterior Riesz-kernel convolution decay**:
   for `1 ≤ lam ≤ 2` and `1 ≤ ‖x‖`, a three-region decomposition into `closedBall 0 (‖x‖ / 2)`,
   `ball x (‖x‖ / 2)`, and the complement yields constants independent of `lam` and `x`:
   * Subcritical regime (`N - α < σ < N`):
     `MeasureTheory.exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_lt` bounds the convolution
     by `C * (lam + ‖x‖ ^ 2) ^ ((N - α - σ) / 2)`.
   * Supercritical regime (`N < σ`):
     `MeasureTheory.exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_gt` bounds the convolution
     by `C * (lam + ‖x‖ ^ 2) ^ (-α / 2)`.
4. **standard Lean axioms non-vacuity and sharpness witnesses on `ℝ`**:
   concrete positive bounds at `α = 1 / 2` in both the supercritical (`σ = 3 / 2`) and subcritical
   (`σ = 3 / 4`) regimes, together with non-integrability counterexamples at the sharp boundaries
   `σ = N - α` (`α = 1 / 2`, `σ = 1 / 2`), `σ = N` (`σ = 1`), and `α = N` (`α = 1`).

## Main declarations

* `MeasureTheory.integrable_lam_add_norm_sq_rpow`,
  `MeasureTheory.integrable_lam_add_norm_sq_rpow_iff`,
  `MeasureTheory.integrable_one_add_norm_sq_rpow`: integrability of `(lam + ‖y‖ ^ 2) ^ (-σ / 2)` for
  `σ > dim E` and `lam > 0`.
* `MeasureTheory.integrable_norm_sub_rpow_mul_add_norm_sq_rpow`: global integrability of
  `y ↦ ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2)` for `0 < α < dim E`, `dim E - α < σ`,
  `0 < lam`, and every `x : E`.
* `MeasureTheory.integral_norm_sub_rpow_mul_add_norm_sq_rpow_pos`: strict positivity of the
  convolution integral.
* `MeasureTheory.exists_norm_le_one_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le`: uniform upper
  bound for `1 ≤ lam` and `‖x‖ ≤ 1`.
* `MeasureTheory.exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_lt`,
  `MeasureTheory.exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_gt`: uniform exterior decay
  bounds for `1 ≤ lam ≤ 2` and `1 ≤ ‖x‖` in the regimes `N - α < σ < N` and `N < σ`.
* `MeasureTheory.integrable_one_add_sq_rpow_neg_three_fourths_real`,
  `MeasureTheory.integrable_abs_sub_half_mul_add_sq_three_fourths_real`,
  `MeasureTheory.exists_integral_abs_sub_half_mul_add_sq_three_fourths_pos_le_real`,
  `MeasureTheory.exists_integral_abs_sub_half_mul_add_sq_three_eighths_pos_le_real`,
  `MeasureTheory.not_integrable_abs_rpow_neg_half_mul_one_add_sq_rpow_neg_quarter_real`,
  `MeasureTheory.not_integrable_one_add_sq_rpow_neg_half_real`,
  `MeasureTheory.not_integrable_abs_inv_mul_one_add_sq_inv_real`: standard Lean axioms positive and
  sharpness
  witnesses on `(ℝ, volume)`.

## References

* Roberta Filippucci, Marius Ghergu, *Higher order evolution inequalities with nonlinear
  convolution terms*, arXiv:2203.10911 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Metric Set TauCeti

section Helpers

private lemma nontrivial_of_lt_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα0 : 0 < α) (hαN : α < (Module.finrank ℝ E : ℝ)) : Nontrivial E := by
  have hN : 0 < Module.finrank ℝ E := by exact_mod_cast hα0.trans hαN
  exact not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    simp [Module.finrank_zero_of_subsingleton] at hN

private lemma div_pos_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a / b) ^ s = b ^ (-s) * a ^ s := by
  rw [div_eq_mul_inv, Real.mul_rpow ha (by positivity), Real.inv_rpow hb.le,
    ← Real.rpow_neg hb.le, mul_comm]

private lemma norm_sq_rpow_neg_half {E : Type*} [NormedAddCommGroup E] (y : E) (σ : ℝ) :
    (‖y‖ ^ 2) ^ (-σ / 2) = ‖y‖ ^ (-σ) := by
  rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul (norm_nonneg y)]
  congr 1
  ring

private lemma rpow_neg_le_mul_add_sq_rpow {lam R p : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hR : 1 ≤ R) (hp : 0 ≤ p) :
    R ^ (-p) ≤ (3 : ℝ) ^ (p / 2) * (lam + R ^ 2) ^ (-p / 2) := by
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hle : lam + R ^ 2 ≤ 3 * R ^ 2 := by linarith
  have hpos : 0 < lam + R ^ 2 := by positivity
  have hrpow : (3 * R ^ 2) ^ (-p / 2) ≤ (lam + R ^ 2) ^ (-p / 2) :=
    Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  have hRsq : (R ^ 2) ^ (-p / 2) = R ^ (-p) := by
    rw [← Real.rpow_two R, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [Real.mul_rpow (by norm_num) (by positivity), hRsq] at hrpow
  calc R ^ (-p) = (3 : ℝ) ^ (p / 2) * ((3 : ℝ) ^ (-p / 2) * R ^ (-p)) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num),
          show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero, one_mul]
    _ ≤ (3 : ℝ) ^ (p / 2) * (lam + R ^ 2) ^ (-p / 2) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

private lemma norm_sub_rpow_mul_add_norm_sq_rpow_le {E : Type*} [NormedAddCommGroup E]
    {α σ lam k : ℝ} {x y : E} (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hk : 0 < k)
    (hy : 0 < ‖y‖) (hxy : ‖y‖ / k ≤ ‖x - y‖) :
    ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ≤ k ^ α * ‖y‖ ^ (-α - σ) := by
  have h1 : ‖x - y‖ ^ (-α) ≤ (‖y‖ / k) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith)
  have h2 : (lam + ‖y‖ ^ 2) ^ (-σ / 2) ≤ ‖y‖ ^ (-σ) := by
    calc (lam + ‖y‖ ^ 2) ^ (-σ / 2)
        ≤ (‖y‖ ^ 2) ^ (-σ / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = ‖y‖ ^ (-σ) := norm_sq_rpow_neg_half y σ
  calc ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2)
      ≤ (‖y‖ / k) ^ (-α) * ‖y‖ ^ (-σ) := by gcongr
    _ = k ^ α * (‖y‖ ^ (-α) * ‖y‖ ^ (-σ)) := by
        rw [div_pos_rpow hy.le hk, neg_neg, mul_assoc]
    _ = k ^ α * ‖y‖ ^ (-α - σ) := by
        rw [← Real.rpow_add hy, ← sub_eq_add_neg]

private lemma closedBall_subset_ball_add {E : Type*} [NormedAddCommGroup E] {R : ℝ} (x : E) :
    closedBall (0 : E) R ⊆ ball x (R + ‖x‖ + 1) := fun y hy ↦ by
  rw [mem_closedBall, dist_zero_right] at hy
  rw [mem_ball, dist_eq_norm]
  calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
    _ < R + ‖x‖ + 1 := by linarith

private lemma integral_norm_rpow_compl_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E] {s R : ℝ}
    (hs : s < -(Module.finrank ℝ E : ℝ)) (hR : 0 < R) :
    ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂μ =
      (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / -((Module.finrank ℝ E : ℝ) + s)) := by
  let N := Module.finrank ℝ E
  have hN : 1 ≤ N := Module.finrank_pos
  let f : ℝ → ℝ := (Ioi R).indicator fun r ↦ r ^ s
  have hconv : ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂μ = ∫ x : E, f ‖x‖ ∂μ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    congr 1
    funext x
    simp [f, Set.indicator, mem_closedBall, dist_zero_right]
  have heq : EqOn (fun r : ℝ ↦ r ^ (N - 1) • f r)
      ((Ioi R).indicator fun r ↦ r ^ ((N : ℝ) - 1 + s)) (Ioi 0) := by
    intro r hr
    by_cases h : R < r
    · simp only [f, indicator_of_mem (show r ∈ Ioi R from h), smul_eq_mul]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hr]
    · simp [f, h]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (N - 1) • f r =
      R ^ ((N : ℝ) + s) / -((N : ℝ) + s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt (by linarith) hR]
    have hexp : (N : ℝ) - 1 + s + 1 = (N : ℝ) + s := by ring
    rw [hexp, neg_div, ← div_neg]
  rw [hconv, integral_fun_norm_addHaar μ f, hrad]
  simp only [nsmul_eq_mul, smul_eq_mul]
  simp [N, mul_assoc]

end Helpers

/-! ### 1. Integrability of regularized quadratic weights and Riesz convolutions -/

section Integrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For `σ > dim E` and `lam > 0`, the regularized quadratic weight
`y ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2)` is integrable with respect to any additive Haar measure on `E`.
-/
theorem integrable_lam_add_norm_sq_rpow {σ lam : ℝ}
    (hσ : (Module.finrank ℝ E : ℝ) < σ) (hlam : 0 < lam) :
    Integrable (fun y : E ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2)) μ := by
  have hcont : Continuous fun y : E ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2) :=
    Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by positivity)
  rcases subsingleton_or_nontrivial E with hE | hE
  · have huniv : closedBall (0 : E) 1 = univ :=
      eq_univ_of_forall fun y ↦ by simp [Subsingleton.elim y 0]
    rw [← integrableOn_univ, ← huniv]
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hN0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hσ0 : 0 < σ := hN0.trans hσ
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1), integrableOn_union]
  refine ⟨hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1), ?_⟩
  have htail : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-σ)) (closedBall (0 : E) 1)ᶜ μ :=
    (integrableOn_norm_rpow_compl_closedBall_iff (mu := μ) one_pos).mpr (by linarith)
  refine htail.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
  have hy1 : 1 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
  rw [Real.norm_of_nonneg (by positivity)]
  calc (lam + ‖y‖ ^ 2) ^ (-σ / 2)
      ≤ (‖y‖ ^ 2) ^ (-σ / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = ‖y‖ ^ (-σ) := norm_sq_rpow_neg_half y σ

/-- On a nontrivial finite-dimensional space with `0 < lam`, the regularized quadratic weight
`y ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2)` is integrable if and only if `dim E < σ`. -/
theorem integrable_lam_add_norm_sq_rpow_iff [Nontrivial E] {σ lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun y : E ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2)) μ ↔
      (Module.finrank ℝ E : ℝ) < σ := by
  refine ⟨fun h ↦ ?_, fun hσ ↦ integrable_lam_add_norm_sq_rpow hσ hlam⟩
  by_contra hns
  have hσN : σ ≤ (Module.finrank ℝ E : ℝ) := not_lt.mp hns
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have htail : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-N)) (closedBall (0 : E) 1)ᶜ μ := by
    refine ((h.integrableOn.const_mul ((lam + 1) ^ (N / 2))).mono'
      (by fun_prop : Measurable fun y : E ↦ ‖y‖ ^ (-N)).aestronglyMeasurable.restrict ?_)
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy1 : 1 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hy2 : 1 < ‖y‖ ^ 2 := one_lt_pow₀ hy1 (by norm_num)
    have hlam_le : lam + ‖y‖ ^ 2 ≤ (lam + 1) * ‖y‖ ^ 2 := by nlinarith
    have hexp : (-N / 2 : ℝ) ≤ -σ / 2 := by linarith
    have h1 : (lam + ‖y‖ ^ 2) ^ (-N / 2) ≤ (lam + ‖y‖ ^ 2) ^ (-σ / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have h2 : ((lam + 1) * ‖y‖ ^ 2) ^ (-N / 2) ≤ (lam + ‖y‖ ^ 2) ^ (-N / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlam_le (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity), norm_sq_rpow_neg_half y N] at h2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    calc ‖y‖ ^ (-N)
        = (lam + 1) ^ (N / 2) * ((lam + 1) ^ (-N / 2) * ‖y‖ ^ (-N)) := by
          rw [← mul_assoc, ← Real.rpow_add (by positivity),
            show N / 2 + -N / 2 = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ (lam + 1) ^ (N / 2) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
  exact lt_irrefl (-N) ((integrableOn_norm_rpow_compl_closedBall_iff (mu := μ) one_pos).mp htail)

/-- For `σ > dim E`, the weight `y ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2)` is integrable with respect to any
additive Haar measure on `E`. -/
theorem integrable_one_add_norm_sq_rpow {σ : ℝ} (hσ : (Module.finrank ℝ E : ℝ) < σ) :
    Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2)) μ :=
  integrable_lam_add_norm_sq_rpow hσ zero_lt_one

/-- For `0 < α < dim E`, `dim E - α < σ`, `0 < lam`, and any `x : E`, the Riesz–kernel convolution
integrand `y ↦ ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2)` is globally integrable on `E`. -/
theorem integrable_norm_sub_rpow_mul_add_norm_sq_rpow {α σ lam : ℝ}
    (hα0 : 0 < α) (hαN : α < (Module.finrank ℝ E : ℝ))
    (hσ : (Module.finrank ℝ E : ℝ) - α < σ) (hlam : 0 < lam) (x : E) :
    Integrable (fun y : E ↦ ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2)) μ := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα0 hαN
  have hσ0 : 0 < σ := by linarith
  set R : ℝ := 2 * ‖x‖ + 1
  have hRpos : 0 < R := by positivity
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2)) μ :=
    (by fun_prop : Measurable fun y : E ↦
      ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2)).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) R), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hloc : IntegrableOn (fun y : E ↦ lam ^ (-σ / 2) * ‖x - y‖ ^ (-α))
        (closedBall (0 : E) R) μ :=
      ((integrableOn_norm_sub_rpow_ball (mu := μ) (s := -α) (by linarith) x
        (R := R + ‖x‖ + 1)).mono_set (closedBall_subset_ball_add x)).const_mul _
    refine hloc.mono' hmeas.restrict ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : (lam + ‖y‖ ^ 2) ^ (-σ / 2) ≤ lam ^ (-σ / 2) :=
      Real.rpow_le_rpow_of_nonpos hlam (by linarith [sq_nonneg ‖y‖]) (by linarith)
    calc ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2)
        ≤ ‖x - y‖ ^ (-α) * lam ^ (-σ / 2) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (norm_nonneg _) _)
      _ = lam ^ (-σ / 2) * ‖x - y‖ ^ (-α) := mul_comm _ _
  · have htail : IntegrableOn (fun y : E ↦ (2 : ℝ) ^ α * ‖y‖ ^ (-α - σ))
        (closedBall (0 : E) R)ᶜ μ :=
      ((integrableOn_norm_rpow_compl_closedBall_iff (mu := μ) hRpos).mpr
        (by linarith)).const_mul _
    refine htail.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hyR : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
      have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by simpa [norm_sub_rev] using norm_sub_norm_le y x
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_sub_rpow_mul_add_norm_sq_rpow_le hα0.le hσ0.le hlam.le zero_lt_two
      (hRpos.trans hyR) hxy

/-- For `0 < α < dim E`, `dim E - α < σ`, `0 < lam`, and any `x : E`, the convolution integral
`∫ y, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ` is strictly positive. -/
theorem integral_norm_sub_rpow_mul_add_norm_sq_rpow_pos {α σ lam : ℝ}
    (hα0 : 0 < α) (hαN : α < (Module.finrank ℝ E : ℝ))
    (hσ : (Module.finrank ℝ E : ℝ) - α < σ) (hlam : 0 < lam) (x : E) :
    0 < ∫ y : E, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα0 hαN
  have hσ0 : 0 < σ := by linarith
  have hint := integrable_norm_sub_rpow_mul_add_norm_sq_rpow (μ := μ) hα0 hαN hσ hlam x
  set c : ℝ := (‖x‖ + 1) ^ (-α) * (lam + 1) ^ (-σ / 2)
  have hc : 0 < c := by positivity
  have hball_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hconst_int : Integrable ((ball (0 : E) 1).indicator fun _ : E ↦ c) μ :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hpos_int : 0 < ∫ y : E, (ball (0 : E) 1).indicator (fun _ : E ↦ c) y ∂μ := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    exact mul_pos hball_pos hc
  refine hpos_int.trans_le (integral_mono_ae hconst_int hint ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := μ) x)] with y hyx
  by_cases hy : y ∈ ball (0 : E) 1
  · rw [indicator_of_mem hy]
    rw [mem_ball, dist_zero_right] at hy
    have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyx h.symm)
    have hxy_le : ‖x - y‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_le x y]
    have h1 : (‖x‖ + 1) ^ (-α) ≤ ‖x - y‖ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hxy0 hxy_le (by linarith)
    have h2 : (lam + 1) ^ (-σ / 2) ≤ (lam + ‖y‖ ^ 2) ^ (-σ / 2) := by
      have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    dsimp only [c]
    gcongr
  · rw [indicator_of_notMem hy]
    positivity

end Integrability

/-! ### 2. Unit-ball uniform bound and exterior convolution decay -/

section DecayEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Uniform unit-ball bound**: for `0 < α < dim E` and `dim E - α < σ`, there exists `C > 0`
such that `∫ y, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤ C` uniformly for all `1 ≤ lam`
and `‖x‖ ≤ 1`. -/
theorem exists_norm_le_one_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le
    {α σ : ℝ} (hα0 : 0 < α) (hαN : α < (Module.finrank ℝ E : ℝ))
    (hσ : (Module.finrank ℝ E : ℝ) - α < σ) :
    ∃ C > 0, ∀ (lam : ℝ), 1 ≤ lam → ∀ x : E, ‖x‖ ≤ 1 →
      ∫ y : E, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤ C := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα0 hαN
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN0 : 0 < N := hα0.trans hαN
  have hσ0 : 0 < σ := by linarith
  have hNα : 0 < N - α := by linarith
  have hden : 0 < α + σ - N := by linarith
  have hball_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set C₁ : ℝ := N * μ.real (ball (0 : E) 1) * ((4 : ℝ) ^ (N - α) / (N - α))
  set C₂ : ℝ := (2 : ℝ) ^ α *
    (N * μ.real (ball (0 : E) 1) * ((2 : ℝ) ^ (N - α - σ) / (α + σ - N)))
  refine ⟨C₁ + C₂, by dsimp only [C₁, C₂]; positivity, fun lam hlam x hx ↦ ?_⟩
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hint := integrable_norm_sub_rpow_mul_add_norm_sq_rpow (μ := μ) hα0 hαN hσ hlam0 x
  rw [← integral_add_compl (isClosed_closedBall (x := (0 : E)) (ε := 2)).measurableSet hint]
  refine add_le_add ?_ ?_
  · have hsub : closedBall (0 : E) 2 ⊆ ball x 4 :=
      (closedBall_subset_ball_add x).trans (ball_subset_ball (by linarith))
    have hball_int : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-α)) (ball x 4) μ :=
      integrableOn_norm_sub_rpow_ball (by linarith) x
    calc ∫ y in closedBall (0 : E) 2, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
        ≤ ∫ y in closedBall (0 : E) 2, ‖x - y‖ ^ (-α) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn (hball_int.mono_set hsub)
            isClosed_closedBall.measurableSet fun y _ ↦ ?_
          have hle1 : (lam + ‖y‖ ^ 2) ^ (-σ / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖y‖]) (by linarith)
          simpa using mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (norm_nonneg (x - y)) _)
      _ ≤ ∫ y in ball x 4, ‖x - y‖ ^ (-α) ∂μ :=
          setIntegral_mono_set hball_int
            (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
      _ = C₁ := by
          rw [integral_norm_sub_rpow_ball (by linarith) (by positivity) x]
          simp only [C₁, N, ← sub_eq_add_neg]
  · have htail_int : IntegrableOn (fun y : E ↦ (2 : ℝ) ^ α * ‖y‖ ^ (-α - σ))
        (closedBall (0 : E) 2)ᶜ μ :=
      ((integrableOn_norm_rpow_compl_closedBall_iff (mu := μ) (by norm_num)).mpr
        (by linarith)).const_mul _
    calc ∫ y in (closedBall (0 : E) 2)ᶜ,
            ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
        ≤ ∫ y in (closedBall (0 : E) 2)ᶜ, (2 : ℝ) ^ α * ‖y‖ ^ (-α - σ) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn htail_int
            isClosed_closedBall.measurableSet.compl fun y hy ↦ ?_
          have hy2 : 2 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
          have hxy : ‖y‖ / 2 ≤ ‖x - y‖ := by
            have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
              simpa [norm_sub_rev] using norm_sub_norm_le y x
            linarith
          exact norm_sub_rpow_mul_add_norm_sq_rpow_le hα0.le hσ0.le hlam0.le zero_lt_two
            (by linarith) hxy
      _ = C₂ := by
          rw [integral_const_mul, integral_norm_rpow_compl_closedBall (by linarith) (by norm_num)]
          have h1 : N + (-α - σ) = N - α - σ := by ring
          have h2 : -(N - α - σ) = α + σ - N := by ring
          simp only [C₂, N, h1, h2]

private lemma integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_inner_add {α σ : ℝ}
    (hα0 : 0 < α) (hαN : α < (Module.finrank ℝ E : ℝ))
    (hσ : (Module.finrank ℝ E : ℝ) - α < σ) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 0 < lam → ∀ ⦃x : E⦄, 1 ≤ ‖x‖ →
      ∫ y : E, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤
        (2 : ℝ) ^ α * ‖x‖ ^ (-α) *
          (∫ y in ball (0 : E) (‖x‖ / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ) +
        C * ‖x‖ ^ ((Module.finrank ℝ E : ℝ) - α - σ) := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα0 hαN
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN0 : 0 < N := hα0.trans hαN
  have hσ0 : 0 < σ := by linarith
  have hNα : 0 < N - α := by linarith
  have hden : 0 < α + σ - N := by linarith
  have hball_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set C₂ : ℝ := (2 : ℝ) ^ (σ + α - N) * (N * μ.real (ball (0 : E) 1) / (N - α))
  set C₃ : ℝ := (3 : ℝ) ^ α * (2 : ℝ) ^ (α + σ - N) *
    (N * μ.real (ball (0 : E) 1) / (α + σ - N))
  refine ⟨C₂ + C₃, by dsimp only [C₂, C₃]; positivity, fun lam hlam x hx ↦ ?_⟩
  set R : ℝ := ‖x‖
  have hRpos : 0 < R := zero_lt_one.trans_le hx
  have hR2pos : 0 < R / 2 := by positivity
  set A₁ : Set E := closedBall (0 : E) (R / 2)
  set A₂ : Set E := ball x (R / 2)
  have hA₁m : MeasurableSet A₁ := isClosed_closedBall.measurableSet
  have hA₂m : MeasurableSet A₂ := measurableSet_ball
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_closedBall, dist_zero_right] at hy₁
    rw [mem_ball, dist_eq_norm] at hy₂
    have htri : R ≤ ‖y‖ + ‖y - x‖ := by
      simpa [R, norm_sub_rev] using norm_le_norm_add_norm_sub' x y
    linarith
  have hint := integrable_norm_sub_rpow_mul_add_norm_sq_rpow (μ := μ) hα0 hαN hσ hlam x
  rw [← integral_add_compl (hA₁m.union hA₂m) hint,
    setIntegral_union hdisj hA₂m hint.integrableOn hint.integrableOn,
    add_assoc, add_mul]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · have hw_int : IntegrableOn (fun y : E ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2)) A₁ μ :=
      (Continuous.rpow_const (by fun_prop) fun y ↦
        Or.inl (by positivity)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    calc ∫ y in A₁, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
        ≤ ∫ y in A₁, ((2 : ℝ) ^ α * R ^ (-α)) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn (hw_int.const_mul _) hA₁m fun y hy ↦ ?_
          rw [mem_closedBall, dist_zero_right] at hy
          have hxy : R / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
          have h1 : ‖x - y‖ ^ (-α) ≤ (R / 2) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hR2pos hxy (by linarith)
          rw [div_pos_rpow hRpos.le zero_lt_two, neg_neg] at h1
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ α * R ^ (-α) *
            ∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ := by
          rw [integral_const_mul, setIntegral_congr_set (μ.addHaar_closedBall_ae_eq_ball 0 (R / 2))]
  · have hker_int : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-α)) A₂ μ :=
      integrableOn_norm_sub_rpow_ball (by linarith) x
    calc ∫ y in A₂, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
        ≤ ∫ y in A₂, (R / 2) ^ (-σ) * ‖x - y‖ ^ (-α) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn (hker_int.const_mul _) hA₂m fun y hy ↦ ?_
          rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
          have hyR : R / 2 ≤ ‖y‖ := by
            have htri : R - ‖x - y‖ ≤ ‖y‖ := by simpa [R] using norm_sub_norm_le x (x - y)
            linarith
          have hy0 : 0 < ‖y‖ := hR2pos.trans_le hyR
          have h1 : (lam + ‖y‖ ^ 2) ^ (-σ / 2) ≤ (R / 2) ^ (-σ) := by
            calc (lam + ‖y‖ ^ 2) ^ (-σ / 2)
                ≤ (‖y‖ ^ 2) ^ (-σ / 2) :=
                  Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy0) (by linarith) (by linarith)
              _ = ‖y‖ ^ (-σ) := norm_sq_rpow_neg_half y σ
              _ ≤ (R / 2) ^ (-σ) := Real.rpow_le_rpow_of_nonpos hR2pos hyR (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (R / 2) ^ (-σ) * (N * μ.real (ball (0 : E) 1) * ((R / 2) ^ (N - α) / (N - α))) := by
          rw [integral_const_mul, integral_norm_sub_rpow_ball (by linarith) hR2pos.le x]
          simp only [N, ← sub_eq_add_neg]
      _ = C₂ * R ^ (N - α - σ) := by
          have hpow : (R / 2) ^ (-σ) * (R / 2) ^ (N - α) =
              (2 : ℝ) ^ (σ + α - N) * R ^ (N - α - σ) := by
            rw [← Real.rpow_add hR2pos, show -σ + (N - α) = N - α - σ by ring,
              div_pos_rpow hRpos.le zero_lt_two,
              show -(N - α - σ) = σ + α - N by ring]
          simp only [C₂]
          calc (R / 2) ^ (-σ) * (N * μ.real (ball (0 : E) 1) * ((R / 2) ^ (N - α) / (N - α)))
              = (N * μ.real (ball (0 : E) 1) / (N - α)) * ((R / 2) ^ (-σ) * (R / 2) ^ (N - α)) :=
                by ring
            _ = _ := by rw [hpow]; ring
  · have hsub : (A₁ ∪ A₂)ᶜ ⊆ A₁ᶜ := compl_subset_compl.mpr subset_union_left
    have htail_int : IntegrableOn (fun y : E ↦ (3 : ℝ) ^ α * ‖y‖ ^ (-α - σ)) A₁ᶜ μ :=
      ((integrableOn_norm_rpow_compl_closedBall_iff (mu := μ) hR2pos).mpr
        (by linarith)).const_mul _
    calc ∫ y in (A₁ ∪ A₂)ᶜ, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
        ≤ ∫ y in (A₁ ∪ A₂)ᶜ, (3 : ℝ) ^ α * ‖y‖ ^ (-α - σ) ∂μ := by
          refine setIntegral_mono_on hint.integrableOn (htail_int.mono_set hsub)
            (hA₁m.union hA₂m).compl fun y hy ↦ ?_
          have hy₁ : R / 2 < ‖y‖ := by
            have hny : y ∉ A₁ := fun h ↦ hy (Or.inl h)
            simpa [A₁, mem_closedBall, dist_zero_right] using hny
          have hy₂ : R / 2 ≤ ‖x - y‖ := by
            have hny : y ∉ A₂ := fun h ↦ hy (Or.inr h)
            simpa [A₂, mem_ball, dist_eq_norm, norm_sub_rev] using hny
          have hxy : ‖y‖ / 3 ≤ ‖x - y‖ := by
            have htri : ‖y‖ ≤ R + ‖x - y‖ := by simpa [R] using norm_sub_le x (x - y)
            linarith
          exact norm_sub_rpow_mul_add_norm_sq_rpow_le hα0.le hσ0.le hlam.le (by norm_num)
            (hR2pos.trans hy₁) hxy
      _ ≤ ∫ y in A₁ᶜ, (3 : ℝ) ^ α * ‖y‖ ^ (-α - σ) ∂μ :=
          setIntegral_mono_set htail_int
            (ae_of_all _ fun y ↦ by positivity) hsub.eventuallySubset
      _ = C₃ * R ^ (N - α - σ) := by
          rw [integral_const_mul, integral_norm_rpow_compl_closedBall (by linarith) hR2pos]
          have h1 : N + (-α - σ) = N - α - σ := by ring
          have h2 : -(N - α - σ) = α + σ - N := by ring
          have h3 : (R / 2) ^ (N - α - σ) = (2 : ℝ) ^ (α + σ - N) * R ^ (N - α - σ) := by
            rw [div_pos_rpow hRpos.le zero_lt_two, show -(N - α - σ) = α + σ - N by ring]
          simp only [C₃, N, h1, h2, h3]
          ring

/-- **Uniform exterior Riesz-kernel convolution decay (subcritical regime `N - α < σ < N`)**:
for `0 < α < dim E` and `dim E - α < σ < dim E`, there exists `C > 0` independent of
`lam ∈ [1, 2]` and `x` (`1 ≤ ‖x‖`) such that
`∫ y, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤ C * (lam + ‖x‖ ^ 2) ^ ((dim E - α - σ) / 2)`.
-/
theorem exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_lt {α σ : ℝ}
    (hα0 : 0 < α) (hαN : α < (Module.finrank ℝ E : ℝ))
    (hσ0 : (Module.finrank ℝ E : ℝ) - α < σ)
    (hσN : σ < (Module.finrank ℝ E : ℝ)) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → lam ≤ 2 → ∀ ⦃x : E⦄, 1 ≤ ‖x‖ →
      ∫ y : E, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤
        C * (lam + ‖x‖ ^ 2) ^ (((Module.finrank ℝ E : ℝ) - α - σ) / 2) := by
  have hnt : Nontrivial E := nontrivial_of_lt_finrank hα0 hαN
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN0 : 0 < N := hα0.trans hαN
  have hσ_pos : 0 < σ := by linarith
  have hNσ : 0 < N - σ := by linarith
  have hball_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_out, hC_out, hout⟩ :=
    integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_inner_add (μ := μ) hα0 hαN hσ0
  set C_in : ℝ := (2 : ℝ) ^ α * (N * μ.real (ball (0 : E) 1) * ((2 : ℝ) ^ (σ - N) / (N - σ)))
  set C : ℝ := (C_in + C_out) * (3 : ℝ) ^ ((α + σ - N) / 2)
  refine ⟨C, by dsimp only [C, C_in]; positivity, fun lam hlam1 hlam2 x hx ↦ ?_⟩
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam1
  set R : ℝ := ‖x‖
  have hRpos : 0 < R := zero_lt_one.trans_le hx
  have hinner : ∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤
      N * μ.real (ball (0 : E) 1) * ((R / 2) ^ (N - σ) / (N - σ)) := by
    have hw_int : IntegrableOn (fun y : E ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2))
        (ball (0 : E) (R / 2)) μ :=
      (Continuous.rpow_const (by fun_prop) fun y ↦
        Or.inl (by positivity)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
    calc ∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
        ≤ ∫ y in ball (0 : E) (R / 2), ‖y‖ ^ (-σ) ∂μ := by
          refine setIntegral_mono_ae hw_int (integrableOn_norm_rpow_ball (by linarith)) ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := μ) (0 : E))] with y hy
          calc (lam + ‖y‖ ^ 2) ^ (-σ / 2)
              ≤ (‖y‖ ^ 2) ^ (-σ / 2) :=
                Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hy))
                  (by linarith) (by linarith)
            _ = ‖y‖ ^ (-σ) := norm_sq_rpow_neg_half y σ
      _ = N * μ.real (ball (0 : E) 1) * ((R / 2) ^ (N - σ) / (N - σ)) := by
          rw [integral_norm_rpow_ball (by linarith) (by positivity)]
          simp only [N, ← sub_eq_add_neg]
  have hterm1 : (2 : ℝ) ^ α * R ^ (-α) *
      (∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ) ≤
      C_in * R ^ (N - α - σ) := by
    have hpow : R ^ (-α) * R ^ (N - σ) = R ^ (N - α - σ) := by
      rw [← Real.rpow_add hRpos]
      congr 1
      ring
    have heq : (2 : ℝ) ^ α * R ^ (-α) *
        (N * μ.real (ball (0 : E) 1) * ((R / 2) ^ (N - σ) / (N - σ))) =
        C_in * R ^ (N - α - σ) := by
      simp only [C_in]
      rw [div_pos_rpow hRpos.le zero_lt_two, neg_sub, ← hpow]
      ring
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq heq
  have hrpow : R ^ (N - α - σ) ≤
      (3 : ℝ) ^ ((α + σ - N) / 2) * (lam + R ^ 2) ^ ((N - α - σ) / 2) := by
    have hle := rpow_neg_le_mul_add_sq_rpow hlam0.le hlam2 hx (show 0 ≤ α + σ - N by linarith)
    simpa only [show -(α + σ - N) = N - α - σ by ring,
      show -(α + σ - N) / 2 = (N - α - σ) / 2 by ring] using hle
  calc ∫ y : E, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
      ≤ (2 : ℝ) ^ α * R ^ (-α) *
          (∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ) +
        C_out * R ^ (N - α - σ) := hout hlam0 hx
    _ ≤ (C_in + C_out) * R ^ (N - α - σ) := by linarith
    _ ≤ C * (lam + R ^ 2) ^ ((N - α - σ) / 2) := by
        simp only [C, mul_assoc]
        exact mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- **Uniform exterior Riesz-kernel convolution decay (supercritical regime `N < σ`)**:
for `0 < α < dim E` and `dim E < σ`, there exists `C > 0` independent of `lam ∈ [1, 2]` and `x`
(`1 ≤ ‖x‖`) such that
`∫ y, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤ C * (lam + ‖x‖ ^ 2) ^ (-α / 2)`. -/
theorem exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_gt {α σ : ℝ}
    (hα0 : 0 < α) (hαN : α < (Module.finrank ℝ E : ℝ))
    (hσN : (Module.finrank ℝ E : ℝ) < σ) :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → lam ≤ 2 → ∀ ⦃x : E⦄, 1 ≤ ‖x‖ →
      ∫ y : E, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤
        C * (lam + ‖x‖ ^ 2) ^ (-α / 2) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hσ0 : N - α < σ := by linarith
  obtain ⟨C_out, hC_out, hout⟩ :=
    integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_inner_add (μ := μ) hα0 hαN hσ0
  have hint_w : Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2)) μ :=
    integrable_one_add_norm_sq_rpow hσN
  set I_w : ℝ := ∫ y : E, (1 + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
  have hI_w : 0 ≤ I_w := integral_nonneg fun y ↦ by positivity
  set C_in : ℝ := (2 : ℝ) ^ α * I_w
  set C : ℝ := (C_in + C_out) * (3 : ℝ) ^ (α / 2)
  refine ⟨C, by dsimp only [C, C_in]; positivity, fun lam hlam1 hlam2 x hx ↦ ?_⟩
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam1
  set R : ℝ := ‖x‖
  have hinner : ∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ ≤ I_w := by
    have hw_int : IntegrableOn (fun y : E ↦ (lam + ‖y‖ ^ 2) ^ (-σ / 2))
        (ball (0 : E) (R / 2)) μ :=
      (integrable_lam_add_norm_sq_rpow hσN hlam0).integrableOn
    calc ∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
        ≤ ∫ y in ball (0 : E) (R / 2), (1 + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ := by
          refine setIntegral_mono_on hw_int hint_w.integrableOn measurableSet_ball fun y _ ↦ ?_
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ ≤ I_w := setIntegral_le_integral hint_w (ae_of_all _ fun y ↦ by positivity)
  have hrpow_cmp : R ^ (N - α - σ) ≤ R ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hrpow : R ^ (-α) ≤ (3 : ℝ) ^ (α / 2) * (lam + R ^ 2) ^ (-α / 2) :=
    rpow_neg_le_mul_add_sq_rpow hlam0.le hlam2 hx hα0.le
  calc ∫ y : E, ‖x - y‖ ^ (-α) * (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ
      ≤ (2 : ℝ) ^ α * R ^ (-α) *
          (∫ y in ball (0 : E) (R / 2), (lam + ‖y‖ ^ 2) ^ (-σ / 2) ∂μ) +
        C_out * R ^ (N - α - σ) := hout hlam0 hx
    _ ≤ (2 : ℝ) ^ α * R ^ (-α) * I_w + C_out * R ^ (-α) := by gcongr
    _ = (C_in + C_out) * R ^ (-α) := by simp only [C_in]; ring
    _ ≤ C * (lam + R ^ 2) ^ (-α / 2) := by
        simp only [C, mul_assoc]
        exact mul_le_mul_of_nonneg_left hrpow (by positivity)

end DecayEstimates

/-! ### 3. standard Lean axioms positive and sharpness witnesses on `(ℝ, volume)` -/

section Witnesses

/-- Positive integrability witness on `(ℝ, volume)` (`dim ℝ = 1`): `(1 + y ^ 2) ^ (-3 / 4)` is
Lebesgue integrable. -/
theorem integrable_one_add_sq_rpow_neg_three_fourths_real :
    Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-3 / 4 : ℝ)) volume := by
  have h := integrable_one_add_norm_sq_rpow (E := ℝ) (μ := volume) (σ := 3 / 2)
    (by simp; norm_num)
  simpa only [Real.norm_eq_abs, sq_abs, show -(3 / 2 : ℝ) / 2 = (-3 / 4 : ℝ) by norm_num] using h

/-- Positive convolution integrability witness on `(ℝ, volume)` (`α = 1 / 2`, `σ = 3 / 2`):
`y ↦ |x - y| ^ (-1 / 2) * (lam + y ^ 2) ^ (-3 / 4)` is integrable for every `lam > 0` and
`x : ℝ`. -/
theorem integrable_abs_sub_half_mul_add_sq_three_fourths_real {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) :
    Integrable (fun y : ℝ ↦ |x - y| ^ (-1 / 2 : ℝ) * (lam + y ^ 2) ^ (-3 / 4 : ℝ)) volume := by
  have h := integrable_norm_sub_rpow_mul_add_norm_sq_rpow (E := ℝ) (μ := volume)
    (α := 1 / 2) (σ := 3 / 2) (by norm_num) (by simp; norm_num) (by simp; norm_num) hlam x
  simpa only [Real.norm_eq_abs, sq_abs, show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num,
    show -(3 / 2 : ℝ) / 2 = (-3 / 4 : ℝ) by norm_num] using h

/-- Positive and supercritical decay witness on `(ℝ, volume)` (`α = 1 / 2`, `σ = 3 / 2 > 1`):
the convolution integral is strictly positive and decays at rate `(lam + x ^ 2) ^ (-1 / 4)`
uniformly for `1 ≤ lam ≤ 2` and `1 ≤ |x|`. -/
theorem exists_integral_abs_sub_half_mul_add_sq_three_fourths_pos_le_real :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → lam ≤ 2 → ∀ ⦃x : ℝ⦄, 1 ≤ |x| →
      0 < ∫ y : ℝ, |x - y| ^ (-1 / 2 : ℝ) * (lam + y ^ 2) ^ (-3 / 4 : ℝ) ∧
        ∫ y : ℝ, |x - y| ^ (-1 / 2 : ℝ) * (lam + y ^ 2) ^ (-3 / 4 : ℝ) ≤
          C * (lam + x ^ 2) ^ (-1 / 4 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_gt (E := ℝ) (μ := volume)
      (α := 1 / 2) (σ := 3 / 2) (by norm_num) (by simp; norm_num) (by simp; norm_num)
  refine ⟨C, hC, fun lam hlam1 hlam2 x hx ↦ ⟨?_, ?_⟩⟩
  · have hpos := integral_norm_sub_rpow_mul_add_norm_sq_rpow_pos (E := ℝ) (μ := volume)
      (α := 1 / 2) (σ := 3 / 2) (by norm_num) (by simp; norm_num) (by simp; norm_num)
      (zero_lt_one.trans_le hlam1) x
    simpa only [Real.norm_eq_abs, sq_abs, show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num,
      show -(3 / 2 : ℝ) / 2 = (-3 / 4 : ℝ) by norm_num] using hpos
  · have hb := hbound hlam1 hlam2 hx
    simpa only [Real.norm_eq_abs, sq_abs, show (-1 / 2 : ℝ) / 2 = (-1 / 4 : ℝ) by norm_num,
      show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num,
      show -(3 / 2 : ℝ) / 2 = (-3 / 4 : ℝ) by norm_num] using hb

/-- Positive and subcritical decay witness on `(ℝ, volume)` (`α = 1 / 2`, `σ = 3 / 4 ∈ (1/2, 1)`):
the convolution integral is strictly positive and decays at rate `(lam + x ^ 2) ^ (-1 / 8)`
uniformly for `1 ≤ lam ≤ 2` and `1 ≤ |x|`. -/
theorem exists_integral_abs_sub_half_mul_add_sq_three_eighths_pos_le_real :
    ∃ C > 0, ∀ ⦃lam : ℝ⦄, 1 ≤ lam → lam ≤ 2 → ∀ ⦃x : ℝ⦄, 1 ≤ |x| →
      0 < ∫ y : ℝ, |x - y| ^ (-1 / 2 : ℝ) * (lam + y ^ 2) ^ (-3 / 8 : ℝ) ∧
        ∫ y : ℝ, |x - y| ^ (-1 / 2 : ℝ) * (lam + y ^ 2) ^ (-3 / 8 : ℝ) ≤
          C * (lam + x ^ 2) ^ (-1 / 8 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_integral_norm_sub_rpow_mul_add_norm_sq_rpow_le_lt (E := ℝ) (μ := volume)
      (α := 1 / 2) (σ := 3 / 4) (by norm_num) (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num)
  refine ⟨C, hC, fun lam hlam1 hlam2 x hx ↦ ⟨?_, ?_⟩⟩
  · have hpos := integral_norm_sub_rpow_mul_add_norm_sq_rpow_pos (E := ℝ) (μ := volume)
      (α := 1 / 2) (σ := 3 / 4) (by norm_num) (by simp; norm_num) (by simp; norm_num)
      (zero_lt_one.trans_le hlam1) x
    simpa only [Real.norm_eq_abs, sq_abs, show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num,
      show -(3 / 4 : ℝ) / 2 = (-3 / 8 : ℝ) by norm_num] using hpos
  · have hb := hbound hlam1 hlam2 hx
    simpa only [Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.cast_one,
      show -(1 / 2 : ℝ) = (-1 / 2 : ℝ) by norm_num,
      show -(3 / 4 : ℝ) / 2 = (-3 / 8 : ℝ) by norm_num,
      show (1 - 1 / 2 - 3 / 4 : ℝ) / 2 = (-1 / 8 : ℝ) by norm_num] using hb

/-- Sharpness witness for `N - α < σ`: on `(ℝ, volume)` (`dim ℝ = 1`), at the borderline
`α = 1 / 2`, `σ = 1 / 2 = 1 - α`, the function `y ↦ |y| ^ (-1 / 2) * (1 + y ^ 2) ^ (-1 / 4)`
is not Lebesgue integrable. -/
theorem not_integrable_abs_rpow_neg_half_mul_one_add_sq_rpow_neg_quarter_real :
    ¬ Integrable (fun y : ℝ ↦ |y| ^ (-1 / 2 : ℝ) * (1 + y ^ 2) ^ (-1 / 4 : ℝ)) volume := by
  intro hint
  have htail : IntegrableOn (fun y : ℝ ↦ ‖y‖ ^ (-1 : ℝ)) (closedBall (0 : ℝ) 1)ᶜ volume := by
    refine ((hint.integrableOn.const_mul ((2 : ℝ) ^ (1 / 4 : ℝ))).mono'
      (by fun_prop : Measurable fun y : ℝ ↦ ‖y‖ ^ (-1 : ℝ)).aestronglyMeasurable.restrict ?_)
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy1 : 1 < |y| := by simpa [mem_closedBall, dist_zero_right] using hy
    have hy0 : 0 < |y| := zero_lt_one.trans hy1
    have hy2 : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith [sq_abs y]
    have hpow1 : (2 * y ^ 2) ^ (-1 / 4 : ℝ) ≤ (1 + y ^ 2) ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hy2 (by norm_num)
    have hpow2 : (2 * y ^ 2) ^ (-1 / 4 : ℝ) = (2 : ℝ) ^ (-1 / 4 : ℝ) * |y| ^ (-1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← sq_abs y, ← Real.rpow_two |y|,
        ← Real.rpow_mul hy0.le]
      norm_num
    have hprod : |y| ^ (-1 / 2 : ℝ) * |y| ^ (-1 / 2 : ℝ) = |y| ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hy0]
      norm_num
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), Real.norm_eq_abs]
    calc |y| ^ (-1 : ℝ)
        = (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-1 / 4 : ℝ) *
            (|y| ^ (-1 / 2 : ℝ) * |y| ^ (-1 / 2 : ℝ))) := by
          rw [hprod, ← mul_assoc, ← Real.rpow_add zero_lt_two,
            show (1 / 4 : ℝ) + -1 / 4 = 0 by ring, Real.rpow_zero, one_mul]
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (|y| ^ (-1 / 2 : ℝ) * (2 * y ^ 2) ^ (-1 / 4 : ℝ)) := by
          rw [hpow2]; ring
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (|y| ^ (-1 / 2 : ℝ) * (1 + y ^ 2) ^ (-1 / 4 : ℝ)) := by gcongr
  exact lt_irrefl (-1 : ℝ)
    (by simpa using (integrableOn_norm_rpow_compl_closedBall_iff (E := ℝ) (mu := volume)
      (s := -1) one_pos).mp htail)

/-- Sharpness witness for `dim E < σ`: on `(ℝ, volume)` (`dim ℝ = 1`), at the borderline
`σ = 1`, `(1 + y ^ 2) ^ (-1 / 2)` is not Lebesgue integrable. -/
theorem not_integrable_one_add_sq_rpow_neg_half_real :
    ¬ Integrable (fun y : ℝ ↦ (1 + y ^ 2) ^ (-1 / 2 : ℝ)) volume := by
  have h := (integrable_lam_add_norm_sq_rpow_iff (E := ℝ) (μ := volume) (σ := 1) (lam := 1)
    zero_lt_one).not.mpr (by simp)
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Sharpness witness for `α < dim E`: on `(ℝ, volume)` (`dim ℝ = 1`), at the borderline
`α = 1`, `σ = 2`, the function `y ↦ |y| ^ (-1) * (1 + y ^ 2) ^ (-1)` is not Lebesgue integrable. -/
theorem not_integrable_abs_inv_mul_one_add_sq_inv_real :
    ¬ Integrable (fun y : ℝ ↦ |y| ^ (-1 : ℝ) * (1 + y ^ 2) ^ (-1 : ℝ)) volume := by
  intro hint
  have hball : IntegrableOn (fun y : ℝ ↦ ‖y‖ ^ (-1 : ℝ)) (ball (0 : ℝ) 1) volume := by
    refine ((hint.integrableOn.const_mul 2).mono'
      (by fun_prop : Measurable fun y : ℝ ↦ ‖y‖ ^ (-1 : ℝ)).aestronglyMeasurable.restrict ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy1 : |y| < 1 := by simpa [mem_ball, dist_zero_right] using hy
    have hy2 : 1 + y ^ 2 ≤ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    have hpow : (2 : ℝ) ^ (-1 : ℝ) ≤ (1 + y ^ 2) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hy2 (by norm_num)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), Real.norm_eq_abs]
    calc |y| ^ (-1 : ℝ) = 2 * (|y| ^ (-1 : ℝ) * (2 : ℝ) ^ (-1 : ℝ)) := by norm_num; ring
      _ ≤ 2 * (|y| ^ (-1 : ℝ) * (1 + y ^ 2) ^ (-1 : ℝ)) := by gcongr
  exact lt_irrefl (-1 : ℝ)
    (by simpa using (integrableOn_norm_rpow_ball_iff (E := ℝ) (mu := volume)
      (s := -1) one_pos).mp hball)

end Witnesses

end MeasureTheory
