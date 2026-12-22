/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.Cumulant
public import PaperLib.Probability.RandomMatrixUniversality.CumulantExpansion
public import TauCeti.Probability.Distributions.StudentT.Moments

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Pearson Kurtosis and Excess Kurtosis

This module defines Pearson kurtosis `ProbabilityTheory.pearsonKurtosis` and excess kurtosis
`ProbabilityTheory.excessKurtosis` for real-valued random variables on arbitrary measure spaces
`(Ω, mΩ, μ)`, proves invariance and Cauchy--Schwarz bounds, characterizes sub-, meso-, and
super-kurtotic regimes via cumulants, and evaluates Pearson kurtosis for Gaussian, Rademacher, and
Student-$t_r$ distributions. (For Pearson linear correlation `ProbabilityTheory.pearsonCorr`, see
`PaperLib.Statistics.Dependence.Correlation`.)

## Main declarations

* `ProbabilityTheory.pearsonKurtosis`, `ProbabilityTheory.excessKurtosis`: Pearson kurtosis
  $\mu_4 / \sigma^4$ and excess kurtosis $\mu_4 / \sigma^4 - 3$.
* `ProbabilityTheory.pearsonKurtosis_affine`, `ProbabilityTheory.one_le_pearsonKurtosis`,
  `ProbabilityTheory.excessKurtosis_eq_fourthCumulant_div_sq`: affine invariance, Cauchy--Schwarz
  lower bound $\kappa \ge 1$, and exact excess-kurtosis cumulant formula $\kappa_4 / \kappa_2^2$.
* `ProbabilityTheory.pearsonKurtosis_id_gaussianReal`,
  `ProbabilityTheory.pearsonKurtosis_id_rademacherMeasure`,
  `ProbabilityTheory.integral_pow_four_studentTMeasure`,
  `ProbabilityTheory.pearsonKurtosis_id_studentTMeasure`: exact evaluations for Gaussian ($3$),
  Rademacher ($1$), and Student-$t_r$ ($(3r-6)/(r-4)$ for $r > 4$) laws, together with sharp
  regime separation witnesses.

## References

* John Fry, Mark Austin, Silvio Fanzon, *Elementary econometric and strategic analysis of
  curling matches*, arXiv:2406.18601 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Definitions and basic congruence API -/

section Definitions

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Pearson kurtosis $\mu_4(X; \mu) / \mathrm{Var}(X; \mu)^2$ of a real-valued random variable
`X : Ω → ℝ` under a measure `μ`. -/
def pearsonKurtosis (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 4 μ / variance X μ ^ 2

/-- Definitional unfolding of `ProbabilityTheory.pearsonKurtosis`. -/
theorem pearsonKurtosis_def (X : Ω → ℝ) (μ : Measure Ω) :
    pearsonKurtosis X μ = centralMoment X 4 μ / variance X μ ^ 2 := by
  rfl

/-- Excess kurtosis $\mu_4(X; \mu) / \mathrm{Var}(X; \mu)^2 - 3$ of a real-valued random variable
`X : Ω → ℝ` under a measure `μ`. -/
def excessKurtosis (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  pearsonKurtosis X μ - 3

/-- Definitional unfolding of `ProbabilityTheory.excessKurtosis`. -/
theorem excessKurtosis_def (X : Ω → ℝ) (μ : Measure Ω) :
    excessKurtosis X μ = pearsonKurtosis X μ - 3 := by
  rfl

/-- Almost-everywhere equal observables have identical Pearson kurtosis. -/
theorem pearsonKurtosis_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    pearsonKurtosis X μ = pearsonKurtosis Y μ := by
  rw [pearsonKurtosis_def, pearsonKurtosis_def, centralMoment_congr_ae hXY, variance_congr hXY]

/-- Pearson kurtosis of `X` under `μ` equals Pearson kurtosis of `id` under `μ.map X`. -/
theorem pearsonKurtosis_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    pearsonKurtosis id (μ.map X) = pearsonKurtosis X μ := by
  have hmean : ∫ x : ℝ, x ∂μ.map X = μ[X] := by
    simpa [id_eq] using integral_map hX aestronglyMeasurable_id
  have hcm : centralMoment id 4 (μ.map X) = centralMoment X 4 μ := by
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq]
    rw [hmean, integral_map hX (by fun_prop)]
  rw [pearsonKurtosis_def, pearsonKurtosis_def, hcm, variance_id_map hX]

/-- Identically distributed real random variables have equal Pearson kurtosis. -/
theorem pearsonKurtosis_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω}
    {ν : Measure Ω'} (hXY : IdentDistrib X Y μ ν) :
    pearsonKurtosis X μ = pearsonKurtosis Y ν := by
  rw [← pearsonKurtosis_id_map hXY.aemeasurable_fst,
    ← pearsonKurtosis_id_map hXY.aemeasurable_snd, hXY.map_eq]

/-- Pearson kurtosis is always nonnegative. -/
theorem pearsonKurtosis_nonneg (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ pearsonKurtosis X μ := by
  rw [pearsonKurtosis_def]
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply]
  refine div_nonneg (integral_nonneg fun ω ↦ ?_) (sq_nonneg _)
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  exact sq_nonneg _

end Definitions

/-! ### Invariance, Cauchy--Schwarz bounds, and cumulant relations -/

section Properties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a probability space, for `X ∈ L²(μ)`, Pearson kurtosis is invariant under any nonzero
affine rescaling `X ↦ a * X + c` (`a ≠ 0`). -/
theorem pearsonKurtosis_affine [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    pearsonKurtosis (fun ω ↦ a * X ω + c) μ = pearsonKurtosis X μ := by
  have hXa : MemLp (fun ω ↦ a * X ω + c) 2 μ := (hX.const_mul a).add (memLp_const c)
  rw [pearsonKurtosis_def, pearsonKurtosis_def,
    ← centralMoment_two_eq_variance hXa.aemeasurable,
    ← centralMoment_two_eq_variance hX.aemeasurable]
  exact centralMoment_four_div_sq_const_mul_add_const (hX.integrable one_le_two) ha c

/-- Negating an `L²` random variable preserves Pearson kurtosis on a probability space. -/
theorem pearsonKurtosis_neg [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    pearsonKurtosis (-X) μ = pearsonKurtosis X μ := by
  have h := pearsonKurtosis_affine hX (a := -1) (by norm_num) 0
  have hneg : (fun ω ↦ (-1 : ℝ) * X ω + 0) = -X := by
    ext ω
    simp only [Pi.neg_apply]
    ring
  rwa [hneg] at h

/-- Cauchy--Schwarz lower bound for kurtosis: on a probability space, if `X ∈ L⁴(μ)` and
`0 < variance X μ`, then `1 ≤ pearsonKurtosis X μ`. -/
theorem one_le_pearsonKurtosis [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ)
    (hvar : 0 < variance X μ) :
    1 ≤ pearsonKurtosis X μ := by
  rw [pearsonKurtosis_def, one_le_div (pow_pos hvar 2)]
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hpow := (integrable_pow_of_memLp_max (n := 4) (by simpa using hX)).2
  have hcent := integrable_sub_integral_pow hpow
  have h4 : Integrable (fun ω ↦ (X ω - μ[X]) ^ 4) μ := hcent 4 le_rfl
  have h2 : Integrable (fun ω ↦ (X ω - μ[X]) ^ 2) μ := hcent 2 (by decide)
  have hvar_eq : ∫ ω, (X ω - μ[X]) ^ 2 ∂μ = variance X μ :=
    (variance_eq_integral hX2.aemeasurable).symm
  have hnn : 0 ≤ ∫ ω, ((X ω - μ[X]) ^ 2 - variance X μ) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand :
      (fun ω ↦ ((X ω - μ[X]) ^ 2 - variance X μ) ^ 2) =
        fun ω ↦ ((X ω - μ[X]) ^ 4 - 2 * variance X μ * (X ω - μ[X]) ^ 2) +
          variance X μ ^ 2 := by
    ext ω
    ring
  have hint_sub :
      Integrable (fun ω ↦ (X ω - μ[X]) ^ 4 - 2 * variance X μ * (X ω - μ[X]) ^ 2) μ :=
    h4.sub (h2.const_mul _)
  rw [hexpand, integral_add hint_sub (integrable_const _),
    integral_sub h4 (h2.const_mul _), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul, hvar_eq] at hnn
  change 0 ≤ centralMoment X 4 μ - 2 * variance X μ * variance X μ + variance X μ ^ 2 at hnn
  linarith

/-- On a probability space, when `0 ∈ interior (integrableExpSet X μ)` and `0 < variance X μ`,
excess kurtosis equals `κ₄(X; μ) / κ₂(X; μ) ^ 2`. -/
theorem excessKurtosis_eq_fourthCumulant_div_sq [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hvar : 0 < variance X μ) :
    excessKurtosis X μ = cumulant X 4 μ / cumulant X 2 μ ^ 2 := by
  have hc2 : cumulant X 2 μ = variance X μ := cumulant_two_eq_variance hX
  have hc2m : cumulant X 2 μ = centralMoment X 2 μ := cumulant_two_eq_centralMoment hX
  have hc4 : cumulant X 4 μ = centralMoment X 4 μ - 3 * centralMoment X 2 μ ^ 2 :=
    cumulant_four_eq_centralMoment hX
  rw [excessKurtosis_def, pearsonKurtosis_def, hc2, hc4, ← hc2m, hc2]
  field_simp [hvar.ne']

/-- On a probability space, when `0 ∈ interior (integrableExpSet X μ)` and `0 < variance X μ`,
`pearsonKurtosis X μ = 3 + cumulant X 4 μ / cumulant X 2 μ ^ 2`. -/
theorem pearsonKurtosis_eq_three_add_fourthCumulant_div_sq [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hvar : 0 < variance X μ) :
    pearsonKurtosis X μ = 3 + cumulant X 4 μ / cumulant X 2 μ ^ 2 := by
  have h := excessKurtosis_eq_fourthCumulant_div_sq hX hvar
  rw [excessKurtosis_def] at h
  linarith

/-- Characterization of `IsSubkurtotic` (`fourthCumulant ≤ 0`) as `pearsonKurtosis ≤ 3`. -/
theorem isSubkurtotic_iff_pearsonKurtosis_le_three [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 4 μ) (hvar : 0 < variance X μ) :
    IsSubkurtotic X μ ↔ pearsonKurtosis X μ ≤ 3 := by
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hvar_eq : variance X μ = centralMoment X 2 μ :=
    (centralMoment_two_eq_variance hX2.aemeasurable).symm
  rw [isSubkurtotic_iff, fourthCumulant_eq_central_moment hX, pearsonKurtosis_def]
  change centralMoment X 4 μ - 3 * centralMoment X 2 μ ^ 2 ≤ 0 ↔
    centralMoment X 4 μ / variance X μ ^ 2 ≤ 3
  rw [← hvar_eq, div_le_iff₀ (pow_pos hvar 2)]
  constructor <;> intro h <;> linarith

/-- Characterization of `IsMesokurtic` (`fourthCumulant = 0`) as `pearsonKurtosis = 3`. -/
theorem isMesokurtic_iff_pearsonKurtosis_eq_three [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 4 μ) (hvar : 0 < variance X μ) :
    IsMesokurtic X μ ↔ pearsonKurtosis X μ = 3 := by
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hvar_eq : variance X μ = centralMoment X 2 μ :=
    (centralMoment_two_eq_variance hX2.aemeasurable).symm
  rw [isMesokurtic_iff, fourthCumulant_eq_central_moment hX, pearsonKurtosis_def]
  change centralMoment X 4 μ - 3 * centralMoment X 2 μ ^ 2 = 0 ↔
    centralMoment X 4 μ / variance X μ ^ 2 = 3
  rw [← hvar_eq, div_eq_iff (pow_pos hvar 2).ne']
  constructor <;> intro h <;> linarith

/-- Characterization of `IsSuperkurtotic` (`0 < fourthCumulant`) as `3 < pearsonKurtosis`. -/
theorem isSuperkurtotic_iff_three_lt_pearsonKurtosis [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 4 μ) (hvar : 0 < variance X μ) :
    IsSuperkurtotic X μ ↔ 3 < pearsonKurtosis X μ := by
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_num)
  have hvar_eq : variance X μ = centralMoment X 2 μ :=
    (centralMoment_two_eq_variance hX2.aemeasurable).symm
  rw [isSuperkurtotic_iff, fourthCumulant_eq_central_moment hX, pearsonKurtosis_def]
  change 0 < centralMoment X 4 μ - 3 * centralMoment X 2 μ ^ 2 ↔
    3 < centralMoment X 4 μ / variance X μ ^ 2
  rw [← hvar_eq, lt_div_iff₀ (pow_pos hvar 2)]
  constructor <;> intro h <;> linarith

end Properties

/-! ### Exact evaluations on Gaussian, Rademacher, and Student-$t_r$ distributions -/

section Distributions

/-- Any nondegenerate real Gaussian `gaussianReal m v` (`v ≠ 0`) has Pearson kurtosis `3`. -/
@[simp]
theorem pearsonKurtosis_id_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    pearsonKurtosis id (gaussianReal m v) = 3 := by
  rw [pearsonKurtosis_def, variance_id_gaussianReal]
  have hcm : centralMoment id 4 (gaussianReal m v) = 3 * (v : ℝ) ^ 2 := by
    simpa [centralMoment, id_eq] using TauCeti.Probability.integral_sub_pow_four_gaussianReal m v
  have hvpos : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [hcm]
  field_simp

/-- Any nondegenerate real Gaussian `gaussianReal m v` (`v ≠ 0`) has zero excess kurtosis. -/
@[simp]
theorem excessKurtosis_id_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    excessKurtosis id (gaussianReal m v) = 0 := by
  rw [excessKurtosis_def, pearsonKurtosis_id_gaussianReal m hv, sub_self]

/-- The symmetric Rademacher measure `TauCeti.Probability.rademacherMeasure` has Pearson kurtosis
`1` (attaining the Cauchy--Schwarz lower bound). -/
@[simp]
theorem pearsonKurtosis_id_rademacherMeasure :
    pearsonKurtosis id TauCeti.Probability.rademacherMeasure = 1 := by
  rw [pearsonKurtosis_def, TauCeti.Probability.variance_id_rademacherMeasure]
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq,
    TauCeti.Probability.integral_id_rademacherMeasure, sub_zero]
  rw [TauCeti.Probability.integral_pow_rademacherMeasure 4]
  simp [show Even (4 : ℕ) by decide]

private lemma studentTKernel_pow_four {r : ℝ} (hr : 0 < r) (x : ℝ) :
    x ^ 4 * (1 + x ^ 2 / r) ^ (-((r + 1) / 2)) =
      r ^ 2 * ((1 + x ^ 2 / r) ^ (-((r - 3) / 2)) -
        2 * (1 + x ^ 2 / r) ^ (-((r - 1) / 2)) +
        (1 + x ^ 2 / r) ^ (-((r + 1) / 2))) := by
  have hbase : 0 < 1 + x ^ 2 / r := by positivity
  have h1 : (1 + x ^ 2 / r) ^ (-((r - 1) / 2)) =
      (1 + x ^ 2 / r) * (1 + x ^ 2 / r) ^ (-((r + 1) / 2)) := by
    rw [show -((r - 1) / 2) = 1 + -((r + 1) / 2) by ring, Real.rpow_add hbase, Real.rpow_one]
  have h2 : (1 + x ^ 2 / r) ^ (-((r - 3) / 2)) =
      (1 + x ^ 2 / r) ^ 2 * (1 + x ^ 2 / r) ^ (-((r + 1) / 2)) := by
    rw [show -((r - 3) / 2) = (2 : ℕ) + -((r + 1) / 2) by push_cast; ring,
      Real.rpow_add hbase, Real.rpow_natCast]
  rw [h1, h2]
  field_simp [hr.ne']
  ring

/-- Fourth raw moment of Student's $t_r$ distribution (`TauCeti.Probability.studentTMeasure r`)
for `4 < r`: $\mathbb{E}[X^4] = \frac{3r^2}{(r-2)(r-4)}$. -/
theorem integral_pow_four_studentTMeasure {r : ℝ} (hr : 4 < r) :
    ∫ x, x ^ 4 ∂TauCeti.Probability.studentTMeasure r =
      3 * r ^ 2 / ((r - 2) * (r - 4)) := by
  have hrpos : 0 < r := by linarith
  have hi1 : Integrable fun x : ℝ ↦ (1 + x ^ 2 / r) ^ (-((r - 3) / 2)) :=
    TauCeti.integrable_one_add_sq_div_rpow hrpos (by linarith)
  have hi2 : Integrable fun x : ℝ ↦ (1 + x ^ 2 / r) ^ (-((r - 1) / 2)) :=
    TauCeti.integrable_one_add_sq_div_rpow hrpos (by linarith)
  have hi3 : Integrable fun x : ℝ ↦ (1 + x ^ 2 / r) ^ (-((r + 1) / 2)) :=
    TauCeti.integrable_one_add_sq_div_rpow hrpos (by linarith)
  have hker :
      (∫ x : ℝ, x ^ 4 * (1 + x ^ 2 / r) ^ (-((r + 1) / 2))) =
        r ^ 2 * (√r * ProbabilityTheory.beta (1 / 2) ((r - 3) / 2 - 1 / 2) -
          2 * (√r * ProbabilityTheory.beta (1 / 2) ((r - 1) / 2 - 1 / 2)) +
          √r * ProbabilityTheory.beta (1 / 2) ((r + 1) / 2 - 1 / 2)) := by
    have hcongr :
        (∫ x : ℝ, x ^ 4 * (1 + x ^ 2 / r) ^ (-((r + 1) / 2))) =
          ∫ x : ℝ, r ^ 2 * ((1 + x ^ 2 / r) ^ (-((r - 3) / 2)) -
            2 * (1 + x ^ 2 / r) ^ (-((r - 1) / 2)) +
            (1 + x ^ 2 / r) ^ (-((r + 1) / 2))) :=
      integral_congr_ae (ae_of_all _ (studentTKernel_pow_four hrpos))
    have hadd1 := MeasureTheory.integral_add (hi1.sub (hi2.const_mul 2)) hi3
    have hsub1 := MeasureTheory.integral_sub hi1 (hi2.const_mul 2)
    have hmul2 := MeasureTheory.integral_const_mul (μ := volume) (2 : ℝ)
      (fun x : ℝ ↦ (1 + x ^ 2 / r) ^ (-((r - 1) / 2)))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub1
    rw [hcongr, MeasureTheory.integral_const_mul, hadd1, hsub1, hmul2,
      TauCeti.integral_one_add_sq_div_rpow hrpos (by linarith),
      TauCeti.integral_one_add_sq_div_rpow hrpos (by linarith),
      TauCeti.integral_one_add_sq_div_rpow hrpos (by linarith)]
  rw [TauCeti.Probability.integral_studentTMeasure_eq]
  simp_rw [smul_eq_mul, TauCeti.Probability.studentTPDFReal_of_pos hrpos]
  have hpull :
      (∫ x : ℝ,
        Real.Gamma ((r + 1) / 2) / (√(r * Real.pi) * Real.Gamma (r / 2)) *
          (1 + x ^ 2 / r) ^ (-((r + 1) / 2)) * x ^ 4) =
      Real.Gamma ((r + 1) / 2) / (√(r * Real.pi) * Real.Gamma (r / 2)) *
        ∫ x : ℝ, x ^ 4 * (1 + x ^ 2 / r) ^ (-((r + 1) / 2)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext x
    ring
  rw [hpull, hker]
  set b₀ : ℝ := (r - 4) / 2
  set a₀ : ℝ := (r - 3) / 2
  have hb0 : 0 < b₀ := by dsimp [b₀]; linarith
  have hb1 : 0 < b₀ + 1 := by linarith
  have ha0 : 0 < a₀ := by dsimp [a₀]; linarith
  have ha1 : 0 < a₀ + 1 := by linarith
  rw [show (r - 3) / 2 - 1 / 2 = b₀ by dsimp [b₀]; ring,
    show (r - 1) / 2 - 1 / 2 = b₀ + 1 by dsimp [b₀]; ring,
    show (r + 1) / 2 - 1 / 2 = b₀ + 1 + 1 by dsimp [b₀]; ring,
    show r / 2 = b₀ + 1 + 1 by dsimp [b₀]; ring,
    show (r + 1) / 2 = a₀ + 1 + 1 by dsimp [a₀]; ring,
    ProbabilityTheory.beta, ProbabilityTheory.beta, ProbabilityTheory.beta,
    show 1 / 2 + b₀ = a₀ by dsimp [a₀, b₀]; ring,
    show 1 / 2 + (b₀ + 1) = a₀ + 1 by dsimp [a₀, b₀]; ring,
    show 1 / 2 + (b₀ + 1 + 1) = a₀ + 1 + 1 by dsimp [a₀, b₀]; ring,
    Real.Gamma_one_half_eq,
    Real.Gamma_add_one hb1.ne', Real.Gamma_add_one hb0.ne',
    Real.Gamma_add_one ha1.ne', Real.Gamma_add_one ha0.ne',
    Real.sqrt_mul hrpos.le]
  have hGb : Real.Gamma b₀ ≠ 0 := (Real.Gamma_pos_of_pos hb0).ne'
  have hGa : Real.Gamma a₀ ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
  have hsqrtr : √r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hsqrtpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hr2 : r - 2 ≠ 0 := by linarith
  have hr4 : r - 4 ≠ 0 := by linarith
  field_simp [hb0.ne', hb1.ne', ha0.ne', ha1.ne']
  dsimp [a₀, b₀]
  ring

/-- Pearson kurtosis of Student's $t_r$ distribution (`TauCeti.Probability.studentTMeasure r`) for
`4 < r`: $\mathrm{Kurtosis}[t_r] = \frac{3r - 6}{r - 4}$. -/
theorem pearsonKurtosis_id_studentTMeasure {r : ℝ} (hr : 4 < r) :
    pearsonKurtosis id (TauCeti.Probability.studentTMeasure r) = (3 * r - 6) / (r - 4) := by
  rw [pearsonKurtosis_def]
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq,
    TauCeti.Probability.integral_id_studentTMeasure, sub_zero]
  rw [integral_pow_four_studentTMeasure hr,
    TauCeti.Probability.variance_id_studentTMeasure (by linarith : 2 < r)]
  have hr0 : r ≠ 0 := by linarith
  have hr2 : r - 2 ≠ 0 := by linarith
  have hr4 : r - 4 ≠ 0 := by linarith
  field_simp
  ring

/-- Every Student-$t_r$ distribution with `4 < r` is strictly super-kurtotic (`3 < kurtosis`). -/
theorem three_lt_pearsonKurtosis_id_studentTMeasure {r : ℝ} (hr : 4 < r) :
    3 < pearsonKurtosis id (TauCeti.Probability.studentTMeasure r) := by
  rw [pearsonKurtosis_id_studentTMeasure hr, lt_div_iff₀ (by linarith : 0 < r - 4)]
  linarith

/-- Concrete separation witness across all three kurtosis regimes on `ℝ`:
Rademacher (`1 < 3`), standard normal (`3`), and Student-$t_6$ (`6 > 3`). -/
theorem exists_pearsonKurtosis_separation :
    (∃ μ₁ : Measure ℝ, IsProbabilityMeasure μ₁ ∧ pearsonKurtosis id μ₁ < 3) ∧
      (∃ μ₂ : Measure ℝ, IsProbabilityMeasure μ₂ ∧ pearsonKurtosis id μ₂ = 3) ∧
      (∃ μ₃ : Measure ℝ, IsProbabilityMeasure μ₃ ∧ 3 < pearsonKurtosis id μ₃) :=
  ⟨⟨TauCeti.Probability.rademacherMeasure, inferInstance,
      by rw [pearsonKurtosis_id_rademacherMeasure]; norm_num⟩,
   ⟨gaussianReal 0 1, inferInstance, pearsonKurtosis_id_gaussianReal 0 one_ne_zero⟩,
   ⟨TauCeti.Probability.studentTMeasure 6,
      TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num),
      three_lt_pearsonKurtosis_id_studentTMeasure (by norm_num)⟩⟩

end Distributions

end ProbabilityTheory

end
