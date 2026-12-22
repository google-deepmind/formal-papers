/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Statistics.TimeSeries.Mixing
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Hairer–Mattingly Weighted Oscillation Contraction for Markov Kernels

Weighted oscillation seminorms and quantitative geometric contraction for discrete-time Markov
kernels under Foster–Lyapunov drift and small-set minorization (Hairer–Mattingly 2011; Meyn–Tweedie
2009), multi-step ($\kappa^L$) geometric $L^1(\pi)$ and pointwise bounded-observable contraction,
and a concrete non-compact contracting $\mathrm{AR}(1)$ witness on $\mathbb{R}$.

## Main declarations

* `ProbabilityTheory.weightedOscNorm`, `ProbabilityTheory.weightedOscNorm_nonneg`,
  `ProbabilityTheory.weightedOscNorm_const`, `ProbabilityTheory.weightedOscNorm_le_of_bdd`,
  `ProbabilityTheory.exists_osc_contraction_of_drift_minorization`,
  `ProbabilityTheory.exists_weightedOscNorm_contraction_of_drift_minorization`.
* `ProbabilityTheory.exists_pow_osc_contraction_of_drift_minorization`,
  `ProbabilityTheory.exists_pointwise_pow_contraction_of_pow_drift_minorization`,
  `ProbabilityTheory.exists_l1_pow_contraction_of_pow_drift_minorization`.
* `ProbabilityTheory.randomIterKernel`, `ProbabilityTheory.ar1UnifMeasure`,
  `ProbabilityTheory.ar1UnifKernel`, `ProbabilityTheory.drift_ar1UnifKernel_sq`,
  `ProbabilityTheory.minorization_ar1UnifKernel_sq`,
  `ProbabilityTheory.exists_l1_contraction_ar1UnifKernel`.

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Weighted Oscillation Seminorm and 1-Step Hairer–Mattingly Contraction -/

section WeightedOscNorm

variable {E : Type*}

/-- Weighted oscillation seminorm of an observable `φ : E → ℝ` with Lyapunov weight `V : E → ℝ`
and scale `β : ℝ`: $\sup_{x,y} |\varphi(x) - \varphi(y)| / (2 + \beta V(x) + \beta V(y))$. -/
def weightedOscNorm (V : E → ℝ) (β : ℝ) (φ : E → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : E, r = |φ x - φ y| / (2 + β * V x + β * V y)}

/-- Definitional unfolding of `ProbabilityTheory.weightedOscNorm`. -/
theorem weightedOscNorm_def (V : E → ℝ) (β : ℝ) (φ : E → ℝ) :
    weightedOscNorm V β φ =
      sSup {r : ℝ | ∃ x y : E, r = |φ x - φ y| / (2 + β * V x + β * V y)} := rfl

private lemma two_add_mul_pos {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) {β : ℝ} (hβ0 : 0 ≤ β) (x y : E) :
    0 < 2 + β * V x + β * V y := by
  linarith [mul_nonneg hβ0 (hV0 x), mul_nonneg hβ0 (hV0 y)]

/-- Nonnegativity of `ProbabilityTheory.weightedOscNorm` when `V ≥ 0` and `β ≥ 0`. -/
theorem weightedOscNorm_nonneg {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) {β : ℝ} (hβ0 : 0 ≤ β)
    (φ : E → ℝ) : 0 ≤ weightedOscNorm V β φ :=
  Real.sSup_nonneg fun _ ⟨x, y, hr⟩ ↦
    hr ▸ div_nonneg (abs_nonneg _) (two_add_mul_pos hV0 hβ0 x y).le

/-- Constant functions have zero weighted oscillation seminorm. -/
@[simp]
theorem weightedOscNorm_const (V : E → ℝ) (β c : ℝ) :
    weightedOscNorm V β (fun _ : E ↦ c) = 0 := by
  rw [weightedOscNorm_def]
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · have hemp : {r : ℝ | ∃ x y : E,
        r = |(fun _ : E ↦ c) x - (fun _ : E ↦ c) y| / (2 + β * V x + β * V y)} = ∅ := by
      ext r; simp
    rw [hemp, Real.sSup_empty]
  · have hset : {r : ℝ | ∃ x y : E,
        r = |(fun _ : E ↦ c) x - (fun _ : E ↦ c) y| / (2 + β * V x + β * V y)} = {0} := by
      ext r; simp only [mem_ofPred_eq, sub_self, abs_zero, zero_div, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨x₀, x₀, hr⟩⟩
    rw [hset, csSup_singleton]

/-- Translation invariance of `ProbabilityTheory.weightedOscNorm` by additive constants. -/
@[simp]
theorem weightedOscNorm_add_const (V : E → ℝ) (β : ℝ) (φ : E → ℝ) (c : ℝ) :
    weightedOscNorm V β (fun x ↦ φ x + c) = weightedOscNorm V β φ := by
  simp only [weightedOscNorm_def, add_sub_add_right_eq_sub]

/-- Negation invariance of `ProbabilityTheory.weightedOscNorm`. -/
@[simp]
theorem weightedOscNorm_neg (V : E → ℝ) (β : ℝ) (φ : E → ℝ) :
    weightedOscNorm V β (fun x ↦ -φ x) = weightedOscNorm V β φ := by
  rw [weightedOscNorm_def, weightedOscNorm_def]
  congr 1; ext r; constructor <;> rintro ⟨x, y, rfl⟩ <;>
    exact ⟨x, y, by rw [neg_sub_neg, abs_sub_comm]⟩

/-- Upper bound `weightedOscNorm V β φ ≤ M` from pairwise weighted oscillation bounds. -/
theorem weightedOscNorm_le_of_forall_le {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) {β : ℝ} (hβ0 : 0 ≤ β)
    {φ : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y : E, |φ x - φ y| ≤ M * (2 + β * V x + β * V y)) :
    weightedOscNorm V β φ ≤ M := by
  rw [weightedOscNorm_def]
  set S := {r : ℝ | ∃ x y : E, r = |φ x - φ y| / (2 + β * V x + β * V y)}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; exact hM
  · refine csSup_le hS fun r ⟨x, y, hr⟩ ↦ ?_
    rw [hr, div_le_iff₀ (two_add_mul_pos hV0 hβ0 x y)]
    exact h x y

/-- Pointwise oscillation bound from `weightedOscNorm V β φ` when `φ` has finite weighted
oscillation. -/
theorem abs_sub_le_weightedOscNorm_mul {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) {β : ℝ} (hβ0 : 0 ≤ β)
    {φ : E → ℝ} {M : ℝ} (h : ∀ x y : E, |φ x - φ y| ≤ M * (2 + β * V x + β * V y)) (x y : E) :
    |φ x - φ y| ≤ weightedOscNorm V β φ * (2 + β * V x + β * V y) := by
  have hden := two_add_mul_pos hV0 hβ0 x y
  rw [← div_le_iff₀ hden, weightedOscNorm_def]
  refine le_csSup ⟨max M 0, fun r ⟨u, w, hr⟩ ↦ ?_⟩ ⟨x, y, rfl⟩
  rw [hr, div_le_iff₀ (two_add_mul_pos hV0 hβ0 u w)]
  exact (h u w).trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
    (two_add_mul_pos hV0 hβ0 u w).le)

/-- Every function uniformly bounded by `C ≥ 0` satisfies `weightedOscNorm V β φ ≤ C`. -/
theorem weightedOscNorm_le_of_bdd {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x) {β : ℝ} (hβ0 : 0 ≤ β)
    {φ : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ x : E, |φ x| ≤ C) :
    weightedOscNorm V β φ ≤ C := by
  refine weightedOscNorm_le_of_forall_le hV0 hβ0 hC fun x y ↦ ?_
  have h1 : |φ x - φ y| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hφ x, hφ y])
  have h2 : (2 : ℝ) ≤ 2 + β * V x + β * V y := by
    linarith [mul_nonneg hβ0 (hV0 x), mul_nonneg hβ0 (hV0 y)]
  nlinarith

end WeightedOscNorm

section HairerMattinglyContraction

variable {E : Type*} [MeasurableSpace E]

private lemma integral_const_add_mul {μ : Measure E} [IsFiniteMeasure μ]
    {V : E → ℝ} (hV : Integrable V μ) (a b : ℝ) :
    ∫ x, (a + b * V x) ∂μ = a * μ.real univ + b * ∫ x, V x ∂μ := by
  rw [integral_add (integrable_const a) (hV.const_mul b), integral_const, integral_const_mul,
    smul_eq_mul, mul_comm (μ.real univ) a]

private lemma integrable_of_osc_bound {μ : Measure E} [IsFiniteMeasure μ]
    {V : E → ℝ} (hVμ : Integrable V μ) {β : ℝ} {φ : E → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hosc : ∀ x y : E, |φ x - φ y| ≤ M * (2 + β * V x + β * V y)) (x₀ : E) :
    Integrable φ μ := by
  have hdom : Integrable (fun z ↦ |M| * (2 + |β| * |V z| + |β| * |V x₀|) + |φ x₀|) μ :=
    ((((integrable_const (2 : ℝ)).add (hVμ.norm.const_mul |β|)).add
      (integrable_const _)).const_mul |M|).add (integrable_const _)
  refine hdom.mono' hφ.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |φ z| ≤ |φ z - φ x₀| + |φ x₀| := by
    simpa only [sub_add_cancel] using abs_add_le (φ z - φ x₀) (φ x₀)
  have h2 : M * (2 + β * V z + β * V x₀) ≤ |M * (2 + β * V z + β * V x₀)| := le_abs_self _
  have h3 : |M * (2 + β * V z + β * V x₀)| ≤ |M| * (2 + |β| * |V z| + |β| * |V x₀|) := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
    have ha : |2 + β * V z + β * V x₀| ≤ |2 + β * V z| + |β * V x₀| := abs_add_le _ _
    have hb : |2 + β * V z| ≤ 2 + |β * V z| := by
      simpa only [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using abs_add_le (2 : ℝ) (β * V z)
    rw [abs_mul] at ha; rw [abs_mul] at hb; linarith
  linarith [hosc z x₀]

private lemma integral_diff_bound_of_finite {μ₁ μ₂ : Measure E}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {V : E → ℝ} (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂)
    {β M : ℝ} (_hM : 0 ≤ M) {φ : E → ℝ} (hφ : Measurable φ)
    (hosc : ∀ u w : E, |φ u - φ w| ≤ M * (2 + β * V u + β * V w)) (x₀ : E) :
    |μ₂.real univ * (∫ z, φ z ∂μ₁) - μ₁.real univ * (∫ w, φ w ∂μ₂)| ≤
      M * (2 * μ₁.real univ * μ₂.real univ +
        μ₂.real univ * β * (∫ z, V z ∂μ₁) + μ₁.real univ * β * (∫ w, V w ∂μ₂)) := by
  have hφ1 := integrable_of_osc_bound hV1 hφ hosc x₀
  have hφ2 := integrable_of_osc_bound hV2 hφ hosc x₀
  let g : E → ℝ := fun w ↦ ∫ z, (φ z - φ w) ∂μ₁
  have hg_eq : ∀ w, g w = (∫ z, φ z ∂μ₁) - μ₁.real univ * φ w := fun w ↦ by
    dsimp only [g]; rw [integral_sub hφ1 (integrable_const _), integral_const, smul_eq_mul]
  have hlhs : μ₂.real univ * (∫ z, φ z ∂μ₁) - μ₁.real univ * (∫ w, φ w ∂μ₂) = ∫ w, g w ∂μ₂ := by
    simp_rw [hg_eq]
    rw [integral_sub (integrable_const _) (hφ2.const_mul _), integral_const, integral_const_mul,
      smul_eq_mul]
  have hg_le : ∀ w, |g w| ≤ M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) := fun w ↦ by
    have hdom1 : Integrable (fun z ↦ M * (2 + β * V z + β * V w)) μ₁ :=
      (((integrable_const (2 : ℝ)).add (hV1.const_mul β)).add (integrable_const _)).const_mul M
    have hlin1 : (fun z ↦ 2 + β * V z + β * V w) = fun z ↦ (2 + β * V w) + β * V z :=
      funext fun _ ↦ by ring
    calc |g w| ≤ ∫ z, |φ z - φ w| ∂μ₁ := abs_integral_le_integral_abs
      _ ≤ ∫ z, M * (2 + β * V z + β * V w) ∂μ₁ :=
          integral_mono (hφ1.sub (integrable_const _)).norm hdom1 fun z ↦ hosc z w
      _ = M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) := by
          rw [integral_const_mul, hlin1, integral_const_add_mul hV1]
  have hg_int : Integrable (fun w ↦ |g w|) μ₂ := by
    simpa only [hg_eq, Pi.sub_apply, Real.norm_eq_abs] using
      ((integrable_const (∫ z, φ z ∂μ₁)).sub (hφ2.const_mul (μ₁.real univ))).norm
  have hdom2 : Integrable (fun w ↦ M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁)) μ₂ :=
    (((((integrable_const (2 : ℝ)).add (hV2.const_mul β)).mul_const _)).add
      (integrable_const _)).const_mul M
  have hlin2 : (fun w ↦ (2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) =
      fun w ↦ (2 * μ₁.real univ + β * ∫ z, V z ∂μ₁) + (μ₁.real univ * β) * V w :=
    funext fun _ ↦ by ring
  rw [hlhs]
  calc |∫ w, g w ∂μ₂| ≤ ∫ w, |g w| ∂μ₂ := abs_integral_le_integral_abs
    _ ≤ ∫ w, M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) ∂μ₂ :=
        integral_mono hg_int hdom2 hg_le
    _ = M * (2 * μ₁.real univ * μ₂.real univ +
          μ₂.real univ * β * (∫ z, V z ∂μ₁) + μ₁.real univ * β * (∫ w, V w ∂μ₂)) := by
        rw [integral_const_mul, hlin2, integral_const_add_mul hV2]; ring

/-- Quantitative one-step weighted oscillation contraction under Foster–Lyapunov geometric drift
and small-set minorization (Hairer–Mattingly 2011): there exist `β > 0` and `ρ ∈ (0, 1)` such that
whenever a measurable observable `φ` satisfies `|φ x - φ y| ≤ M * (2 + β * V x + β * V y)`, its
Markov transition `x ↦ ∫ z, φ z ∂κ x` contracts by factor `ρ`. -/
theorem exists_osc_contraction_of_drift_minorization {κ : Kernel E E} [IsMarkovKernel κ]
    {V : E → ℝ} (_hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂κ x ≤ γ * V x + K)
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ κ x) :
    ∃ β > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (φ : E → ℝ) (M : ℝ), Measurable φ → 0 ≤ M →
        (∀ x y : E, |φ x - φ y| ≤ M * (2 + β * V x + β * V y)) →
        ∀ x y : E, |(∫ z, φ z ∂κ x) - (∫ z, φ z ∂κ y)| ≤
          (ρ * M) * (2 + β * V x + β * V y) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  let β : ℝ := α / (2 * (K + 1))
  let γbar : ℝ := γ + 2 * K / R
  let ρ₁ : ℝ := (2 + β * γbar * R) / (2 + β * R)
  let ρ : ℝ := max ρ₁ (max (1 - α / 2) γ)
  have hβpos : 0 < β := div_pos hα0 (by linarith)
  have hβR : 0 < β * R := mul_pos hβpos hRpos
  have hβK : β * K ≤ α / 2 := by
    have hK1 : 0 < K + 1 := by linarith
    have heq : β * K = (α / 2) * (K / (K + 1)) := by dsimp [β]; field_simp [hK1.ne']
    rw [heq]; have hfrac : K / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by linarith); nlinarith
  have hγbar0 : 0 ≤ γbar := add_nonneg hγ0 (div_nonneg (by linarith) hRpos.le)
  have hγbar1 : γbar < 1 := by
    have h2K : 2 * K < R * (1 - γ) := (div_lt_iff₀ h1γ).mp hR
    have hdiv : 2 * K / R < 1 - γ := (div_lt_iff₀ hRpos).mpr (by linarith); linarith
  have hρ1_pos : 0 < ρ₁ := div_pos (by nlinarith) (by linarith)
  have hρ1_lt1 : ρ₁ < 1 := (div_lt_one (by linarith)).mpr (by nlinarith)
  have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hρ1_pos (le_max_left _ _), max_lt hρ1_lt1 (max_lt (by linarith) hγ1)⟩
  refine ⟨β, hβpos, ρ, hρ_mem, fun φ M hφ hM hosc x y ↦ ?_⟩
  have hVx := (hdrift x).1; have hVy := (hdrift y).1
  by_cases hC : V x + V y < R
  · have hxR : V x ≤ R := by linarith [hV0 y]
    have hyR : V y ≤ R := by linarith [hV0 x]
    have hα_le1 : α ≤ 1 := by
      have hle := hmin x hxR univ
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one, measure_univ] at hle
      exact ENNReal.ofReal_le_one.mp hle
    set σ : Measure E := ENNReal.ofReal α • ν
    set μx : Measure E := κ x - σ; set μy : Measure E := κ y - σ
    have hfinσ : IsFiniteMeasure σ :=
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have hfinx : IsFiniteMeasure μx := isFiniteMeasure_of_le (κ x) Measure.sub_le
    have hfiny : IsFiniteMeasure μy := isFiniteMeasure_of_le (κ y) Measure.sub_le
    have hκx_eq : μx + σ = κ x := Measure.sub_add_cancel_of_le (hmin x hxR)
    have hκy_eq : μy + σ = κ y := Measure.sub_add_cancel_of_le (hmin y hyR)
    have hφx := integrable_of_osc_bound hVx hφ hosc x
    have hφy := integrable_of_osc_bound hVy hφ hosc x
    have hcancel : (∫ z, φ z ∂κ x) - (∫ z, φ z ∂κ y) = (∫ z, φ z ∂μx) - (∫ z, φ z ∂μy) := by
      rw [← hκx_eq, ← hκy_eq,
        integral_add_measure (hφx.mono_measure Measure.sub_le) (hφx.mono_measure (hmin x hxR)),
        integral_add_measure (hφy.mono_measure Measure.sub_le) (hφy.mono_measure (hmin y hyR))]
      ring
    have hσ_univ : σ.real univ = α := by
      rw [Measure.real, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ENNReal.toReal_ofReal hα0.le]
    have hμx_univ : μx.real univ = 1 - α := by
      have h1 : (μx + σ).real univ = (κ x).real univ := by rw [hκx_eq]
      rw [Measure.real_def, add_apply,
        ENNReal.toReal_add (measure_ne_top μx _) (measure_ne_top σ _),
        ← Measure.real_def, ← Measure.real_def, hσ_univ, probReal_univ (μ := κ x)] at h1; linarith
    have hμy_univ : μy.real univ = 1 - α := by
      have h1 : (μy + σ).real univ = (κ y).real univ := by rw [hκy_eq]
      rw [Measure.real_def, add_apply,
        ENNReal.toReal_add (measure_ne_top μy _) (measure_ne_top σ _),
        ← Measure.real_def, ← Measure.real_def, hσ_univ, probReal_univ (μ := κ y)] at h1; linarith
    rw [hcancel]
    rcases eq_or_lt_of_le hα_le1 with rfl | hα_lt1
    · rw [Measure.real_def, sub_self] at hμx_univ hμy_univ
      have hx0 : μx = 0 := Measure.measure_univ_eq_zero.mp
        ((ENNReal.toReal_eq_zero_iff _).mp hμx_univ |>.resolve_right (measure_ne_top μx _))
      have hy0 : μy = 0 := Measure.measure_univ_eq_zero.mp
        ((ENNReal.toReal_eq_zero_iff _).mp hμy_univ |>.resolve_right (measure_ne_top μy _))
      rw [hx0, hy0, integral_zero_measure, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hρ_mem.1.le hM) (two_add_mul_pos hV0 hβpos.le x y).le
    · have h1α : 0 < 1 - α := sub_pos.mpr hα_lt1
      have hbd := integral_diff_bound_of_finite (μ₁ := μx) (μ₂ := μy)
        (hVx.mono_measure Measure.sub_le) (hVy.mono_measure Measure.sub_le) hM hφ hosc x
      rw [hμx_univ, hμy_univ, ← mul_sub, abs_mul, abs_of_pos h1α] at hbd
      have hVx_sub : ∫ z, V z ∂μx ≤ γ * V x + K :=
        (integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVx).trans (hdrift x).2
      have hVy_sub : ∫ w, V w ∂μy ≤ γ * V y + K :=
        (integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVy).trans (hdrift y).2
      have hsumV : (1 - α) * β * (∫ z, V z ∂μx + ∫ w, V w ∂μy) ≤
          (1 - α) * β * (γ * (V x + V y) + 2 * K) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h1α.le hβpos.le)
      have hfactor : 2 * (1 - α) * (1 - α) + (1 - α) * β * ∫ z, V z ∂μx +
          (1 - α) * β * ∫ w, V w ∂μy ≤
          (1 - α) * (2 * (1 - α) + 2 * β * K + β * γ * (V x + V y)) := by linarith
      have hbd' : (1 - α) * |(∫ z, φ z ∂μx) - (∫ z, φ z ∂μy)| ≤
          (1 - α) * (M * (2 * (1 - α) + 2 * β * K + β * γ * (V x + V y))) :=
        hbd.trans ((mul_le_mul_of_nonneg_left hfactor hM).trans_eq (by ring))
      have hdiv := le_of_mul_le_mul_left hbd' h1α
      have h1a_ρ : 1 - α / 2 ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
      have hγ_ρ : γ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
      have hS0 : 0 ≤ V x + V y := add_nonneg (hV0 x) (hV0 y)
      have h1 : γ * (β * (V x + V y)) ≤ ρ * (β * (V x + V y)) :=
        mul_le_mul_of_nonneg_right hγ_ρ (mul_nonneg hβpos.le hS0)
      have h2 : 2 * (1 - α / 2) ≤ 2 * ρ := mul_le_mul_of_nonneg_left h1a_ρ zero_le_two
      have hstep : 2 * (1 - α) + 2 * β * K + β * γ * (V x + V y) ≤
          ρ * (2 + β * V x + β * V y) := by linarith
      exact hdiv.trans ((mul_le_mul_of_nonneg_left hstep hM).trans_eq (by ring))
  · have hSge : R ≤ V x + V y := not_lt.mp hC
    have hbd := integral_diff_bound_of_finite hVx hVy hM hφ hosc x
    rw [probReal_univ (μ := κ x), probReal_univ (μ := κ y), one_mul, one_mul] at hbd
    have hinner : 2 * 1 * 1 + 1 * β * (∫ z, V z ∂κ x) + 1 * β * (∫ w, V w ∂κ y) ≤
        2 + β * γ * (V x + V y) + 2 * β * K := by
      have := (hdrift x).2; have := (hdrift y).2; nlinarith [hβpos]
    have hbd1 : |(∫ z, φ z ∂κ x) - (∫ w, φ w ∂κ y)| ≤
        M * (2 + β * γ * (V x + V y) + 2 * β * K) :=
      hbd.trans (mul_le_mul_of_nonneg_left hinner hM)
    have h2K_le : 2 * K ≤ (2 * K / R) * (V x + V y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]; nlinarith
    have hγS : 2 + β * γ * (V x + V y) + 2 * β * K ≤ 2 + β * γbar * (V x + V y) := by
      dsimp only [γbar]; nlinarith
    have hden : 0 < 2 + β * R := by linarith
    have hmain : 2 + β * γbar * (V x + V y) ≤ ρ₁ * (2 + β * (V x + V y)) := by
      have hdiff_ge : 0 ≤ 2 * β * (1 - γbar) * (V x + V y - R) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβpos.le) (by linarith)) (by linarith)
      have hprod : (2 + β * γbar * (V x + V y)) * (2 + β * R) ≤
          (2 + β * γbar * R) * (2 + β * (V x + V y)) := by nlinarith
      dsimp only [ρ₁]
      exact ((le_div_iff₀ hden).mpr (by linarith)).trans_eq (div_mul_eq_mul_div _ _ _).symm
    have hW_pos : 0 ≤ 2 + β * (V x + V y) := by
      linarith [mul_nonneg hβpos.le (add_nonneg (hV0 x) (hV0 y))]
    have hstep : 2 + β * γ * (V x + V y) + 2 * β * K ≤ ρ * (2 + β * V x + β * V y) := by
      calc 2 + β * γ * (V x + V y) + 2 * β * K ≤ 2 + β * γbar * (V x + V y) := hγS
        _ ≤ ρ₁ * (2 + β * (V x + V y)) := hmain
        _ ≤ ρ * (2 + β * (V x + V y)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hW_pos
        _ = ρ * (2 + β * V x + β * V y) := by ring
    exact hbd1.trans (by nlinarith)

/-- Seminorm form of Hairer–Mattingly's one-step weighted oscillation contraction:
`weightedOscNorm V β (fun x ↦ ∫ z, φ z ∂κ x) ≤ ρ * weightedOscNorm V β φ` for every measurable `φ`
with finite weighted oscillation. -/
theorem exists_weightedOscNorm_contraction_of_drift_minorization {κ : Kernel E E} [IsMarkovKernel κ]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂κ x ≤ γ * V x + K)
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ κ x) :
    ∃ β > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ φ : E → ℝ, Measurable φ →
        (∃ M ≥ 0, ∀ x y : E, |φ x - φ y| ≤ M * (2 + β * V x + β * V y)) →
        weightedOscNorm V β (fun x ↦ ∫ z, φ z ∂κ x) ≤ ρ * weightedOscNorm V β φ := by
  obtain ⟨β, hβ, ρ, hρ, hstep⟩ :=
    exists_osc_contraction_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  refine ⟨β, hβ, ρ, hρ, fun φ hφ ⟨M, _hM, hMbound⟩ ↦ ?_⟩
  have hnorm0 : 0 ≤ weightedOscNorm V β φ := weightedOscNorm_nonneg hV0 hβ.le φ
  refine weightedOscNorm_le_of_forall_le hV0 hβ.le (mul_nonneg hρ.1.le hnorm0) ?_
  exact hstep φ (weightedOscNorm V β φ) hφ hnorm0 (abs_sub_le_weightedOscNorm_mul hV0 hβ.le hMbound)

private lemma integrable_of_bdd_one {μ : Measure E} [IsFiniteMeasure μ]
    {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) : Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hbdd z)

private lemma integral_kernel_comp_of_bdd (η ξ : Kernel E E) [IsMarkovKernel η] [IsMarkovKernel ξ]
    {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) (x : E) :
    ∫ z, φ z ∂((η ∘ₖ ξ) x) = ∫ y, (∫ z, φ z ∂η y) ∂(ξ x) := by
  rw [Kernel.comp_apply]
  have hcomp : η ∘ₘ (ξ x) = (η ∘ₖ Kernel.const Unit (ξ x)) () := Measure.comp_eq_comp_const_apply
  have hf : Integrable φ ((η ∘ₖ Kernel.const Unit (ξ x)) ()) := by
    rw [← hcomp]; exact integrable_of_bdd_one hφ hbdd
  rw [hcomp]; simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integral_comp_measure_of_bdd (η : Kernel E E) [IsMarkovKernel η]
    (μ : Measure E) [IsFiniteMeasure μ] {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) :
    ∫ z, φ z ∂(η ∘ₘ μ) = ∫ y, (∫ z, φ z ∂η y) ∂μ := by
  have hcomp : η ∘ₘ μ = (η ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  have hf : Integrable φ ((η ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← hcomp]; exact integrable_of_bdd_one hφ hbdd
  rw [hcomp]; simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma measurable_integral_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : Kernel α β) {φ : β → ℝ} (hφ : Measurable φ) :
    Measurable (fun x : α ↦ ∫ z, φ z ∂η x) :=
  (hφ.stronglyMeasurable.integral_kernel).measurable

private lemma abs_integral_prob_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {φ : α → ℝ} (hbdd : ∀ z, |φ z| ≤ 1) :
    |∫ z, φ z ∂μ| ≤ 1 := by
  by_cases hint : Integrable φ μ
  · calc |∫ z, φ z ∂μ| ≤ ∫ z, |φ z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hint.abs (integrable_const 1) hbdd
      _ = 1 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  · rw [integral_undef hint, abs_zero]; exact zero_le_one

private lemma integral_abs_sub_le_of_pointwise (η : Kernel E E)
    (π : Measure E) {W : E → ℝ} (hWπ : Integrable W π)
    {c : ℝ} {φ : E → ℝ} (hφ : Measurable φ)
    (hpt : ∀ x : E, |∫ z, φ z ∂η x - ∫ z, φ z ∂π| ≤ W x * c) :
    ∫ x, |∫ z, φ z ∂η x - ∫ z, φ z ∂π| ∂π ≤ (∫ x, W x ∂π) * c := by
  let g : E → ℝ := fun x ↦ |∫ z, φ z ∂η x - ∫ z, φ z ∂π|
  have hgm : Measurable g := ((measurable_integral_kernel η hφ).sub measurable_const).norm
  have hg_int : Integrable g π := (hWπ.mul_const c).mono' hgm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hpt x)
  exact (integral_mono hg_int (hWπ.mul_const c) hpt).trans_eq (integral_mul_const _ _)

/-- Iterated `n`-step geometric contraction of bounded observables against an invariant probability
measure `π`, both pointwise in `x` and integrated in `L^1(π)` (Hairer–Mattingly 2011). -/
theorem exists_pow_osc_contraction_of_drift_minorization {κ : Kernel E E} [IsMarkovKernel κ]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂κ x ≤ γ * V x + K)
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ κ x)
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hVπ : Integrable V π) :
    ∃ β > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (n : ℕ) (φ : E → ℝ), Measurable φ → (∀ z, |φ z| ≤ 1) →
        (∀ x : E, |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π| ≤
          (2 + β * V x + β * ∫ w, V w ∂π) * ρ ^ n) ∧
        ∫ x, |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π| ∂π ≤
          (2 + 2 * β * ∫ w, V w ∂π) * ρ ^ n := by
  obtain ⟨β, hβ, ρ, hρ, hstep⟩ :=
    exists_osc_contraction_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  refine ⟨β, hβ, ρ, hρ, fun n φ hφ hbdd ↦ ?_⟩
  have hpair : ∀ k : ℕ, ∀ x y : E,
      |(∫ z, φ z ∂((κ ^ k) x)) - (∫ z, φ z ∂((κ ^ k) y))| ≤
        ρ ^ k * (2 + β * V x + β * V y) := by
    intro k; induction k with
    | zero =>
      intro x y
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, Kernel.id_apply,
        integral_dirac' φ x hφ.stronglyMeasurable,
        integral_dirac' φ y hφ.stronglyMeasurable, pow_zero, one_mul]
      have h1 : |φ x - φ y| ≤ 2 := (abs_sub _ _).trans (by linarith [hbdd x, hbdd y])
      linarith [mul_nonneg hβ.le (hV0 x), mul_nonneg hβ.le (hV0 y)]
    | succ k ih =>
      intro x y
      let ψ : E → ℝ := fun u ↦ ∫ z, φ z ∂((κ ^ k) u)
      have hstep_k := hstep ψ (ρ ^ k) (measurable_integral_kernel (κ ^ k) hφ)
        (pow_nonneg hρ.1.le k) ih x y
      have hkx : ∫ z, φ z ∂((κ ^ (k + 1)) x) = ∫ u, ψ u ∂κ x := by
        rw [pow_succ κ k]; exact integral_kernel_comp_of_bdd (κ ^ k) κ hφ hbdd x
      have hky : ∫ z, φ z ∂((κ ^ (k + 1)) y) = ∫ u, ψ u ∂κ y := by
        rw [pow_succ κ k]; exact integral_kernel_comp_of_bdd (κ ^ k) κ hφ hbdd y
      rw [hkx, hky, pow_succ']; exact hstep_k
  have hpt : ∀ x : E, |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π| ≤
      (2 + β * V x + β * ∫ w, V w ∂π) * ρ ^ n := fun x ↦ by
    let ψ : E → ℝ := fun y ↦ ∫ z, φ z ∂((κ ^ n) y)
    have hψ_int : Integrable ψ π := integrable_of_bdd_one (measurable_integral_kernel (κ ^ n) hφ)
      fun y ↦ abs_integral_prob_le_one ((κ ^ n) y) hbdd
    have hπ_eq : ∫ z, φ z ∂π = ∫ y, ψ y ∂π := by
      conv_lhs => rw [← (hπ.pow n).def]
      exact integral_comp_measure_of_bdd (κ ^ n) π hφ hbdd
    have hdiff_eq : (∫ z, φ z ∂((κ ^ n) x)) - ∫ z, φ z ∂π = ∫ y, (ψ x - ψ y) ∂π := by
      rw [hπ_eq, integral_sub (integrable_const _) hψ_int, integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    have hdom : Integrable (fun y ↦ ρ ^ n * (2 + β * V x + β * V y)) π :=
      ((integrable_const (2 + β * V x)).add (hVπ.const_mul β)).const_mul (ρ ^ n)
    have hlin : (fun y ↦ 2 + β * V x + β * V y) = fun y ↦ (2 + β * V x) + β * V y :=
      funext fun _ ↦ rfl
    rw [hdiff_eq]
    calc |∫ y, (ψ x - ψ y) ∂π| ≤ ∫ y, |ψ x - ψ y| ∂π := abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ ^ n * (2 + β * V x + β * V y) ∂π :=
          integral_mono ((integrable_const _).sub hψ_int).norm hdom fun y ↦ hpair n x y
      _ = (2 + β * V x + β * ∫ w, V w ∂π) * ρ ^ n := by
          rw [integral_const_mul, hlin, integral_const_add_mul hVπ, probReal_univ, mul_one]; ring
  refine ⟨hpt, ?_⟩
  have hWπ : Integrable (fun x ↦ 2 + β * V x + β * ∫ w, V w ∂π) π :=
    ((integrable_const (2 : ℝ)).add (hVπ.const_mul β)).add (integrable_const _)
  have hlin2 : (fun x ↦ 2 + β * V x + β * ∫ w, V w ∂π) =
      fun x ↦ (2 + β * ∫ w, V w ∂π) + β * V x := funext fun _ ↦ by ring
  refine (integral_abs_sub_le_of_pointwise (κ ^ n) π hWπ hφ hpt).trans_eq ?_
  rw [hlin2, integral_const_add_mul hVπ, probReal_univ, mul_one]; ring

/-- Multi-step (`κ ^ L`, `1 ≤ L`) uniform-in-observable pointwise geometric contraction: if `κ ^ L`
satisfies Foster–Lyapunov drift and small-set minorization with `π` `κ`-invariant and `V ∈ L^1(π)`,
there exist an integrable weight `W : E → ℝ` with `∫ W ∂π > 0` and `ρ ∈ (0, 1)` bounding
`|∫ φ ∂((κ ^ n) x) - ∫ φ ∂π| ≤ W x * ρ ^ n` for all `n : ℕ`, `x : E`, and measurable `|φ| ≤ 1`. -/
theorem exists_pointwise_pow_contraction_of_pow_drift_minorization {κ : Kernel E E}
    [IsMarkovKernel κ] {L : ℕ} (hL : 1 ≤ L)
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V ((κ ^ L) x) ∧ ∫ y, V y ∂((κ ^ L) x) ≤ γ * V x + K)
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ (κ ^ L) x)
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hVπ : Integrable V π) :
    ∃ W : E → ℝ, Measurable W ∧ (∀ x, 0 ≤ W x) ∧ Integrable W π ∧ 0 < ∫ x, W x ∂π ∧
      ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (n : ℕ) (φ : E → ℝ), Measurable φ → (∀ z, |φ z| ≤ 1) →
        ∀ x : E, |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π| ≤ W x * ρ ^ n := by
  have hπL : (κ ^ L).Invariant π := hπ.pow L
  obtain ⟨β, hβ, ρ₀, ⟨hρ₀_pos, hρ₀_lt1⟩, hLcontr⟩ :=
    exists_pow_osc_contraction_of_drift_minorization (κ := κ ^ L) hV hV0 hγ0 hγ1 hK0 hR hα0
      hdrift hmin hπL hVπ
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let ρ : ℝ := ρ₀ ^ ((1 : ℝ) / (L : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hρ₀_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hρ₀_pos.le hρ₀_lt1 (div_pos zero_lt_one hLpos)
  have hρ_powL : ρ ^ L = ρ₀ := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ₀_pos.le, one_div_mul_cancel hLpos.ne',
      Real.rpow_one]
  let cV : ℝ := ∫ w, V w ∂π
  have hcV0 : 0 ≤ cV := integral_nonneg hV0
  let W : E → ℝ := fun x ↦ ρ₀⁻¹ * (2 + β * V x + β * cV)
  have hWm : Measurable W :=
    ((measurable_const.add (hV.const_mul β)).add measurable_const).const_mul _
  have hW_ge : ∀ x, 2 * ρ₀⁻¹ ≤ W x := fun x ↦ by
    dsimp only [W]
    have : 0 ≤ β * V x + β * cV := add_nonneg (mul_nonneg hβ.le (hV0 x)) (mul_nonneg hβ.le hcV0)
    nlinarith [inv_pos.mpr hρ₀_pos]
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ (mul_pos zero_lt_two (inv_pos.mpr hρ₀_pos)).le.trans (hW_ge x)
  have hWπ : Integrable W π :=
    (((integrable_const (2 : ℝ)).add (hVπ.const_mul β)).add (integrable_const _)).const_mul _
  have hW_int_pos : 0 < ∫ x, W x ∂π := by
    have hlow : 2 * ρ₀⁻¹ ≤ ∫ x, W x ∂π := by
      simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using
        integral_mono (integrable_const (2 * ρ₀⁻¹)) hWπ hW_ge
    exact lt_of_lt_of_le (mul_pos zero_lt_two (inv_pos.mpr hρ₀_pos)) hlow
  refine ⟨W, hWm, hW0, hWπ, hW_int_pos, ρ, ⟨hρ_pos, hρ_lt1⟩, fun n φ hφ hbdd x ↦ ?_⟩
  let q : ℕ := n / L; let r : ℕ := n % L
  have hdiv_eq : r + L * q = n := by rw [add_comm]; exact Nat.div_add_mod n L
  have hn_le : n ≤ L * (q + 1) := by
    have hlt : n % L < L := Nat.mod_lt n (by omega)
    have hdm : L * q + n % L = n := Nat.div_add_mod n L
    nlinarith
  let ψ : E → ℝ := fun w ↦ ∫ z, φ z ∂((κ ^ r) w)
  have hpow_eq : (κ ^ n : Kernel E E) = (κ ^ r) ∘ₖ ((κ ^ L) ^ q) := by
    rw [← pow_mul, ← hdiv_eq, pow_add]; rfl
  have hlhs1 : ∫ z, φ z ∂((κ ^ n) x) = ∫ w, ψ w ∂(((κ ^ L) ^ q) x) := by
    rw [hpow_eq]; exact integral_kernel_comp_of_bdd (κ ^ r) ((κ ^ L) ^ q) hφ hbdd x
  have hlhs2 : ∫ z, φ z ∂π = ∫ w, ψ w ∂π := by
    conv_lhs => rw [← (hπ.pow r).def]
    exact integral_comp_measure_of_bdd (κ ^ r) π hφ hbdd
  rw [hlhs1, hlhs2]
  have hq_bd := (hLcontr q ψ (measurable_integral_kernel (κ ^ r) hφ)
    fun w ↦ abs_integral_prob_le_one ((κ ^ r) w) hbdd).1 x
  have hρ_cmp : ρ₀ ^ q ≤ ρ₀⁻¹ * ρ ^ n := by
    have h1 : ρ ^ (L * (q + 1)) ≤ ρ ^ n := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hn_le
    have h2 : ρ ^ (L * (q + 1)) = ρ₀ * ρ₀ ^ q := by rw [pow_mul, hρ_powL, pow_succ']
    rw [h2] at h1
    calc ρ₀ ^ q = ρ₀⁻¹ * (ρ₀ * ρ₀ ^ q) := by rw [inv_mul_cancel_left₀ hρ₀_pos.ne']
      _ ≤ ρ₀⁻¹ * ρ ^ n := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ₀_pos.le)
  have hbase0 : 0 ≤ 2 + β * V x + β * cV := by
    linarith [mul_nonneg hβ.le (hV0 x), mul_nonneg hβ.le hcV0]
  calc |∫ w, ψ w ∂(((κ ^ L) ^ q) x) - ∫ w, ψ w ∂π|
      ≤ (2 + β * V x + β * cV) * ρ₀ ^ q := hq_bd
    _ ≤ (2 + β * V x + β * cV) * (ρ₀⁻¹ * ρ ^ n) := mul_le_mul_of_nonneg_left hρ_cmp hbase0
    _ = W x * ρ ^ n := by dsimp only [W]; ring

/-- Multi-step (`κ ^ L`, `1 ≤ L`) geometric `L^1(π)` contraction corollary: if `κ ^ L` satisfies
Foster–Lyapunov drift and small-set minorization and `π` is `κ`-invariant with `V ∈ L^1(π)`, there
exist `C > 0` and `ρ ∈ (0, 1)` such that
`∫ x, |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π| ∂π ≤ C * ρ ^ n` for all `n : ℕ` and all measurable
`φ` with `|φ| ≤ 1`. -/
theorem exists_l1_pow_contraction_of_pow_drift_minorization {κ : Kernel E E}
    [IsMarkovKernel κ] {L : ℕ} (hL : 1 ≤ L)
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V ((κ ^ L) x) ∧ ∫ y, V y ∂((κ ^ L) x) ≤ γ * V x + K)
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ (κ ^ L) x)
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hVπ : Integrable V π) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ n : ℕ, ∀ φ : E → ℝ, Measurable φ → (∀ z, |φ z| ≤ 1) →
        ∫ x, |∫ z, φ z ∂((κ ^ n) x) - ∫ z, φ z ∂π| ∂π ≤ C * ρ ^ n := by
  obtain ⟨W, _hWm, _hW0, hWπ, hWpos, ρ, hρ, hpt⟩ :=
    exists_pointwise_pow_contraction_of_pow_drift_minorization hL hV hV0 hγ0 hγ1 hK0 hR hα0
      hdrift hmin hπ hVπ
  exact ⟨∫ x, W x ∂π, hWpos, ρ, hρ, fun n φ hφ hbdd ↦
    integral_abs_sub_le_of_pointwise (κ ^ n) π hWπ hφ (hpt n φ hφ hbdd)⟩

end HairerMattinglyContraction

/-! ### 2. Random-Iteration Markov Kernel and Non-Compact AR(1) Witness on `ℝ` -/

section RandomIterAndWitness

/-- Random-iteration Markov transition kernel on `E` driven by step map `Φ : E → F → E` and
innovation law `μ : Measure F`: `x ↦ μ.map (Φ x)`. -/
def randomIterKernel {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (Φ : E → F → E) (μ : Measure F) : Kernel E E :=
  Kernel.map (Kernel.id ×ₖ Kernel.const E μ) (Function.uncurry Φ)

/-- Definitional unfolding of `ProbabilityTheory.randomIterKernel`. -/
theorem randomIterKernel_def {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (Φ : E → F → E) (μ : Measure F) :
    randomIterKernel Φ μ = Kernel.map (Kernel.id ×ₖ Kernel.const E μ) (Function.uncurry Φ) := rfl

/-- Pointwise evaluation `randomIterKernel Φ μ x = μ.map (Φ x)` for jointly measurable `Φ` and
s-finite `μ`. -/
theorem randomIterKernel_apply {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {Φ : E → F → E} (hΦ : Measurable (Function.uncurry Φ)) (μ : Measure F) [SFinite μ] (x : E) :
    randomIterKernel Φ μ x = μ.map (Φ x) := by
  rw [randomIterKernel_def, Kernel.map_apply _ hΦ, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hΦ measurable_prodMk_left]
  rfl

/-- `randomIterKernel Φ μ` is a Markov kernel whenever `Φ` is jointly measurable and `μ` is a
probability measure. -/
theorem isMarkovKernel_randomIterKernel {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {Φ : E → F → E} (hΦ : Measurable (Function.uncurry Φ)) (μ : Measure F)
    [IsProbabilityMeasure μ] : IsMarkovKernel (randomIterKernel Φ μ) :=
  Kernel.IsMarkovKernel.map _ hΦ

/-- Uniform probability distribution on `[-1, 1] ⊆ ℝ`. -/
def ar1UnifMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `ProbabilityTheory.ar1UnifMeasure`. -/
theorem ar1UnifMeasure_def :
    ar1UnifMeasure = (2⁻¹ : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1) := rfl

/-- `ProbabilityTheory.ar1UnifMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureAr1UnifMeasure : IsProbabilityMeasure ar1UnifMeasure := by
  refine ⟨?_⟩
  rw [ar1UnifMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Contracting affine $\mathrm{AR}(1)$ Markov kernel on $\mathbb{R}$ associated with
$X_{n+1} = \frac{1}{2} X_n + U_n$, $U_n \sim \mathrm{Unif}[-1, 1]$. -/
def ar1UnifKernel : Kernel ℝ ℝ :=
  randomIterKernel (fun x u : ℝ ↦ (1 / 2) * x + u) ar1UnifMeasure

/-- Definitional unfolding of `ProbabilityTheory.ar1UnifKernel`. -/
theorem ar1UnifKernel_def :
    ar1UnifKernel = randomIterKernel (fun x u : ℝ ↦ (1 / 2) * x + u) ar1UnifMeasure := rfl

/-- `ProbabilityTheory.ar1UnifKernel` is a Markov kernel on `ℝ`. -/
instance instIsMarkovKernelAr1UnifKernel : IsMarkovKernel ar1UnifKernel :=
  isMarkovKernel_randomIterKernel (by fun_prop) ar1UnifMeasure

/-- Quadratic Foster–Lyapunov drift `∫ y, y ^ 2 ∂(ar1UnifKernel x) = (1 / 4) * x ^ 2 + 1 / 3` on
the non-compact state space `ℝ`. -/
theorem drift_ar1UnifKernel_sq (x : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ 2) (ar1UnifKernel x) ∧
      ∫ y, y ^ 2 ∂(ar1UnifKernel x) ≤ (1 / 4) * x ^ 2 + 1 / 3 := by
  have hm_step : Measurable (fun u : ℝ ↦ (1 / 2) * x + u) := by fun_prop
  have hm_sq : Measurable (fun y : ℝ ↦ y ^ 2) := by fun_prop
  rw [ar1UnifKernel_def, randomIterKernel_apply (by fun_prop)]
  have hcomp : Integrable (fun u : ℝ ↦ ((1 / 2) * x + u) ^ 2) ar1UnifMeasure := by
    rw [ar1UnifMeasure_def, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
    exact (Continuous.integrableOn_Icc (by fun_prop)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure hm_sq.aestronglyMeasurable hm_step.aemeasurable).mpr hcomp, ?_⟩
  rw [integral_map hm_step.aemeasurable hm_sq.aestronglyMeasurable, ar1UnifMeasure_def,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hexp : (fun u : ℝ ↦ ((1 / 2) * x + u) ^ 2) =
      fun u ↦ ((1 / 2) * x) ^ 2 + x * u + u ^ 2 := funext fun u ↦ by ring
  have hi_lin : IntervalIntegrable (fun u : ℝ ↦ x * u) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hexp, intervalIntegral.integral_add (intervalIntegrable_const.add hi_lin)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add intervalIntegrable_const hi_lin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    show (fun u : ℝ ↦ u) = fun u ↦ u ^ 1 from funext fun u ↦ (pow_one u).symm,
    integral_pow, integral_pow]
  norm_num; linarith

/-- Small-set Doeblin minorization of `ar1UnifKernel` on `{x : ℝ | x ^ 2 ≤ 1}` by `1 / 2` times
the uniform measure on `[-1 / 2, 1 / 2]`. -/
theorem minorization_ar1UnifKernel_sq :
    IsProbabilityMeasure (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) ∧
      ∀ x : ℝ, x ^ 2 ≤ 1 →
        ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)) ≤
          ar1UnifKernel x := by
  have hprob : IsProbabilityMeasure (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc,
      show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.ofReal_one]⟩
  refine ⟨hprob, fun x hx ↦ Measure.le_iff.mpr fun B hB ↦ ?_⟩
  have hx_bd : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  have hm_step : Measurable (fun u : ℝ ↦ (1 / 2) * x + u) := by fun_prop
  rw [ar1UnifKernel_def, randomIterKernel_apply (by fun_prop), Measure.map_apply hm_step hB,
    ar1UnifMeasure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (hB.preimage hm_step), Measure.restrict_apply hB,
    show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have htrans : volume (B ∩ Icc (-1 / 2 : ℝ) (1 / 2)) =
      (volume.map (fun u : ℝ ↦ (1 / 2) * x + u)) (B ∩ Icc (-1 / 2 : ℝ) (1 / 2)) := by
    rw [(measurePreserving_add_left volume ((1 / 2) * x)).map_eq]
  rw [htrans, Measure.map_apply hm_step (hB.inter measurableSet_Icc)]
  refine measure_mono fun u ⟨huB, huI⟩ ↦ ⟨huB, ?_⟩
  simp only [mem_Icc] at huI ⊢; constructor <;> linarith

/-- Concrete non-compact infinite-state-space witness: any invariant probability measure `π` for
the contracting affine $\mathrm{AR}(1)$ kernel `ar1UnifKernel` on `ℝ` with finite second moment
satisfies geometric `L^1(π)` contraction over all bounded measurable observables. -/
theorem exists_l1_contraction_ar1UnifKernel {π : Measure ℝ} [IsProbabilityMeasure π]
    (hπ : ar1UnifKernel.Invariant π) (hVπ : Integrable (fun x : ℝ ↦ x ^ 2) π) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (n : ℕ) (φ : ℝ → ℝ), Measurable φ → (∀ z, |φ z| ≤ 1) →
        ∫ x, |∫ z, φ z ∂((ar1UnifKernel ^ n) x) - ∫ z, φ z ∂π| ∂π ≤ C * ρ ^ n := by
  obtain ⟨hν_prob, hmin⟩ := minorization_ar1UnifKernel_sq
  exact exists_l1_pow_contraction_of_pow_drift_minorization (κ := ar1UnifKernel) (L := 1)
    (γ := 1 / 4) (K := 1 / 3) (R := 1) (α := 1 / 2)
    le_rfl (by fun_prop) (fun x ↦ sq_nonneg x) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa only [pow_one] using drift_ar1UnifKernel_sq)
    (by simpa only [pow_one] using hmin) hπ hVπ

end RandomIterAndWitness


end ProbabilityTheory
