/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ExtremeValue.GarchVolatility.Basic
public import PaperLib.Probability.MarkovChain.CausalIterationMixing
public import PaperLib.Probability.MarkovChain.HarrisContraction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Compact

/-!
# Geometric Ergodicity and Geometric Strong Mixing for Stationary GARCH(1,1) Processes

We establish geometric ergodicity and geometric strong ($\alpha$-) mixing (both past-vs-future and
interval-vs-complement) for the stationary causal $\mathrm{GARCH}(1,1)$ squared-volatility
perpetuity
$Z_v^2 = \alpha_0(1 + \sum_{k=0}^\infty \prod_{j=0}^k (\alpha_1 \xi_{v-1-j}^2 + \beta_1))$
and volatility $Z_v = \sqrt{Z_v^2}$ under fractional moment contraction $\mathbb{E}[A_0^s] < 1$
($s \in (0, 1]$) and a strictly positive Lebesgue innovation density $f_\xi > 0$
(Boussama 1998; Lindner 2009; Meyn–Tweedie 2009; Hairer–Mattingly 2011; Mikosch–Rezapour 2013).

## Main declarations

* `ProbabilityTheory.garchSqStep`, `ProbabilityTheory.garchSqKernel`,
  `ProbabilityTheory.garchSqClampedStep`, `ProbabilityTheory.garchSqClampedKernel`,
  `ProbabilityTheory.garchLyapunov`.
* `ProbabilityTheory.drift_garchSqClampedKernel_one`,
  `ProbabilityTheory.drift_garchSqClampedKernel_sq`,
  `ProbabilityTheory.integrable_garchLyapunov_garchSqSeries`.
* `ProbabilityTheory.garchFactorDensity`,
  `ProbabilityTheory.map_garchFactor_eq_withDensity`,
  `ProbabilityTheory.minorization_garchSqClampedKernel_sq`.
* `ProbabilityTheory.exists_geometric_alphaMixing_garchSqSeries`,
  `ProbabilityTheory.exists_geometric_alphaMixing_garchVol`,
  `ProbabilityTheory.exists_geometric_alphaMixing_garchVol_of_kesten`,
  `ProbabilityTheory.laplaceDensity`,
  `ProbabilityTheory.exists_geometric_alphaMixing_garchVol_laplace`.

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. GARCH(1,1) Transition Kernels and Foster–Lyapunov Fractional-Moment Drift -/

section GarchMarkovKernel

/-- One-step squared-volatility update map
$(x, u) \mapsto \alpha_0 + (\alpha_1 u^2 + \beta_1) x$. -/
def garchSqStep (α₀ α₁ β₁ x u : ℝ) : ℝ :=
  α₀ + (α₁ * u ^ 2 + β₁) * x

/-- Canonical one-step Markov transition kernel on $\mathbb{R}$ for $\mathrm{GARCH}(1,1)$ squared
volatility driven by innovation law $\mu_\xi$. -/
def garchSqKernel (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ) : Kernel ℝ ℝ :=
  randomIterKernel (garchSqStep α₀ α₁ β₁) μ_ξ

/-- Definitional unfolding of `ProbabilityTheory.garchSqKernel`. -/
theorem garchSqKernel_def (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ) :
    garchSqKernel α₀ α₁ β₁ μ_ξ = randomIterKernel (garchSqStep α₀ α₁ β₁) μ_ξ := rfl

/-- Pointwise evaluation `garchSqKernel α₀ α₁ β₁ μ_ξ x = μ_ξ.map (garchSqStep α₀ α₁ β₁ x)`. -/
@[simp]
theorem garchSqKernel_apply (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ) [SFinite μ_ξ] (x : ℝ) :
    garchSqKernel α₀ α₁ β₁ μ_ξ x = μ_ξ.map (garchSqStep α₀ α₁ β₁ x) :=
  randomIterKernel_apply (by unfold garchSqStep; fun_prop) μ_ξ x

/-- `garchSqKernel α₀ α₁ β₁ μ_ξ` is a Markov kernel whenever `μ_ξ` is a probability measure. -/
theorem isMarkovKernel_garchSqKernel (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_ξ] : IsMarkovKernel (garchSqKernel α₀ α₁ β₁ μ_ξ) :=
  isMarkovKernel_randomIterKernel (by unfold garchSqStep; fun_prop) μ_ξ

/-- Lower-clamped squared-volatility step map
$(x, u) \mapsto \alpha_0 + (\alpha_1 u^2 + \beta_1) \max(x, \alpha_0)$, which agrees with
`garchSqStep` on $[\alpha_0, \infty)$ while keeping the state space $\mathbb{R}$. -/
def garchSqClampedStep (α₀ α₁ β₁ x u : ℝ) : ℝ :=
  α₀ + (α₁ * u ^ 2 + β₁) * max x α₀

/-- Markov transition kernel induced by `garchSqClampedStep`. -/
def garchSqClampedKernel (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ) : Kernel ℝ ℝ :=
  randomIterKernel (garchSqClampedStep α₀ α₁ β₁) μ_ξ

/-- Definitional unfolding of `ProbabilityTheory.garchSqClampedKernel`. -/
theorem garchSqClampedKernel_def (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ) :
    garchSqClampedKernel α₀ α₁ β₁ μ_ξ = randomIterKernel (garchSqClampedStep α₀ α₁ β₁) μ_ξ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.garchSqClampedKernel`. -/
@[simp]
theorem garchSqClampedKernel_apply (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ) [SFinite μ_ξ] (x : ℝ) :
    garchSqClampedKernel α₀ α₁ β₁ μ_ξ x = μ_ξ.map (garchSqClampedStep α₀ α₁ β₁ x) :=
  randomIterKernel_apply (by unfold garchSqClampedStep; fun_prop) μ_ξ x

/-- `garchSqClampedKernel α₀ α₁ β₁ μ_ξ` is a Markov kernel when `μ_ξ` is a probability measure. -/
theorem isMarkovKernel_garchSqClampedKernel (α₀ α₁ β₁ : ℝ) (μ_ξ : Measure ℝ)
    [IsProbabilityMeasure μ_ξ] : IsMarkovKernel (garchSqClampedKernel α₀ α₁ β₁ μ_ξ) :=
  isMarkovKernel_randomIterKernel (by unfold garchSqClampedStep; fun_prop) μ_ξ

/-- Agreement of `garchSqClampedKernel` and `garchSqKernel` on `[α₀, ∞)`. -/
theorem garchSqClampedKernel_eq_of_ge {α₀ x : ℝ} (hx : α₀ ≤ x) (α₁ β₁ : ℝ) (μ_ξ : Measure ℝ)
    [SFinite μ_ξ] :
    garchSqClampedKernel α₀ α₁ β₁ μ_ξ x = garchSqKernel α₀ α₁ β₁ μ_ξ x := by
  rw [garchSqClampedKernel_apply, garchSqKernel_apply]
  congr 1; ext u; simp only [garchSqClampedStep, garchSqStep, max_eq_left hx]

/-- Fractional-moment Foster–Lyapunov potential $V(x) = \max(x, \alpha_0)^s$ on $\mathbb{R}$. -/
def garchLyapunov (α₀ s x : ℝ) : ℝ :=
  (max x α₀) ^ s

/-- Definitional unfolding of `ProbabilityTheory.garchLyapunov`. -/
@[simp]
theorem garchLyapunov_def (α₀ s x : ℝ) :
    garchLyapunov α₀ s x = (max x α₀) ^ s := rfl

/-- Nonnegativity of `garchLyapunov α₀ s x` when `0 ≤ α₀`. -/
theorem garchLyapunov_nonneg {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (s x : ℝ) :
    0 ≤ garchLyapunov α₀ s x :=
  Real.rpow_nonneg (hα₀.trans (le_max_right x α₀)) s

/-- Measurability of `garchLyapunov α₀ s`. -/
theorem measurable_garchLyapunov (α₀ s : ℝ) : Measurable (garchLyapunov α₀ s) :=
  ((measurable_id.max measurable_const).pow_const s)

/-- One-step Foster–Lyapunov fractional-moment drift for `garchSqClampedKernel`:
`∫ y, V y ∂(κ x) ≤ γ * V x + α₀ ^ s` where `γ = ∫ u, (α₁ * u ^ 2 + β₁) ^ s ∂μ_ξ`. -/
theorem drift_garchSqClampedKernel_one {α₀ α₁ β₁ s : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hβ₁ : 0 ≤ β₁) (hs0 : 0 < s) (hs1 : s ≤ 1) {μ_ξ : Measure ℝ} [IsProbabilityMeasure μ_ξ]
    (hA_int : Integrable (fun u : ℝ ↦ (α₁ * u ^ 2 + β₁) ^ s) μ_ξ) (x : ℝ) :
    Integrable (garchLyapunov α₀ s) (garchSqClampedKernel α₀ α₁ β₁ μ_ξ x) ∧
      ∫ y, garchLyapunov α₀ s y ∂(garchSqClampedKernel α₀ α₁ β₁ μ_ξ x) ≤
        (∫ u, (α₁ * u ^ 2 + β₁) ^ s ∂μ_ξ) * garchLyapunov α₀ s x + α₀ ^ s := by
  have hstep_m : Measurable (garchSqClampedStep α₀ α₁ β₁ x) := by
    unfold garchSqClampedStep; fun_prop
  have hV_m : Measurable (garchLyapunov α₀ s) := measurable_garchLyapunov α₀ s
  have hpt : ∀ u : ℝ, garchLyapunov α₀ s (garchSqClampedStep α₀ α₁ β₁ x u) ≤
      (α₁ * u ^ 2 + β₁) ^ s * garchLyapunov α₀ s x + α₀ ^ s := fun u ↦ by
    have hA0 : 0 ≤ α₁ * u ^ 2 + β₁ := add_nonneg (mul_nonneg hα₁ (sq_nonneg u)) hβ₁
    have hm0 : 0 ≤ max x α₀ := hα₀.le.trans (le_max_right x α₀)
    have hge : α₀ ≤ garchSqClampedStep α₀ α₁ β₁ x u := by
      dsimp only [garchSqClampedStep]; linarith [mul_nonneg hA0 hm0]
    rw [garchLyapunov_def, max_eq_left hge, garchSqClampedStep, add_comm]
    calc ((α₁ * u ^ 2 + β₁) * max x α₀ + α₀) ^ s
        ≤ ((α₁ * u ^ 2 + β₁) * max x α₀) ^ s + α₀ ^ s :=
          Real.rpow_add_le_add_rpow (mul_nonneg hA0 hm0) hα₀.le hs0.le hs1
      _ = (α₁ * u ^ 2 + β₁) ^ s * garchLyapunov α₀ s x + α₀ ^ s := by
          rw [Real.mul_rpow hA0 hm0, garchLyapunov_def]
  have hdom : Integrable (fun u : ℝ ↦ (α₁ * u ^ 2 + β₁) ^ s * garchLyapunov α₀ s x + α₀ ^ s) μ_ξ :=
    (hA_int.mul_const (garchLyapunov α₀ s x)).add (integrable_const (α₀ ^ s))
  have hcomp : Integrable (fun u : ℝ ↦ garchLyapunov α₀ s (garchSqClampedStep α₀ α₁ β₁ x u)) μ_ξ :=
    hdom.mono' (hV_m.comp hstep_m).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (garchLyapunov_nonneg hα₀.le s _)]; exact hpt u)
  rw [garchSqClampedKernel_apply]
  refine ⟨(integrable_map_measure hV_m.aestronglyMeasurable hstep_m.aemeasurable).mpr hcomp, ?_⟩
  rw [integral_map hstep_m.aemeasurable hV_m.aestronglyMeasurable]
  calc ∫ u, garchLyapunov α₀ s (garchSqClampedStep α₀ α₁ β₁ x u) ∂μ_ξ
      ≤ ∫ u, ((α₁ * u ^ 2 + β₁) ^ s * garchLyapunov α₀ s x + α₀ ^ s) ∂μ_ξ :=
        integral_mono hcomp hdom hpt
    _ = (∫ u, (α₁ * u ^ 2 + β₁) ^ s ∂μ_ξ) * garchLyapunov α₀ s x + α₀ ^ s := by
        rw [integral_add (hA_int.mul_const _) (integrable_const _), integral_mul_const,
          integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Two-step Foster–Lyapunov fractional-moment drift for
`(garchSqClampedKernel α₀ α₁ β₁ μ_ξ) ^ 2`. -/
theorem drift_garchSqClampedKernel_sq {α₀ α₁ β₁ s : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hβ₁ : 0 ≤ β₁) (hs0 : 0 < s) (hs1 : s ≤ 1) {μ_ξ : Measure ℝ} [IsProbabilityMeasure μ_ξ]
    (hA_int : Integrable (fun u : ℝ ↦ (α₁ * u ^ 2 + β₁) ^ s) μ_ξ) (x : ℝ) :
    Integrable (garchLyapunov α₀ s) (((garchSqClampedKernel α₀ α₁ β₁ μ_ξ) ^ 2) x) ∧
      ∫ y, garchLyapunov α₀ s y ∂(((garchSqClampedKernel α₀ α₁ β₁ μ_ξ) ^ 2) x) ≤
        (∫ u, (α₁ * u ^ 2 + β₁) ^ s ∂μ_ξ) ^ 2 * garchLyapunov α₀ s x +
          (1 + ∫ u, (α₁ * u ^ 2 + β₁) ^ s ∂μ_ξ) * α₀ ^ s := by
  set κ := garchSqClampedKernel α₀ α₁ β₁ μ_ξ
  have := isMarkovKernel_garchSqClampedKernel α₀ α₁ β₁ μ_ξ
  set V := garchLyapunov α₀ s
  have hVm : Measurable V := measurable_garchLyapunov α₀ s
  have hV0 : ∀ z, 0 ≤ V z := garchLyapunov_nonneg hα₀.le s
  set γ : ℝ := ∫ u, (α₁ * u ^ 2 + β₁) ^ s ∂μ_ξ
  have hγ0 : 0 ≤ γ := integral_nonneg fun u ↦
    Real.rpow_nonneg (add_nonneg (mul_nonneg hα₁ (sq_nonneg u)) hβ₁) s
  have h1 := drift_garchSqClampedKernel_one hα₀ hα₁ hβ₁ hs0 hs1 hA_int
  have hpow2 : (κ ^ 2) x = (κ x).bind κ := by rw [pow_two]; rfl
  have hlin_bd : ∫⁻ y, ENNReal.ofReal (V y) ∂((κ ^ 2) x) ≤
      ENNReal.ofReal (γ ^ 2 * V x + (1 + γ) * α₀ ^ s) := by
    rw [hpow2, Measure.lintegral_bind (Kernel.aemeasurable κ) hVm.ennreal_ofReal.aemeasurable]
    have hinner : ∀ z, ∫⁻ y, ENNReal.ofReal (V y) ∂κ z ≤ ENNReal.ofReal (γ * V z + α₀ ^ s) :=
      fun z ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (h1 z).1 (ae_of_all _ hV0)]
        exact ENNReal.ofReal_le_ofReal (h1 z).2
    have hdom2 : Integrable (fun z ↦ γ * V z + α₀ ^ s) (κ x) :=
      ((h1 x).1.const_mul γ).add (integrable_const (α₀ ^ s))
    calc ∫⁻ z, (∫⁻ y, ENNReal.ofReal (V y) ∂κ z) ∂κ x
        ≤ ∫⁻ z, ENNReal.ofReal (γ * V z + α₀ ^ s) ∂κ x := lintegral_mono hinner
      _ = ENNReal.ofReal (∫ z, (γ * V z + α₀ ^ s) ∂κ x) :=
          (ofReal_integral_eq_lintegral_ofReal hdom2
            (ae_of_all _ fun z ↦
              add_nonneg (mul_nonneg hγ0 (hV0 z)) (Real.rpow_nonneg hα₀.le s))).symm
      _ ≤ ENNReal.ofReal (γ ^ 2 * V x + (1 + γ) * α₀ ^ s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_add ((h1 x).1.const_mul γ) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul, probReal_univ, one_mul]
          have := (h1 x).2; nlinarith
  have hV_enorm : (fun z ↦ ‖V z‖ₑ) = fun z ↦ ENNReal.ofReal (V z) :=
    funext fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV0 z)]
  have hV_int : Integrable V ((κ ^ 2) x) :=
    ⟨hVm.aestronglyMeasurable, by
      dsimp only [HasFiniteIntegral]
      rw [hV_enorm]; exact lt_of_le_of_lt hlin_bd ENNReal.ofReal_lt_top⟩
  refine ⟨hV_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (sq_nonneg γ) (hV0 x))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hα₀.le s))),
    ofReal_integral_eq_lintegral_ofReal hV_int (ae_of_all _ hV0)]
  exact hlin_bd

private lemma rpow_one_add_finset_sum_le {ι : Type*} (t : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + ∑ i ∈ t, f i) ^ s ≤ 1 + ∑ i ∈ t, (f i) ^ s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (f a), ← add_assoc]
    calc (1 + ∑ i ∈ t, f i + f a) ^ s
        ≤ (1 + ∑ i ∈ t, f i) ^ s + (f a) ^ s :=
          Real.rpow_add_le_add_rpow (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hf i))
            (hf a) hs0 hs1
      _ ≤ (1 + ∑ i ∈ t, (f i) ^ s) + (f a) ^ s := add_le_add_left ih _
      _ = 1 + (f a ^ s + ∑ i ∈ t, (f i) ^ s) := by rw [add_assoc, add_comm (∑ i ∈ t, f i ^ s)]

/-- Integrability of `garchLyapunov α₀ s` under the stationary marginal law
`P.map (garchSqSeries α₀ α₁ β₁ ξ 0)` whenever `E[A₀ ^ s] < 1` (`0 < s ≤ 1`). -/
theorem integrable_garchLyapunov_garchSqSeries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₀ α₁ β₁ s : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ s) P)
    (hA_lt : ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P < 1) :
    Integrable (garchLyapunov α₀ s) (P.map (garchSqSeries α₀ α₁ β₁ ξ 0)) := by
  have := hξ_ind.isProbabilityMeasure
  let A := garchFactor α₁ β₁ ξ
  have hA_pos : ∀ u ω, 0 < A u ω := garchFactor_pos hα₁ hβ₁ ξ
  let f : ℕ → Ω → ℝ := fun k ω ↦ ∏ j ∈ Finset.range (k + 1), A (0 - 1 - (j : ℤ)) ω
  have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω ↦ Finset.prod_nonneg fun _ _ ↦ (hA_pos _ ω).le
  have hfm : ∀ k, Measurable (f k) := fun k ↦
    Finset.measurable_fun_prod _ fun _ _ ↦ measurable_garchFactor α₁ β₁ hξ_meas _
  set r : ℝ := ∫ ω, (A 0 ω) ^ s ∂P
  have hr0 : 0 ≤ r := integral_nonneg fun ω ↦ Real.rpow_nonneg (hA_pos 0 ω).le s
  have hmA : Measurable (fun x : ℝ ↦ α₁ * x ^ 2 + β₁) := by fun_prop
  have hterm : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal ((f k ω) ^ s) ∂P = ENNReal.ofReal (r ^ (k + 1)) := by
    intro k
    have hinj : Function.Injective (fun j : ℕ ↦ (0 : ℤ) - 1 - (j : ℤ)) := fun a b h ↦ by
      dsimp at h; omega
    have hX_ind :
        iIndepFun (fun (j : ℕ) (ω : Ω) ↦ ENNReal.ofReal ((A (0 - 1 - (j : ℤ)) ω) ^ s)) P :=
      ((hξ_ind.comp (fun _ x ↦ α₁ * x ^ 2 + β₁) (fun _ ↦ hmA)).precomp hinj).comp
        (fun _ a ↦ ENNReal.ofReal (a ^ s)) (fun _ ↦ by fun_prop)
    have hprod_eq : ∀ ω, ENNReal.ofReal ((f k ω) ^ s) =
        ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal ((A (0 - 1 - (j : ℤ)) ω) ^ s) := fun ω ↦ by
      dsimp only [f]
      rw [finset_prod_rpow_of_pos _ (fun _ _ ↦ hA_pos _ ω),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hA_pos _ ω).le s]
    simp_rw [hprod_eq]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (k + 1))
      (fun j ω ↦ ENNReal.ofReal ((A (0 - 1 - (j : ℤ)) ω) ^ s)) hX_ind
      (fun j ↦ ((measurable_garchFactor α₁ β₁ hξ_meas _).pow_const s).ennreal_ofReal)]
    have hfac : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal ((A (0 - 1 - (j : ℤ)) ω) ^ s) ∂P = ENNReal.ofReal r :=
      fun j ↦ by
        have hid : IdentDistrib (fun ω ↦ ENNReal.ofReal ((A (0 - 1 - (j : ℤ)) ω) ^ s))
            (fun ω ↦ ENNReal.ofReal ((A 0 ω) ^ s)) P P :=
          (((hξ_id (0 - 1 - (j : ℤ)) 0).comp hmA).comp (measurable_id.pow_const s)).comp
            ENNReal.measurable_ofReal
        rw [hid.lintegral_eq, ← ofReal_integral_eq_lintegral_ofReal hA_int
          (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hA_pos 0 ω).le s)]
    simp_rw [hfac, Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow hr0]
  have hae_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ f k ω) := by
    filter_upwards [ae_summable_garchSqTerms_of_rpow_lt_one hα₁ hβ₁ hξ_meas hξ_ind hξ_id hs0 hs1
      hA_int hA_lt] with ω hω using hω 0
  let g_seq : ℕ → Ω → ℝ≥0∞ := fun N ω ↦
    ENNReal.ofReal (α₀ ^ s * (1 + ∑ k ∈ Finset.range N, f k ω) ^ s)
  have hg_mono : Monotone g_seq := fun m n hmn ω ↦ by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, f k ω := Finset.sum_nonneg fun k _ ↦ hf_nn k ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) ?_ hs0.le)
      (Real.rpow_nonneg hα₀.le s))
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun k _ _ ↦ hf_nn k ω]
  have hg_meas : ∀ N, Measurable (g_seq N) := fun N ↦
    (((Finset.measurable_fun_sum _ fun k _ ↦ hfm k).const_add 1).pow_const s |>.const_mul
      (α₀ ^ s)).ennreal_ofReal
  have hg_bound : ∀ N, ∫⁻ ω, g_seq N ω ∂P ≤
      ENNReal.ofReal (α₀ ^ s) * (1 + ∑' k : ℕ, ENNReal.ofReal (r ^ (k + 1))) := fun N ↦ by
    have hpt : ∀ ω, g_seq N ω ≤
        ENNReal.ofReal (α₀ ^ s) * (1 + ∑ k ∈ Finset.range N, ENNReal.ofReal ((f k ω) ^ s)) :=
      fun ω ↦ by
        dsimp only [g_seq]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hα₀.le s)]
        refine mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal
          (rpow_one_add_finset_sum_le _ (fun k ↦ hf_nn k ω) hs0.le hs1)).trans ?_) bot_le
        induction Finset.range N using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (f a ω ^ s), ← add_assoc,
            ENNReal.ofReal_add (add_nonneg zero_le_one
              (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hf_nn k ω) s))
              (Real.rpow_nonneg (hf_nn a ω) s),
            add_comm (ENNReal.ofReal (f a ω ^ s)), ← add_assoc]
          exact add_le_add_left ih _
    have hsum_meas : Measurable (fun ω ↦ 1 + ∑ k ∈ Finset.range N, ENNReal.ofReal ((f k ω) ^ s)) :=
      measurable_const.add
        (Finset.measurable_fun_sum _ fun k _ ↦ ((hfm k).pow_const s).ennreal_ofReal)
    have hfin_sum_lint : ∫⁻ ω, ∑ k ∈ Finset.range N, ENNReal.ofReal ((f k ω) ^ s) ∂P =
        ∑ k ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal ((f k ω) ^ s) ∂P := by
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left ((hfm a).pow_const s).ennreal_ofReal, ih]
    calc ∫⁻ ω, g_seq N ω ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (α₀ ^ s) *
            (1 + ∑ k ∈ Finset.range N, ENNReal.ofReal ((f k ω) ^ s)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (α₀ ^ s) *
            (1 + ∑ k ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal ((f k ω) ^ s) ∂P) := by
          rw [lintegral_const_mul _ hsum_meas,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            hfin_sum_lint]
      _ ≤ ENNReal.ofReal (α₀ ^ s) * (1 + ∑' k : ℕ, ENNReal.ofReal (r ^ (k + 1))) := by
          simp_rw [hterm]
          exact mul_le_mul_of_nonneg_left
            (add_le_add_right (sum_le_tsum (Finset.range N)) 1) bot_le
  have htsum_fin : ∑' k : ℕ, ENNReal.ofReal (r ^ (k + 1)) < ⊤ := by
    have hsum : Summable (fun k : ℕ ↦ r ^ (k + 1)) :=
      (summable_geometric_of_lt_one hr0 hA_lt).comp_injective Nat.succ_injective
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr0 _) hsum]
    exact ENNReal.ofReal_lt_top
  have hsup_eq : ∀ᵐ ω ∂P, (⨆ N : ℕ, g_seq N ω) =
      ENNReal.ofReal (garchLyapunov α₀ s (garchSqSeries α₀ α₁ β₁ ξ 0 ω)) := by
    filter_upwards [hae_sum] with ω hω
    have hge : α₀ ≤ garchSqSeries α₀ α₁ β₁ ξ 0 ω :=
      garchSqSeries_ge hα₀.le hα₁ hβ₁.le ξ 0 ω
    have htsum_nn : 0 ≤ ∑' k : ℕ,
        ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (0 - 1 - (j : ℤ)) ω :=
      tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (hA_pos _ ω).le
    rw [garchLyapunov_def, max_eq_left hge, garchSqSeries_apply,
      Real.mul_rpow hα₀.le (by linarith)]
    have hcont : Continuous (fun t : ℝ ↦
        ENNReal.ofReal (α₀ ^ s * (1 + t) ^ s)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have ht : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k ω) atTop (𝓝 (∑' k : ℕ, f k ω)) :=
      hω.hasSum.tendsto_sum_nat
    have hlim := (hcont.tendsto (∑' k : ℕ, f k ω)).comp ht
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn ω) hlim
  have hfin_int :
      ∫⁻ ω, ENNReal.ofReal (garchLyapunov α₀ s (garchSqSeries α₀ α₁ β₁ ξ 0 ω)) ∂P < ⊤ := by
    rw [← lintegral_congr_ae hsup_eq, lintegral_iSup hg_meas hg_mono]
    exact lt_of_le_of_lt (iSup_le hg_bound)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, htsum_fin⟩))
  have hX0_m := measurable_garchSqSeries α₀ hα₁ hβ₁.le hξ_meas 0
  have hVm := measurable_garchLyapunov α₀ s
  have hV_enorm : (fun ω ↦ ‖(garchLyapunov α₀ s ∘ garchSqSeries α₀ α₁ β₁ ξ 0) ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal (garchLyapunov α₀ s (garchSqSeries α₀ α₁ β₁ ξ 0 ω)) :=
    funext fun ω ↦ by
      simp only [Function.comp_apply, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (garchLyapunov_nonneg hα₀.le s _)]
  refine (integrable_map_measure hVm.aestronglyMeasurable hX0_m.aemeasurable).mpr ?_
  refine ⟨(hVm.comp hX0_m).aestronglyMeasurable, ?_⟩
  dsimp only [HasFiniteIntegral]
  rw [hV_enorm]
  exact hfin_int

end GarchMarkovKernel

/-! ### 2. Pushforward Factor Density and 2-Step Uniform Small-Set Minorization -/

section GarchFactorDensityAndMinorization

/-- Pushforward Lebesgue density of $A = \alpha_1 \xi^2 + \beta_1$ when $\xi$ has Lebesgue density
$f_\xi$: $g_A(a) = (f_\xi(\sqrt{(a - \beta_1)/\alpha_1}) + f_\xi(-\sqrt{(a - \beta_1)/\alpha_1})) /
(2 \sqrt{\alpha_1 (a - \beta_1)})$ for $a > \beta_1$, and $0$ otherwise. -/
def garchFactorDensity (α₁ β₁ : ℝ) (f_ξ : ℝ → ℝ) (a : ℝ) : ℝ :=
  if β₁ < a then
    (f_ξ (Real.sqrt ((a - β₁) / α₁)) + f_ξ (-Real.sqrt ((a - β₁) / α₁))) /
      (2 * Real.sqrt (α₁ * (a - β₁)))
  else 0

/-- Definitional unfolding of `ProbabilityTheory.garchFactorDensity`. -/
theorem garchFactorDensity_def (α₁ β₁ : ℝ) (f_ξ : ℝ → ℝ) (a : ℝ) :
    garchFactorDensity α₁ β₁ f_ξ a = if β₁ < a then
      (f_ξ (Real.sqrt ((a - β₁) / α₁)) + f_ξ (-Real.sqrt ((a - β₁) / α₁))) /
        (2 * Real.sqrt (α₁ * (a - β₁)))
    else 0 := rfl

/-- Nonnegativity of `garchFactorDensity` when `0 ≤ f_ξ`. -/
theorem garchFactorDensity_nonneg (α₁ β₁ : ℝ) {f_ξ : ℝ → ℝ} (hf : ∀ u, 0 ≤ f_ξ u) (a : ℝ) :
    0 ≤ garchFactorDensity α₁ β₁ f_ξ a := by
  dsimp only [garchFactorDensity]; split_ifs with ha
  · exact div_nonneg (add_nonneg (hf _) (hf _)) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  · exact le_rfl

/-- Strict positivity of `garchFactorDensity` on `(β₁, ∞)` when `0 < α₁` and `0 < f_ξ`. -/
theorem garchFactorDensity_pos {α₁ : ℝ} (hα₁ : 0 < α₁) (β₁ : ℝ) {f_ξ : ℝ → ℝ}
    (hf : ∀ u, 0 < f_ξ u) {a : ℝ} (ha : β₁ < a) :
    0 < garchFactorDensity α₁ β₁ f_ξ a := by
  rw [garchFactorDensity_def]; simp only [ha, ↓reduceIte]
  exact div_pos (add_pos (hf _) (hf _))
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hα₁ (sub_pos.mpr ha))))

/-- Measurability of `garchFactorDensity` for measurable `f_ξ`. -/
theorem measurable_garchFactorDensity (α₁ β₁ : ℝ) {f_ξ : ℝ → ℝ} (hf : Measurable f_ξ) :
    Measurable (garchFactorDensity α₁ β₁ f_ξ) := by
  unfold garchFactorDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((hf.comp (by fun_prop)).add (hf.comp (by fun_prop))).div (by fun_prop)

private lemma hasDerivAt_quad_step (α₁ β₁ u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ α₁ * x ^ 2 + β₁) (2 * α₁ * u) u := by
  convert ((hasDerivAt_pow 2 u).const_mul α₁).add_const β₁ using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

private lemma image_Ioi_zero_quad {α₁ : ℝ} (hα₁ : 0 < α₁) (β₁ : ℝ) :
    (fun u : ℝ ↦ α₁ * u ^ 2 + β₁) '' Ioi 0 = Ioi β₁ := by
  ext a; simp only [mem_image, mem_Ioi]; constructor
  · rintro ⟨u, hu, rfl⟩; linarith [mul_pos hα₁ (sq_pos_of_pos hu)]
  · intro ha
    refine ⟨Real.sqrt ((a - β₁) / α₁), Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ha) hα₁), ?_⟩
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ha.le) hα₁.le),
      mul_div_cancel₀ _ hα₁.ne', sub_add_cancel]

private lemma image_Iio_zero_quad {α₁ : ℝ} (hα₁ : 0 < α₁) (β₁ : ℝ) :
    (fun u : ℝ ↦ α₁ * u ^ 2 + β₁) '' Iio 0 = Ioi β₁ := by
  ext a; simp only [mem_image, mem_Iio]; constructor
  · rintro ⟨u, hu, rfl⟩; exact lt_add_of_pos_left β₁ (mul_pos hα₁ (sq_pos_of_neg hu))
  · intro ha
    refine ⟨-Real.sqrt ((a - β₁) / α₁),
      neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr ha) hα₁)), ?_⟩
    rw [neg_sq, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ha.le) hα₁.le),
      mul_div_cancel₀ _ hα₁.ne', sub_add_cancel]

private lemma two_mul_sqrt_mul_eq {α₁ u : ℝ} (β₁ : ℝ) (hα₁ : 0 < α₁) (hu : 0 ≤ u) :
    2 * Real.sqrt (α₁ * (α₁ * u ^ 2 + β₁ - β₁)) = 2 * α₁ * u := by
  have h1 : α₁ * (α₁ * u ^ 2 + β₁ - β₁) = (α₁ * u) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (mul_nonneg hα₁.le hu)]; ring

/-- Exact pushforward Lebesgue density of $\alpha_1 \xi^2 + \beta_1$ under
$\mu_\xi = f_\xi \, \mathrm{d}\lambda$ ($\alpha_1 > 0$). -/
theorem map_garchFactor_eq_withDensity {α₁ : ℝ} (hα₁ : 0 < α₁) (β₁ : ℝ) {f_ξ : ℝ → ℝ}
    (hf_meas : Measurable f_ξ) (hf_nn : ∀ u, 0 ≤ f_ξ u) :
    (volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u))).map (fun u : ℝ ↦ α₁ * u ^ 2 + β₁) =
      volume.withDensity (fun a ↦ ENNReal.ofReal (garchFactorDensity α₁ β₁ f_ξ a)) := by
  let φ : ℝ → ℝ := fun u ↦ α₁ * u ^ 2 + β₁
  have hφm : Measurable φ := by unfold φ; fun_prop
  ext B hB
  rw [Measure.map_apply hφm hB, withDensity_apply _ (hB.preimage hφm),
    withDensity_apply _ hB, ← lintegral_indicator (hB.preimage hφm),
    ← lintegral_indicator hB]
  have hcompl : ({0} : Set ℝ)ᶜ = Iio 0 ∪ Ioi 0 := by
    ext u
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hsplit : ∫⁻ u, (φ ⁻¹' B).indicator (fun u ↦ ENNReal.ofReal (f_ξ u)) u ∂volume =
      (∫⁻ u in Iio 0, B.indicator 1 (φ u) * ENNReal.ofReal (f_ξ u) ∂volume) +
      (∫⁻ u in Ioi 0, B.indicator 1 (φ u) * ENNReal.ofReal (f_ξ u) ∂volume) := by
    have h0 : ∫⁻ u in ({0} : Set ℝ),
        (φ ⁻¹' B).indicator (fun u ↦ ENNReal.ofReal (f_ξ u)) u ∂volume = 0 := by
      rw [setLIntegral_measure_zero _ _ Real.volume_singleton]
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ lt_asymm hx1 hx2
    rw [← lintegral_add_compl _ (measurableSet_singleton (0 : ℝ)), h0, zero_add, hcompl,
      lintegral_union measurableSet_Ioi hdisj]
    congr 1 <;> refine setLIntegral_congr_fun (by measurability) (fun u _ ↦ ?_) <;>
      by_cases hu : φ u ∈ B <;> simp [hu]
  let g_pos : ℝ → ℝ≥0∞ := fun a ↦ B.indicator 1 a *
    ENNReal.ofReal (f_ξ (Real.sqrt ((a - β₁) / α₁)) / (2 * Real.sqrt (α₁ * (a - β₁))))
  let g_neg : ℝ → ℝ≥0∞ := fun a ↦ B.indicator 1 a *
    ENNReal.ofReal (f_ξ (-Real.sqrt ((a - β₁) / α₁)) / (2 * Real.sqrt (α₁ * (a - β₁))))
  have hpos_int : ∫⁻ u in Ioi 0, B.indicator 1 (φ u) * ENNReal.ofReal (f_ξ u) ∂volume =
      ∫⁻ a in Ioi β₁, g_pos a ∂volume := by
    rw [← image_Ioi_zero_quad hα₁ β₁,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
        (fun u _ ↦ (hasDerivAt_quad_step α₁ β₁ u).hasDerivWithinAt)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          have hsq : u₁ ^ 2 = u₂ ^ 2 := by nlinarith
          nlinarith [mem_Ioi.mp hu₁, mem_Ioi.mp hu₂]) g_pos]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ ?_)
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hsqrt : Real.sqrt ((φ u - β₁) / α₁) = u := by
      dsimp [φ]; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα₁.ne', Real.sqrt_sq hu0.le]
    have hden : 2 * Real.sqrt (α₁ * (φ u - β₁)) = 2 * α₁ * u := two_mul_sqrt_mul_eq β₁ hα₁ hu0.le
    have hder : 0 < 2 * α₁ * u := by positivity
    have hmul : ENNReal.ofReal (2 * α₁ * u) * ENNReal.ofReal (f_ξ u / (2 * α₁ * u)) =
        ENNReal.ofReal (f_ξ u) := by
      rw [← ENNReal.ofReal_mul hder.le, mul_div_cancel₀ _ hder.ne']
    dsimp only [g_pos]
    rw [abs_of_pos hder, hsqrt, hden, ← hmul, ← mul_assoc,
      mul_comm (B.indicator 1 (φ u)), mul_assoc]
  have hneg_int : ∫⁻ u in Iio 0, B.indicator 1 (φ u) * ENNReal.ofReal (f_ξ u) ∂volume =
      ∫⁻ a in Ioi β₁, g_neg a ∂volume := by
    rw [← image_Iio_zero_quad hα₁ β₁,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iio
        (fun u _ ↦ (hasDerivAt_quad_step α₁ β₁ u).hasDerivWithinAt)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          have hsq : u₁ ^ 2 = u₂ ^ 2 := by nlinarith
          nlinarith [mem_Iio.mp hu₁, mem_Iio.mp hu₂]) g_neg]
    refine setLIntegral_congr_fun measurableSet_Iio (fun u hu ↦ ?_)
    have hu0 : u < 0 := mem_Iio.mp hu
    have hsqrt : -Real.sqrt ((φ u - β₁) / α₁) = u := by
      dsimp [φ]; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα₁.ne',
        ← neg_sq u, Real.sqrt_sq (by linarith)]; ring
    have hden : 2 * Real.sqrt (α₁ * (φ u - β₁)) = 2 * α₁ * (-u) := by
      simpa only [neg_sq] using two_mul_sqrt_mul_eq β₁ hα₁ (by linarith : 0 ≤ -u)
    have hder : |2 * α₁ * u| = 2 * α₁ * (-u) := by
      rw [abs_of_neg (by nlinarith : 2 * α₁ * u < 0)]; ring
    have hder_pos : 0 < 2 * α₁ * (-u) := by nlinarith
    have hmul : ENNReal.ofReal (2 * α₁ * (-u)) * ENNReal.ofReal (f_ξ u / (2 * α₁ * (-u))) =
        ENNReal.ofReal (f_ξ u) := by
      rw [← ENNReal.ofReal_mul hder_pos.le, mul_div_cancel₀ _ hder_pos.ne']
    dsimp only [g_neg]
    rw [hder, hsqrt, hden, ← hmul, ← mul_assoc,
      mul_comm (B.indicator 1 (φ u)), mul_assoc]
  rw [hsplit, hneg_int, hpos_int,
    ← lintegral_add_left
      (f := fun a ↦ B.indicator 1 a *
        ENNReal.ofReal (f_ξ (-Real.sqrt ((a - β₁) / α₁)) / (2 * Real.sqrt (α₁ * (a - β₁)))))
      ((measurable_const.indicator hB).mul (by measurability))]
  have hsum_eq : EqOn (fun a ↦ g_neg a + g_pos a)
      (B.indicator fun a ↦ ENNReal.ofReal (garchFactorDensity α₁ β₁ f_ξ a)) (Ioi β₁) := by
    intro a ha
    have ha_gt : β₁ < a := mem_Ioi.mp ha
    have hden_pos : 0 < 2 * Real.sqrt (α₁ * (a - β₁)) :=
      mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hα₁ (sub_pos.mpr ha_gt)))
    have hgd : garchFactorDensity α₁ β₁ f_ξ a =
        (f_ξ (Real.sqrt ((a - β₁) / α₁)) + f_ξ (-Real.sqrt ((a - β₁) / α₁))) /
          (2 * Real.sqrt (α₁ * (a - β₁))) := by
      rw [garchFactorDensity_def]; simp only [ha_gt, ↓reduceIte]
    dsimp only [g_neg, g_pos]
    rw [← mul_add, ← ENNReal.ofReal_add (div_nonneg (hf_nn _) hden_pos.le)
      (div_nonneg (hf_nn _) hden_pos.le), ← add_div, add_comm (f_ξ (-_)) (f_ξ _), ← hgd]
    by_cases hmem : a ∈ B <;> simp [hmem]
  rw [setLIntegral_congr_fun measurableSet_Ioi hsum_eq]
  refine setLIntegral_eq_of_support_subset fun a ha ↦ ?_
  by_contra hnot
  have hle : a ≤ β₁ := not_lt.mp (by simpa only [mem_Ioi] using hnot)
  have hzero : garchFactorDensity α₁ β₁ f_ξ a = 0 := by rw [garchFactorDensity_def]; simp [hle]
  have : B.indicator (fun a ↦ ENNReal.ofReal (garchFactorDensity α₁ β₁ f_ξ a)) a = 0 := by
    by_cases hmem : a ∈ B <;> simp [hmem, hzero]
  exact ha this

private lemma continuousOn_garchMinorizationKernel_aux {α₀ β₁ M y₁ y₂ b_hi : ℝ}
    (hα₀ : 0 < α₀) (hβ₁ : 0 < β₁) (hM_ge : α₀ ≤ M) (hy1_gt : α₀ < y₁)
    (hIa_sub_J : Icc (β₁ + 1) (β₁ + 2) ⊆ Icc (β₁ + 1) b_hi)
    {h : ℝ → ℝ} (hm_h : Measurable h) (hh_nn : ∀ t, 0 ≤ h t) (hh_le1 : ∀ t, h t ≤ 1)
    (hb_in_J : ∀ x ∈ Icc α₀ M, ∀ y ∈ Icc y₁ y₂, ∀ a ∈ Icc (β₁ + 1) (β₁ + 2),
      (y - α₀) / (α₀ + a * x) ∈ Icc (β₁ + 1) b_hi) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ a in Icc (β₁ + 1) (β₁ + 2), h a * h ((p.2 - α₀) / (α₀ + a * p.1)) * (α₀ + a * p.1)⁻¹)
      (Icc α₀ M ×ˢ Icc y₁ y₂) := by
  set I_a : Set ℝ := Icc (β₁ + 1) (β₁ + 2)
  set J : Set ℝ := Icc (β₁ + 1) b_hi
  let F : ℝ → ℝ → ℝ := fun x y ↦ ∫ a in I_a, h a * h ((y - α₀) / (α₀ + a * x)) * (α₀ + a * x)⁻¹
  let K_box : Set (ℝ × ℝ) := Icc α₀ M ×ˢ Icc y₁ y₂
  let c_J : ℝ := (y₁ - α₀) * α₀ / (α₀ + (β₁ + 2) * M) ^ 2
  have hcJ_pos : 0 < c_J :=
    div_pos (mul_pos (sub_pos.mpr hy1_gt) hα₀) (sq_pos_of_pos (by nlinarith))
  let C_unif : ℝ := α₀⁻¹ * (1 + c_J⁻¹)
  have hCunif_nn : 0 ≤ C_unif := by positivity
  have hJ_int : Integrable (J.indicator h) volume := by
    have : IntegrableOn h J volume :=
      Integrable.of_bound hm_h.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn t)]; exact hh_le1 t)
    exact (integrable_indicator_iff measurableSet_Icc).mpr this
  have happrox : ∀ n : ℕ, ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ t, ψ t ≤ 1) ∧
      ∀ q : K_box, |(∫ a in I_a, ψ a * ψ ((q.val.2 - α₀) / (α₀ + a * q.val.1)) *
        (α₀ + a * q.val.1)⁻¹) - F q.val.1 q.val.2| ≤ C_unif / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨g, _, hg_lint, hg_cont, _⟩ :=
      hJ_int.exists_hasCompactSupport_lintegral_sub_le (ENNReal.ofReal_pos.mpr hε).ne'
    let ψ : ℝ → ℝ := fun t ↦ max 0 (min 1 (g t))
    have hψ_cont : Continuous ψ := continuous_const.max (continuous_const.min hg_cont)
    have hψ_nn : ∀ t, 0 ≤ ψ t := fun _ ↦ le_max_left _ _
    have hψ_le1 : ∀ t, ψ t ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
    have hclamp_lip : ∀ a ∈ J, |ψ a - h a| ≤ |g a - h a| := fun a _ ↦ by
      dsimp only [ψ]; rw [abs_sub_le_iff]
      have hh0 := hh_nn a; have hh1 := hh_le1 a
      constructor
      · have hle : max 0 (min 1 (g a)) ≤ max 0 (g a) := max_le_max_left 0 (min_le_right _ _)
        rcases le_total 0 (g a) with h0 | h0
        · rw [max_eq_right h0] at hle; linarith [le_abs_self (g a - h a)]
        · rw [max_eq_left h0] at hle; linarith [neg_abs_le (g a - h a)]
      · rcases le_total 1 (g a) with h1 | h1
        · rw [min_eq_left h1]
          linarith [le_max_right (0 : ℝ) 1, abs_nonneg (g a - h a)]
        · rw [min_eq_right h1]
          linarith [le_max_right (0 : ℝ) (g a), neg_abs_le (g a - h a)]
    have hL1_J : ∫⁻ a in J, ENNReal.ofReal |ψ a - h a| ∂volume ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      calc ∫⁻ a in J, ENNReal.ofReal |ψ a - h a| ∂volume
          ≤ ∫⁻ a in J, ‖J.indicator h a - g a‖ₑ ∂volume := by
            refine setLIntegral_mono' measurableSet_Icc fun a ha ↦ ?_
            rw [indicator_of_mem ha, Real.eNorm_eq_ofReal_abs, abs_sub_comm (h a)]
            exact ENNReal.ofReal_le_ofReal (hclamp_lip a ha)
        _ ≤ ∫⁻ a, ‖J.indicator h a - g a‖ₑ ∂volume := setLIntegral_le_lintegral J _
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := hg_lint
    refine ⟨ψ, hψ_cont, hψ_nn, hψ_le1, fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
    have hx : x ∈ Icc α₀ M := hxy.1; have hy : y ∈ Icc y₁ y₂ := hxy.2
    let φ_xy : ℝ → ℝ := fun a ↦ (y - α₀) / (α₀ + a * x)
    have hφ_m : Measurable φ_xy := by unfold φ_xy; fun_prop
    have hφ_inj : InjOn φ_xy I_a := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hd1 : 0 < α₀ + a₁ * x := by nlinarith [ha₁.1, hx.1]
      have hd2 : 0 < α₀ + a₂ * x := by nlinarith [ha₂.1, hx.1]
      have hy0 : 0 < y - α₀ := by linarith [hy.1]
      dsimp [φ_xy] at heq; rw [div_eq_div_iff hd1.ne' hd2.ne'] at heq
      have hmul : a₂ * x = a₁ * x := by
        have h1 : α₀ + a₂ * x = α₀ + a₁ * x := mul_left_cancel₀ hy0.ne' heq
        linarith
      exact (mul_right_cancel₀ (hα₀.trans_le hx.1).ne' hmul).symm
    have hφ_deriv : ∀ a ∈ I_a, HasDerivWithinAt φ_xy
        (-(y - α₀) * x / (α₀ + a * x) ^ 2) I_a a := fun a ha ↦ by
      have hd : α₀ + a * x ≠ 0 := by nlinarith [ha.1, hx.1]
      have h1 : HasDerivAt (fun z : ℝ ↦ α₀ + z * x) x a := by
        simpa using ((hasDerivAt_id a).mul_const x).const_add α₀
      convert ((h1.inv hd).const_mul (y - α₀)).hasDerivWithinAt using 1
      · ext z; dsimp [φ_xy]; ring
      · field_simp [hd]
    have hφ_img : φ_xy '' I_a ⊆ J := by rintro _ ⟨a, ha, rfl⟩; exact hb_in_J x hx y hy a ha
    have hchv : ENNReal.ofReal c_J *
        (∫⁻ a in I_a, ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume) ≤
        ∫⁻ t in J, ENNReal.ofReal |ψ t - h t| ∂volume := by
      have hstep1 : ∫⁻ a in I_a, ENNReal.ofReal (c_J * |ψ (φ_xy a) - h (φ_xy a)|) ∂volume ≤
          ∫⁻ a in I_a, ENNReal.ofReal |-(y - α₀) * x / (α₀ + a * x) ^ 2| *
            ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume := by
        refine setLIntegral_mono' measurableSet_Icc fun a ha ↦ ?_
        rw [ENNReal.ofReal_mul hcJ_pos.le]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
        have hd_pos : 0 < α₀ + a * x := by nlinarith [ha.1, hx.1]
        have hd_le : α₀ + a * x ≤ α₀ + (β₁ + 2) * M := by
          have : a * x ≤ (β₁ + 2) * M :=
            mul_le_mul ha.2 hx.2 (hα₀.le.trans hx.1) (by linarith)
          linarith
        have hneg : -(y - α₀) * x / (α₀ + a * x) ^ 2 < 0 :=
          div_neg_of_neg_of_pos (by nlinarith [hy.1, hx.1]) (sq_pos_of_pos hd_pos)
        rw [abs_of_neg hneg, show -(-(y - α₀) * x / (α₀ + a * x) ^ 2) =
          (y - α₀) * x / (α₀ + a * x) ^ 2 by ring]
        dsimp [c_J]
        exact div_le_div₀ (by nlinarith [hy.1, hx.1]) (by nlinarith [hy.1, hx.1])
          (sq_pos_of_pos hd_pos) (sq_le_sq' (by nlinarith) hd_le)
      calc ENNReal.ofReal c_J *
            (∫⁻ a in I_a, ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume)
          = ∫⁻ a in I_a, ENNReal.ofReal (c_J * |ψ (φ_xy a) - h (φ_xy a)|) ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_congr_fun measurableSet_Icc
              fun a _ ↦ (ENNReal.ofReal_mul hcJ_pos.le).symm
        _ ≤ ∫⁻ a in I_a, ENNReal.ofReal |-(y - α₀) * x / (α₀ + a * x) ^ 2| *
              ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume := hstep1
        _ = ∫⁻ t in φ_xy '' I_a, ENNReal.ofReal |ψ t - h t| ∂volume :=
            (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hφ_deriv hφ_inj
              (fun t ↦ ENNReal.ofReal |ψ t - h t|)).symm
        _ ≤ ∫⁻ t in J, ENNReal.ofReal |ψ t - h t| ∂volume := lintegral_mono_set hφ_img
    let f₁ : ℝ → ℝ := fun a ↦ ψ a * ψ (φ_xy a) * (α₀ + a * x)⁻¹
    let f₂ : ℝ → ℝ := fun a ↦ h a * h (φ_xy a) * (α₀ + a * x)⁻¹
    have hinv_m : Measurable (fun a : ℝ ↦ (α₀ + a * x)⁻¹) := by fun_prop
    have hf₁_m : Measurable f₁ := (hψ_cont.measurable.mul (hψ_cont.measurable.comp hφ_m)).mul hinv_m
    have hf₂_m : Measurable f₂ := (hm_h.mul (hm_h.comp hφ_m)).mul hinv_m
    have hf₁_int : IntegrableOn f₁ I_a volume :=
      Integrable.of_bound hf₁_m.aestronglyMeasurable α₀⁻¹
        (ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ by
          have hd_ge : α₀ ≤ α₀ + a * x := by nlinarith [ha.1, hx.1]
          have hinv_nn : 0 ≤ (α₀ + a * x)⁻¹ := inv_nonneg.mpr (hα₀.le.trans hd_ge)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hψ_nn a) (hψ_nn _)) hinv_nn)]
          have h1 : ψ a * ψ (φ_xy a) ≤ 1 := by
            nlinarith [hψ_nn a, hψ_le1 a, hψ_nn (φ_xy a), hψ_le1 (φ_xy a)]
          exact (mul_le_mul h1 (inv_anti₀ hα₀ hd_ge) hinv_nn zero_le_one).trans_eq (one_mul _))
    have hf₂_int : IntegrableOn f₂ I_a volume :=
      Integrable.of_bound hf₂_m.aestronglyMeasurable α₀⁻¹
        (ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ by
          have hd_ge : α₀ ≤ α₀ + a * x := by nlinarith [ha.1, hx.1]
          have hinv_nn : 0 ≤ (α₀ + a * x)⁻¹ := inv_nonneg.mpr (hα₀.le.trans hd_ge)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hh_nn a) (hh_nn _)) hinv_nn)]
          have h1 : h a * h (φ_xy a) ≤ 1 := by
            nlinarith [hh_nn a, hh_le1 a, hh_nn (φ_xy a), hh_le1 (φ_xy a)]
          exact (mul_le_mul h1 (inv_anti₀ hα₀ hd_ge) hinv_nn zero_le_one).trans_eq (one_mul _))
    have hpt_diff : ∀ a ∈ I_a,
        |f₁ a - f₂ a| ≤ α₀⁻¹ * (|ψ a - h a| + |ψ (φ_xy a) - h (φ_xy a)|) := fun a ha ↦ by
      have hd_ge : α₀ ≤ α₀ + a * x := by nlinarith [ha.1, hx.1]
      have hd_nn : 0 ≤ (α₀ + a * x)⁻¹ := inv_nonneg.mpr (hα₀.le.trans hd_ge)
      have hsp : f₁ a - f₂ a = ((ψ a - h a) * ψ (φ_xy a) + h a * (ψ (φ_xy a) - h (φ_xy a))) *
          (α₀ + a * x)⁻¹ := by dsimp [f₁, f₂]; ring
      rw [hsp, abs_mul, abs_of_nonneg hd_nn]
      have htri : |(ψ a - h a) * ψ (φ_xy a) + h a * (ψ (φ_xy a) - h (φ_xy a))| ≤
          |ψ a - h a| + |ψ (φ_xy a) - h (φ_xy a)| :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul, abs_mul, abs_of_nonneg (hψ_nn _), abs_of_nonneg (hh_nn _)]
          nlinarith [hψ_le1 (φ_xy a), hh_le1 a, abs_nonneg (ψ a - h a),
            abs_nonneg (ψ (φ_xy a) - h (φ_xy a))]
      exact (mul_le_mul htri (inv_anti₀ hα₀ hd_ge) hd_nn (by positivity)).trans_eq (mul_comm _ _)
    have hterm1_enn : ∫⁻ a in I_a, ENNReal.ofReal |ψ a - h a| ∂volume ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := (lintegral_mono_set hIa_sub_J).trans hL1_J
    have hterm2_enn : ∫⁻ a in I_a, ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume ≤
        ENNReal.ofReal (c_J⁻¹ * (1 / ((n : ℝ) + 1))) := by
      have h1 : ENNReal.ofReal c_J *
          (∫⁻ a in I_a, ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := hchv.trans hL1_J
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcJ_pos.le), ENNReal.ofReal_inv_of_pos hcJ_pos]
      calc ∫⁻ a in I_a, ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume
          = (ENNReal.ofReal c_J)⁻¹ * (ENNReal.ofReal c_J *
              (∫⁻ a in I_a, ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcJ_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal c_J)⁻¹ * ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 bot_le
    have hm_t1 : Measurable (fun a : ℝ ↦ ENNReal.ofReal |ψ a - h a|) :=
      (continuous_abs.measurable.comp (hψ_cont.measurable.sub hm_h)).ennreal_ofReal
    have hm_t2 : Measurable (fun a : ℝ ↦ ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)|) :=
      (continuous_abs.measurable.comp
        ((hψ_cont.measurable.comp hφ_m).sub (hm_h.comp hφ_m))).ennreal_ofReal
    have herr_enn : ∫⁻ a in I_a, ENNReal.ofReal |f₁ a - f₂ a| ∂volume ≤
        ENNReal.ofReal (C_unif / ((n : ℝ) + 1)) := by
      have hrewrite :
          (fun a : ℝ ↦ ENNReal.ofReal (α₀⁻¹ * (|ψ a - h a| + |ψ (φ_xy a) - h (φ_xy a)|))) =
          fun a ↦ ENNReal.ofReal α₀⁻¹ * (ENNReal.ofReal |ψ a - h a| +
            ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)|) := funext fun a ↦ by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hα₀.le),
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      calc ∫⁻ a in I_a, ENNReal.ofReal |f₁ a - f₂ a| ∂volume
          ≤ ∫⁻ a in I_a, ENNReal.ofReal (α₀⁻¹ * (|ψ a - h a| + |ψ (φ_xy a) - h (φ_xy a)|))
              ∂volume := setLIntegral_mono' measurableSet_Icc fun a ha ↦
                ENNReal.ofReal_le_ofReal (hpt_diff a ha)
        _ = ENNReal.ofReal α₀⁻¹ * ((∫⁻ a in I_a, ENNReal.ofReal |ψ a - h a| ∂volume) +
              (∫⁻ a in I_a, ENNReal.ofReal |ψ (φ_xy a) - h (φ_xy a)| ∂volume)) := by
            rw [hrewrite, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm_t1]
        _ ≤ ENNReal.ofReal α₀⁻¹ * (ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
              ENNReal.ofReal (c_J⁻¹ * (1 / ((n : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1_enn hterm2_enn) bot_le
        _ = ENNReal.ofReal (C_unif / ((n : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hα₀.le)]
            congr 1; dsimp [C_unif]; ring
    change |(∫ a in I_a, f₁ a ∂volume) - (∫ a in I_a, f₂ a ∂volume)| ≤ C_unif / ((n : ℝ) + 1)
    rw [← integral_sub hf₁_int hf₂_int]
    have habs_le : |∫ a in I_a, (f₁ a - f₂ a) ∂volume| ≤
        ∫ a in I_a, |f₁ a - f₂ a| ∂volume := abs_integral_le_integral_abs
    have hdiff_int : Integrable (fun a ↦ |f₁ a - f₂ a|) (volume.restrict I_a) := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hf₁_int.sub hf₂_int).norm
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (div_nonneg hCunif_nn (by positivity))] at herr_enn
    exact habs_le.trans herr_enn
  choose ψ hψ_cont hψ_nn hψ_le1 hψ_unif using happrox
  let Fn : ℕ → K_box → ℝ := fun n q ↦
    ∫ a in I_a, ψ n a * ψ n ((q.val.2 - α₀) / (α₀ + a * q.val.1)) * (α₀ + a * q.val.1)⁻¹
  have hFn_cont : ∀ n : ℕ, Continuous (Fn n) := fun n ↦ by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ ↦ α₀⁻¹) (fun q ↦ ?_) (fun q ↦ ?_) (integrable_const _) ?_
    · exact ((hψ_cont n).measurable.mul
        ((hψ_cont n).measurable.comp (by fun_prop))).mul (by fun_prop) |>.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ ?_
      have hd_ge : α₀ ≤ α₀ + a * q.val.1 := by nlinarith [ha.1, q.property.1.1]
      have hinv_nn : 0 ≤ (α₀ + a * q.val.1)⁻¹ := inv_nonneg.mpr (hα₀.le.trans hd_ge)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hψ_nn n a) (hψ_nn n _)) hinv_nn)]
      have h1 : ψ n a * ψ n ((q.val.2 - α₀) / (α₀ + a * q.val.1)) ≤ 1 := by
        nlinarith [hψ_nn n a, hψ_le1 n a, hψ_nn n ((q.val.2 - α₀) / (α₀ + a * q.val.1)),
          hψ_le1 n ((q.val.2 - α₀) / (α₀ + a * q.val.1))]
      exact (mul_le_mul h1 (inv_anti₀ hα₀ hd_ge) hinv_nn zero_le_one).trans_eq (one_mul _)
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ ?_
      have hden_cont : Continuous (fun q : K_box ↦ α₀ + a * q.val.1) := by fun_prop
      have hden_ne : ∀ q : K_box, α₀ + a * q.val.1 ≠ 0 :=
          fun q ↦ by nlinarith [ha.1, q.property.1.1]
      exact (continuous_const.mul ((hψ_cont n).comp
        ((continuous_snd.comp continuous_subtypeVal |>.sub continuous_const).div
          hden_cont hden_ne))).mul (hden_cont.inv₀ hden_ne)
  have hFn_unif : TendstoUniformly Fn (fun q : K_box ↦ F q.val.1 q.val.2) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C_unif / ε)
    filter_upwards [eventually_ge_atTop N] with n hn q
    rw [Real.dist_eq, abs_sub_comm]; dsimp only [Fn]; refine (hψ_unif n q).trans_lt ?_
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn1]
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hmul : C_unif < ε * ((N : ℝ) + 1) := by have := (div_lt_iff₀ hε).mp hN; nlinarith
    nlinarith
  rw [continuousOn_iff_continuous_domRestrict]
  exact hFn_unif.continuous (Filter.Eventually.of_forall hFn_cont).frequently

/-- Two-step uniform small-set Doeblin minorization of `(garchSqClampedKernel α₀ α₁ β₁ μ_ξ) ^ 2`
on sublevel sets `{x : ℝ | garchLyapunov α₀ s x ≤ R}` when `ξ₀` admits a strictly positive
Lebesgue density `f_ξ > 0`. -/
theorem minorization_garchSqClampedKernel_sq {α₀ α₁ β₁ s R : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hβ₁ : 0 < β₁) (hs0 : 0 < s) {f_ξ : ℝ → ℝ} (hf_meas : Measurable f_ξ)
    (hf_pos : ∀ u, 0 < f_ξ u) {μ_ξ : Measure ℝ} [IsProbabilityMeasure μ_ξ]
    (hμ_ξ : μ_ξ = volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u))) :
    let M : ℝ := max α₀ (R ^ (1 / s))
    let y₁ : ℝ := α₀ + (β₁ + 1) * (α₀ + (β₁ + 2) * M)
    let y₂ : ℝ := y₁ + 1
    IsProbabilityMeasure (volume.restrict (Icc y₁ y₂)) ∧
      ∃ α > 0, ∀ x : ℝ, garchLyapunov α₀ s x ≤ R →
        ENNReal.ofReal α • volume.restrict (Icc y₁ y₂) ≤
          ((garchSqClampedKernel α₀ α₁ β₁ μ_ξ) ^ 2) x := by
  intro M y₁ y₂
  have hprob_ν : IsProbabilityMeasure (volume.restrict (Icc y₁ y₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc,
      show y₂ - y₁ = 1 by dsimp [y₂]; ring, ENNReal.ofReal_one]⟩
  refine ⟨hprob_ν, ?_⟩
  set g_A : ℝ → ℝ := garchFactorDensity α₁ β₁ f_ξ
  have hgA_m : Measurable g_A := measurable_garchFactorDensity α₁ β₁ hf_meas
  have hgA_pos : ∀ a > β₁, 0 < g_A a := fun _ ha ↦ garchFactorDensity_pos hα₁ β₁ hf_pos ha
  let h : ℝ → ℝ := fun t ↦ min (g_A t) 1
  have hm_h : Measurable h := hgA_m.min measurable_const
  have hh_le1 : ∀ t, h t ≤ 1 := fun _ ↦ min_le_right _ _
  have hh_nn : ∀ t, 0 ≤ h t := fun t ↦
    le_min (garchFactorDensity_nonneg α₁ β₁ (fun u ↦ (hf_pos u).le) t) zero_le_one
  have hh_pos : ∀ t > β₁, 0 < h t := fun t ht ↦ lt_min (hgA_pos t ht) zero_lt_one
  set I_a : Set ℝ := Icc (β₁ + 1) (β₁ + 2)
  have hM_ge : α₀ ≤ M := le_max_left _ _
  have hy1_gt : α₀ < y₁ := by
    have hpos1 : 0 < β₁ + 1 := by linarith
    have hpos2 : 0 < α₀ + (β₁ + 2) * M := by nlinarith
    dsimp [y₁]; nlinarith [mul_pos hpos1 hpos2]
  set b_hi : ℝ := (y₂ - α₀) / α₀
  set J : Set ℝ := Icc (β₁ + 1) b_hi
  have hb_in_J : ∀ x ∈ Icc α₀ M, ∀ y ∈ Icc y₁ y₂, ∀ a ∈ I_a,
      (y - α₀) / (α₀ + a * x) ∈ J := by
    intro x hx y hy a ha
    have hden_ge : α₀ ≤ α₀ + a * x := by nlinarith [hx.1, ha.1]
    have hden_le : α₀ + a * x ≤ α₀ + (β₁ + 2) * M := by nlinarith [hx.1, hx.2, ha.1, ha.2]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hden_le (by linarith : 0 ≤ β₁ + 1)
      have hy1 := hy.1; dsimp [y₁] at hy1; linarith
    · rw [div_le_iff₀ (by linarith)]
      have hnum : y - α₀ ≤ b_hi * α₀ := by
        dsimp [b_hi]; rw [div_mul_cancel₀ _ hα₀.ne']; linarith [hy.2]
      nlinarith [div_nonneg (by linarith : 0 ≤ y₂ - α₀) hα₀.le]
  let F : ℝ → ℝ → ℝ := fun x y ↦
    ∫ a in I_a, h a * h ((y - α₀) / (α₀ + a * x)) * (α₀ + a * x)⁻¹
  have hF_pos : ∀ x ∈ Icc α₀ M, ∀ y ∈ Icc y₁ y₂, 0 < F x y := by
    intro x hx y hy
    have hx1 : α₀ ≤ x := hx.1
    let φ_a : ℝ → ℝ := fun a ↦ h a * h ((y - α₀) / (α₀ + a * x)) * (α₀ + a * x)⁻¹
    have hφ_m : Measurable φ_a := (hm_h.mul (hm_h.comp (by fun_prop))).mul (by fun_prop)
    have hφ_pos : ∀ a ∈ I_a, 0 < φ_a a := fun a ha ↦ by
      have ha_gt : β₁ < a := by linarith [ha.1]
      have hb_gt : β₁ < (y - α₀) / (α₀ + a * x) := by linarith [(hb_in_J x hx y hy a ha).1]
      have hden_pos : 0 < α₀ + a * x := by nlinarith [ha.1]
      exact mul_pos (mul_pos (hh_pos a ha_gt) (hh_pos _ hb_gt)) (inv_pos.mpr hden_pos)
    have hφ_int : IntegrableOn φ_a I_a volume := by
      refine Integrable.of_bound hφ_m.aestronglyMeasurable α₀⁻¹
        (ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_pos a ha).le]
      have hden_ge : α₀ ≤ α₀ + a * x := by nlinarith [ha.1]
      have hinv_nn : 0 ≤ (α₀ + a * x)⁻¹ := inv_nonneg.mpr (hα₀.le.trans hden_ge)
      have h1 : h a * h ((y - α₀) / (α₀ + a * x)) ≤ 1 := by
        nlinarith [hh_nn a, hh_le1 a, hh_nn ((y - α₀) / (α₀ + a * x)),
          hh_le1 ((y - α₀) / (α₀ + a * x))]
      exact (mul_le_mul h1 (inv_anti₀ hα₀ hden_ge) hinv_nn zero_le_one).trans_eq (one_mul _)
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ (hφ_pos a ha).le) hφ_int]
    have hsub : I_a ⊆ Function.support φ_a := fun a ha ↦ (hφ_pos a ha).ne'
    rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_self_of_subset_right hsub,
      Real.volume_Icc]
    norm_num [I_a]
  have hIa_sub_J : I_a ⊆ J := by
    intro a ha; refine ⟨ha.1, ha.2.trans ?_⟩
    have hy1_ge : α₀ + (β₁ + 1) * (α₀ + (β₁ + 2) * α₀) ≤ y₁ := by
      dsimp [y₁]
      have h1 : (β₁ + 2) * α₀ ≤ (β₁ + 2) * M := mul_le_mul_of_nonneg_left hM_ge (by linarith)
      have h2 : (β₁ + 1) * (α₀ + (β₁ + 2) * α₀) ≤ (β₁ + 1) * (α₀ + (β₁ + 2) * M) :=
        mul_le_mul_of_nonneg_left (add_le_add_right h1 α₀) (by linarith)
      exact add_le_add_right h2 α₀
    have hb_ge : (y₁ - α₀) / α₀ ≤ b_hi :=
      div_le_div_of_nonneg_right (by dsimp [y₂]; linarith) hα₀.le
    have hquad : β₁ + 2 ≤ (β₁ + 1) * (1 + (β₁ + 2)) := by nlinarith
    have hdiv : (β₁ + 1) * (1 + (β₁ + 2)) ≤ (y₁ - α₀) / α₀ := by rw [le_div_iff₀ hα₀]; linarith
    linarith
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc α₀ M ×ˢ Icc y₁ y₂) :=
    continuousOn_garchMinorizationKernel_aux hα₀ hβ₁ hM_ge hy1_gt hIa_sub_J
      hm_h hh_nn hh_le1 hb_in_J
  obtain ⟨⟨x₀, y₀⟩, hxy₀_mem, hxy₀_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(α₀, y₁), ⟨le_rfl, hM_ge⟩, ⟨le_rfl, by dsimp [y₂]; linarith⟩⟩ hF_cont
  refine ⟨F x₀ y₀, hF_pos x₀ hxy₀_mem.1 y₀ hxy₀_mem.2, fun x hxR ↦ ?_⟩
  let x' : ℝ := max x α₀
  have hx'_ge : α₀ ≤ x' := le_max_right x α₀
  have hx'_le : x' ≤ M := by
    have h1 : x' ≤ R ^ (1 / s) := by
      calc x' = ((x') ^ s) ^ (1 / s) := by
            rw [← Real.rpow_mul (hα₀.le.trans hx'_ge), mul_one_div_cancel hs0.ne', Real.rpow_one]
        _ ≤ R ^ (1 / s) := Real.rpow_le_rpow (Real.rpow_nonneg (hα₀.le.trans hx'_ge) s) hxR
            (one_div_nonneg.mpr hs0.le)
    exact h1.trans (le_max_right _ _)
  have hx'_mem : x' ∈ Icc α₀ M := ⟨hx'_ge, hx'_le⟩
  set κ := garchSqClampedKernel α₀ α₁ β₁ μ_ξ
  have := isMarkovKernel_garchSqClampedKernel α₀ α₁ β₁ μ_ξ
  have hκ_eq : κ x = κ x' := by
    dsimp only [κ]; rw [garchSqClampedKernel_apply, garchSqClampedKernel_apply]
    congr 1; ext u; simp only [garchSqClampedStep, x', max_eq_left hx'_ge]
  let μ_A : Measure ℝ := volume.withDensity (fun a ↦ ENNReal.ofReal (g_A a))
  have hμA_eq : μ_ξ.map (fun u : ℝ ↦ α₁ * u ^ 2 + β₁) = μ_A := by
    rw [hμ_ξ]; exact map_garchFactor_eq_withDensity hα₁ β₁ hf_meas (fun u ↦ (hf_pos u).le)
  have hκ_map : ∀ z : ℝ, κ z = μ_A.map (fun a : ℝ ↦ α₀ + a * max z α₀) := fun z ↦ by
    rw [garchSqClampedKernel_apply, ← hμA_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hpow2 : (κ ^ 2) x = (κ x).bind κ := by rw [pow_two]; rfl
  rw [Measure.le_iff]; intro B hB
  have hκB_m : Measurable (fun z : ℝ ↦ (κ z) B) := Kernel.measurable_coe κ hB
  have hκB_comp_m : Measurable (fun a : ℝ ↦ (κ (α₀ + a * max x' α₀)) B) :=
    hκB_m.comp (by fun_prop)
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hB, hpow2,
    Measure.bind_apply hB (Kernel.aemeasurable κ), hκ_eq, hκ_map x',
    lintegral_map hκB_m (by fun_prop)]
  dsimp only [μ_A]
  rw [lintegral_withDensity_eq_lintegral_mul _ (hgA_m.ennreal_ofReal) hκB_comp_m]
  have hstep1 : ∫⁻ a in I_a, ENNReal.ofReal (h a) *
      (κ (α₀ + a * max x' α₀)) B ∂volume ≤
      ∫⁻ a, ENNReal.ofReal (g_A a) * (κ (α₀ + a * max x' α₀)) B ∂volume := by
    refine (setLIntegral_mono' measurableSet_Icc fun a _ ↦
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) bot_le).trans
      (setLIntegral_le_lintegral I_a _)
  refine le_trans ?_ hstep1
  have hstep2 : ∀ a ∈ I_a,
      ∫⁻ y in Icc y₁ y₂ ∩ B,
        ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume ≤
      (κ (α₀ + a * max x' α₀)) B := fun a ha ↦ by
    have hd_pos : 0 < α₀ + a * x' := by nlinarith [ha.1, hx'_ge]
    have hmax1 : max x' α₀ = x' := max_eq_left hx'_ge
    have hmax2 : max (α₀ + a * x') α₀ = α₀ + a * x' := max_eq_left (by nlinarith [ha.1, hx'_ge])
    rw [hmax1, hκ_map, hmax2, Measure.map_apply (by fun_prop) hB]
    dsimp only [μ_A]
    rw [withDensity_apply _ (hB.preimage (by fun_prop)),
      ← lintegral_indicator (hB.preimage (by fun_prop))]
    have hsub_J : ∫⁻ b in J, ENNReal.ofReal (h b) *
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (α₀ + b * (α₀ + a * x')) ∂volume ≤
        ∫⁻ b, ((fun u ↦ α₀ + u * (α₀ + a * x')) ⁻¹' B).indicator
          (fun b ↦ ENNReal.ofReal (g_A b)) b ∂volume := by
      refine (setLIntegral_mono' measurableSet_Icc fun b _ ↦ ?_).trans
        (setLIntegral_le_lintegral J _)
      by_cases hbB : α₀ + b * (α₀ + a * x') ∈ B
      · simp only [mem_preimage, hbB, indicator_of_mem, mul_one]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · simp [hbB]
    let ψ_b : ℝ → ℝ := fun b ↦ α₀ + b * (α₀ + a * x')
    have hψb_img : Icc y₁ y₂ ⊆ ψ_b '' J := by
      intro y hy; refine ⟨(y - α₀) / (α₀ + a * x'), hb_in_J x' hx'_mem y hy a ha, ?_⟩
      dsimp [ψ_b]; rw [div_mul_cancel₀ _ hd_pos.ne', add_sub_cancel]
    have hchv_b : ENNReal.ofReal (α₀ + a * x') *
        (∫⁻ b in J, ENNReal.ofReal (h b) *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψ_b b) ∂volume) =
        ∫⁻ y in ψ_b '' J, ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x'))) *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hderiv_b : ∀ b ∈ J, HasDerivWithinAt ψ_b (α₀ + a * x') J b := fun b _ ↦
        ((((hasDerivAt_id b).mul_const (α₀ + a * x')).const_add α₀).congr_deriv
          (one_mul _)).hasDerivWithinAt
      have hinj_b : InjOn ψ_b J := fun b₁ _ b₂ _ heq ↦ by
        dsimp [ψ_b] at heq; exact mul_right_cancel₀ hd_pos.ne' (add_left_cancel heq)
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv_b hinj_b
        (fun y ↦ ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x'))) *
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y)]
      refine setLIntegral_congr_fun measurableSet_Icc (fun b _ ↦ ?_)
      have hy_eq : (ψ_b b - α₀) / (α₀ + a * x') = b := by
        dsimp [ψ_b]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd_pos.ne']
      rw [abs_of_pos hd_pos, hy_eq]
    have hlow_b : ∫⁻ y in Icc y₁ y₂ ∩ B,
        ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume ≤
        ∫⁻ b in J, ENNReal.ofReal (h b) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψ_b b) ∂volume := by
      have h1 : ENNReal.ofReal (α₀ + a * x') *
          (∫⁻ y in Icc y₁ y₂ ∩ B,
            ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume) ≤
          ∫⁻ y in ψ_b '' J, ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x'))) *
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ∫⁻ y in Icc y₁ y₂ ∩ B, ENNReal.ofReal (α₀ + a * x') *
              ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume
            = ∫⁻ y in Icc y₁ y₂, ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x'))) *
                B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := by
              rw [inter_comm (Icc y₁ y₂) B, ← Measure.restrict_restrict hB,
                ← lintegral_indicator hB]
              refine setLIntegral_congr_fun measurableSet_Icc (fun y _ ↦ ?_)
              by_cases hyB : y ∈ B
              · simp only [hyB, indicator_of_mem, mul_one]
                rw [← ENNReal.ofReal_mul hd_pos.le, mul_comm (α₀ + a * x'), mul_assoc,
                  inv_mul_cancel₀ hd_pos.ne', mul_one]
              · simp [hyB]
          _ ≤ ∫⁻ y in ψ_b '' J, ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x'))) *
                B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := lintegral_mono_set hψb_img
      rw [← hchv_b] at h1
      calc ∫⁻ y in Icc y₁ y₂ ∩ B,
            ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume
          = (ENNReal.ofReal (α₀ + a * x'))⁻¹ * (ENNReal.ofReal (α₀ + a * x') *
              (∫⁻ y in Icc y₁ y₂ ∩ B,
                ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hd_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (α₀ + a * x'))⁻¹ * (ENNReal.ofReal (α₀ + a * x') *
              (∫⁻ b in J, ENNReal.ofReal (h b) *
                B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψ_b b) ∂volume)) :=
            mul_le_mul_of_nonneg_left h1 bot_le
        _ = ∫⁻ b in J, ENNReal.ofReal (h b) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψ_b b) ∂volume := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hd_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
    exact hlow_b.trans hsub_J
  have hker_m : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (h p.2 * h ((p.1 - α₀) / (α₀ + p.2 * x')) * (α₀ + p.2 * x')⁻¹)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ h p.2) := hm_h.comp measurable_snd
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ h ((p.1 - α₀) / (α₀ + p.2 * x'))) :=
      hm_h.comp ((measurable_fst.sub measurable_const).div
        (measurable_const.add (measurable_snd.mul measurable_const)))
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ (α₀ + p.2 * x')⁻¹) :=
      (measurable_const.add (measurable_snd.mul measurable_const)).inv
    exact ((hm1.mul hm2).mul hm3).ennreal_ofReal
  have hswap : ∫⁻ y in Icc y₁ y₂ ∩ B, (∫⁻ a in I_a,
      ENNReal.ofReal (h a * h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume) ∂volume ≤
      ∫⁻ a in I_a, ENNReal.ofReal (h a) * (κ (α₀ + a * max x' α₀)) B ∂volume := by
    calc ∫⁻ y in Icc y₁ y₂ ∩ B, (∫⁻ a in I_a,
          ENNReal.ofReal (h a * h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume) ∂volume
        = ∫⁻ a in I_a, (∫⁻ y in Icc y₁ y₂ ∩ B,
            ENNReal.ofReal (h a * h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume)
              ∂volume := lintegral_lintegral_swap hker_m.aemeasurable
      _ = ∫⁻ a in I_a, ENNReal.ofReal (h a) * (∫⁻ y in Icc y₁ y₂ ∩ B,
            ENNReal.ofReal (h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume) ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Icc (fun a _ ↦ ?_)
          simp_rw [mul_assoc (h a), ENNReal.ofReal_mul (hh_nn a)]
          exact lintegral_const_mul _ (by measurability)
      _ ≤ ∫⁻ a in I_a, ENNReal.ofReal (h a) * (κ (α₀ + a * max x' α₀)) B ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun a ha ↦
            mul_le_mul_of_nonneg_left (hstep2 a ha) bot_le
  have hF_low : ENNReal.ofReal (F x₀ y₀) * volume (Icc y₁ y₂ ∩ B) ≤
      ∫⁻ y in Icc y₁ y₂ ∩ B, (∫⁻ a in I_a,
        ENNReal.ofReal (h a * h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) ∂volume) ∂volume := by
    rw [← setLIntegral_const (Icc y₁ y₂ ∩ B) (ENNReal.ofReal (F x₀ y₀))]
    refine setLIntegral_mono' (measurableSet_Icc.inter hB) fun y hy ↦ ?_
    have hd_pos_a : ∀ a ∈ I_a, 0 < α₀ + a * x' := fun a ha ↦ by nlinarith [ha.1, hx'_ge]
    have h_int_y : IntegrableOn
        (fun a ↦ h a * h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹) I_a volume :=
      Integrable.of_bound
        ((hm_h.mul (hm_h.comp (by fun_prop))).mul (by fun_prop)).aestronglyMeasurable
        α₀⁻¹ (ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦ by
          have hd_ge : α₀ ≤ α₀ + a * x' := by nlinarith [ha.1, hx'_ge]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hh_nn a) (hh_nn _))
            (inv_nonneg.mpr (hd_pos_a a ha).le))]
          calc h a * h ((y - α₀) / (α₀ + a * x')) * (α₀ + a * x')⁻¹ ≤ 1 * 1 * α₀⁻¹ :=
                mul_le_mul (mul_le_mul (hh_le1 a) (hh_le1 _) (hh_nn _) zero_le_one)
                  (inv_anti₀ hα₀ hd_ge) (inv_nonneg.mpr (hd_pos_a a ha).le) (by positivity)
            _ = α₀⁻¹ := by ring)
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_y
      (ae_restrict_of_forall_mem measurableSet_Icc fun a ha ↦
        mul_nonneg (mul_nonneg (hh_nn a) (hh_nn _)) (inv_nonneg.mpr (hd_pos_a a ha).le))]
    have hle : F x₀ y₀ ≤ F x' y :=
      hxy₀_min (show (x', y) ∈ Icc α₀ M ×ˢ Icc y₁ y₂ from ⟨hx'_mem, hy.1⟩)
    exact ENNReal.ofReal_le_ofReal hle
  rw [inter_comm B (Icc y₁ y₂)]
  exact hF_low.trans hswap

end GarchFactorDensityAndMinorization

/-! ### 3. Geometric Strong Mixing for Stationary GARCH(1,1) Processes and Laplace Witness -/

section GarchGeometricMixing

/-- Geometric strong ($\alpha$-) mixing (both past-vs-future and interval-vs-complement) for the
stationary causal $\mathrm{GARCH}(1,1)$ squared-volatility process `garchSqSeries α₀ α₁ β₁ ξ`
under fractional moment contraction $\mathbb{E}[A_0^s] < 1$ ($s \in (0, 1]$) and a strictly
positive Lebesgue innovation density $f_\xi > 0$. -/
theorem exists_geometric_alphaMixing_garchSqSeries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₀ α₁ β₁ s : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {f_ξ : ℝ → ℝ} (hf_meas : Measurable f_ξ) (hf_pos : ∀ u, 0 < f_ξ u)
    (hμ_ξ : P.map (ξ 0) = volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u)))
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ s) P)
    (hA_lt : ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P < 1) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      (∀ h : ℕ, processAlphaMixing (garchSqSeries α₀ α₁ β₁ ξ) P h ≤ C * ρ ^ h) ∧
      (∀ u v : ℤ, u ≤ v → ∀ h : ℕ, 1 ≤ h → ∀ A B : Set ℤ,
        A ⊆ (Finset.Icc u v : Set ℤ) → B ⊆ {k : ℤ | k ≤ u - (h : ℤ) ∨ v + (h : ℤ) ≤ k} →
        alphaMixing (⨆ k ∈ A, MeasurableSpace.comap (garchSqSeries α₀ α₁ β₁ ξ k) inferInstance)
          (⨆ k ∈ B, MeasurableSpace.comap (garchSqSeries α₀ α₁ β₁ ξ k) inferInstance) P ≤
            C * ρ ^ h) := by
  have := hξ_ind.isProbabilityMeasure
  have hμξ_prob : IsProbabilityMeasure (P.map (ξ 0)) :=
    ⟨by rw [Measure.map_apply (hξ_meas 0) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Φ : ℝ → ℝ → ℝ := garchSqClampedStep α₀ α₁ β₁
  have hΦ : Measurable (Function.uncurry Φ) := by unfold Φ garchSqClampedStep; fun_prop
  have hmA_s : Measurable (fun u : ℝ ↦ (α₁ * u ^ 2 + β₁) ^ s) := by fun_prop
  have hA_int_law : Integrable (fun u : ℝ ↦ (α₁ * u ^ 2 + β₁) ^ s) (P.map (ξ 0)) :=
    (integrable_map_measure hmA_s.aestronglyMeasurable (hξ_meas 0).aemeasurable).mpr hA_int
  set γ : ℝ := ∫ u : ℝ, (α₁ * u ^ 2 + β₁) ^ s ∂(P.map (ξ 0))
  have hγ_eq : γ = ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P :=
    integral_map (hξ_meas 0).aemeasurable hmA_s.aestronglyMeasurable
  have hγ0 : 0 ≤ γ := by
    rw [hγ_eq]
    exact integral_nonneg fun ω ↦ Real.rpow_nonneg (garchFactor_pos hα₁.le hβ₁ ξ 0 ω).le s
  have hγ1 : γ < 1 := hγ_eq.symm ▸ hA_lt
  set γ₂ : ℝ := γ ^ 2
  set K₂ : ℝ := (1 + γ) * α₀ ^ s
  set R : ℝ := 2 * K₂ / (1 - γ₂) + 1
  have hγ₂_0 : 0 ≤ γ₂ := sq_nonneg γ
  have hγ₂_1 : γ₂ < 1 := by dsimp [γ₂]; nlinarith
  have hK₂_pos : 0 < K₂ := mul_pos (by linarith) (Real.rpow_pos_of_pos hα₀ s)
  have hR_gt : 2 * K₂ / (1 - γ₂) < R := by dsimp [R]; linarith
  obtain ⟨hν_prob, α, hα_pos, hmin⟩ :=
    minorization_garchSqClampedKernel_sq (R := R) hα₀ hα₁ hβ₁ hs0 hf_meas hf_pos hμ_ξ
  have hae_sum := ae_summable_garchSqTerms_of_rpow_lt_one hα₁.le hβ₁ hξ_meas hξ_ind hξ_id hs0 hs1
    hA_int hA_lt
  have hX_caus : ∀ v : ℤ,
      Measurable[⨆ u < v, MeasurableSpace.comap (ξ u) inferInstance]
        (garchSqSeries α₀ α₁ β₁ ξ v) := fun v ↦ by
    have hblk : Measurable[TauCeti.Probability.blockSigma ξ {u : ℤ | u < v}]
        (garchSqSeries α₀ α₁ β₁ ξ v) := by
      have heq : garchSqSeries α₀ α₁ β₁ ξ v = fun ω ↦ (garchVol α₀ α₁ β₁ ξ v ω) ^ 2 :=
        funext fun ω ↦ (garchVol_sq hα₀.le hα₁.le hβ₁.le ξ v ω).symm
      rw [heq]; exact (measurable_garchVol_blockSigma α₀ hα₁.le hβ₁.le v).pow_const 2
    exact (TauCeti.Probability.blockSigma_def ξ {u : ℤ | u < v}) ▸ hblk
  have hX_rec : ∀ v : ℤ,
      garchSqSeries α₀ α₁ β₁ ξ (v + 1) =ᵐ[P]
        fun ω ↦ Φ (garchSqSeries α₀ α₁ β₁ ξ v ω) (ξ v ω) := by
    intro v
    filter_upwards [ae_garchVol_sq_recurrence hα₀.le hα₁.le hβ₁.le hae_sum] with ω hω
    have h1 := hω (v + 1)
    rw [add_sub_cancel_right, garchVol_sq hα₀.le hα₁.le hβ₁.le,
      garchVol_sq hα₀.le hα₁.le hβ₁.le] at h1
    dsimp only [Φ, garchSqClampedStep]
    rw [max_eq_left (garchSqSeries_ge hα₀.le hα₁.le hβ₁.le ξ v ω), h1, garchFactor_apply, mul_comm]
  have hX_stat : ∀ v : ℤ,
      IdentDistrib (garchSqSeries α₀ α₁ β₁ ξ v) (garchSqSeries α₀ α₁ β₁ ξ 0) P P := fun v ↦ by
    simpa only [Function.comp_def, zero_add] using
      (identDistrib_garchSqSeries_shift α₀ hα₁.le hβ₁.le hξ_ind hξ_id v).comp
        (measurable_pi_apply (0 : ℤ))
  exact exists_geometric_alphaMixing_of_causal_pow_drift_minorization hΦ hξ_meas hξ_ind hξ_id
    hX_caus hX_rec hX_stat
    (L := 2) (by omega) (measurable_garchLyapunov α₀ s) (garchLyapunov_nonneg hα₀.le s)
    (integrable_garchLyapunov_garchSqSeries hα₀ hα₁.le hβ₁ hs0 hs1 hξ_meas hξ_ind hξ_id
      hA_int hA_lt)
    hγ₂_0 hγ₂_1 hK₂_pos.le hR_gt hα_pos
    (drift_garchSqClampedKernel_sq hα₀ hα₁.le hβ₁.le hs0 hs1 hA_int_law) hmin

private lemma alphaMixing_mono_right_left {Ω : Type*} (m₀ m₁ m₂ n₁ n₂ : MeasurableSpace Ω)
    (P : @Measure Ω m₀) [IsFiniteMeasure P] (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    @alphaMixing Ω m₁ n₁ m₀ P ≤ @alphaMixing Ω m₂ n₂ m₀ P := by
  rw [@alphaMixing_le_iff Ω m₁ n₁ m₀ P]; intro A B hA hB
  exact (@alphaMixing_le_iff Ω m₂ n₂ m₀ P _ _).mp le_rfl A B (hm A hA) (hn B hB)

/-- Geometric strong ($\alpha$-) mixing for the stationary causal $\mathrm{GARCH}(1,1)$ volatility
process `garchVol α₀ α₁ β₁ ξ` under fractional moment contraction $\mathbb{E}[A_0^s] < 1$
($s \in (0, 1]$) and a strictly positive Lebesgue innovation density $f_\xi > 0$. -/
theorem exists_geometric_alphaMixing_garchVol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₀ α₁ β₁ s : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {f_ξ : ℝ → ℝ} (hf_meas : Measurable f_ξ) (hf_pos : ∀ u, 0 < f_ξ u)
    (hμ_ξ : P.map (ξ 0) = volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u)))
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ s) P)
    (hA_lt : ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ s ∂P < 1) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      (∀ h : ℕ, processAlphaMixing (garchVol α₀ α₁ β₁ ξ) P h ≤ C * ρ ^ h) ∧
      (∀ u v : ℤ, u ≤ v → ∀ h : ℕ, 1 ≤ h → ∀ A B : Set ℤ,
        A ⊆ (Finset.Icc u v : Set ℤ) → B ⊆ {k : ℤ | k ≤ u - (h : ℤ) ∨ v + (h : ℤ) ≤ k} →
        alphaMixing (⨆ k ∈ A, MeasurableSpace.comap (garchVol α₀ α₁ β₁ ξ k) inferInstance)
          (⨆ k ∈ B, MeasurableSpace.comap (garchVol α₀ α₁ β₁ ξ k) inferInstance) P ≤
            C * ρ ^ h) := by
  have := hξ_ind.isProbabilityMeasure
  obtain ⟨C, hC, ρ, hρ, hproc, hintv⟩ := exists_geometric_alphaMixing_garchSqSeries
    hα₀ hα₁ hβ₁ hs0 hs1 hξ_meas hξ_ind hξ_id hf_meas hf_pos hμ_ξ hA_int hA_lt
  have hcomap_le : ∀ k : ℤ,
      MeasurableSpace.comap (garchVol α₀ α₁ β₁ ξ k) inferInstance ≤
        MeasurableSpace.comap (garchSqSeries α₀ α₁ β₁ ξ k) inferInstance := fun k ↦ by
    have heq : garchVol α₀ α₁ β₁ ξ k = Real.sqrt ∘ garchSqSeries α₀ α₁ β₁ ξ k := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Real.continuous_sqrt.measurable.comap_le
  refine ⟨C, hC, ρ, hρ, fun h ↦ ?_, fun u v huv h hh A B hA hB ↦ ?_⟩
  · rw [processAlphaMixing_le_iff]; intro t
    refine (alphaMixing_mono_right_left _ _ _ _ _ P ?_ ?_).trans
      ((processAlphaMixing_le_iff.mp (hproc h)) t)
    · refine sSup_le ?_; rintro _ ⟨s, hs, rfl⟩
      exact (hcomap_le s).trans (le_sSup ⟨s, hs, rfl⟩)
    · refine sSup_le ?_; rintro _ ⟨s, hs, rfl⟩
      exact (hcomap_le s).trans (le_sSup ⟨s, hs, rfl⟩)
  · refine le_trans ?_ (hintv u v huv h hh A B hA hB)
    refine alphaMixing_mono_right_left _ _ _ _ _ P ?_ ?_
    · exact iSup₂_le fun k hk ↦ (hcomap_le k).trans (le_iSup_of_le k (le_iSup_of_le hk le_rfl))
    · exact iSup₂_le fun k hk ↦ (hcomap_le k).trans (le_iSup_of_le k (le_iSup_of_le hk le_rfl))

/-- Geometric strong ($\alpha$-) mixing for `garchVol α₀ α₁ β₁ ξ` under Kesten's logarithmic
drift condition $\mathbb{E}[\log A_0] < 0$, $\mathbb{E}[A_0^{\kappa_0}] \in (1, \infty)$, and a
strictly positive Lebesgue innovation density $f_\xi > 0$. -/
theorem exists_geometric_alphaMixing_garchVol_of_kesten {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₀ α₁ β₁ κ₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hκ₀ : 0 < κ₀) {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    {f_ξ : ℝ → ℝ} (hf_meas : Measurable f_ξ) (hf_pos : ∀ u, 0 < f_ξ u)
    (hμ_ξ : P.map (ξ 0) = volume.withDensity (fun u ↦ ENNReal.ofReal (f_ξ u)))
    (hlog_int : Integrable (fun ω ↦ Real.log (garchFactor α₁ β₁ ξ 0 ω)) P)
    (hlog_neg : ∫ ω, Real.log (garchFactor α₁ β₁ ξ 0 ω) ∂P < 0)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (hA_gt : 1 < ∫ ω, (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀ ∂P) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      (∀ h : ℕ, processAlphaMixing (garchVol α₀ α₁ β₁ ξ) P h ≤ C * ρ ^ h) ∧
      (∀ u v : ℤ, u ≤ v → ∀ h : ℕ, 1 ≤ h → ∀ A B : Set ℤ,
        A ⊆ (Finset.Icc u v : Set ℤ) → B ⊆ {k : ℤ | k ≤ u - (h : ℤ) ∨ v + (h : ℤ) ≤ k} →
        alphaMixing (⨆ k ∈ A, MeasurableSpace.comap (garchVol α₀ α₁ β₁ ξ k) inferInstance)
          (⨆ k ∈ B, MeasurableSpace.comap (garchVol α₀ α₁ β₁ ξ k) inferInstance) P ≤
            C * ρ ^ h) := by
  have := hξ_ind.isProbabilityMeasure
  let A₀ := garchFactor α₁ β₁ ξ 0
  have hA₀_m : Measurable A₀ := measurable_garchFactor α₁ β₁ hξ_meas 0
  have hA₀_pos : ∀ ω, 0 < A₀ ω := garchFactor_pos hα₁.le hβ₁ ξ 0
  obtain ⟨α_K, ⟨⟨hαK_pos, hαK_lt⟩, hαK_eq⟩, _⟩ :=
    existsUnique_kestenExponent hA₀_m hA₀_pos hlog_int hlog_neg hκ₀ hA_int hA_gt
  let s : ℝ := min 1 (α_K / 2)
  have hs0 : 0 < s := lt_min zero_lt_one (half_pos hαK_pos)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs_lt : s < α_K := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hαK_pos)
  have hs_int : Integrable (fun ω ↦ (A₀ ω) ^ s) P :=
    integrable_rpow_of_mem_Icc hA₀_m (fun ω ↦ (hA₀_pos ω).le) hA_int
      ⟨hs0.le, hs_lt.le.trans hαK_lt.le⟩
  have hs_lt1 : ∫ ω, (A₀ ω) ^ s ∂P < 1 :=
    kestenMomentFun_lt_one_of_mem_Ioo hA₀_m hA₀_pos hlog_int hlog_neg hκ₀ hA_int
      ⟨hαK_pos, hαK_lt⟩ hαK_eq ⟨hs0, hs_lt⟩
  exact exists_geometric_alphaMixing_garchVol hα₀ hα₁ hβ₁ hs0 hs1 hξ_meas hξ_ind hξ_id
    hf_meas hf_pos hμ_ξ hs_int hs_lt1

/-- Standard symmetric Laplace probability density $f_\xi(u) = \frac{1}{2} \mathrm{e}^{-|u|}$ on
$\mathbb{R}$, satisfying $f_\xi > 0$ and $\int_{\mathbb{R}} u^2 f_\xi(u)\, \mathrm{d}u = 2$. -/
def laplaceDensity (u : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-|u|)

private lemma integral_laplaceDensity_eq_one : ∫ u : ℝ, laplaceDensity u ∂volume = 1 := by
  have hpos : ∫ u in Ioi (0 : ℝ), Real.exp (-u) ∂volume = 1 := by
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-u)) u :=
      fun u _ ↦ (((hasDerivAt_id u).neg.exp).fun_neg).congr_deriv (by simp)
    have hlim : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 (-0)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
    rw [neg_zero] at hlim
    have := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun u _ ↦ Real.exp_nonneg _) hlim
    rw [neg_zero, sub_neg_eq_add, Real.exp_zero, zero_add] at this; exact this
  have heq : (fun u : ℝ ↦ laplaceDensity u) = fun u ↦ (1 / 2) * Real.exp (-|u|) := rfl
  rw [heq, integral_const_mul, integral_comp_abs (f := fun u : ℝ ↦ Real.exp (-u)), hpos]
  norm_num

private lemma integral_sq_mul_laplaceDensity_eq_two :
    ∫ u : ℝ, u ^ 2 * laplaceDensity u ∂volume = 2 := by
  let F_ant : ℝ → ℝ := fun u ↦ -(u ^ 2 + 2 * u + 2) * Real.exp (-u)
  have hF_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F_ant (u ^ 2 * Real.exp (-u)) u := fun u _ ↦ by
    have ha : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have hb : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    convert (((ha.add hb).add_const 2).fun_neg).mul h2 using 1
    simp only [Pi.add_apply]; ring
  have hF_lim : Tendsto F_ant atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hsum : Tendsto (fun u : ℝ ↦
        -(u ^ 2 * Real.exp (-u)) - 2 * (u ^ 1 * Real.exp (-u)) - 2 * Real.exp (-u)) atTop
        (𝓝 (-0 - 2 * 0 - 2 * 0)) := (h0.neg.sub (h1.const_mul 2)).sub (h2.const_mul 2)
    rw [show (-0 - 2 * 0 - 2 * 0 : ℝ) = 0 by ring] at hsum
    refine hsum.congr fun u ↦ ?_; dsimp [F_ant]; ring
  have hpos : ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-u) ∂volume = 2 := by
    have := integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv
      (fun u _ ↦ mul_nonneg (sq_nonneg u) (Real.exp_nonneg _)) hF_lim
    dsimp [F_ant] at this; norm_num at this; exact this
  have heq : (fun u : ℝ ↦ u ^ 2 * laplaceDensity u) =
      fun u ↦ (1 / 2) * (|u| ^ 2 * Real.exp (-|u|)) := by
    ext u; dsimp [laplaceDensity]; rw [sq_abs]; ring
  rw [heq, integral_const_mul, integral_comp_abs (f := fun u : ℝ ↦ u ^ 2 * Real.exp (-u)), hpos]
  norm_num

/-- Non-degenerate explicit witness: a stationary causal $\mathrm{GARCH}(1,1)$ volatility process
with parameters $(\alpha_0, \alpha_1, \beta_1) = (1, 1/4, 1/4)$ driven by i.i.d. standard symmetric
Laplace innovations (`laplaceDensity`) satisfies $\mathbb{E}[A_0] = 3/4 < 1$ and is geometrically
$\alpha$-mixing. -/
theorem exists_geometric_alphaMixing_garchVol_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hμ_ξ : P.map (ξ 0) = volume.withDensity (fun u ↦ ENNReal.ofReal (laplaceDensity u))) :
    ∃ C > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      (∀ h : ℕ, processAlphaMixing (garchVol 1 (1 / 4) (1 / 4) ξ) P h ≤ C * ρ ^ h) ∧
      (∀ u v : ℤ, u ≤ v → ∀ h : ℕ, 1 ≤ h → ∀ A B : Set ℤ,
        A ⊆ (Finset.Icc u v : Set ℤ) → B ⊆ {k : ℤ | k ≤ u - (h : ℤ) ∨ v + (h : ℤ) ≤ k} →
        alphaMixing
          (⨆ k ∈ A, MeasurableSpace.comap (garchVol 1 (1 / 4) (1 / 4) ξ k) inferInstance)
          (⨆ k ∈ B, MeasurableSpace.comap (garchVol 1 (1 / 4) (1 / 4) ξ k) inferInstance) P ≤
            C * ρ ^ h) := by
  have := hξ_ind.isProbabilityMeasure
  have hlap_m : Measurable laplaceDensity := by unfold laplaceDensity; fun_prop
  have hlap_pos : ∀ u, 0 < laplaceDensity u := fun u ↦ by unfold laplaceDensity; positivity
  let f_nn : ℝ → ℝ≥0 := fun u ↦ Real.toNNReal (laplaceDensity u)
  have hfnn_m : Measurable f_nn := hlap_m.real_toNNReal
  have hμ_coe : P.map (ξ 0) = volume.withDensity (fun u ↦ (f_nn u : ℝ≥0∞)) := by rw [hμ_ξ]; congr 1
  have h1 : Integrable (fun u : ℝ ↦ u ^ 2 * laplaceDensity u) volume := by
    by_contra hnot; have := integral_undef hnot; linarith [integral_sq_mul_laplaceDensity_eq_two]
  have h2 : Integrable laplaceDensity volume := by
    by_contra hnot; have := integral_undef hnot; linarith [integral_laplaceDensity_eq_one]
  let g_quad : ℝ → ℝ := fun u ↦ ((1 / 4 : ℝ) * u ^ 2 + (1 / 4)) ^ (1 : ℝ)
  have hg_m : Measurable g_quad := by unfold g_quad; fun_prop
  have hsmul_eq : (fun u : ℝ ↦ f_nn u • g_quad u) =
      fun u ↦ (1 / 4 : ℝ) * (u ^ 2 * laplaceDensity u) + (1 / 4 : ℝ) * laplaceDensity u := by
    ext u; simp only [f_nn, g_quad, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (hlap_pos u).le, Real.rpow_one]; ring
  have hint_vol : Integrable (fun u : ℝ ↦ f_nn u • g_quad u) volume := by
    rw [hsmul_eq]; exact (h1.const_mul _).add (h2.const_mul _)
  have hint_law : Integrable g_quad (P.map (ξ 0)) := by
    rw [hμ_coe]; exact (integrable_withDensity_iff_integrable_smul hfnn_m).mpr hint_vol
  have hint_P : Integrable (fun ω ↦ (garchFactor (1 / 4) (1 / 4) ξ 0 ω) ^ (1 : ℝ)) P :=
    (integrable_map_measure hg_m.aestronglyMeasurable (hξ_meas 0).aemeasurable).mp hint_law
  have hval : ∫ ω, (garchFactor (1 / 4) (1 / 4) ξ 0 ω) ^ (1 : ℝ) ∂P < 1 := by
    have hmap : ∫ ω, (garchFactor (1 / 4) (1 / 4) ξ 0 ω) ^ (1 : ℝ) ∂P =
        ∫ u, g_quad u ∂(P.map (ξ 0)) :=
      (integral_map (hξ_meas 0).aemeasurable hg_m.aestronglyMeasurable).symm
    rw [hmap, hμ_coe, integral_withDensity_eq_integral_smul hfnn_m, hsmul_eq,
      integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      integral_sq_mul_laplaceDensity_eq_two, integral_laplaceDensity_eq_one]
    norm_num
  exact exists_geometric_alphaMixing_garchVol (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one le_rfl hξ_meas hξ_ind hξ_id hlap_m hlap_pos hμ_ξ hint_P hval

end GarchGeometricMixing

end ProbabilityTheory
