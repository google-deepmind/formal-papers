module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Abelian Asymptotics for Laplace Transforms of Regularly Varying Tails

This module establishes the tail-integral representation of the Laplace transform deficit
$1 - \int \mathrm{e}^{-s \tau(\omega)}\,\mathrm{d}\mu(\omega)$ for a nonnegative random variable
$\tau \ge 0$ a.e. on a probability space $(\Omega, \mu)$, its first-order linear asymptotic when
$\tau \in L^1(\mu)$, and Karamata's Abelian theorem at $s \to 0^+$ (and along sequences
$a_n \to +\infty$) when the tail function $t \mapsto \mu\{\tau > t\}$ is regularly varying of
index $-\alpha$ with $\alpha \in (0, 1)$.

## Main declarations

- `Asymptotics.one_sub_integral_exp_neg_mul_eq_integral_tail`: Fubini tail-integral identity
  $1 - \int \mathrm{e}^{-s \tau}\,\mathrm{d}\mu =
  s \int_0^\infty \mathrm{e}^{-s t} \mu\{\tau > t\}\,\mathrm{d}t$ for $s > 0$ and
  $\tau \ge 0$ a.e.
- `Asymptotics.tendsto_one_sub_integral_exp_neg_mul_div`,
  `Asymptotics.isEquivalent_one_sub_integral_exp_neg_mul_of_integrable`: small-$s$ derivative limit
  and linear asymptotic equivalence
  $1 - \int \mathrm{e}^{-s \tau}\,\mathrm{d}\mu \sim s \int \tau\,\mathrm{d}\mu$ when
  $\tau \ge 0$ a.e. is integrable.
- `Asymptotics.IsRegularlyVarying.isEquivalent_one_sub_integral_exp_neg_mul`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_one_sub_integral_exp_neg_inv_mul`: Karamata's
  Abelian asymptotics
  $1 - \int \mathrm{e}^{-s \tau}\,\mathrm{d}\mu \sim \Gamma(1 - \alpha)\,\mu\{\tau > s^{-1}\}$
  as $s \to 0^+$ and along sequences $a_n \to +\infty$ for regularly varying tails of
  index $-\alpha$ ($\alpha \in (0, 1)$).

## References

* Andrey Pilipenko, Vadym Tkachenko, *Explosion and implosion of birth-and-death continuous-time
  random walks*, arXiv:2511.11076 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

private lemma integral_indicator_Iio_exp_neg_mul {s x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), (Iio x).indicator (fun t ↦ s * Real.exp (-s * t)) t =
      1 - Real.exp (-s * x) := by
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-s * u)) (s * Real.exp (-s * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -s * u) (-s) t := by
      simpa using (hasDerivAt_id t).const_mul (-s)
    convert h1.exp.neg using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ s * Real.exp (-s * t)) volume 0 x :=
    (continuous_const.mul ((continuous_const.mul continuous_id).rexp)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integrableOn_mul_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ s * Real.exp (-s * t)) (Ioi (0 : ℝ)) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul s

private lemma integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun ω ↦ Real.exp (-s * τ ω)) μ := by
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (-s * τ ω)) μ :=
    ((continuous_const.mul continuous_id).rexp.measurable.comp hτ_meas).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hexp_meas ?_
  filter_upwards [hτ_nn] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

/-- Tail-integral representation of the Laplace transform deficit
$1 - \int \mathrm{e}^{-s \tau(\omega)}\,\mathrm{d}\mu(\omega)$ for a nonnegative random variable
$\tau \ge 0$ a.e. and $s > 0$:
$1 - \int \mathrm{e}^{-s \tau(\omega)}\,\mathrm{d}\mu(\omega) =
s \int_0^\infty \mathrm{e}^{-s t} \mu\{\tau > t\}\,\mathrm{d}t$. -/
theorem one_sub_integral_exp_neg_mul_eq_integral_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    {s : ℝ} (hs : 0 < s) :
    1 - ∫ ω, Real.exp (-s * τ ω) ∂μ =
      s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * μ.real {ω | t < τ ω} := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let E : Set (Ω × ℝ) := {p | p.2 < τ p.1}
  let f : Ω × ℝ → ℝ := E.indicator (fun p ↦ s * Real.exp (-s * p.2))
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_snd (hτ_meas.comp measurable_fst)
  have hf_meas : AEStronglyMeasurable f (μ.prod ν) :=
    (((continuous_const.mul ((continuous_const.mul continuous_id).rexp)).measurable.comp
      measurable_snd).aestronglyMeasurable).indicator hE_meas
  have hg_int : Integrable (fun p : Ω × ℝ ↦ (1 : ℝ) * (s * Real.exp (-s * p.2))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mul_prod (integrableOn_mul_exp_neg_mul_Ioi hs)
  have hf_int : Integrable f (μ.prod ν) := by
    refine hg_int.mono' hf_meas (Eventually.of_forall fun p ↦ ?_)
    dsimp only [f]
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_pos (by positivity), one_mul]
    · rw [indicator_of_notMem hp, norm_zero, one_mul]
      positivity
  have hlhs : ∫ z, f z ∂(μ.prod ν) = 1 - ∫ ω, Real.exp (-s * τ ω) ∂μ := by
    rw [integral_prod f hf_int]
    have h_inner : ∀ᵐ ω ∂μ, ∫ t, f (ω, t) ∂ν = 1 - Real.exp (-s * τ ω) := by
      filter_upwards [hτ_nn] with ω hω
      have h_eq : (fun t ↦ f (ω, t)) = (Iio (τ ω)).indicator (fun t ↦ s * Real.exp (-s * t)) := by
        ext t
        by_cases ht : t < τ ω <;> simp [f, E, ht]
      rw [h_eq]
      exact integral_indicator_Iio_exp_neg_mul hω
    rw [integral_congr_ae h_inner,
      integral_sub (integrable_const 1) (integrable_exp_neg_mul hτ_meas hτ_nn hs),
      integral_const, probReal_univ, one_smul]
  have hrhs : ∫ z, f z ∂(μ.prod ν) =
      s * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * μ.real {ω | t < τ ω} := by
    rw [integral_prod_symm f hf_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h_eq : (fun ω ↦ f (ω, t)) =
        ({ω | t < τ ω}).indicator (fun _ ↦ s * Real.exp (-s * t)) := by
      ext ω
      by_cases ht : t < τ ω <;> simp [f, E, ht]
    have hset : MeasurableSet {ω | t < τ ω} := measurableSet_lt measurable_const hτ_meas
    rw [h_eq, integral_indicator hset, setIntegral_const, smul_eq_mul]
    ring
  exact hlhs.symm.trans hrhs

private lemma tendsto_one_sub_exp_neg_mul_div (x : ℝ) :
    Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s * x)) / s) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * x)) (-x) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s * x) (-x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const x
    simpa using h1.exp
  have hsl := hd.tendsto_slope_zero.neg
  simp only [zero_mul, neg_zero, Real.exp_zero, smul_eq_mul, neg_neg] at hsl
  have hsl' : Tendsto (fun s : ℝ ↦ (1 - Real.exp (-s * x)) / s) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    refine hsl.congr fun s ↦ ?_
    rw [div_eq_inv_mul]
    ring_nf
  exact hsl'.mono_left (nhdsWithin_mono _ fun _ hs ↦ ne_of_gt hs)

/-- Small-$s$ limit of the normalized Laplace transform deficit for a nonnegative integrable
random variable $\tau \ge 0$ a.e.:
$\lim_{s \to 0^+} s^{-1} (1 - \int \mathrm{e}^{-s \tau(\omega)}\,\mathrm{d}\mu(\omega)) =
\int \tau(\omega)\,\mathrm{d}\mu(\omega)$. -/
theorem tendsto_one_sub_integral_exp_neg_mul_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hτ_int : Integrable τ μ) :
    Tendsto (fun s : ℝ ↦ (1 - ∫ ω, Real.exp (-s * τ ω) ∂μ) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, τ ω ∂μ)) := by
  let F : ℝ → Ω → ℝ := fun s ω ↦ (1 - Real.exp (-s * τ ω)) / s
  have hF_meas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s ↦
      ((measurable_const.sub ((measurable_const.mul hτ_meas).exp)).div_const s).aestronglyMeasurable
  have hF_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂μ, ‖F s ω‖ ≤ τ ω := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [hτ_nn] with ω hω
    have h1 : Real.exp (-s * τ ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 1 - s * τ ω ≤ Real.exp (-s * τ ω) := by
      linarith [Real.add_one_le_exp (-s * τ ω)]
    have hnn : 0 ≤ F s ω := div_nonneg (by linarith) hs.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (div_le_iff₀ hs).mpr (by linarith)
  have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun s ↦ F s ω) (𝓝[>] (0 : ℝ)) (𝓝 (τ ω)) :=
    Eventually.of_forall fun ω ↦ tendsto_one_sub_exp_neg_mul_div (τ ω)
  have h_dct := tendsto_integral_filter_of_dominated_convergence τ hF_meas hF_le hτ_int hF_lim
  refine h_dct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [F]
  rw [integral_div, integral_sub (integrable_const 1) (integrable_exp_neg_mul hτ_meas hτ_nn hs),
    integral_const, probReal_univ, one_smul]

/-- Linear small-$s$ asymptotic equivalence
$1 - \int \mathrm{e}^{-s \tau(\omega)}\,\mathrm{d}\mu(\omega) \sim
s \int \tau(\omega)\,\mathrm{d}\mu(\omega)$ as $s \to 0^+$ when $\tau \ge 0$ a.e. is integrable
with $\int \tau\,\mathrm{d}\mu > 0$. -/
theorem isEquivalent_one_sub_integral_exp_neg_mul_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hτ_int : Integrable τ μ) (hτ_pos : 0 < ∫ ω, τ ω ∂μ) :
    (fun s : ℝ ↦ 1 - ∫ ω, Real.exp (-s * τ ω) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ s * ∫ ω, τ ω ∂μ) := by
  have hlim := tendsto_one_sub_integral_exp_neg_mul_div hτ_meas hτ_nn hτ_int
  have hlim1 : Tendsto
      (fun s : ℝ ↦ (1 - ∫ ω, Real.exp (-s * τ ω) ∂μ) / (s * ∫ ω, τ ω ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hdiv := hlim.div_const (∫ ω, τ ω ∂μ)
    rw [div_self hτ_pos.ne'] at hdiv
    exact hdiv.congr fun s ↦ by rw [div_div]
  exact isEquivalent_of_tendsto_one hlim1

/-- Karamata's Abelian theorem for the Laplace transform deficit of a nonnegative random variable
with regularly varying tail of index $-\alpha$ ($\alpha \in (0, 1)$):
$1 - \int \mathrm{e}^{-s \tau(\omega)}\,\mathrm{d}\mu(\omega) \sim
\Gamma(1 - \alpha)\,\mu\{\tau > s^{-1}\}$ as $s \to 0^+$. -/
theorem IsRegularlyVarying.isEquivalent_one_sub_integral_exp_neg_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hreg : IsRegularlyVarying (fun t : ℝ ↦ μ.real {ω | t < τ ω}) (-α)) :
    (fun s : ℝ ↦ 1 - ∫ ω, Real.exp (-s * τ ω) ∂μ) ~[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ Real.Gamma (1 - α) * μ.real {ω | s⁻¹ < τ ω}) := by
  let G : ℝ → ℝ := fun t ↦ μ.real {ω | t < τ ω}
  have hG_anti : Antitone G := fun t₁ t₂ ht ↦
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt ht hω
  have hG_meas : Measurable G := hG_anti.measurable
  have hG_loc : LocallyIntegrableOn G (Ici 0) volume := fun x _ ↦ by
    refine ⟨Icc (x - 1) (x + 1),
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hG_meas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    calc μ.real {ω | t < τ ω} ≤ μ.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hab := hreg.isEquivalent_integral_exp_neg_mul hG_meas (by linarith : -1 < -α) hG_loc
  have hab_mul : (fun s : ℝ ↦ s * ∫ t in Ioi 0, Real.exp (-s * t) * G t) ~[𝓝[>] 0]
      (fun s : ℝ ↦ s * (Real.Gamma (-α + 1) * s⁻¹ * G s⁻¹)) :=
    Asymptotics.IsEquivalent.refl.mul hab
  have h_id : (fun s : ℝ ↦ 1 - ∫ ω, Real.exp (-s * τ ω) ∂μ) =ᶠ[𝓝[>] 0]
      (fun s : ℝ ↦ s * ∫ t in Ioi 0, Real.exp (-s * t) * G t) :=
    eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦
      one_sub_integral_exp_neg_mul_eq_integral_tail hτ_meas hτ_nn hs
  have h_rhs : (fun s : ℝ ↦ s * (Real.Gamma (-α + 1) * s⁻¹ * G s⁻¹)) =ᶠ[𝓝[>] 0]
      (fun s : ℝ ↦ Real.Gamma (1 - α) * G s⁻¹) :=
    eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ by
      have hα_eq : -α + 1 = 1 - α := by ring
      rw [hα_eq]
      calc s * (Real.Gamma (1 - α) * s⁻¹ * G s⁻¹)
          = (s * s⁻¹) * (Real.Gamma (1 - α) * G s⁻¹) := by ring
        _ = Real.Gamma (1 - α) * G s⁻¹ := by rw [mul_inv_cancel₀ hs.ne', one_mul]
  exact h_id.isEquivalent.trans (hab_mul.trans h_rhs.isEquivalent)

/-- Sequence specialization of `IsRegularlyVarying.isEquivalent_one_sub_integral_exp_neg_mul`
along any sequence $a_n \to +\infty$:
$1 - \int \mathrm{e}^{-a_n^{-1} \tau(\omega)}\,\mathrm{d}\mu(\omega) \sim
\Gamma(1 - \alpha)\,\mu\{\tau > a_n\}$ as $n \to \infty$. -/
theorem IsRegularlyVarying.isEquivalent_one_sub_integral_exp_neg_inv_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ : Ω → ℝ} (hτ_meas : Measurable τ) (hτ_nn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hreg : IsRegularlyVarying (fun t : ℝ ↦ μ.real {ω | t < τ ω}) (-α))
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    (fun n : ℕ ↦ 1 - ∫ ω, Real.exp (-(a n)⁻¹ * τ ω) ∂μ) ~[atTop]
      (fun n : ℕ ↦ Real.Gamma (1 - α) * μ.real {ω | a n < τ ω}) := by
  have hcomp := (hreg.isEquivalent_one_sub_integral_exp_neg_mul hτ_meas hτ_nn hα0 hα1).comp_tendsto
    (tendsto_inv_atTop_nhdsGT_zero.comp ha)
  exact hcomp.trans (EventuallyEq.isEquivalent <| Eventually.of_forall fun n ↦ by
    dsimp only [Function.comp_apply]; rw [inv_inv])

end Asymptotics
