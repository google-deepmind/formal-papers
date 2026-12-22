module

public import PaperLib.Probability.Diffusion.EulerMaruyamaLangevin
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.MarkovProcess.WeightedErgodicity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Langevin Discretization and Durmus--Moulines Total-Variation Bound

This module establishes weak-convergence lower semicontinuity tools on $\mathbb{R}^d$, weak
convergence of fine-grid Unadjusted Langevin Algorithm (ULA) kernels to the overdamped Langevin
pathwise flow, and the finite-horizon Durmus--Moulines total-variation discretization bound under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weak-convergence lower semicontinuity**
   (`PaperLib.ProbabilityTheory.tvDist_le_of_tendsto_integral_continuous`,
   `PaperLib.ProbabilityTheory.le_measure_of_tendsto_integral_continuous`): passing total-variation
   upper bounds and measure minorization lower bounds to weak limits on `EuclideanSpace ℝ (Fin d)`.
2. **Gaussian law of ULA and fine-grid weak convergence**
   (`PaperLib.ProbabilityTheory.eulerMaruyamaUlaKernel_eq_multivariateGaussian`,
   `PaperLib.ProbabilityTheory.tendsto_integral_eulerMaruyamaUlaKernel_pow`,
   `PaperLib.ProbabilityTheory.tendsto_integral_eulerMaruyamaUlaKernel_pow_comp`): identification
   of the one-step ULA kernel with a multivariate Gaussian transition kernel and convergence of
   $((Q_{T/(N+1)})^{N+1})$ integrals to the overdamped Langevin pathwise flow expectation via
   diffusive space-time rescaling and $L^2$ Euler--Maruyama convergence.
3. **Finite-dimensional Gaussian KL chain rule and Durmus--Moulines TV bound**
   (`PaperLib.ProbabilityTheory.klDiv_eulerMaruyamaUlaKernel_pow_le`,
   `PaperLib.ProbabilityTheory.tvDist_eulerMaruyamaUlaKernel_pow_langevinFlow_le`): non-asymptotic
   Kullback--Leibler divergence bound between coarse-grid and fine-grid ULA iterates, yielding the
   Durmus--Moulines finite-horizon total-variation discretization bound via Pinsker's inequality
   and weak lower semicontinuity.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace ProbabilityTheory

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Weak-Convergence Lower Semicontinuity of Total Variation and Measure Bounds -/

section WeakConvergenceLSC

private lemma abs_sub_clamp_le {a b x y : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    |x - max a (min b y)| ≤ |x - y| := by
  by_cases h1 : y ≤ a
  · rw [min_eq_right (h1.trans (hxa.trans hxb)), max_eq_left h1]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · push Not at h1
    by_cases h2 : y ≤ b
    · rw [min_eq_right h2, max_eq_right h1.le]
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (hxa.trans hxb)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

private lemma exists_continuous_clamped_approx {d : ℕ}
    {μ ν : Measure (Euc(d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) {h : Euc(d) → ℝ} (hm : Measurable h)
    (ha : ∀ x, a ≤ h x) (hb : ∀ x, h x ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Euc(d) → ℝ, Continuous f ∧ (∀ x, a ≤ f x) ∧ (∀ x, f x ≤ b) ∧
      (∫ x, |h x - f x| ∂μ) + (∫ x, |h x - f x| ∂ν) ≤ ε := by
  have hρ_fin : IsFiniteMeasure (μ + ν) := inferInstance
  have hbd : ∀ x, ‖h x‖ ≤ max |a| |b| := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have ha' : -max |a| |b| ≤ a := by
      have := neg_abs_le a
      have := le_max_left |a| |b|
      linarith
    have hb' : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨ha'.trans (ha x), (hb x).trans hb'⟩
  have hh_int : Integrable h (μ + ν) :=
    Integrable.of_bound hm.aestronglyMeasurable (max |a| |b|) (.of_forall hbd)
  obtain ⟨f₀, _, hf₀_le, hf₀_cont, hf₀_int⟩ :=
    hh_int.exists_hasCompactSupport_integral_sub_le hε
  let f : Euc(d) → ℝ := fun x ↦ max a (min b (f₀ x))
  have hf_cont : Continuous f := by fun_prop
  have hf_a : ∀ x, a ≤ f x := fun x ↦ le_max_left _ _
  have hf_b : ∀ x, f x ≤ b := fun x ↦ max_le hab (min_le_left _ _)
  have hf_le_f₀ : ∀ x, |h x - f x| ≤ |h x - f₀ x| := fun x ↦
    abs_sub_clamp_le (ha x) (hb x)
  have hf_bd : ∀ x, ‖f x‖ ≤ max |a| |b| := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have ha' : -max |a| |b| ≤ a := by
      have := neg_abs_le a
      have := le_max_left |a| |b|
      linarith
    have hb' : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨ha'.trans (hf_a x), (hf_b x).trans hb'⟩
  have hf_int_add : Integrable (fun x ↦ |h x - f x|) (μ + ν) :=
    (hh_int.sub (Integrable.of_bound hf_cont.aestronglyMeasurable (max |a| |b|)
      (.of_forall hf_bd))).abs
  have hf_int_μ : Integrable (fun x ↦ |h x - f x|) μ := hf_int_add.left_of_add_measure
  have hf_int_ν : Integrable (fun x ↦ |h x - f x|) ν := hf_int_add.right_of_add_measure
  refine ⟨f, hf_cont, hf_a, hf_b, ?_⟩
  calc (∫ x, |h x - f x| ∂μ) + (∫ x, |h x - f x| ∂ν)
      = ∫ x, |h x - f x| ∂(μ + ν) := (integral_add_measure hf_int_μ hf_int_ν).symm
    _ ≤ ∫ x, ‖h x - f₀ x‖ ∂(μ + ν) :=
        integral_mono hf_int_add (hh_int.sub hf₀_int).norm fun x ↦ by
          simpa [Real.norm_eq_abs] using hf_le_f₀ x
    _ ≤ ε := hf₀_le

/-- Weak-convergence lower semicontinuity of total-variation distance on
`EuclideanSpace ℝ (Fin d)`: if `νs N → ν` against bounded continuous test functions and
`tvDist μ (νs N) ≤ C` for all `N`, then `tvDist μ ν ≤ C`. -/
theorem tvDist_le_of_tendsto_integral_continuous {d : ℕ}
    {μ ν : Measure (Euc(d))} {νs : ℕ → Measure (Euc(d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ N, IsProbabilityMeasure (νs N)]
    {C : ℝ} (hC : 0 ≤ C)
    (htend : ∀ f : Euc(d) → ℝ, Continuous f → (∀ x, |f x| ≤ 1) →
      Tendsto (fun N ↦ ∫ x, f x ∂(νs N)) atTop (𝓝 (∫ x, f x ∂ν)))
    (hbound : ∀ N, tvDist μ (νs N) ≤ C) :
    tvDist μ ν ≤ C := by
  rw [← weightedTVDist_one]
  refine (weightedTVDist_le_iff (integrable_const 1) (integrable_const 1) hC).mpr fun h hm hbd ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, hf_cont, hfa, hfb, happrox⟩ :=
    exists_continuous_clamped_approx (μ := μ) (ν := ν) (a := -1) (b := 1) (by norm_num) hm
      (fun x ↦ (abs_le.mp (hbd x)).1) (fun x ↦ (abs_le.mp (hbd x)).2) hε
  have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ abs_le.mpr ⟨hfa x, hfb x⟩
  have hstep : ∀ N, |∫ x, f x ∂μ - ∫ x, f x ∂(νs N)| ≤ C := fun N ↦ by
    have h1 := abs_integral_sub_le_weightedTVDist (W := fun _ ↦ (1 : ℝ)) (μ := μ) (ν := νs N)
      (integrable_const 1) (integrable_const 1) hf_cont.measurable hf_abs
    rw [weightedTVDist_one] at h1
    exact h1.trans (hbound N)
  have hlim : Tendsto (fun N ↦ |∫ x, f x ∂μ - ∫ x, f x ∂(νs N)|) atTop
      (𝓝 |∫ x, f x ∂μ - ∫ x, f x ∂ν|) :=
    ((tendsto_const_nhds.sub (htend f hf_cont hf_abs)).abs)
  have hf_le : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hstep)
  have hh_int_μ : Integrable h μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall hbd)
  have hh_int_ν : Integrable h ν :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall hbd)
  have hf_int_μ : Integrable f μ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1 (.of_forall hf_abs)
  have hf_int_ν : Integrable f ν :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1 (.of_forall hf_abs)
  have hdiff_μ : |∫ x, h x ∂μ - ∫ x, f x ∂μ| ≤ ∫ x, |h x - f x| ∂μ := by
    rw [← integral_sub hh_int_μ hf_int_μ]
    exact abs_integral_le_integral_abs
  have hdiff_ν : |∫ x, f x ∂ν - ∫ x, h x ∂ν| ≤ ∫ x, |h x - f x| ∂ν := by
    rw [← integral_sub hf_int_ν hh_int_ν]
    calc |∫ x, (f x - h x) ∂ν| ≤ ∫ x, |f x - h x| ∂ν := abs_integral_le_integral_abs
      _ = ∫ x, |h x - f x| ∂ν := by simp_rw [abs_sub_comm]
  have htri : |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤
      |∫ x, h x ∂μ - ∫ x, f x ∂μ| + |∫ x, f x ∂μ - ∫ x, f x ∂ν| +
        |∫ x, f x ∂ν - ∫ x, h x ∂ν| := by
    have h1 := abs_add_le (∫ x, h x ∂μ - ∫ x, f x ∂μ)
      ((∫ x, f x ∂μ - ∫ x, f x ∂ν) + (∫ x, f x ∂ν - ∫ x, h x ∂ν))
    have h2 := abs_add_le (∫ x, f x ∂μ - ∫ x, f x ∂ν) (∫ x, f x ∂ν - ∫ x, h x ∂ν)
    have heq : (∫ x, h x ∂μ - ∫ x, f x ∂μ) +
        ((∫ x, f x ∂μ - ∫ x, f x ∂ν) + (∫ x, f x ∂ν - ∫ x, h x ∂ν)) =
        ∫ x, h x ∂μ - ∫ x, h x ∂ν := by ring
    rw [heq] at h1
    linarith
  linarith

/-- Weak-convergence preservation of measure minorization on `EuclideanSpace ℝ (Fin d)`: if
`νs N → ν` against continuous `[0, 1]`-valued test functions and `ENNReal.ofReal α • ν₀ ≤ νs N`
for all `N`, then `ENNReal.ofReal α • ν₀ ≤ ν`. -/
theorem le_measure_of_tendsto_integral_continuous {d : ℕ}
    {ν₀ ν : Measure (Euc(d))} {νs : ℕ → Measure (Euc(d))}
    [IsFiniteMeasure ν₀] [IsProbabilityMeasure ν] [∀ N, IsProbabilityMeasure (νs N)]
    {α : ℝ} (hα : 0 ≤ α)
    (htend : ∀ f : Euc(d) → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      Tendsto (fun N ↦ ∫ x, f x ∂(νs N)) atTop (𝓝 (∫ x, f x ∂ν)))
    (hbound : ∀ N, ENNReal.ofReal α • ν₀ ≤ νs N) :
    ENNReal.ofReal α • ν₀ ≤ ν := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top ν₀ B),
    ← ENNReal.ofReal_toReal (measure_ne_top ν B), ← ENNReal.ofReal_mul hα]
  refine ENNReal.ofReal_le_ofReal ?_
  change α * ν₀.real B ≤ ν.real B
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let h : Euc(d) → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hm : Measurable h := measurable_const.indicator hB
  have h0 : ∀ x, 0 ≤ h x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h1 : ∀ x, h x ≤ 1 := fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨f, hf_cont, hf0, hf1, happrox⟩ :=
    exists_continuous_clamped_approx (μ := ν₀) (ν := ν) (a := 0) (b := 1) zero_le_one hm h0 h1
      (div_pos hε hα1)
  have hf_int_ν₀ : Integrable f ν₀ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have hf_int_ν : Integrable f ν :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
  have hstep : ∀ N, α * ∫ x, f x ∂ν₀ ≤ ∫ x, f x ∂(νs N) := fun N ↦ by
    have hf_int_N : Integrable f (νs N) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)
    have hlint : ENNReal.ofReal (α * ∫ x, f x ∂ν₀) ≤ ENNReal.ofReal (∫ x, f x ∂(νs N)) := by
      rw [ENNReal.ofReal_mul hα,
        ofReal_integral_eq_lintegral_ofReal hf_int_ν₀ (.of_forall hf0),
        ofReal_integral_eq_lintegral_ofReal hf_int_N (.of_forall hf0),
        ← smul_eq_mul, ← lintegral_smul_measure]
      exact lintegral_mono' (hbound N) le_rfl
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf0)).mp hlint
  have hf_le : α * ∫ x, f x ∂ν₀ ≤ ∫ x, f x ∂ν :=
    ge_of_tendsto (htend f hf_cont hf0 hf1) (Filter.Eventually.of_forall hstep)
  have hh_int_ν₀ : Integrable h ν₀ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have hh_int_ν : Integrable h ν :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have hB_ν₀ : ∫ x, h x ∂ν₀ = ν₀.real B := by
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hB_ν : ∫ x, h x ∂ν = ν.real B := by
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hdiff_ν₀ : ∫ x, h x ∂ν₀ - ∫ x, f x ∂ν₀ ≤ ∫ x, |h x - f x| ∂ν₀ := by
    rw [← integral_sub hh_int_ν₀ hf_int_ν₀]
    exact (le_abs_self _).trans abs_integral_le_integral_abs
  have hdiff_ν : ∫ x, f x ∂ν - ∫ x, h x ∂ν ≤ ∫ x, |h x - f x| ∂ν := by
    rw [← integral_sub hf_int_ν hh_int_ν]
    calc ∫ x, (f x - h x) ∂ν ≤ |∫ x, (f x - h x) ∂ν| := le_abs_self _
      _ ≤ ∫ x, |f x - h x| ∂ν := abs_integral_le_integral_abs
      _ = ∫ x, |h x - f x| ∂ν := by simp_rw [abs_sub_comm]
  have hnn_ν₀ : 0 ≤ ∫ x, |h x - f x| ∂ν₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hnn_ν : 0 ≤ ∫ x, |h x - f x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  have hmul_le : α * (∫ x, |h x - f x| ∂ν₀) + (∫ x, |h x - f x| ∂ν) ≤ ε := by
    have hsum : α * (∫ x, |h x - f x| ∂ν₀) + (∫ x, |h x - f x| ∂ν) ≤
        (α + 1) * ((∫ x, |h x - f x| ∂ν₀) + (∫ x, |h x - f x| ∂ν)) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left happrox hα1.le
    rw [mul_div_cancel₀ _ hα1.ne'] at hmul
    exact hsum.trans hmul
  rw [← hB_ν₀, ← hB_ν]
  have hα_diff := mul_le_mul_of_nonneg_left hdiff_ν₀ hα
  linarith

end WeakConvergenceLSC

/-! ### 2. Gaussian Law of ULA and Fine-Grid Weak Convergence to Langevin Flow -/

section FineGridWeakConvergence

/-- Identification of the one-step Euler--Maruyama ULA kernel with a multivariate Gaussian
measure: for measurable `g` and `0 ≤ τ`,
`eulerMaruyamaUlaKernel g τ x = multivariateGaussian (x - τ • g x) ((2 * τ) • 1)`. -/
theorem eulerMaruyamaUlaKernel_eq_multivariateGaussian {d : ℕ}
    {g : Euc(d) → Euc(d)} (hg : Measurable g) {τ : ℝ} (hτ : 0 ≤ τ) (x : Euc(d)) :
    eulerMaruyamaUlaKernel g τ x =
      multivariateGaussian (x - τ • g x) ((2 * τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hmg0 : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2) =
      multivariateGaussian (0 : Euc(d)) (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa using (TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : Euc(d))).symm
  have hula_m : Measurable (ulaStep g τ x) := by
    rw [ulaStep_def]; fun_prop
  rw [eulerMaruyamaUlaKernel_apply hg τ x, ulaGaussianNoise_eq_map_sqrt hτ, hmg0,
    Measure.map_map hula_m (by fun_prop)]
  have hfun : (ulaStep g τ x ∘ fun z : Euc(d) ↦ √(2 * τ) • z) =
      fun z : Euc(d) ↦ (x - τ • g x) + √(2 * τ) • z := by
    ext z
    simp [ulaStep_def]
  rw [hfun, TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc(d))
    (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef) (x - τ • g x) √(2 * τ),
    smul_zero, add_zero, Real.sq_sqrt (by positivity)]

private lemma eulerMaruyamaUlaKernel_zero_eq_id {d : ℕ} {g : Euc(d) → Euc(d)} (hg : Measurable g) :
    eulerMaruyamaUlaKernel g 0 = Kernel.id := by
  ext x s hs
  rw [eulerMaruyamaUlaKernel_eq_multivariateGaussian hg le_rfl x, zero_smul, sub_zero, mul_zero,
    zero_smul, TauCeti.Probability.multivariateGaussian_zero_right, Kernel.id_apply]

private lemma lipschitzWith_rescaledDrift {d : ℕ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hg : LipschitzWith L g) {c : ℝ} (hc : 0 ≤ c) :
    LipschitzWith ⟨c * c * L, by positivity⟩ (fun z ↦ c • g (c • z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  have h1 : ‖g (c • x) - g (c • y)‖ ≤ (L : ℝ) * ‖c • x - c • y‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul (c • x) (c • y)
  have h2 : ‖c • x - c • y‖ = c * ‖x - y‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  calc c * ‖g (c • x) - g (c • y)‖
      ≤ c * ((L : ℝ) * (c * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq (by rw [h2])) hc
    _ = ((⟨c * c * L, by positivity⟩ : ℝ≥0) : ℝ) * ‖x - y‖ := by
        simp; ring

private lemma map_smul_eulerMaruyamaUlaKernel {d : ℕ}
    {g : Euc(d) → Euc(d)} (hg : Measurable g) {T h : ℝ} (hT : 0 < T) (hh : 0 ≤ h) (z : Euc(d)) :
    (eulerMaruyamaUlaKernel (fun u ↦ √T • g (√T • u)) h z).map (fun y ↦ √T • y) =
      eulerMaruyamaUlaKernel g (T * h) (√T • z) := by
  let c : ℝ := √T
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hT
  have hc_sq : c ^ 2 = T := Real.sq_sqrt hT.le
  have hg_c : Measurable (fun u : Euc(d) ↦ c • g (c • u)) :=
    (hg.comp (measurable_const_smul c)).const_smul c
  rw [eulerMaruyamaUlaKernel_eq_multivariateGaussian hg_c hh z,
    eulerMaruyamaUlaKernel_eq_multivariateGaussian hg (mul_nonneg hT.le hh) (c • z)]
  have hpos : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (z - h • (c • g (c • z))) hpos (0 : Euc(d)) c
  simp only [zero_add] at hmap
  rw [hmap, smul_sub, smul_smul, smul_smul, smul_smul, hc_sq]
  have h1 : c * h * c = T * h := by
    calc c * h * c = c ^ 2 * h := by ring
      _ = T * h := by rw [hc_sq]
  have h2 : T * (2 * h) = 2 * (T * h) := by ring
  rw [h1, h2]

private lemma kernel_pow_succ_apply {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (k : ℕ) (x : α) :
    (κ ^ (k + 1) : Kernel α α) x = ((κ ^ k : Kernel α α) x).bind κ := by
  rw [pow_succ']
  exact Kernel.comp_apply κ (κ ^ k) x

private lemma kernel_mul_comp_measure {α : Type*} [MeasurableSpace α]
    (κ η : Kernel α α) (μ : Measure α) :
    ((κ * η : Kernel α α) ∘ₘ μ) = κ ∘ₘ (η ∘ₘ μ) :=
  Measure.comp_assoc.symm

private lemma map_smul_eulerMaruyamaUlaKernel_pow {d : ℕ}
    {g : Euc(d) → Euc(d)} (hg : Measurable g) {T h : ℝ} (hT : 0 < T) (hh : 0 ≤ h)
    (k : ℕ) (z : Euc(d)) :
    ((eulerMaruyamaUlaKernel (fun u ↦ √T • g (√T • u)) h ^ k : Kernel (Euc(d)) (Euc(d))) z).map
        (fun y ↦ √T • y) =
      (eulerMaruyamaUlaKernel g (T * h) ^ k : Kernel (Euc(d)) (Euc(d))) (√T • z) := by
  let κT := eulerMaruyamaUlaKernel (fun u ↦ √T • g (√T • u)) h
  let κ := eulerMaruyamaUlaKernel g (T * h)
  have hm : Measurable (fun y : Euc(d) ↦ √T • y) := by fun_prop
  induction k generalizing z with
  | zero =>
    simp [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.map_dirac' hm]
  | succ k ih =>
    rw [kernel_pow_succ_apply, kernel_pow_succ_apply]
    ext s hs
    rw [Measure.map_apply hm hs, Measure.bind_apply (hm hs) κT.aemeasurable,
      Measure.bind_apply hs κ.aemeasurable, ← ih z,
      lintegral_map (κ.measurable_coe hs) hm]
    refine lintegral_congr fun y ↦ ?_
    rw [← Measure.map_apply hm hs, map_smul_eulerMaruyamaUlaKernel hg hT hh y]

private lemma isPreBrownianReal_rescaledCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {B : ℝ → Ω → Euc(d)} (hB : IsStandardBrownianVec B P)
    {t : ℝ} (ht : 0 < t) (i : Fin d) :
    IsPreBrownianReal (fun (u : ℝ≥0) ω ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i) P := by
  let t_nn : ℝ≥0 := ⟨t, ht.le⟩
  have ht_ne : t_nn ≠ 0 := NNReal.coe_ne_zero.mp ht.ne'
  have h := (hB.coord_preBrownian i).smul ht_ne
  have heq : (fun (u : ℝ≥0) ω ↦ (√(t_nn : ℝ))⁻¹ * B ((t_nn * u : ℝ≥0) : ℝ) ω i) =
      fun (u : ℝ≥0) ω ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i := by
    ext u ω
    rw [NNReal.coe_mul]
    rfl
  exact heq ▸ h

private lemma iIndepFun_rescaledWiener {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {B : ℝ → Ω → Euc(d)} (hB : IsStandardBrownianVec B P)
    {t : ℝ} (ht : 0 < t)
    (hcont : ∀ i : Fin d, ∀ ω, Continuous (fun u : ℝ≥0 ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω i)) :
    iIndepFun (fun (i : Fin d) ω ↦
      unitIntervalRestrict
        (fun (u : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (u : ℝ)) ω' i) (hcont i) ω) P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ P).mp hB.coord_indep) fun i ↦ ?_
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro u
  let r_u : ℝ≥0 := ⟨t * (u : ℝ), mul_nonneg ht.le (unitInterval.nonneg u)⟩
  have hcomp : (fun γ : C(unitInterval, ℝ) ↦ γ u) ∘
      (fun ω ↦ unitIntervalRestrict (fun (v : ℝ≥0) ω' ↦ (√t)⁻¹ * B (t * (v : ℝ)) ω' i)
        (hcont i) ω) =
      (fun g : ℝ≥0 → ℝ ↦ (√t)⁻¹ * g r_u) ∘ (fun ω (r : ℝ≥0) ↦ B r ω i) := by
    ext ω
    simp only [Function.comp_apply, unitIntervalRestrict_apply]
    rfl
  rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
  have hg : Measurable (fun g : ℝ≥0 → ℝ ↦ (√t)⁻¹ * g r_u) := by fun_prop
  exact MeasurableSpace.comap_mono hg.comap_le

private lemma solvesOverdampedLangevin_rescaledPath {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hg_lip : LipschitzWith L g)
    (w : ℝ → Euc(d)) (hw0 : w 0 = 0) (hw_cont : Continuous w)
    (x₀ : Euc(d)) {T : ℝ} (hT : 0 < T)
    (W_path : Fin d → C(unitInterval, ℝ))
    (hW : ∀ i (u : unitInterval), W_path i u = (√T)⁻¹ * w (T * (u : ℝ)) i) :
    let c : ℝ := √T
    let g_T : Euc(d) → Euc(d) := fun z ↦ c • g (c • z)
    let Z_path : C(unitInterval, Euc(d)) :=
      ⟨fun u : unitInterval ↦
          c⁻¹ • pathwiseFlow (-g) (fun s ↦ √2 • w s) x₀ (T * (u : ℝ)),
        ((continuous_pathwiseFlow (-g) (hw_cont.const_smul √2) x₀).comp
          (continuous_subtypeVal.const_mul T)).const_smul c⁻¹⟩
    SolvesOverdampedLangevin (-g_T) (√2) (c⁻¹ • x₀) W_path Z_path := by
  intro c g_T Z_path u
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hT
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c ^ 2 = T := Real.sq_sqrt hT.le
  let Y : ℝ → Euc(d) := pathwiseFlow (-g) (fun s ↦ √2 • w s) x₀
  have hflow : Y (T * (u : ℝ)) =
      x₀ + (∫ r in (0 : ℝ)..(T * (u : ℝ)), (-g) (Y r)) +
        ((√2 • w) (T * (u : ℝ)) - (√2 • w) 0) :=
    pathwiseFlow_eq_integral hg_lip.neg (hw_cont.const_smul √2) x₀ (T * (u : ℝ))
  change c⁻¹ • Y (T * (u : ℝ)) = _
  rw [hflow, smul_add, smul_add]
  have hnoise : c⁻¹ • ((√2 • w) (T * (u : ℝ)) - (√2 • w) 0) =
      √2 • (euclideanWienerPath d W_path u - euclideanWienerPath d W_path 0) := by
    ext i
    simp [hW i u, hW i 0, hw0, c]
    ring
  have hdrift : c⁻¹ • (∫ r in (0 : ℝ)..(T * (u : ℝ)), (-g) (Y r)) =
      ∫ s in (0 : ℝ)..(u : ℝ), (-g_T) (Z_path (clampUnitInterval s)) := by
    have hcongr : ∫ s in (0 : ℝ)..(u : ℝ), (-g_T) (Z_path (clampUnitInterval s)) =
        ∫ s in (0 : ℝ)..(u : ℝ), c • (-g (Y (T * s))) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (unitInterval.nonneg u)] at hs
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (unitInterval.le_one u)⟩
      have hclamp : clampUnitInterval s = ⟨s, hs_mem⟩ :=
        Subtype.ext (coe_clampUnitInterval_of_mem hs_mem)
      dsimp only [Pi.neg_apply, g_T, Z_path, ContinuousMap.coe_mk]
      rw [hclamp, smul_inv_smul₀ hc_ne (Y (T * s)), smul_neg]
    rw [hcongr, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left (fun r ↦ -g (Y r)) hT.ne',
      mul_zero, smul_smul]
    congr 1
    rw [← hc_sq, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  rw [hnoise, hdrift]

private lemma integral_pathwiseFlow_eq_wiener {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {T : ℝ} (hT : 0 < T) (x₀ : Euc(d))
    {f : Euc(d) → ℝ} (hf_cont : Continuous f) :
    (∫ a, f (pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x₀ T) ∂(canonicalBrownianMeasure d)) =
      ∫ w, f (√T • overdampedLangevinStep (-(fun z ↦ √T • g (√T • z))) (√2) ((√T)⁻¹ • x₀) w)
        ∂(euclideanWienerMeasure d) := by
  let c : ℝ := √T
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hT
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let g_T : Euc(d) → Euc(d) := fun z ↦ c • g (c • z)
  have hlip_T := lipschitzWith_rescaledDrift hlip hc_pos.le
  have hB := isStandardBrownianVec_canonical d
  let B_scaled : Fin d → ℝ≥0 → canonicalBrownianSpace d → ℝ :=
    fun i u a ↦ c⁻¹ * canonicalBrownianProcess d (T * (u : ℝ)) a i
  have hB_scaled : ∀ i : Fin d, IsPreBrownianReal (B_scaled i) (canonicalBrownianMeasure d) :=
    fun i ↦ isPreBrownianReal_rescaledCoord hB hT i
  have hcont : ∀ i : Fin d, ∀ a, Continuous (fun u : ℝ≥0 ↦ B_scaled i u a) := fun i a ↦
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      ((hB.continuous_path a).comp (continuous_const.mul NNReal.continuous_coe)))
  let W : canonicalBrownianSpace d → (Fin d → C(unitInterval, ℝ)) :=
    fun a i ↦ unitIntervalRestrict (B_scaled i) (hcont i) a
  have hW_coord : ∀ i : Fin d,
      HasLaw (fun a ↦ W a i) (stdWienerMeasure : Measure C(unitInterval, ℝ))
        (canonicalBrownianMeasure d) :=
    fun i ↦ hasLaw_unitIntervalRestrict_stdWienerMeasure (hB_scaled i) (hcont i)
  have hW_indep : iIndepFun (fun i a ↦ W a i) (canonicalBrownianMeasure d) :=
    iIndepFun_rescaledWiener hB hT hcont
  have hW_law : HasLaw W (euclideanWienerMeasure d) (canonicalBrownianMeasure d) :=
    hW_indep.hasLaw_pi hW_coord
  have hdiff_eq : ∀ (a : canonicalBrownianSpace d) (r : ℝ),
      Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
        (canonicalBrownianProcess d r a) = √2 • canonicalBrownianProcess d r a := fun a r ↦ by
    rw [diffSqrt_one]
    ext i
    simp [Matrix.toEuclideanLin]
  have hpath_eq : ∀ a : canonicalBrownianSpace d,
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x₀ T =
        c • overdampedLangevinStep (-g_T) (√2) (c⁻¹ • x₀) (W a) := fun a ↦ by
    simp_rw [hdiff_eq a]
    have hsol := solvesOverdampedLangevin_rescaledPath hlip
      (fun r ↦ canonicalBrownianProcess d r a) (hB.init_zero a) (hB.continuous_path a)
      x₀ hT (W a) (fun i u ↦ unitIntervalRestrict_apply (B_scaled i) (hcont i) a u)
    have heq := eq_overdampedLangevinPath_of_solvesOverdampedLangevin hlip_T.neg hsol
    have heval := DFunLike.congr_fun heq (1 : unitInterval)
    change c⁻¹ • pathwiseFlow (-g) (fun s ↦ √2 • canonicalBrownianProcess d s a) x₀ (T * 1) =
      overdampedLangevinPath (-g_T) (√2) (c⁻¹ • x₀) (W a) 1 at heval
    rw [mul_one, ← overdampedLangevinStep_apply] at heval
    rw [← heval, smul_inv_smul₀ hc_ne]
  simp_rw [hpath_eq]
  have hφ_cont : Continuous (fun w : Fin d → C(unitInterval, ℝ) ↦
      f (c • overdampedLangevinStep (-g_T) (√2) (c⁻¹ • x₀) w)) :=
    hf_cont.comp ((continuous_const_smul c).comp
      ((continuous_overdampedLangevinStep hlip_T.neg (√2)).comp
        (continuous_const.prodMk continuous_id)))
  rw [← hW_law.map_eq, integral_map hW_law.aemeasurable hφ_cont.aestronglyMeasurable]

private lemma discrete_gronwall_lin {a : ℕ → ℝ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (ha0 : a 0 = 0) (hstep : ∀ k, a (k + 1) ≤ (1 + r) * a k + c) :
    ∀ k : ℕ, a k ≤ Real.exp ((k : ℝ) * r) * (k : ℝ) * c := by
  intro k
  induction k with
  | zero => simp [ha0]
  | succ k ih =>
    have hb := (mul_le_mul_of_nonneg_left ih (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r] :
        1 + r ≤ Real.exp r) (by positivity))
    have hc_le := le_mul_of_one_le_left hc
      (Real.one_le_exp (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * r))
    have hexp_mul : Real.exp r * (Real.exp ((k : ℝ) * r) * (k : ℝ) * c) =
        Real.exp (((k + 1 : ℕ) : ℝ) * r) * (k : ℝ) * c := by
      rw [← mul_assoc (Real.exp r), ← mul_assoc (Real.exp r), ← Real.exp_add]
      congr 3; push_cast; ring
    have hlast : Real.exp (((k + 1 : ℕ) : ℝ) * r) * (k : ℝ) * c +
        Real.exp (((k + 1 : ℕ) : ℝ) * r) * c =
        Real.exp (((k + 1 : ℕ) : ℝ) * r) * ((k + 1 : ℕ) : ℝ) * c := by
      push_cast; ring
    linarith [hstep k]

private lemma tendsto_emState_overdampedLangevinStep {d : ℕ}
    {g : Euc(d) → Euc(d)} {K : ℝ≥0} (hlip : LipschitzWith K g)
    (x₀ : Euc(d)) (w : Fin d → C(unitInterval, ℝ)) :
    Tendsto (fun N : ℕ ↦ emState (N + 1) g x₀ w (N + 1))
      atTop (𝓝 (overdampedLangevinStep (-g) (√2) x₀ w)) := by
  let X : C(unitInterval, Euc(d)) := overdampedLangevinPath (-g) (√2) x₀ w
  have hsol : SolvesOverdampedLangevin (-g) (√2) x₀ w X :=
    solvesOverdampedLangevin_overdampedLangevinPath hlip.neg (√2) x₀ w
  have hX_uc : UniformContinuous X := CompactSpace.uniformContinuous_of_continuous X.continuous
  rw [Metric.uniformContinuous_iff] at hX_uc
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (Real.exp (K : ℝ) * (K : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hX_uc η hη_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le N)
  let h : ℝ := 1 / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    dsimp only [h, M]
    rw [div_lt_iff₀ hM_pos]
    have h1 : 1 / δ < (M : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      have : (N : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      linarith
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  let e : ℕ → ℝ := fun k ↦ if k ≤ M then ‖emState M g x₀ w k - X (emGridTime M k)‖ else 0
  have he0 : e 0 = 0 := by
    simp [e, emState_zero, emGridTime_zero, hsol.apply_zero]
  have he_step : ∀ k : ℕ, e (k + 1) ≤ (1 + (K : ℝ) * h) * e k + ((K : ℝ) * h) * η := by
    intro k
    by_cases hk : k + 1 ≤ M
    · have hk_le : k ≤ M := Nat.le_of_succ_le hk
      simp only [e, hk, hk_le, ↓reduceIte]
      let tk : unitInterval := emGridTime M k
      let tk1 : unitInterval := emGridTime M (k + 1)
      have htk_le : (tk : ℝ) ≤ (tk1 : ℝ) := emGridTime_mono (Nat.le_succ k)
      have hdt : (tk1 : ℝ) - (tk : ℝ) = h := by
        dsimp only [tk, tk1, h]
        rw [coe_emGridTime hM1 hk, coe_emGridTime hM1 hk_le]
        push_cast; ring
      have hcont_gX : Continuous (fun s : ℝ ↦ g (X (clampUnitInterval s))) :=
        hlip.continuous.comp (X.continuous.comp continuous_clampUnitInterval)
      have hcont_neg : Continuous (fun s : ℝ ↦ (-g) (X (clampUnitInterval s))) :=
        hlip.neg.continuous.comp (X.continuous.comp continuous_clampUnitInterval)
      have hX_diff : X tk1 - X tk =
          -(∫ s in (tk : ℝ)..(tk1 : ℝ), g (X (clampUnitInterval s))) +
            √2 • (euclideanWienerPath d w tk1 - euclideanWienerPath d w tk) := by
        have h1 := hsol.eq_at tk1
        have h2 := hsol.eq_at tk
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hcont_neg.intervalIntegrable (μ := volume) (0 : ℝ) (tk : ℝ))
          (hcont_neg.intervalIntegrable (μ := volume) (tk : ℝ) (tk1 : ℝ))
        have hneg_int : (∫ s in (tk : ℝ)..(tk1 : ℝ), (-g) (X (clampUnitInterval s))) =
            -(∫ s in (tk : ℝ)..(tk1 : ℝ), g (X (clampUnitInterval s))) :=
          intervalIntegral.integral_neg
        rw [h1, h2, ← hadj, hneg_int]
        simp only [smul_sub]
        abel
      have hEM_diff : emState M g x₀ w (k + 1) - emState M g x₀ w k =
          -(∫ _ in (tk : ℝ)..(tk1 : ℝ), g (emState M g x₀ w k)) +
            √2 • (euclideanWienerPath d w tk1 - euclideanWienerPath d w tk) := by
        rw [emState_succ, ulaStep_def, intervalIntegral.integral_const, hdt]
        change (emState M g x₀ w k - h • g (emState M g x₀ w k) +
          √2 • (euclideanWienerPath d w tk1 - euclideanWienerPath d w tk)) -
          emState M g x₀ w k = _
        abel
      have hsub_eq : emState M g x₀ w (k + 1) - X tk1 =
          (emState M g x₀ w k - X tk) +
            ∫ s in (tk : ℝ)..(tk1 : ℝ),
              (g (X (clampUnitInterval s)) - g (emState M g x₀ w k)) := by
        have hint_sub := intervalIntegral.integral_sub
          (hcont_gX.intervalIntegrable (μ := volume) (tk : ℝ) (tk1 : ℝ))
          (intervalIntegrable_const (c := g (emState M g x₀ w k)))
        rw [hint_sub]
        have hsplit : emState M g x₀ w (k + 1) - X tk1 =
            (emState M g x₀ w k - X tk) +
              ((emState M g x₀ w (k + 1) - emState M g x₀ w k) - (X tk1 - X tk)) := by abel
        rw [hsplit, hEM_diff, hX_diff]
        abel
      rw [hsub_eq]
      have htri := norm_add_le (emState M g x₀ w k - X tk)
        (∫ s in (tk : ℝ)..(tk1 : ℝ), (g (X (clampUnitInterval s)) - g (emState M g x₀ w k)))
      have hint_norm :
          ‖∫ s in (tk : ℝ)..(tk1 : ℝ),
              (g (X (clampUnitInterval s)) - g (emState M g x₀ w k))‖ ≤
            ((K : ℝ) * h) * (‖emState M g x₀ w k - X tk‖ + η) := by
        have hmono :
            (∫ s in (tk : ℝ)..(tk1 : ℝ),
                ‖g (X (clampUnitInterval s)) - g (emState M g x₀ w k)‖) ≤
              ∫ _ in (tk : ℝ)..(tk1 : ℝ),
                ((K : ℝ) * (‖emState M g x₀ w k - X tk‖ + η)) := by
          refine intervalIntegral.integral_mono_on htk_le
            ((hcont_gX.sub continuous_const).norm.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦ ?_
          have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
            ⟨(unitInterval.nonneg tk).trans hs.1, hs.2.trans (unitInterval.le_one tk1)⟩
          have hdist_t : dist (clampUnitInterval s) tk < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, coe_clampUnitInterval_of_mem hs_mem,
              abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2]
          have hX_close : ‖X (clampUnitInterval s) - X tk‖ < η := by
            simpa [dist_eq_norm] using hδ hdist_t
          have hlip_s : ‖g (X (clampUnitInterval s)) - g (emState M g x₀ w k)‖ ≤
              (K : ℝ) * ‖X (clampUnitInterval s) - emState M g x₀ w k‖ := by
            simpa [dist_eq_norm] using hlip.dist_le_mul (X (clampUnitInterval s))
              (emState M g x₀ w k)
          have htri_s : ‖X (clampUnitInterval s) - emState M g x₀ w k‖ ≤
              ‖emState M g x₀ w k - X tk‖ + η := by
            have h1 := norm_add_le (X (clampUnitInterval s) - X tk)
              (X tk - emState M g x₀ w k)
            rw [sub_add_sub_cancel, norm_sub_rev (X tk)] at h1
            linarith
          exact hlip_s.trans (mul_le_mul_of_nonneg_left htri_s K.coe_nonneg)
        calc ‖∫ s in (tk : ℝ)..(tk1 : ℝ),
                (g (X (clampUnitInterval s)) - g (emState M g x₀ w k))‖
            ≤ ∫ s in (tk : ℝ)..(tk1 : ℝ),
                ‖g (X (clampUnitInterval s)) - g (emState M g x₀ w k)‖ :=
              intervalIntegral.norm_integral_le_integral_norm htk_le
          _ ≤ ∫ _ in (tk : ℝ)..(tk1 : ℝ), ((K : ℝ) * (‖emState M g x₀ w k - X tk‖ + η)) := hmono
          _ = ((K : ℝ) * h) * (‖emState M g x₀ w k - X tk‖ + η) := by
              rw [intervalIntegral.integral_const, hdt, smul_eq_mul]; ring
      linarith
    · simp only [e, hk, ↓reduceIte]
      have he_nn : 0 ≤ e k := by
        dsimp only [e]; split_ifs
        · exact norm_nonneg _
        · exact le_rfl
      exact add_nonneg (mul_nonneg (by positivity) he_nn) (by positivity)
  have hgron := discrete_gronwall_lin (hr := by positivity) (hc := by positivity) he0 he_step M
  have heM : e M = ‖emState M g x₀ w M - overdampedLangevinStep (-g) (√2) x₀ w‖ := by
    simp [e, emGridTime_self hM1, overdampedLangevinStep_apply, X]
  rw [heM] at hgron
  have hMh : (M : ℝ) * ((K : ℝ) * h) = (K : ℝ) := by
    dsimp only [h]; field_simp [hM_pos.ne']
  rw [dist_eq_norm]
  calc ‖emState M g x₀ w M - overdampedLangevinStep (-g) (√2) x₀ w‖
      ≤ Real.exp ((M : ℝ) * ((K : ℝ) * h)) * (M : ℝ) * (((K : ℝ) * h) * η) := hgron
    _ = Real.exp (K : ℝ) * (K : ℝ) * η := by
        rw [hMh, ← mul_assoc, mul_assoc (Real.exp (K : ℝ)), hMh]
    _ < (Real.exp (K : ℝ) * (K : ℝ) + 1) * η := by
        nlinarith [hη_pos]
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma measurable_emState_aux {d : ℕ} (N : ℕ)
    {g : Euc(d) → Euc(d)} (hg : Measurable g) (x₀ : Euc(d)) (k : ℕ) :
    Measurable (fun w : Fin d → C(unitInterval, ℝ) ↦ emState N g x₀ w k) := by
  induction k with
  | zero => simp only [emState_zero]; exact measurable_const
  | succ k ih =>
    simp_rw [emState_succ, ulaStep_def]
    exact (ih.sub ((hg.comp ih).const_smul (1 / (N : ℝ)))).add
      (((measurable_euclideanWienerPath d _).sub
        (measurable_euclideanWienerPath d _)).const_smul (√2))

/-- Fine-grid weak convergence of ULA iterates to the overdamped Langevin pathwise flow: for
Lipschitz drift `g`, horizon `0 ≤ T`, starting point `x₀`, and bounded continuous `f`, the
expectation under `(eulerMaruyamaUlaKernel g (T / (N + 1))) ^ (N + 1)` converges to the
expectation of `f` along `pathwiseFlow (-g)` at time `T`. -/
theorem tendsto_integral_eulerMaruyamaUlaKernel_pow {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : Euc(d))
    {f : Euc(d) → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bd : ∀ y, |f y| ≤ M) :
    Tendsto (fun N : ℕ ↦
        ∫ y, f y ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) x₀))
      atTop
      (𝓝 (∫ a, f (pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x₀ T) ∂(canonicalBrownianMeasure d))) := by
  have hprob_bm : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hker : ∀ N : ℕ,
        (eulerMaruyamaUlaKernel g (0 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) x₀ = Measure.dirac x₀ := fun N ↦ by
      rw [zero_div, eulerMaruyamaUlaKernel_zero_eq_id hlip.continuous.measurable,
        ← Kernel.one_def, one_pow, Kernel.one_def, Kernel.id_apply]
    simp_rw [hker, integral_dirac, pathwiseFlow_zero, integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  · let c : ℝ := √T
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hT_pos
    have hc_ne : c ≠ 0 := hc_pos.ne'
    let g_T : Euc(d) → Euc(d) := fun z ↦ c • g (c • z)
    let K_T : ℝ≥0 := ⟨c * c * L, by positivity⟩
    have hlip_T : LipschitzWith K_T g_T := lipschitzWith_rescaledDrift hlip hc_pos.le
    let z₀ : Euc(d) := c⁻¹ • x₀
    have hcz₀ : c • z₀ = x₀ := smul_inv_smul₀ hc_ne x₀
    have hEm_eq : ∀ N : ℕ,
        (∫ y, f y ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) x₀)) =
          ∫ w, f (c • emState (N + 1) g_T z₀ w (N + 1)) ∂(euclideanWienerMeasure d) := fun N ↦ by
      have h1 : T / ((N + 1 : ℕ) : ℝ) = T * (1 / ((N + 1 : ℕ) : ℝ)) := by ring
      rw [h1, ← hcz₀,
        ← map_smul_eulerMaruyamaUlaKernel_pow hlip.continuous.measurable hT_pos (by positivity)
          (N + 1) z₀,
        ← map_emState_euclideanWienerMeasure (Nat.succ_le_succ (Nat.zero_le N))
          hlip_T.continuous.measurable z₀ le_rfl,
        Measure.map_map (by fun_prop) (measurable_emState_aux (N + 1)
          hlip_T.continuous.measurable z₀ (N + 1))]
      have hm_comp : AEMeasurable
          ((fun y : Euc(d) ↦ c • y) ∘ fun w ↦ emState (N + 1) g_T z₀ w (N + 1))
          (euclideanWienerMeasure d) :=
        ((continuous_const_smul c).measurable.comp
          (measurable_emState_aux (N + 1) hlip_T.continuous.measurable z₀ (N + 1))).aemeasurable
      exact integral_map hm_comp hf_cont.aestronglyMeasurable
    simp_rw [hEm_eq]
    rw [integral_pathwiseFlow_eq_wiener hlip hT_pos x₀ hf_cont]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun N ↦ (hf_cont.measurable.comp ((continuous_const_smul c).measurable.comp
        (measurable_emState_aux (N + 1) hlip_T.continuous.measurable z₀
          (N + 1)))).aestronglyMeasurable)
      (integrable_const M)
      (fun N ↦ .of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hf_bd _)
      (.of_forall fun w ↦ ((hf_cont.comp (continuous_const_smul c)).tendsto _).comp
        (tendsto_emState_overdampedLangevinStep hlip_T z₀ w))

/-- Measure-averaged fine-grid weak convergence of ULA iterates to the overdamped Langevin
pathwise flow: for any initial probability measure `μ`, the expectation under
`(eulerMaruyamaUlaKernel g (T / (N + 1))) ^ (N + 1) ∘ₘ μ` converges to the `μ`-averaged
expectation of `f` along `pathwiseFlow (-g)` at time `T`. -/
theorem tendsto_integral_eulerMaruyamaUlaKernel_pow_comp {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {T : ℝ} (hT : 0 ≤ T) {μ : Measure (Euc(d))} [IsProbabilityMeasure μ]
    {f : Euc(d) → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bd : ∀ y, |f y| ≤ M) :
    Tendsto (fun N : ℕ ↦
        ∫ y, f y ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) ∘ₘ μ))
      atTop
      (𝓝 (∫ x₀, ∫ a, f (pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x₀ T) ∂(canonicalBrownianMeasure d) ∂μ)) := by
  have hcomp_eq : ∀ N : ℕ,
      (∫ y, f y ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
        Kernel (Euc(d)) (Euc(d))) ∘ₘ μ)) =
      ∫ x₀, ∫ y, f y ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
        Kernel (Euc(d)) (Euc(d))) x₀) ∂μ := fun N ↦ by
    let κ : Kernel (Euc(d)) (Euc(d)) :=
      eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1)
    have hf_int : Integrable f (κ ∘ₘ μ) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable M
        (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hf_bd y)
    have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
    rw [hcomp] at hf_int ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hf_int
  simp_rw [hcomp_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun N ↦ (hf_cont.measurable.stronglyMeasurable.integral_kernel).aestronglyMeasurable)
    (integrable_const M)
    (fun N ↦ .of_forall fun x₀ ↦ ?_)
    (.of_forall fun x₀ ↦ tendsto_integral_eulerMaruyamaUlaKernel_pow hlip hT x₀ hf_cont hf_bd)
  rw [Real.norm_eq_abs]
  calc |∫ y, f y ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) x₀)|
      ≤ ∫ y, |f y| ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) x₀) := abs_integral_le_integral_abs
    _ ≤ ∫ _y, M ∂((eulerMaruyamaUlaKernel g (T / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) x₀) :=
        integral_mono (Integrable.of_bound hf_cont.aestronglyMeasurable M
          (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hf_bd y)).abs
          (integrable_const M) hf_bd
    _ = M := by simp

end FineGridWeakConvergence

/-! ### 3. Finite-Dimensional Gaussian KL Chain Rule and Durmus--Moulines TV Bound -/

section DurmusMoulinesBound

private lemma eulerMaruyamaUlaKernel_const_pow {d : ℕ} (c : Euc(d)) {h : ℝ} (hh : 0 ≤ h)
    (r : ℕ) (x : Euc(d)) :
    (eulerMaruyamaUlaKernel (fun _ ↦ c) h ^ r : Kernel (Euc(d)) (Euc(d))) x =
      multivariateGaussian (x - ((r : ℝ) * h) • c)
        ((2 * ((r : ℝ) * h)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  induction r with
  | zero =>
    simp [pow_zero, Kernel.one_def, Kernel.id_apply,
      TauCeti.Probability.multivariateGaussian_zero_right]
  | succ r ih =>
    rw [kernel_pow_succ_apply, ih]
    let μr : Measure (Euc(d)) :=
      multivariateGaussian (x - ((r : ℝ) * h) • c)
        ((2 * ((r : ℝ) * h)) • (1 : Matrix (Fin d) (Fin d) ℝ))
    let νh : Measure (Euc(d)) :=
      multivariateGaussian (-(h • c)) ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))
    have hstep : ∀ y : Euc(d),
        eulerMaruyamaUlaKernel (fun _ ↦ c) h y = νh.map (fun z ↦ y + z) := fun y ↦ by
      rw [eulerMaruyamaUlaKernel_eq_multivariateGaussian measurable_const hh y]
      have hpos : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (by positivity)
      have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
        (-(h • c)) hpos y 1
      simp only [one_smul, one_pow] at hmap
      rw [hmap, ← sub_eq_add_neg]
    have hbind_eq_conv : μr.bind (eulerMaruyamaUlaKernel (fun _ ↦ c) h) = μr ∗ νh := by
      ext s hs
      change (μr.bind (eulerMaruyamaUlaKernel (fun _ ↦ c) h)) s =
        ((μr.prod νh).map (fun p : Euc(d) × Euc(d) ↦ p.1 + p.2)) s
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.map_apply continuous_add.measurable hs,
        Measure.prod_apply (continuous_add.measurable hs)]
      refine lintegral_congr fun y ↦ ?_
      rw [hstep y, Measure.map_apply (measurable_const_add y) hs]
      rfl
    rw [hbind_eq_conv,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _
        (Matrix.PosSemidef.one.smul (by positivity))
        (Matrix.PosSemidef.one.smul (by positivity))]
    congr 1
    · push_cast
      rw [add_mul, one_mul, add_smul]
      abel
    · push_cast
      rw [← add_smul]
      congr 1
      ring

private lemma integral_norm_sub_sq_multivariateGaussian {d : ℕ}
    (x v : Euc(d)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ y, ‖y - x‖ ^ 2 ∂(multivariateGaussian (x - v)
        ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ‖v‖ ^ 2 + 2 * (d : ℝ) * s := by
  have hlaw : multivariateGaussian (x - v) ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (ulaGaussianNoise d s).map (fun z ↦ x - v + z) := by
    have h2 : multivariateGaussian (x - v) ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (multivariateGaussian 0 ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
          (fun z ↦ (x - v) + z) := by
      have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc(d))
        (Matrix.PosSemidef.one.smul (by positivity) :
          ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (x - v) 1
      simpa using hm.symm
    have h0 : ulaGaussianNoise d s =
        multivariateGaussian 0 ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have h' := eulerMaruyamaUlaKernel_eq_multivariateGaussian (d := d)
        (g := fun _ ↦ (0 : Euc(d))) measurable_const hs 0
      rw [eulerMaruyamaUlaKernel_apply measurable_const s 0] at h'
      simp only [ulaStep_def, smul_zero, sub_zero, zero_add, Measure.map_id'] at h'
      exact h'
    rw [h0, ← h2]
  rw [hlaw, integral_map (by fun_prop) (by fun_prop)]
  have hexpand : ∀ z : Euc(d),
      ‖x - v + z - x‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, v⟫_ℝ + ‖v‖ ^ 2 := fun z ↦ by
    have hsub : x - v + z - x = z - v := by abel
    rw [hsub, norm_sub_sq_real]
  simp_rw [hexpand]
  obtain ⟨h1, h2, _, _, hsq, _⟩ := ulaGaussianNoise_moments (d := d) hs
  have hinner_int : Integrable (fun z : Euc(d) ↦ ⟪z, v⟫_ℝ) (ulaGaussianNoise d s) := by
    refine (h1.const_mul ‖v‖).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm z v).trans (by rw [mul_comm])
  have hinner_zero : ∫ z : Euc(d), ⟪z, v⟫_ℝ ∂(ulaGaussianNoise d s) = 0 := by
    have hsym : (ulaGaussianNoise d s).map (fun z : Euc(d) ↦ -z) = ulaGaussianNoise d s := by
      have h0 : ulaGaussianNoise d s =
          multivariateGaussian 0 ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        have h' := eulerMaruyamaUlaKernel_eq_multivariateGaussian (d := d)
          (g := fun _ ↦ (0 : Euc(d))) measurable_const hs 0
        rw [eulerMaruyamaUlaKernel_apply measurable_const s 0] at h'
        simp only [ulaStep_def, smul_zero, sub_zero, zero_add, Measure.map_id'] at h'
        exact h'
      rw [h0]
      have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc(d))
        (Matrix.PosSemidef.one.smul (by positivity) :
          ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) (0 : Euc(d)) (-1)
      simpa using hm
    have heq : (∫ z : Euc(d), ⟪z, v⟫_ℝ ∂(ulaGaussianNoise d s)) =
        -(∫ z : Euc(d), ⟪z, v⟫_ℝ ∂(ulaGaussianNoise d s)) := by
      conv_lhs => rw [← hsym]
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp [inner_neg_left, integral_neg]
    linarith
  have hsub_int : Integrable (fun z : Euc(d) ↦ ‖z‖ ^ 2 - 2 * ⟪z, v⟫_ℝ) (ulaGaussianNoise d s) :=
    h2.sub (hinner_int.const_mul 2)
  rw [integral_add hsub_int (integrable_const _), integral_sub h2 (hinner_int.const_mul 2),
    integral_const_mul, hinner_zero, mul_zero, sub_zero, hsq, integral_const, probReal_univ,
    one_smul]
  ring

private lemma klDiv_ula_const_step_le {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {h : ℝ} (hh : 0 < h) (x y : Euc(d)) :
    InformationTheory.klDiv (eulerMaruyamaUlaKernel (fun _ ↦ g x) h y)
        (eulerMaruyamaUlaKernel g h y) ≤
      ENNReal.ofReal (((L : ℝ) ^ 2 * h / 4) * ‖y - x‖ ^ 2) := by
  rw [eulerMaruyamaUlaKernel_eq_multivariateGaussian measurable_const hh.le y,
    eulerMaruyamaUlaKernel_eq_multivariateGaussian hlip.continuous.measurable hh.le y]
  have hS : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  rw [InformationTheory.klDiv_multivariateGaussian_same_cov _ _ hS]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (2 * h)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        mul_inv_cancel₀ (show (2 * h : ℝ) ≠ 0 by positivity), one_smul])
  have hdiff : (y - h • g y) - (y - h • g x) = h • (g x - g y) := by
    rw [smul_sub]; abel
  have hlin : (((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin
      ((y - h • g y) - (y - h • g x)) = (2 * h)⁻¹ • (h • (g x - g y)) := by
    rw [hinv, hdiff]
    ext i
    simp [Matrix.toEuclideanLin]
    ring
  rw [hlin, hdiff, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hlip_sq : ‖g x - g y‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖y - x‖ ^ 2 := by
    have h1 : ‖g x - g y‖ ≤ (L : ℝ) * ‖y - x‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hlip.dist_le_mul x y
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [mul_pow] using h2
  have hcoeff : 2⁻¹ * ((2 * h)⁻¹ * (h * (h * ‖g x - g y‖ ^ 2))) =
      (h / 4) * ‖g x - g y‖ ^ 2 := by
    field_simp [hh.ne']
    ring
  rw [hcoeff]
  have := mul_le_mul_of_nonneg_left hlip_sq (show 0 ≤ h / 4 by positivity)
  linarith

private lemma sum_range_nat_le (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1), (r : ℝ)) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    nlinarith

private lemma sum_range_nat_sq_le (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1), (r : ℝ) ^ 2) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 / 3 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have hdiff : ((N : ℝ) + 1 + 1) ^ 3 / 3 - (((N : ℝ) + 1) ^ 3 / 3 + ((N : ℝ) + 1) ^ 2) =
        (N : ℝ) + 4 / 3 := by ring
    have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith

private lemma klDiv_eulerMaruyamaUlaKernel_one_macro_step {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {τ : ℝ} (hτ : 0 < τ) (N : ℕ) (x : Euc(d)) :
    InformationTheory.klDiv (eulerMaruyamaUlaKernel g τ x)
        ((eulerMaruyamaUlaKernel g (τ / ((N + 1 : ℕ) : ℝ)) ^ (N + 1) :
          Kernel (Euc(d)) (Euc(d))) x) ≤
      ENNReal.ofReal ((L : ℝ) ^ 2 / 4 * (τ ^ 3 / 3 * ‖g x‖ ^ 2 + (d : ℝ) * τ ^ 2)) := by
  let h : ℝ := τ / ((N + 1 : ℕ) : ℝ)
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hh : 0 < h := div_pos hτ hN1
  have hconst_eq : (eulerMaruyamaUlaKernel (fun _ ↦ g x) h ^ (N + 1) :
      Kernel (Euc(d)) (Euc(d))) x = eulerMaruyamaUlaKernel g τ x := by
    rw [eulerMaruyamaUlaKernel_const_pow (g x) hh.le (N + 1) x,
      eulerMaruyamaUlaKernel_eq_multivariateGaussian hlip.continuous.measurable hτ.le x]
    have hmul : ((N + 1 : ℕ) : ℝ) * h = τ := mul_div_cancel₀ τ hN1.ne'
    rw [hmul]
  rw [← hconst_eq]
  have hrec : ∀ r : ℕ,
      InformationTheory.klDiv
          ((eulerMaruyamaUlaKernel (fun _ ↦ g x) h ^ r : Kernel (Euc(d)) (Euc(d))) x)
          ((eulerMaruyamaUlaKernel g h ^ r : Kernel (Euc(d)) (Euc(d))) x) ≤
        ENNReal.ofReal (((L : ℝ) ^ 2 * h / 4) *
          ∑ j ∈ Finset.range r, (((j : ℝ) * h) ^ 2 * ‖g x‖ ^ 2 + 2 * (d : ℝ) * ((j : ℝ) * h))) := by
    intro r
    induction r with
    | zero =>
      simp [pow_zero, Kernel.one_def, Kernel.id_apply]
    | succ r ih =>
      rw [kernel_pow_succ_apply, kernel_pow_succ_apply]
      have hchain := InformationTheory.klDiv_comp_le_klDiv_add_lintegral
        (μ := (eulerMaruyamaUlaKernel (fun _ ↦ g x) h ^ r : Kernel (Euc(d)) (Euc(d))) x)
        (ν := (eulerMaruyamaUlaKernel g h ^ r : Kernel (Euc(d)) (Euc(d))) x)
        (κ := eulerMaruyamaUlaKernel (fun _ ↦ g x) h)
        (η := eulerMaruyamaUlaKernel g h)
      have hlint_le :
          (∫⁻ y, InformationTheory.klDiv (eulerMaruyamaUlaKernel (fun _ ↦ g x) h y)
              (eulerMaruyamaUlaKernel g h y)
            ∂((eulerMaruyamaUlaKernel (fun _ ↦ g x) h ^ r : Kernel (Euc(d)) (Euc(d))) x)) ≤
            ENNReal.ofReal (((L : ℝ) ^ 2 * h / 4) *
              (((r : ℝ) * h) ^ 2 * ‖g x‖ ^ 2 + 2 * (d : ℝ) * ((r : ℝ) * h))) := by
        calc (∫⁻ y, InformationTheory.klDiv (eulerMaruyamaUlaKernel (fun _ ↦ g x) h y)
                (eulerMaruyamaUlaKernel g h y)
              ∂((eulerMaruyamaUlaKernel (fun _ ↦ g x) h ^ r : Kernel (Euc(d)) (Euc(d))) x))
            ≤ ∫⁻ y, ENNReal.ofReal (((L : ℝ) ^ 2 * h / 4) * ‖y - x‖ ^ 2)
                ∂((eulerMaruyamaUlaKernel (fun _ ↦ g x) h ^ r : Kernel (Euc(d)) (Euc(d))) x) :=
              lintegral_mono fun y ↦ klDiv_ula_const_step_le hlip hh x y
          _ = ENNReal.ofReal (∫ y, ((L : ℝ) ^ 2 * h / 4) * ‖y - x‖ ^ 2
                ∂((eulerMaruyamaUlaKernel (fun _ ↦ g x) h ^ r : Kernel (Euc(d)) (Euc(d))) x)) := by
              rw [eulerMaruyamaUlaKernel_const_pow (g x) hh.le r x]
              have hint_norm : Integrable (fun y : Euc(d) ↦ ‖y - x‖ ^ 2)
                  (multivariateGaussian (x - ((r : ℝ) * h) • g x)
                    ((2 * ((r : ℝ) * h)) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
                have hlaw : multivariateGaussian (x - ((r : ℝ) * h) • g x)
                    ((2 * ((r : ℝ) * h)) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
                    (ulaGaussianNoise d ((r : ℝ) * h)).map
                      (fun z ↦ x - ((r : ℝ) * h) • g x + z) := by
                  have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : Euc(d))
                    (Matrix.PosSemidef.one.smul (by positivity) :
                      ((2 * ((r : ℝ) * h)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
                    (x - ((r : ℝ) * h) • g x) 1
                  have h0 : ulaGaussianNoise d ((r : ℝ) * h) =
                      multivariateGaussian 0
                        ((2 * ((r : ℝ) * h)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
                    have h' := eulerMaruyamaUlaKernel_eq_multivariateGaussian (d := d)
                      (g := fun _ ↦ (0 : Euc(d))) measurable_const (τ := (r : ℝ) * h)
                      (by positivity) 0
                    rw [eulerMaruyamaUlaKernel_apply measurable_const ((r : ℝ) * h) 0] at h'
                    simp only [ulaStep_def, smul_zero, sub_zero, zero_add, Measure.map_id'] at h'
                    exact h'
                  rw [h0]
                  simpa using hm.symm
                rw [hlaw, integrable_map_measure (by fun_prop) (by fun_prop)]
                obtain ⟨_, h2, _, _, _, _⟩ := ulaGaussianNoise_moments (d := d)
                  (show 0 ≤ (r : ℝ) * h by positivity)
                refine ((h2.const_mul 2).add
                  (integrable_const (2 * ‖((r : ℝ) * h) • g x‖ ^ 2))).mono' (by fun_prop)
                  (.of_forall fun z ↦ ?_)
                simp only [Function.comp_apply, Pi.add_apply]
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have hsub : x - ((r : ℝ) * h) • g x + z - x = z + (-(((r : ℝ) * h) • g x)) := by
                  abel
                rw [hsub]
                have hle := pow_le_pow_left₀ (norm_nonneg _)
                  (norm_add_le z (-(((r : ℝ) * h) • g x))) 2
                rw [norm_neg] at hle
                nlinarith [sq_nonneg (‖z‖ - ‖((r : ℝ) * h) • g x‖)]
              exact (ofReal_integral_eq_lintegral_ofReal (hint_norm.const_mul _)
                (.of_forall fun _ ↦ by positivity)).symm
          _ = ENNReal.ofReal (((L : ℝ) ^ 2 * h / 4) *
                (((r : ℝ) * h) ^ 2 * ‖g x‖ ^ 2 + 2 * (d : ℝ) * ((r : ℝ) * h))) := by
              rw [eulerMaruyamaUlaKernel_const_pow (g x) hh.le r x, integral_const_mul,
                integral_norm_sub_sq_multivariateGaussian x (((r : ℝ) * h) • g x) (by positivity),
                norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hsum_nn : 0 ≤ ((L : ℝ) ^ 2 * h / 4) *
          ∑ j ∈ Finset.range r, (((j : ℝ) * h) ^ 2 * ‖g x‖ ^ 2 + 2 * (d : ℝ) * ((j : ℝ) * h)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hterm_nn : 0 ≤ ((L : ℝ) ^ 2 * h / 4) *
          (((r : ℝ) * h) ^ 2 * ‖g x‖ ^ 2 + 2 * (d : ℝ) * ((r : ℝ) * h)) := by positivity
      calc InformationTheory.klDiv _ _
          ≤ _ + _ := hchain
        _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := add_le_add ih hlint_le
        _ = ENNReal.ofReal _ := by
            rw [← ENNReal.ofReal_add hsum_nn hterm_nn, Finset.sum_range_succ]
            congr 1
            ring
  refine (hrec (N + 1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum_split :
      (∑ j ∈ Finset.range (N + 1),
          (((j : ℝ) * h) ^ 2 * ‖g x‖ ^ 2 + 2 * (d : ℝ) * ((j : ℝ) * h))) =
        (∑ j ∈ Finset.range (N + 1), (j : ℝ) ^ 2) * (h ^ 2 * ‖g x‖ ^ 2) +
          (∑ j ∈ Finset.range (N + 1), (j : ℝ)) * (2 * (d : ℝ) * h) := by
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_split]
  have h1 := mul_le_mul_of_nonneg_right (sum_range_nat_sq_le N)
    (show 0 ≤ h ^ 2 * ‖g x‖ ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (sum_range_nat_le N)
    (show 0 ≤ 2 * (d : ℝ) * h by positivity)
  have h3 : ((L : ℝ) ^ 2 * h / 4) *
      (((∑ j ∈ Finset.range (N + 1), (j : ℝ) ^ 2) * (h ^ 2 * ‖g x‖ ^ 2)) +
        ((∑ j ∈ Finset.range (N + 1), (j : ℝ)) * (2 * (d : ℝ) * h))) ≤
      ((L : ℝ) ^ 2 * h / 4) *
        ((((N + 1 : ℕ) : ℝ) ^ 3 / 3) * (h ^ 2 * ‖g x‖ ^ 2) +
          (((N + 1 : ℕ) : ℝ) ^ 2 / 2) * (2 * (d : ℝ) * h)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  refine h3.trans_eq ?_
  dsimp only [h]
  field_simp [hN1.ne']

/-- Non-asymptotic Kullback--Leibler divergence bound between `m` coarse ULA steps of size `τ`
and `m * (N + 1)` fine ULA steps of size `τ / (N + 1)`, uniform in `N`. -/
theorem klDiv_eulerMaruyamaUlaKernel_pow_le {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {τ : ℝ} (hτ : 0 < τ) {μ : Measure (Euc(d))} [IsProbabilityMeasure μ]
    (m N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ j < m,
      Integrable (fun y ↦ ‖g y‖ ^ 2)
        ((eulerMaruyamaUlaKernel g τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) ∧
      ∫ y, ‖g y‖ ^ 2
        ∂((eulerMaruyamaUlaKernel g τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) ≤ A) :
    InformationTheory.klDiv
        ((eulerMaruyamaUlaKernel g τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ)
        ((eulerMaruyamaUlaKernel g (τ / ((N + 1 : ℕ) : ℝ)) ^ (m * (N + 1)) :
            Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) ≤
      ENNReal.ofReal
        ((L : ℝ) ^ 2 / 4 * (m : ℝ) * (τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2)) := by
  let h : ℝ := τ / ((N + 1 : ℕ) : ℝ)
  induction m with
  | zero =>
    simp [pow_zero, Kernel.one_def]
  | succ m ih =>
    have ih' := ih fun j hj ↦ hbound j (Nat.lt_succ_of_lt hj)
    obtain ⟨hm_int, hm_le⟩ := hbound m (Nat.lt_succ_self m)
    let μm : Measure (Euc(d)) :=
      (eulerMaruyamaUlaKernel g τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ
    let νm : Measure (Euc(d)) :=
      (eulerMaruyamaUlaKernel g h ^ (m * (N + 1)) : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ
    have hstep_μ :
        ((eulerMaruyamaUlaKernel g τ ^ (m + 1) : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) =
          (eulerMaruyamaUlaKernel g τ) ∘ₘ μm := by
      rw [pow_succ', kernel_mul_comp_measure]
    have hstep_ν :
        ((eulerMaruyamaUlaKernel g h ^ ((m + 1) * (N + 1)) : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) =
          (eulerMaruyamaUlaKernel g h ^ (N + 1) : Kernel (Euc(d)) (Euc(d))) ∘ₘ νm := by
      rw [Nat.add_mul, one_mul, add_comm, pow_add, kernel_mul_comp_measure]
    rw [hstep_μ, hstep_ν]
    have hchain := InformationTheory.klDiv_comp_le_klDiv_add_lintegral
      (μ := μm) (ν := νm)
      (κ := eulerMaruyamaUlaKernel g τ)
      (η := (eulerMaruyamaUlaKernel g h ^ (N + 1) : Kernel (Euc(d)) (Euc(d))))
    have hlint_le :
        (∫⁻ x, InformationTheory.klDiv (eulerMaruyamaUlaKernel g τ x)
            ((eulerMaruyamaUlaKernel g h ^ (N + 1) : Kernel (Euc(d)) (Euc(d))) x) ∂μm) ≤
          ENNReal.ofReal ((L : ℝ) ^ 2 / 4 * (τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2)) := by
      calc (∫⁻ x, InformationTheory.klDiv (eulerMaruyamaUlaKernel g τ x)
              ((eulerMaruyamaUlaKernel g h ^ (N + 1) : Kernel (Euc(d)) (Euc(d))) x) ∂μm)
          ≤ ∫⁻ x, ENNReal.ofReal
              ((L : ℝ) ^ 2 / 4 * (τ ^ 3 / 3 * ‖g x‖ ^ 2 + (d : ℝ) * τ ^ 2)) ∂μm :=
            lintegral_mono fun x ↦ klDiv_eulerMaruyamaUlaKernel_one_macro_step hlip hτ N x
        _ = ENNReal.ofReal (∫ x,
              ((L : ℝ) ^ 2 / 4 * (τ ^ 3 / 3 * ‖g x‖ ^ 2 + (d : ℝ) * τ ^ 2)) ∂μm) := by
            have hint : Integrable (fun x ↦
                (L : ℝ) ^ 2 / 4 * (τ ^ 3 / 3 * ‖g x‖ ^ 2 + (d : ℝ) * τ ^ 2)) μm :=
              ((hm_int.const_mul _).add (integrable_const _)).const_mul _
            exact (ofReal_integral_eq_lintegral_ofReal hint
              (.of_forall fun _ ↦ by positivity)).symm
        _ ≤ ENNReal.ofReal ((L : ℝ) ^ 2 / 4 * (τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul,
              integral_add (hm_int.const_mul _) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
            have := mul_le_mul_of_nonneg_left hm_le (show 0 ≤ τ ^ 3 / 3 by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hnn1 : 0 ≤ (L : ℝ) ^ 2 / 4 * (m : ℝ) * (τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2) := by positivity
    have hnn2 : 0 ≤ (L : ℝ) ^ 2 / 4 * (τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2) := by positivity
    calc InformationTheory.klDiv _ _
        ≤ _ + _ := hchain
      _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ := add_le_add ih' hlint_le
      _ = ENNReal.ofReal _ := by
          rw [← ENNReal.ofReal_add hnn1 hnn2]
          congr 1
          push_cast
          ring

/-- **Durmus--Moulines finite-horizon total-variation discretization bound**: for `L`-Lipschitz
drift `g`, step size `0 < τ`, initial probability measure `μ`, and `m` steps whose ULA iterates
have uniformly bounded second gradient moment `≤ A`, the total-variation distance between
`m` steps of `eulerMaruyamaUlaKernel g τ` and the continuous-time overdamped Langevin flow at
time `m * τ` is bounded by `(L / √2) * √m * √(τ^3 / 3 * A + d * τ^2)`. -/
theorem tvDist_eulerMaruyamaUlaKernel_pow_langevinFlow_le {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {τ : ℝ} (hτ : 0 < τ) {μ : Measure (Euc(d))} [IsProbabilityMeasure μ]
    (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ j < m,
      Integrable (fun y ↦ ‖g y‖ ^ 2)
        ((eulerMaruyamaUlaKernel g τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) ∧
      ∫ y, ‖g y‖ ^ 2
        ∂((eulerMaruyamaUlaKernel g τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) ≤ A) :
    tvDist ((eulerMaruyamaUlaKernel g τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ)
      (μ.bind fun x₀ ↦ (canonicalBrownianMeasure d).map fun a ↦
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x₀ ((m : ℝ) * τ)) ≤
    ((L : ℝ) / √2) * √(m : ℝ) * √(τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2) := by
  have hprob_bm : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [pow_zero, Kernel.one_def, Measure.id_comp, Nat.cast_zero, zero_mul,
      pathwiseFlow_zero, Measure.map_const, measure_univ, one_smul, Measure.bind_dirac,
      tvDist_self, Real.sqrt_zero, mul_zero, zero_mul, le_refl]
  · let T : ℝ := (m : ℝ) * τ
    have hT : 0 ≤ T := by positivity
    let flow : Euc(d) × canonicalBrownianSpace d → Euc(d) := fun p ↦
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r p.2)) p.1 T
    have hflow_meas : Measurable flow :=
      (isStandardBrownianVec_canonical d).measurable_uncurry_pathwiseFlow hlip.neg
        (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) hT
    let K_map : Euc(d) → Measure (Euc(d)) :=
      fun x₀ ↦ (canonicalBrownianMeasure d).map fun a ↦ flow (x₀, a)
    have hK_meas : Measurable K_map := by
      let κ₀ : Kernel (Euc(d)) (Euc(d) × canonicalBrownianSpace d) :=
        Kernel.id ×ₖ Kernel.const (Euc(d)) (canonicalBrownianMeasure d)
      have heq : K_map = ⇑(κ₀.map flow) := by
        funext x₀
        rw [Kernel.map_apply _ hflow_meas, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
          Measure.dirac_prod]
        exact (Measure.map_map hflow_meas (measurable_const.prodMk measurable_id)).symm
      rw [heq]
      exact (κ₀.map flow).measurable
    have hK_prob : ∀ x₀, IsProbabilityMeasure (K_map x₀) := fun x₀ ↦ by
      constructor
      dsimp only [K_map]
      have hm_x₀ : Measurable (fun a ↦ flow (x₀, a)) :=
        hflow_meas.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hm_x₀ .univ, Set.preimage_univ, measure_univ]
    let ν : Measure (Euc(d)) := μ.bind K_map
    have hν_prob : IsProbabilityMeasure ν := by
      constructor
      rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
      simp [fun x₀ ↦ (hK_prob x₀).measure_univ]
    let C : ℝ := ((L : ℝ) / √2) * √(m : ℝ) * √(τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2)
    have hC : 0 ≤ C := by positivity
    let νs : ℕ → Measure (Euc(d)) := fun N ↦
      (eulerMaruyamaUlaKernel g (τ / ((N + 1 : ℕ) : ℝ)) ^ (m * (N + 1)) :
        Kernel (Euc(d)) (Euc(d))) ∘ₘ μ
    refine tvDist_le_of_tendsto_integral_continuous (νs := νs) hC ?_ ?_
    · intro f hf_cont hf_bd
      have hν_int : Integrable f ν :=
        Integrable.of_bound hf_cont.aestronglyMeasurable 1
          (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hf_bd y)
      have htarget : ∫ y, f y ∂ν =
          ∫ x₀, ∫ a, f (flow (x₀, a)) ∂(canonicalBrownianMeasure d) ∂μ := by
        rw [Measure.integral_bind hK_meas.aemeasurable hν_int]
        refine integral_congr_ae (.of_forall fun x₀ ↦ ?_)
        exact integral_map
          (hflow_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
          hf_cont.aestronglyMeasurable
      rw [htarget]
      have hsub : Tendsto (fun N : ℕ ↦ m * (N + 1) - 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨b, fun N hN ↦ ?_⟩
        have h1 : 1 * (N + 1) ≤ m * (N + 1) := Nat.mul_le_mul_right _ hm_pos
        omega
      have htend_base :=
        (tendsto_integral_eulerMaruyamaUlaKernel_pow_comp hlip hT (μ := μ) hf_cont hf_bd).comp hsub
      refine htend_base.congr fun N ↦ ?_
      have hpos_prod : 1 ≤ m * (N + 1) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm_pos.ne' (Nat.succ_ne_zero N))
      have hidx : (m * (N + 1) - 1) + 1 = m * (N + 1) := Nat.sub_add_cancel hpos_prod
      have hstep_eq : T / (((m * (N + 1) - 1) + 1 : ℕ) : ℝ) = τ / ((N + 1 : ℕ) : ℝ) := by
        rw [hidx]
        dsimp only [T]
        push_cast
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hN_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hm_ne, hN_ne]
      dsimp only [Function.comp_apply, νs]
      rw [hstep_eq, hidx]
    · intro N
      have hkl := klDiv_eulerMaruyamaUlaKernel_pow_le hlip hτ m N hA hbound
      have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv
        (μ := (eulerMaruyamaUlaKernel g τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ)
        (ν := νs N)
      have hC_sq : C ^ 2 =
          2 * ((L : ℝ) ^ 2 / 4 * (m : ℝ) * (τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2)) := by
        dsimp only [C]
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (by positivity)]
        ring
      have hetv_le :
          ENNReal.ofReal (tvDist ((eulerMaruyamaUlaKernel g τ ^ m :
            Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) (νs N) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := by
        rw [ENNReal.ofReal_pow tvDist_nonneg, ofReal_tvDist]
        calc etvDist _ _ ^ 2
            ≤ 2 * InformationTheory.klDiv _ _ := hpin
          _ ≤ 2 * ENNReal.ofReal ((L : ℝ) ^ 2 / 4 * (m : ℝ) *
                (τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2)) :=
              mul_le_mul_of_nonneg_left hkl zero_le
          _ = ENNReal.ofReal (C ^ 2) := by
              rw [hC_sq, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      have hsq_le :
          tvDist ((eulerMaruyamaUlaKernel g τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) (νs N) ^ 2 ≤
            C ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hetv_le
      nlinarith [tvDist_nonneg (μ := (eulerMaruyamaUlaKernel g τ ^ m :
        Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) (ν := νs N)]

end DurmusMoulinesBound

end PaperLib.ProbabilityTheory
