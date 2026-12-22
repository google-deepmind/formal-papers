module

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.Probability.MarkovProcess.LangevinDiscretization
import PaperLib.Probability.MarkovProcess.LangevinGibbsInvariance
import PaperLib.Probability.MarkovProcess.LangevinLyapunovDrift
import PaperLib.Probability.MarkovProcess.LangevinMinorization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Overdamped Langevin Semigroup, ULA Kernel, and Ergodic / Discretization Theorems

This module defines the discrete-time unadjusted Langevin algorithm (ULA) Markov kernel
`ProbabilityTheory.ulaKernel` and the continuous-time overdamped Langevin transition semigroup
`ProbabilityTheory.langevinSemigroup` on `EuclideanSpace ℝ (Fin d)` associated with the SDE
$\mathrm{d}X_t = -g(X_t)\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W_t$, establishes their Markov kernel
and semigroup properties, and proves under standard Lean axioms the classical Roberts–Tweedie /
Meyn–Tweedie / Down–Meyn–Tweedie exponential ergodicity theorems and the Durmus–Moulines
finite-time total-variation discretization bound:

1. **Unadjusted Langevin kernel (`ProbabilityTheory.ulaKernel`)**: Gaussian transition kernel
   $R_\tau(x, \cdot) = \mathcal{N}(x - \tau g(x), 2 \max(\tau, 0) I_d)$ when $g$ is measurable
   (and $\mathcal{N}(x, 2 \max(\tau, 0) I_d)$ otherwise), unconditionally Markov for every step
   size $\tau \in \mathbb{R}$, reducing to `Kernel.id` at $\tau = 0$, and coinciding with the
   pushforward of the standard multivariate Gaussian under
   $z \mapsto x - \tau g(x) + \sqrt{2\tau} z$.
2. **Overdamped Langevin semigroup (`ProbabilityTheory.langevinSemigroup`)**: continuous-time
   Markov transition family $P_s(x, \cdot) = \mathrm{Law}(\Phi_s(-g, \sqrt{2} W, x))$ built
   from `ProbabilityTheory.pathwiseFlow` and `ProbabilityTheory.canonicalBrownianProcess`, verified
   to satisfy `ProbabilityTheory.IsMarkovSemigroup` for every globally Lipschitz drift $g$ under
   standard Lean axioms.
3. **Ergodic and discretization theorems (under standard Lean axioms)**:
   * `ProbabilityTheory.robertsTweedie_langevin_quad_ergodic`: $V(x) = \|x - x^*\|^2 + 1$
     exponential ergodicity under quadratic coercivity $\langle g(x), x - x^* \rangle \ge
     \rho \|x - x^*\|^2$ outside a ball (Roberts–Tweedie 1996; Meyn–Tweedie 1993), proved by
     combining `langevinFlow_quad_lyapunov_drift`, uniform small-set minorization from
     `exists_minorization_ulaKernel_pow_of_withDensity`, Gibbs invariance from
     `invariant_langevinFlow_gibbsMeasure_of_linear_coercive`, and
     `existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization`.
   * `ProbabilityTheory.robertsTweedie_langevin_exp_ergodic`: exponential Lyapunov ergodicity in
     $V(x) = \exp(\alpha \sqrt{1 + \|x - x^*\|^2})$ ($\alpha \le c / 2$) under linear coercivity
     $\langle g(x), x - x^* \rangle \ge c \|x - x^*\|$ outside a ball (Roberts–Tweedie 1996;
     Down–Meyn–Tweedie 1995), proved via `langevinFlow_exp_lyapunov_drift` and the same Harris
     ergodicity and Gibbs invariance pipeline.
   * `ProbabilityTheory.durmusMoulines_ula_langevin_tvDist`: finite-horizon total-variation
     discretization bound between $m$ steps of `ulaKernel g τ` and `langevinSemigroup g (m * τ)`
     (Durmus–Moulines 2017), proved via `tvDist_eulerMaruyamaUlaKernel_pow_langevinFlow_le`.
4. **Total-variation corollaries** and **base-case and sharpness theorems** under standard Lean
   axioms (`d = 0` Langevin ergodicity, constant-drift $L = 0$ exactness, non-existence of
   invariant probability measures for zero drift on $\mathbb{R}^1$, and non-integrability of
   $\exp(2\sqrt{1 + \|x\|^2})$ against $\exp(-\sqrt{1 + \|x\|^2})$ when $\alpha > c$).

## Main declarations

* `ProbabilityTheory.ulaKernel`, `ProbabilityTheory.isMarkovKernel_ulaKernel`,
  `ProbabilityTheory.ulaKernel_zero`, `ProbabilityTheory.ulaKernel_apply_of_measurable`,
  `ProbabilityTheory.ulaKernel_eq_map_stdGaussian`.
* `ProbabilityTheory.langevinSemigroup`, `ProbabilityTheory.isMarkovKernel_langevinSemigroup`,
  `ProbabilityTheory.langevinSemigroup_zero`,
  `ProbabilityTheory.isMarkovSemigroup_langevinSemigroup`,
  `ProbabilityTheory.langevinSemigroup_eq_integral`.
* `ProbabilityTheory.robertsTweedie_langevin_quad_ergodic`,
  `ProbabilityTheory.robertsTweedie_langevin_exp_ergodic`,
  `ProbabilityTheory.durmusMoulines_ula_langevin_tvDist`.
* `ProbabilityTheory.tvDist_langevinSemigroup_le_of_quad_ergodic`,
  `ProbabilityTheory.tvDist_langevinSemigroup_comp_le_of_quad_ergodic`,
  `ProbabilityTheory.tvDist_langevinSemigroup_le_of_exp_ergodic`,
  `ProbabilityTheory.tvDist_langevinSemigroup_comp_le_of_exp_ergodic`.
* `ProbabilityTheory.langevinSemigroup_fin_zero_ergodic`,
  `ProbabilityTheory.durmusMoulines_ula_langevin_tvDist_const_drift`,
  `ProbabilityTheory.not_invariant_langevinSemigroup_zero_drift`,
  `ProbabilityTheory.not_integrable_exp_two_norm_lebesgueDensityMeasure_sqrt`.

## References

* Andreas Habring, Alexander Falk, Martin Zach, Thomas Pock, *Diffusion at Absolute Zero:
  Langevin Sampling using Successive Moreau Envelopes*, arXiv:2503.22258 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology WithLp
open scoped ENNReal MatrixOrder NNReal Real RealInnerProductSpace

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. ULA Markov Kernel and Overdamped Langevin Semigroup -/

section Kernels

variable {d : ℕ}

/-- **Unadjusted Langevin Algorithm (ULA) Markov kernel** on `EuclideanSpace ℝ (Fin d)` with
vector field `g` and step size `τ`: maps `x` to `multivariateGaussian (x - τ • g x) ((2 * τ) • 1)`
when `0 ≤ τ` and `g` is measurable (falling back to `x` as mean when `g` is non-measurable, and
clamping `τ` at `0`). -/
def ulaKernel (g : Euc(d) → Euc(d)) (τ : ℝ) : Kernel (Euc(d)) (Euc(d)) where
  toFun x := by
    classical
    exact if Measurable g then
      multivariateGaussian (x - τ • g x) ((2 * max τ 0) • (1 : Matrix (Fin d) (Fin d) ℝ))
    else
      multivariateGaussian x ((2 * max τ 0) • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := by
    classical
    by_cases hg : Measurable g
    · simp only [hg, ↓reduceIte]
      exact measurable_multivariateGaussian.comp
        ((measurable_id.sub (hg.const_smul τ)).prodMk measurable_const)
    · simp only [hg, ↓reduceIte]
      exact measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)

/-- Definitional unfolding of `ProbabilityTheory.ulaKernel`. -/
theorem ulaKernel_def (g : Euc(d) → Euc(d)) (τ : ℝ) (x : Euc(d)) :
    ulaKernel g τ x =
      @ite (Measure (Euc(d))) (Measurable g) (Classical.propDecidable _)
        (multivariateGaussian (x - τ • g x) ((2 * max τ 0) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian x ((2 * max τ 0) • (1 : Matrix (Fin d) (Fin d) ℝ))) := rfl

/-- `ulaKernel g τ` is a Markov kernel for every drift `g` and step size `τ`. -/
theorem isMarkovKernel_ulaKernel (g : Euc(d) → Euc(d)) (τ : ℝ) :
    IsMarkovKernel (ulaKernel g τ) := by
  refine ⟨fun x ↦ ?_⟩
  rw [ulaKernel_def]
  split_ifs <;> infer_instance

/-- Canonical `IsMarkovKernel` instance for `ulaKernel g τ`. -/
instance instIsMarkovKernelUlaKernel (g : Euc(d) → Euc(d)) (τ : ℝ) :
    IsMarkovKernel (ulaKernel g τ) :=
  isMarkovKernel_ulaKernel g τ

/-- Evaluation of `ulaKernel g τ x` for measurable `g` and `0 ≤ τ`. -/
theorem ulaKernel_apply_of_measurable {g : Euc(d) → Euc(d)} (hg : Measurable g)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : Euc(d)) :
    ulaKernel g τ x =
      multivariateGaussian (x - τ • g x) ((2 * τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [ulaKernel_def]
  simp only [hg, ↓reduceIte, max_eq_left hτ]

/-- At step size `τ = 0`, `ulaKernel g 0` equals `Kernel.id`. -/
@[simp]
theorem ulaKernel_zero (g : Euc(d) → Euc(d)) : ulaKernel g 0 = Kernel.id := by
  ext x B hB
  rw [ulaKernel_def, Kernel.id_apply]
  simp only [zero_smul, sub_zero, max_self, mul_zero,
    TauCeti.Probability.multivariateGaussian_zero_right]
  split_ifs <;> rfl

/-- Gaussian pushforward representation of `ulaKernel g τ x` for measurable `g` and `0 ≤ τ`. -/
theorem ulaKernel_eq_map_stdGaussian {g : Euc(d) → Euc(d)} (hg : Measurable g)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : Euc(d)) :
    ulaKernel g τ x =
      (stdGaussian (Euc(d))).map (fun z ↦ (x - τ • g x) + √(2 * τ) • z) := by
  rw [ulaKernel_apply_of_measurable hg hτ, ← multivariateGaussian_zero_one]
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : Euc(d)) (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)
    (x - τ • g x) √(2 * τ)
  have hsq : √(2 * τ) ^ 2 = 2 * τ := Real.sq_sqrt (by positivity)
  simp only [smul_zero, add_zero] at hmap
  rw [hsq] at hmap
  exact hmap.symm

private lemma measurable_uncurry_langevinFlow (g : Euc(d) → Euc(d)) (s : ℝ) :
    Measurable (fun p : Euc(d) × canonicalBrownianSpace d ↦
      if 0 ≤ s then
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r p.2)) p.1 s
      else p.1) := by
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)
  by_cases hs : 0 ≤ s
  · simp only [hs, ↓reduceIte]
    by_cases hlip : ∃ K : ℝ≥0, LipschitzWith K g
    · obtain ⟨K, hK⟩ := hlip
      exact (isStandardBrownianVec_canonical d).measurable_uncurry_pathwiseFlow hK.neg B hs
    · have hnot : ¬ ∃ K : ℝ≥0, LipschitzWith K (-g) := by
        rintro ⟨K, hK⟩
        exact hlip ⟨K, by simpa using hK.neg⟩
      have hconst : (fun p : Euc(d) × canonicalBrownianSpace d ↦ pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r p.2)) p.1 s) =
          fun p ↦ p.1 + Matrix.toEuclideanLin B (canonicalBrownianProcess d s p.2) := by
        ext p
        have hBw : Continuous
            (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r p.2)) :=
          (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
            ((isStandardBrownianVec_canonical d).continuous_path p.2)
        rw [pathwiseFlow_of_not _ _ _ _ (not_and_of_not_left _ hnot),
          (isStandardBrownianVec_canonical d).init_zero, map_zero, sub_zero]
      rw [hconst]
      exact measurable_fst.add
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
          (((isStandardBrownianVec_canonical d).measurable_eval s).comp measurable_snd))
  · simp only [hs, ↓reduceIte]
    exact measurable_fst

/-- **Overdamped Langevin Markov transition semigroup** on `EuclideanSpace ℝ (Fin d)` associated
with the SDE $\mathrm{d}X_t = -g(X_t)\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W_t$ for `s ≥ 0`
(clamped to `Kernel.id` for `s < 0`). -/
def langevinSemigroup (g : Euc(d) → Euc(d)) (s : ℝ) : Kernel (Euc(d)) (Euc(d)) where
  toFun x := (canonicalBrownianMeasure d).map (fun a ↦
    if 0 ≤ s then
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x s
    else x)
  measurable' := by
    have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
      (isStandardBrownianVec_canonical d).isProbabilityMeasure
    let f : Euc(d) × canonicalBrownianSpace d → Euc(d) := fun p ↦
      if 0 ≤ s then
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r p.2)) p.1 s
      else p.1
    have hf : Measurable f := measurable_uncurry_langevinFlow g s
    let κ₀ : Kernel (Euc(d)) (Euc(d) × canonicalBrownianSpace d) :=
      Kernel.id ×ₖ Kernel.const (Euc(d)) (canonicalBrownianMeasure d)
    have heq : (fun x : Euc(d) ↦ (canonicalBrownianMeasure d).map (fun a ↦ f (x, a))) =
        ⇑(κ₀.map f) := by
      funext x
      rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
        Measure.dirac_prod]
      exact (Measure.map_map hf (measurable_const.prodMk measurable_id)).symm
    rw [heq]
    exact (κ₀.map f).measurable

/-- Definitional unfolding of `ProbabilityTheory.langevinSemigroup`. -/
theorem langevinSemigroup_def (g : Euc(d) → Euc(d)) (s : ℝ) (x : Euc(d)) :
    langevinSemigroup g s x = (canonicalBrownianMeasure d).map (fun a ↦
      if 0 ≤ s then
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x s
      else x) := rfl

private lemma measurable_langevinFlow_at (g : Euc(d) → Euc(d)) (s : ℝ) (x : Euc(d)) :
    Measurable (fun a ↦
      if 0 ≤ s then
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x s
      else x) := by
  let f : Euc(d) × canonicalBrownianSpace d → Euc(d) := fun p ↦
    if 0 ≤ s then
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r p.2)) p.1 s
    else p.1
  have hcomp : Measurable (fun a ↦ f (x, a)) :=
    (measurable_uncurry_langevinFlow g s).comp (measurable_const.prodMk measurable_id)
  have heq : (fun a ↦ f (x, a)) = (fun a ↦
      if 0 ≤ s then
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x s
      else x) := by
    ext a
    dsimp only [f]
  rwa [← heq]

/-- `langevinSemigroup g s` is a Markov kernel for every drift `g` and time `s : ℝ`. -/
theorem isMarkovKernel_langevinSemigroup (g : Euc(d) → Euc(d)) (s : ℝ) :
    IsMarkovKernel (langevinSemigroup g s) := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  refine ⟨fun x ↦ ?_⟩
  rw [langevinSemigroup_def]
  infer_instance

/-- Canonical `IsMarkovKernel` instance for `langevinSemigroup g s`. -/
instance instIsMarkovKernelLangevinSemigroup (g : Euc(d) → Euc(d)) (s : ℝ) :
    IsMarkovKernel (langevinSemigroup g s) :=
  isMarkovKernel_langevinSemigroup g s

/-- At time `s = 0`, `langevinSemigroup g 0` equals `Kernel.id`. -/
@[simp]
theorem langevinSemigroup_zero (g : Euc(d) → Euc(d)) :
    langevinSemigroup g 0 = Kernel.id := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  ext x B hB
  rw [langevinSemigroup_def, Kernel.id_apply]
  have hconst : (fun a ↦ if (0 : ℝ) ≤ 0 then
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x 0
      else x) = fun _ ↦ x := by
    ext a
    simp
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- Brownian flow integral representation for `langevinSemigroup g s x` (`0 ≤ s`) and any
measurable `φ₀ : Euc(d) → ℝ` integrable against `langevinSemigroup g s x`. -/
theorem langevinSemigroup_eq_integral (g : Euc(d) → Euc(d)) {s : ℝ} (hs : 0 ≤ s)
    (x : Euc(d)) {φ₀ : Euc(d) → ℝ} (hφ₀ : Measurable φ₀) :
    ∫ y, φ₀ y ∂(langevinSemigroup g s x) =
      ∫ a, φ₀ (pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x s)
        ∂(canonicalBrownianMeasure d) := by
  rw [langevinSemigroup_def,
    integral_map (measurable_langevinFlow_at g s x).aemeasurable hφ₀.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  simp [hs]

/-- For every globally Lipschitz drift `g`, `langevinSemigroup g` satisfies
`ProbabilityTheory.IsMarkovSemigroup`. -/
theorem isMarkovSemigroup_langevinSemigroup {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hlip : LipschitzWith L g) : IsMarkovSemigroup (langevinSemigroup g) := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  refine ⟨fun t _ ↦ isMarkovKernel_langevinSemigroup g t, langevinSemigroup_zero g, ?_⟩
  intro s hs t ht
  ext x B hB
  rw [Kernel.comp_apply]
  set μ₁ := langevinSemigroup g (s + t) x
  set μ₂ := (langevinSemigroup g s x).bind (langevinSemigroup g t)
  have hprob1 : IsProbabilityMeasure μ₁ := inferInstance
  have hprob2 : IsProbabilityMeasure μ₂ := inferInstance
  suffices hreal : μ₁.real B = μ₂.real B by
    rw [← ofReal_measureReal (μ := μ₁) (s := B), ← ofReal_measureReal (μ := μ₂) (s := B), hreal]
  let φ₀ : Euc(d) → ℝ := B.indicator 1
  have hφ₀_meas : Measurable φ₀ := measurable_const.indicator hB
  have hφ₀_bd : ∀ y, |φ₀ y| ≤ (1 : ℝ) := fun y ↦ by
    dsimp only [φ₀]
    by_cases hy : y ∈ B <;> simp [hy]
  have hint1 : μ₁.real B = ∫ y, φ₀ y ∂μ₁ := (integral_indicator_one hB).symm
  have hint2 : μ₂.real B = ∫ y, φ₀ y ∂μ₂ := (integral_indicator_one hB).symm
  rw [hint1, hint2]
  have hint_int2 : Integrable φ₀ ((langevinSemigroup g t) ∘ₘ (langevinSemigroup g s x)) :=
    Integrable.of_bound hφ₀_meas.aestronglyMeasurable 1 (.of_forall hφ₀_bd)
  have hbind_eq : ∫ y, φ₀ y ∂μ₂ =
      ∫ y, (∫ z, φ₀ z ∂(langevinSemigroup g t y)) ∂(langevinSemigroup g s x) := by
    change ∫ y, φ₀ y ∂((langevinSemigroup g t) ∘ₘ (langevinSemigroup g s x)) = _
    have hcomp_m : (langevinSemigroup g t) ∘ₘ (langevinSemigroup g s x) =
        ((langevinSemigroup g t) ∘ₖ Kernel.const Unit (langevinSemigroup g s x)) () :=
      Measure.comp_eq_comp_const_apply
    rw [hcomp_m] at hint_int2 ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp hint_int2
  rw [hbind_eq, langevinSemigroup_eq_integral g (add_nonneg hs ht) x hφ₀_meas]
  have hinner_meas : Measurable (fun y : Euc(d) ↦ ∫ z, φ₀ z ∂(langevinSemigroup g t y)) :=
    (hφ₀_meas.stronglyMeasurable.integral_kernel (κ := langevinSemigroup g t)).measurable
  rw [langevinSemigroup_eq_integral g hs x hinner_meas]
  have hck := (isStandardBrownianVec_canonical d).integral_pathwiseFlow_add hφ₀_meas hφ₀_bd
    hlip.neg (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)) x hs ht
  refine hck.trans (integral_congr_ae (.of_forall fun a₁ ↦ ?_))
  exact (langevinSemigroup_eq_integral g ht _ hφ₀_meas).symm

end Kernels

/-! ### 2. Canonical Langevin Ergodicity and Discretization Theorems -/

section MainTheorems

private lemma langevinSemigroup_apply_of_nonneg {d : ℕ} (g : Euc(d) → Euc(d))
    {s : ℝ} (hs : 0 ≤ s) (x : Euc(d)) :
    langevinSemigroup g s x = (canonicalBrownianMeasure d).map (fun a ↦
      pathwiseFlow (-g)
        (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
          (canonicalBrownianProcess d r a)) x s) := by
  rw [langevinSemigroup_def]
  simp only [hs, ↓reduceIte]

private lemma ulaKernel_eq_eulerMaruyamaUlaKernel {d : ℕ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hlip : LipschitzWith L g) {τ : ℝ} (hτ : 0 ≤ τ) :
    ulaKernel g τ = eulerMaruyamaUlaKernel g τ := by
  refine Kernel.ext fun x ↦ ?_
  rw [ulaKernel_apply_of_measurable hlip.continuous.measurable hτ x,
    eulerMaruyamaUlaKernel_eq_multivariateGaussian hlip.continuous.measurable hτ x]

private lemma isSmallSetDoeblinMinorized_langevinSemigroup_one {d : ℕ} (hd : 0 < d)
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    (xStar : Euc(d)) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ (α : ℝ) (ν : Measure (Euc(d))), 0 < α ∧
      IsSmallSetDoeblinMinorized (langevinSemigroup g 1) (Metric.closedBall xStar R₀) α ν := by
  have hκ : ∀ {h : ℝ}, 0 < h → ∀ x : Euc(d),
      eulerMaruyamaUlaKernel g h x =
        volume.withDensity (fun y ↦ ENNReal.ofReal (ulaDensity d g h x y)) :=
    fun hh x ↦ eulerMaruyamaUlaKernel_eq_withDensity hlip.continuous.measurable hh x
  obtain ⟨α, ν, hα_pos, hν_prob, hmin⟩ :=
    exists_minorization_ulaKernel_pow_of_withDensity hd hlip hκ xStar hR₀
  refine ⟨α, ν, hα_pos, isSmallSetDoeblinMinorized_iff.mpr ⟨hα_pos.le, hν_prob, fun x hx B _ ↦ ?_⟩⟩
  have hprob_lim : IsProbabilityMeasure (langevinSemigroup g 1 x) := inferInstance
  have hprob_seq : ∀ N : ℕ, IsProbabilityMeasure
      ((eulerMaruyamaUlaKernel g (1 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1)) x) := fun _ ↦ inferInstance
  have hle : ENNReal.ofReal α • ν ≤ langevinSemigroup g 1 x := by
    refine le_measure_of_tendsto_integral_continuous
      (νs := fun N : ℕ ↦ (eulerMaruyamaUlaKernel g (1 / ((N + 1 : ℕ) : ℝ)) ^ (N + 1)) x)
      hα_pos.le (fun f hf_cont hf0 hf1 ↦ ?_) (fun N ↦ hmin N x hx)
    have hf_bd : ∀ y, |f y| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg (hf0 y)]; exact hf1 y
    have htend := tendsto_integral_eulerMaruyamaUlaKernel_pow hlip zero_le_one x hf_cont hf_bd
    rwa [← langevinSemigroup_eq_integral g zero_le_one x hf_cont.measurable] at htend
  exact hle B

private lemma invariant_langevinSemigroup_gibbs_of_linear_coercive {d : ℕ}
    {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (xStar : Euc(d)) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫)
    {t : ℝ} (ht : 0 ≤ t) :
    (langevinSemigroup g t).Invariant (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) := by
  rw [Kernel.Invariant]
  have hfun : (fun x : Euc(d) ↦ langevinSemigroup g t x) =
      (fun x : Euc(d) ↦ (canonicalBrownianMeasure d).map fun a ↦
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x t) :=
    funext fun x ↦ langevinSemigroup_apply_of_nonneg g ht x
  change (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))).bind
      (fun x ↦ langevinSemigroup g t x) = _
  rw [hfun]
  exact invariant_langevinFlow_gibbsMeasure_of_linear_coercive hgrad hlip xStar hc hM hdrift ht

/-- **Roberts–Tweedie / Meyn–Tweedie quadratic-Lyapunov exponential ergodicity for overdamped
Langevin diffusions** (Roberts–Tweedie, *Bernoulli* 2(4), 1996, Thms. 2.1–2.2; Meyn–Tweedie,
*Adv. Appl. Probab.* 25(3), 1993, Thm. 6.1):

For `d ≥ 1`, an everywhere differentiable potential `U : Euc(d) → ℝ` with globally Lipschitz
gradient `g = ∇ U`, finite Gibbs normalization `∫ exp(-U) < ∞`, and quadratic outward coercivity
`ρ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫` (`ρ > 0`) outside `ball xStar M`, the continuous-time
overdamped Langevin semigroup `langevinSemigroup g s` converges exponentially in
`weightedTVDist (fun y ↦ ‖y - xStar‖ ^ 2 + 1)` to `lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))`
with geometric factor `κ ∈ (0, 1)` and linear dependence on `‖x₀ - xStar‖ ^ 2 + 1`. -/
theorem robertsTweedie_langevin_quad_ergodic
    {d : ℕ} (hd : 0 < d) {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (xStar : Euc(d)) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → ρ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫) :
    ∃ B > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
      Integrable (fun y ↦ ‖y - xStar‖ ^ 2 + 1)
        (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ∧
      ∀ (x₀ : Euc(d)) (s : ℝ), 0 ≤ s →
        Integrable (fun y ↦ ‖y - xStar‖ ^ 2 + 1) (langevinSemigroup g s x₀) ∧
        weightedTVDist (fun y ↦ ‖y - xStar‖ ^ 2 + 1)
          (langevinSemigroup g s x₀) (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ≤
          (‖x₀ - xStar‖ ^ 2 + 1) * B * κ ^ s := by
  let V : Euc(d) → ℝ := fun y ↦ ‖y - xStar‖ ^ 2 + 1
  have hV_meas : Measurable V := by fun_prop
  have hV1 : ∀ x, 1 ≤ V x := fun x ↦ by dsimp [V]; linarith [sq_nonneg ‖x - xStar‖]
  have hsemi : IsMarkovSemigroup (langevinSemigroup g) :=
    isMarkovSemigroup_langevinSemigroup hlip
  obtain ⟨δ, hδ, b, hb, hlyap⟩ := langevinFlow_quad_lyapunov_drift hlip xStar hρ hM hdrift
  have hlyap' : ∀ t ≥ 0, ∀ x : Euc(d), Integrable V (langevinSemigroup g t x) ∧
      ∫ y, V y ∂(langevinSemigroup g t x) ≤ Real.exp (-δ * t) * V x + b / δ := by
    intro t ht x
    rw [langevinSemigroup_apply_of_nonneg g ht x]
    exact hlyap t ht x
  have hden_pos : 0 < 1 - Real.exp (-δ * 1) := by
    have : Real.exp (-δ * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  set R : ℝ := 2 * (b / δ) / (1 - Real.exp (-δ * 1)) + 1
  have hR_gt : 2 * (b / δ) / (1 - Real.exp (-δ * 1)) < R := lt_add_one _
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ 2 * (b / δ) / (1 - Real.exp (-δ * 1)) := by positivity
    linarith
  set R₀ : ℝ := √R
  obtain ⟨α₀, ν, hα₀, hmin_ball⟩ :=
    isSmallSetDoeblinMinorized_langevinSemigroup_one hd hlip xStar (Real.sqrt_nonneg R)
  have hsub : {x : Euc(d) | V x ≤ R} ⊆ Metric.closedBall xStar R₀ := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - xStar‖ ^ 2 ≤ R := by dsimp [V] at hx; linarith
    calc ‖x - xStar‖ = √(‖x - xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √R := Real.sqrt_le_sqrt hsq
  have hmin : IsSmallSetDoeblinMinorized (langevinSemigroup g 1) {x | V x ≤ R} α₀ ν :=
    isSmallSetDoeblinMinorized_iff.mpr
      ⟨hmin_ball.eps_nonneg, hmin_ball.isProbabilityMeasure,
        fun x hx _ hB ↦ hmin_ball.le_apply (hsub hx) hB⟩
  obtain ⟨π₀, -, hπ_uniq, hVπ, -, B, hB, r, hr, hdecay⟩ :=
    existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization
      hsemi hV_meas hV1 hδ hb zero_lt_one hα₀ hR_gt hlyap' hmin
  let πG : Measure (Euc(d)) := lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt
  have hπG_prob : IsProbabilityMeasure πG :=
    isProbabilityMeasure_lebesgueDensityMeasure
      (Real.continuous_exp.comp hU_cont.neg) (fun _ ↦ Real.exp_pos _) hU_int
  have hlin_drift : ∀ x : Euc(d), max M 1 ≤ ‖x - xStar‖ →
      ρ * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫ := fun x hx ↦ by
    have hM_le : M ≤ ‖x - xStar‖ := (le_max_left M 1).trans hx
    have h1_le : 1 ≤ ‖x - xStar‖ := (le_max_right M 1).trans hx
    have hsq : ‖x - xStar‖ ≤ ‖x - xStar‖ ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsq hρ.le).trans (hdrift x hM_le)
  have hπG_inv : ∀ t ≥ 0, (langevinSemigroup g t).Invariant πG := fun t ht ↦
    invariant_langevinSemigroup_gibbs_of_linear_coercive hgrad hlip xStar hρ
      (le_trans zero_le_one (le_max_right M 1)) hlin_drift ht
  have hπ_eq : πG = π₀ := hπ_uniq πG hπG_prob hπG_inv
  rw [← hπ_eq] at hVπ hdecay
  refine ⟨B, hB, Real.exp (-r), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    hVπ, fun x₀ s hs ↦ ⟨(hlyap' s hs x₀).1, ?_⟩⟩
  have hrpow : (Real.exp (-r)) ^ s = Real.exp (-r * s) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [hrpow]
  exact (hdecay s hs x₀).trans_eq (by ring)

/-- **Roberts–Tweedie / Down–Meyn–Tweedie exponential-Lyapunov ergodicity for overdamped Langevin
diffusions** (Roberts–Tweedie, *Bernoulli* 2(4), 1996, Thms. 2.1–2.2; Down–Meyn–Tweedie,
*Ann. Probab.* 23(4), 1995, Thm. 5.2):

For `d ≥ 1`, an everywhere differentiable potential `U : Euc(d) → ℝ` with globally Lipschitz
gradient `g = ∇ U`, finite Gibbs normalization `∫ exp(-U) < ∞`, linear outward coercivity
`c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫` (`c > 0`) outside `ball xStar M`, and exponential weight
exponent `0 < α ≤ c / 2` (ensuring both negative Lyapunov drift and Gibbs integrability), the
continuous-time overdamped Langevin semigroup converges exponentially in
`weightedTVDist (fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)))` to
`lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))`. -/
theorem robertsTweedie_langevin_exp_ergodic
    {d : ℕ} (hd : 0 < d) {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (xStar : Euc(d)) {c M α : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hα_pos : 0 < α) (hα_le : α ≤ c / 2)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) :
    ∃ B > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
      Integrable (fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)))
        (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ∧
      ∀ (x₀ : Euc(d)) (s : ℝ), 0 ≤ s →
        Integrable (fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)))
          (langevinSemigroup g s x₀) ∧
        weightedTVDist (fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)))
          (langevinSemigroup g s x₀) (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ≤
          Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2)) * B * κ ^ s := by
  let W : Euc(d) → ℝ := fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))
  have hW_meas : Measurable W := by fun_prop
  have hW1 : ∀ x, 1 ≤ W x := fun x ↦
    Real.one_le_exp (mul_nonneg hα_pos.le (Real.sqrt_nonneg _))
  have hsemi : IsMarkovSemigroup (langevinSemigroup g) :=
    isMarkovSemigroup_langevinSemigroup hlip
  obtain ⟨δ, hδ, b, hb, hlyap⟩ :=
    langevinFlow_exp_lyapunov_drift hlip xStar hc hM hα_pos hα_le hdrift
  have hlyap' : ∀ t ≥ 0, ∀ x : Euc(d), Integrable W (langevinSemigroup g t x) ∧
      ∫ y, W y ∂(langevinSemigroup g t x) ≤ Real.exp (-δ * t) * W x + b / δ := by
    intro t ht x
    rw [langevinSemigroup_apply_of_nonneg g ht x]
    exact hlyap t ht x
  have hden_pos : 0 < 1 - Real.exp (-δ * 1) := by
    have : Real.exp (-δ * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  set R : ℝ := 2 * (b / δ) / (1 - Real.exp (-δ * 1)) + 1
  have hR_gt : 2 * (b / δ) / (1 - Real.exp (-δ * 1)) < R := lt_add_one _
  have hR_ge1 : 1 ≤ R := by
    have : 0 ≤ 2 * (b / δ) / (1 - Real.exp (-δ * 1)) := by positivity
    linarith
  set R₀ : ℝ := Real.log R / α
  have hR₀_nn : 0 ≤ R₀ := div_nonneg (Real.log_nonneg hR_ge1) hα_pos.le
  obtain ⟨α₀, ν, hα₀, hmin_ball⟩ :=
    isSmallSetDoeblinMinorized_langevinSemigroup_one hd hlip xStar hR₀_nn
  have hsub : {x : Euc(d) | W x ≤ R} ⊆ Metric.closedBall xStar R₀ := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlog : α * √(1 + ‖x - xStar‖ ^ 2) ≤ Real.log R := by
      have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
      have := Real.log_le_log (Real.exp_pos _) hx
      rwa [Real.log_exp] at this
    have hnorm_le_sqrt : ‖x - xStar‖ ≤ √(1 + ‖x - xStar‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hαn : α * ‖x - xStar‖ ≤ Real.log R :=
      (mul_le_mul_of_nonneg_left hnorm_le_sqrt hα_pos.le).trans hlog
    exact (le_div_iff₀' hα_pos).mpr hαn
  have hmin : IsSmallSetDoeblinMinorized (langevinSemigroup g 1) {x | W x ≤ R} α₀ ν :=
    isSmallSetDoeblinMinorized_iff.mpr
      ⟨hmin_ball.eps_nonneg, hmin_ball.isProbabilityMeasure,
        fun x hx _ hB ↦ hmin_ball.le_apply (hsub hx) hB⟩
  obtain ⟨π₀, -, hπ_uniq, hWπ, -, B, hB, r, hr, hdecay⟩ :=
    existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization
      hsemi hW_meas hW1 hδ hb zero_lt_one hα₀ hR_gt hlyap' hmin
  let πG : Measure (Euc(d)) := lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))
  have hU_cont : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt
  have hπG_prob : IsProbabilityMeasure πG :=
    isProbabilityMeasure_lebesgueDensityMeasure
      (Real.continuous_exp.comp hU_cont.neg) (fun _ ↦ Real.exp_pos _) hU_int
  have hπG_inv : ∀ t ≥ 0, (langevinSemigroup g t).Invariant πG := fun t ht ↦
    invariant_langevinSemigroup_gibbs_of_linear_coercive hgrad hlip xStar hc hM hdrift ht
  have hπ_eq : πG = π₀ := hπ_uniq πG hπG_prob hπG_inv
  rw [← hπ_eq] at hWπ hdecay
  refine ⟨B, hB, Real.exp (-r), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    hWπ, fun x₀ s hs ↦ ⟨(hlyap' s hs x₀).1, ?_⟩⟩
  have hrpow : (Real.exp (-r)) ^ s = Real.exp (-r * s) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [hrpow]
  exact (hdecay s hs x₀).trans_eq (by ring)

/-- **Durmus–Moulines finite-time total-variation discretization bound for ULA** (Durmus–Moulines,
*Ann. Appl. Probab.* 27(3), 2017, Prop. 2):

For `d ≥ 1`, an `L`-Lipschitz drift `g : Euc(d) → Euc(d)`, step size `τ > 0`, initial probability
measure `μ`, and horizon `m : ℕ` with uniform second-moment gradient bound `∫ ‖g‖ ^ 2 ≤ A` across
steps `0 ≤ j < m`, the Mathlib $L^1$ total-variation distance between `m` steps of `ulaKernel g τ`
and `langevinSemigroup g (m * τ)` satisfies
`tvDist (((ulaKernel g τ) ^ m) ∘ₘ μ) ((langevinSemigroup g (m * τ)) ∘ₘ μ) ≤`
`((L : ℝ) / √2) * √m * √(τ ^ 3 / 3 * A + d * τ ^ 2)`. -/
theorem durmusMoulines_ula_langevin_tvDist
    {d : ℕ} (_hd : 0 < d) {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    {τ : ℝ} (hτ : 0 < τ) {μ : Measure (Euc(d))} [IsProbabilityMeasure μ]
    (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ j < m,
      Integrable (fun y ↦ ‖g y‖ ^ 2)
        ((ulaKernel g τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) ∧
      ∫ y, ‖g y‖ ^ 2
        ∂((ulaKernel g τ ^ j : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) ≤ A) :
    tvDist ((ulaKernel g τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ)
        ((langevinSemigroup g (m * τ)) ∘ₘ μ) ≤
      ((L : ℝ) / √2) * √(m : ℝ) * √(τ ^ 3 / 3 * A + (d : ℝ) * τ ^ 2) := by
  have hker : ulaKernel g τ = eulerMaruyamaUlaKernel g τ :=
    ulaKernel_eq_eulerMaruyamaUlaKernel hlip hτ.le
  rw [hker] at hbound ⊢
  have hmτ : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ.le
  have hflow : (langevinSemigroup g ((m : ℝ) * τ)) ∘ₘ μ =
      μ.bind fun x₀ ↦ (canonicalBrownianMeasure d).map fun a ↦
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x₀ ((m : ℝ) * τ) := by
    change μ.bind (fun x₀ ↦ langevinSemigroup g ((m : ℝ) * τ) x₀) = _
    simp_rw [langevinSemigroup_apply_of_nonneg g hmτ]
  rw [hflow]
  exact tvDist_eulerMaruyamaUlaKernel_pow_langevinFlow_le hlip hτ m hA hbound

end MainTheorems

/-! ### 3. Total-Variation Corollaries -/

section Corollaries

private lemma integral_comp_measure_aux {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma continuous_of_forall_hasGradientAt {d : ℕ} {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    (hgrad : ∀ x, HasGradientAt U (g x) x) : Continuous U :=
  continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt

private lemma tvDist_comp_le_integral_weightedTVDist {d : ℕ}
    {V : Euc(d) → ℝ} (hV1 : ∀ x, 1 ≤ V x) {κ : Kernel (Euc(d)) (Euc(d))} [IsMarkovKernel κ]
    {μ π₀ : Measure (Euc(d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure π₀]
    (hVπ : Integrable V π₀) (hVκ : ∀ x, Integrable V (κ x)) (hVμ : Integrable V μ)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x, weightedTVDist V (κ x) π₀ ≤ V x * C) :
    tvDist (κ ∘ₘ μ) π₀ ≤ (∫ x, V x ∂μ) * C := by
  rw [← weightedTVDist_one]
  refine (weightedTVDist_le_iff (integrable_const 1) (integrable_const 1)
    (mul_nonneg (integral_nonneg fun x ↦ le_trans zero_le_one (hV1 x)) hC)).mpr
    fun h hm hbd ↦ ?_
  have h_int_κμ : Integrable h (κ ∘ₘ μ) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall hbd)
  have hx1 : ∀ x, |∫ z, h z ∂(κ x)| ≤ 1 := fun x ↦ by
    calc |∫ z, h z ∂(κ x)| ≤ ∫ z, |h z| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _z, (1 : ℝ) ∂(κ x) :=
        integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall hbd)).norm
          (integrable_const 1) hbd
      _ = 1 := by simp
  have h_ker_int : Integrable (fun x ↦ ∫ z, h z ∂(κ x)) μ :=
    Integrable.of_bound
      (hm.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable 1
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hx1 x)
  have h_eq : ∫ z, h z ∂(κ ∘ₘ μ) - ∫ z, h z ∂π₀ =
      ∫ x, (∫ z, h z ∂(κ x) - ∫ z, h z ∂π₀) ∂μ := by
    rw [integral_comp_measure_aux h_int_κμ, integral_sub h_ker_int (integrable_const _),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  rw [h_eq]
  have h_inner_bd : ∀ x, |∫ z, h z ∂(κ x) - ∫ z, h z ∂π₀| ≤ V x * C := fun x ↦
    (abs_integral_sub_le_weightedTVDist (hVκ x) hVπ hm fun z ↦ (hbd z).trans (hV1 z)).trans
      (hle x)
  have hint_diff : Integrable (fun x ↦ ∫ z, h z ∂(κ x) - ∫ z, h z ∂π₀) μ :=
    h_ker_int.sub (integrable_const _)
  calc |∫ x, (∫ z, h z ∂(κ x) - ∫ z, h z ∂π₀) ∂μ|
      ≤ ∫ x, |∫ z, h z ∂(κ x) - ∫ z, h z ∂π₀| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (V x * C) ∂μ := integral_mono hint_diff.norm (hVμ.mul_const C) h_inner_bd
    _ = (∫ x, V x ∂μ) * C := integral_mul_const C V

/-- Pointwise total-variation exponential ergodicity under quadratic coercivity. -/
theorem tvDist_langevinSemigroup_le_of_quad_ergodic
    {d : ℕ} (hd : 0 < d) {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (xStar : Euc(d)) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → ρ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫) :
    ∃ B > 0, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (x₀ : Euc(d)) (s : ℝ), 0 ≤ s →
      tvDist (langevinSemigroup g s x₀) (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ≤
        (‖x₀ - xStar‖ ^ 2 + 1) * B * κ ^ s := by
  have hprob_π : IsProbabilityMeasure (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) :=
    isProbabilityMeasure_lebesgueDensityMeasure
      (Real.continuous_exp.comp (continuous_of_forall_hasGradientAt hgrad).neg)
      (fun y ↦ Real.exp_pos _) hU_int
  obtain ⟨B, hB, κ, hκ, hVπ, hquad⟩ :=
    robertsTweedie_langevin_quad_ergodic hd hgrad hlip hU_int xStar hρ hM hdrift
  refine ⟨B, hB, κ, hκ, fun x₀ s hs ↦ ?_⟩
  obtain ⟨hVs, hbd⟩ := hquad x₀ s hs
  exact (tvDist_le_weightedTVDist (fun y ↦ by linarith [sq_nonneg ‖y - xStar‖]) hVs hVπ).trans hbd

/-- Measure-averaged total-variation exponential ergodicity under quadratic coercivity. -/
theorem tvDist_langevinSemigroup_comp_le_of_quad_ergodic
    {d : ℕ} (hd : 0 < d) {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (xStar : Euc(d)) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → ρ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫) :
    ∃ B > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
      ∀ (μ : Measure (Euc(d))) [IsProbabilityMeasure μ],
        Integrable (fun y ↦ ‖y - xStar‖ ^ 2) μ →
        ∀ s : ℝ, 0 ≤ s →
          tvDist ((langevinSemigroup g s) ∘ₘ μ)
            (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ≤
            (∫ y, ‖y - xStar‖ ^ 2 ∂μ + 1) * B * κ ^ s := by
  have hprob_π : IsProbabilityMeasure (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) :=
    isProbabilityMeasure_lebesgueDensityMeasure
      (Real.continuous_exp.comp (continuous_of_forall_hasGradientAt hgrad).neg)
      (fun y ↦ Real.exp_pos _) hU_int
  obtain ⟨B, hB, κ, hκ, hVπ, hquad⟩ :=
    robertsTweedie_langevin_quad_ergodic hd hgrad hlip hU_int xStar hρ hM hdrift
  refine ⟨B, hB, κ, hκ, fun μ _ hμ s hs ↦ ?_⟩
  have hVμ : Integrable (fun y ↦ ‖y - xStar‖ ^ 2 + 1) μ := hμ.add (integrable_const 1)
  have hC : 0 ≤ B * κ ^ s := mul_nonneg hB.le (Real.rpow_nonneg hκ.1.le s)
  have hcomp := tvDist_comp_le_integral_weightedTVDist
    (V := fun y ↦ ‖y - xStar‖ ^ 2 + 1)
    (fun y ↦ by linarith [sq_nonneg ‖y - xStar‖]) hVπ (fun x ↦ (hquad x s hs).1)
    hVμ hC fun x ↦ by simpa [mul_assoc] using (hquad x s hs).2
  have hint_eq : ∫ y, (‖y - xStar‖ ^ 2 + 1) ∂μ = ∫ y, ‖y - xStar‖ ^ 2 ∂μ + 1 := by
    rw [integral_add hμ (integrable_const 1), integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul]
  rw [hint_eq] at hcomp
  exact hcomp.trans_eq (by ring)

/-- Pointwise total-variation exponential ergodicity under linear coercivity. -/
theorem tvDist_langevinSemigroup_le_of_exp_ergodic
    {d : ℕ} (hd : 0 < d) {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (xStar : Euc(d)) {c M α : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hα_pos : 0 < α) (hα_le : α ≤ c / 2)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) :
    ∃ B > 0, ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ (x₀ : Euc(d)) (s : ℝ), 0 ≤ s →
      tvDist (langevinSemigroup g s x₀) (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ≤
        Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2)) * B * κ ^ s := by
  have hprob_π : IsProbabilityMeasure (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) :=
    isProbabilityMeasure_lebesgueDensityMeasure
      (Real.continuous_exp.comp (continuous_of_forall_hasGradientAt hgrad).neg)
      (fun y ↦ Real.exp_pos _) hU_int
  obtain ⟨B, hB, κ, hκ, hVπ, hexp⟩ :=
    robertsTweedie_langevin_exp_ergodic hd hgrad hlip hU_int xStar hc hM hα_pos hα_le hdrift
  refine ⟨B, hB, κ, hκ, fun x₀ s hs ↦ ?_⟩
  obtain ⟨hVs, hbd⟩ := hexp x₀ s hs
  have hV1 : ∀ y : Euc(d), 1 ≤ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) := fun y ↦
    Real.one_le_exp (mul_nonneg hα_pos.le (Real.sqrt_nonneg _))
  exact (tvDist_le_weightedTVDist hV1 hVs hVπ).trans hbd

/-- Measure-averaged total-variation exponential ergodicity under linear coercivity. -/
theorem tvDist_langevinSemigroup_comp_le_of_exp_ergodic
    {d : ℕ} (hd : 0 < d) {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)} {L : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt U (g x) x) (hlip : LipschitzWith L g)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume)
    (xStar : Euc(d)) {c M α : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hα_pos : 0 < α) (hα_le : α ≤ c / 2)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) :
    ∃ B > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
      ∀ (μ : Measure (Euc(d))) [IsProbabilityMeasure μ],
        Integrable (fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) μ →
        ∀ s : ℝ, 0 ≤ s →
          tvDist ((langevinSemigroup g s) ∘ₘ μ)
            (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) ≤
            (∫ y, Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂μ) * B * κ ^ s := by
  have hprob_π : IsProbabilityMeasure (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) :=
    isProbabilityMeasure_lebesgueDensityMeasure
      (Real.continuous_exp.comp (continuous_of_forall_hasGradientAt hgrad).neg)
      (fun y ↦ Real.exp_pos _) hU_int
  obtain ⟨B, hB, κ, hκ, hVπ, hexp⟩ :=
    robertsTweedie_langevin_exp_ergodic hd hgrad hlip hU_int xStar hc hM hα_pos hα_le hdrift
  refine ⟨B, hB, κ, hκ, fun μ _ hμ s hs ↦ ?_⟩
  have hV1 : ∀ y : Euc(d), 1 ≤ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) := fun y ↦
    Real.one_le_exp (mul_nonneg hα_pos.le (Real.sqrt_nonneg _))
  have hC : 0 ≤ B * κ ^ s := mul_nonneg hB.le (Real.rpow_nonneg hκ.1.le s)
  have hcomp := tvDist_comp_le_integral_weightedTVDist hV1 hVπ
    (fun x ↦ (hexp x s hs).1) hμ hC fun x ↦ by simpa [mul_assoc] using (hexp x s hs).2
  exact hcomp.trans_eq (by ring)

end Corollaries

/-! ### 4. Base-Case Theorems and Sharpness Witnesses under Standard Lean Axioms -/

section BaseCasesAndWitnesses

/-- **Zero-dimensional base case under standard Lean axioms**: on `EuclideanSpace ℝ (Fin 0)`, any
two probability measures coincide; in particular, `langevinSemigroup g s x₀` equals the Gibbs
measure `lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))` and both `tvDist` and `weightedTVDist`
vanish identically. -/
theorem langevinSemigroup_fin_zero_ergodic (U : Euc(0) → ℝ) (g : Euc(0) → Euc(0))
    (W : Euc(0) → ℝ) (hU_cont : Continuous U)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume) (x₀ : Euc(0)) (s : ℝ) :
    langevinSemigroup g s x₀ = lebesgueDensityMeasure (fun y ↦ Real.exp (-U y)) ∧
      tvDist (langevinSemigroup g s x₀)
        (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) = 0 ∧
      weightedTVDist W (langevinSemigroup g s x₀)
        (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) = 0 := by
  have hprob_π : IsProbabilityMeasure (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) :=
    isProbabilityMeasure_lebesgueDensityMeasure (Real.continuous_exp.comp hU_cont.neg)
      (fun y ↦ Real.exp_pos _) hU_int
  have hprob_s : IsProbabilityMeasure (langevinSemigroup g s x₀) := inferInstance
  have heq : langevinSemigroup g s x₀ = lebesgueDensityMeasure (fun y ↦ Real.exp (-U y)) := by
    ext B hB
    rcases Set.eq_empty_or_nonempty B with rfl | ⟨b, hb⟩
    · simp
    · have hBu : B = Set.univ := Set.eq_univ_of_forall fun z ↦ by
        rwa [Subsingleton.elim z b]
      simp [hBu]
  refine ⟨heq, by simp [heq], by simp [heq]⟩

private lemma map_add_multivariateGaussian {d : ℕ} (m₁ m₂ : Euc(d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m₁ S).map (fun x ↦ x + m₂) = multivariateGaussian (m₁ + m₂) S := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian m₁ hS
    (1 : Matrix (Fin d) (Fin d) ℝ) m₂
  simpa using h

private lemma bind_ulaKernel_const {d : ℕ} (c : Euc(d)) {τ : ℝ} (hτ : 0 ≤ τ)
    (ν : Measure (Euc(d))) :
    (ulaKernel (fun _ ↦ c) τ) ∘ₘ ν =
      ν ∗ multivariateGaussian (-(τ • c)) ((2 * τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let γ := multivariateGaussian (-(τ • c)) ((2 * τ) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hS : ((2 * τ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hker : ∀ x : Euc(d),
      ulaKernel (fun _ ↦ c) τ x = γ.map (fun z ↦ x + z) := fun x ↦ by
    rw [ulaKernel_apply_of_measurable measurable_const hτ,
      show x - τ • c = -(τ • c) + x by rw [sub_eq_add_neg, add_comm],
      ← map_add_multivariateGaussian (-(τ • c)) x hS]
    congr 1; ext z; simp [add_comm]
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  conv_rhs =>
    rw [← lintegral_indicator_one hB,
      Measure.lintegral_conv (f := B.indicator (1 : Euc(d) → ℝ≥0∞))
        (measurable_const.indicator hB)]
  refine lintegral_congr fun x ↦ ?_
  rw [hker x, ← lintegral_indicator_one hB]
  exact lintegral_map (measurable_const.indicator hB) (measurable_const_add x)

private lemma langevinSemigroup_const {d : ℕ} (c : Euc(d)) {s : ℝ} (hs : 0 ≤ s) :
    langevinSemigroup (fun _ ↦ c) s = ulaKernel (fun _ ↦ c) s := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ)
  refine Kernel.ext fun x ↦ ?_
  rw [langevinSemigroup_def, ulaKernel_apply_of_measurable measurable_const hs]
  have hlip : LipschitzWith 0 (-(fun _ : Euc(d) ↦ c)) := (LipschitzWith.const c).neg
  have hflow : (fun a ↦ if 0 ≤ s then
      pathwiseFlow (-fun _ ↦ c)
        (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r a)) x s
      else x) =
      (fun z : Euc(d) ↦ (x - s • c) + √2 • z) ∘ canonicalBrownianProcess d s := by
    ext a
    have hBw : Continuous
        (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
        ((isStandardBrownianVec_canonical d).continuous_path a)
    simp only [hs, ↓reduceIte, Function.comp_apply]
    rw [pathwiseFlow_eq_integral hlip hBw x s, (isStandardBrownianVec_canonical d).init_zero,
      map_zero, sub_zero]
    have hint : (∫ _u in (0 : ℝ)..s, (-fun _ : Euc(d) ↦ c)
        (pathwiseFlow (-fun _ ↦ c)
          (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r a)) x _u)) =
        -(s • c) := by
      simp [intervalIntegral.integral_const]
    have hlin : Matrix.toEuclideanLin B (canonicalBrownianProcess d s a) =
        √2 • canonicalBrownianProcess d s a := by
      simp [B, diffSqrt_one]
    rw [hint, hlin]
    abel
  rw [hflow]
  have hmeas_eval : Measurable (canonicalBrownianProcess d s) :=
    (isStandardBrownianVec_canonical d).measurable_eval s
  have hmeas_aff : Measurable (fun z : Euc(d) ↦ (x - s • c) + √2 • z) :=
    measurable_const.add (measurable_id.const_smul √2)
  rw [← Measure.map_map hmeas_aff hmeas_eval,
    ((isStandardBrownianVec_canonical d).hasLaw_eval hs).map_eq]
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : Euc(d)) (Matrix.PosSemidef.one.smul hs) (x - s • c) √2
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  simp only [smul_zero, add_zero] at hmap
  rw [hsq, smul_smul] at hmap
  exact hmap

private lemma pow_comp_ulaKernel_const {d : ℕ} (c : Euc(d)) {τ : ℝ} (hτ : 0 ≤ τ)
    (μ : Measure (Euc(d))) [IsProbabilityMeasure μ] (m : ℕ) :
    ((ulaKernel (fun _ ↦ c) τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ) =
      (ulaKernel (fun _ ↦ c) ((m : ℝ) * τ)) ∘ₘ μ := by
  induction m with
  | zero =>
    rw [pow_zero, ProbabilityTheory.Kernel.one_def, Measure.id_comp, Nat.cast_zero, zero_mul,
      ulaKernel_zero, Measure.id_comp]
  | succ m ih =>
    have hmτ : 0 ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ
    have hsucc : 0 ≤ ((m + 1 : ℕ) : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ
    have hpow : (ulaKernel (fun _ ↦ c) τ : Kernel (Euc(d)) (Euc(d))) ^ (m + 1) =
        (ulaKernel (fun _ ↦ c) τ) ∘ₖ
          (ulaKernel (fun _ ↦ c) τ ^ m : Kernel (Euc(d)) (Euc(d))) :=
      pow_succ' _ m
    rw [hpow, ← Measure.comp_assoc, ih]
    have hprob1 : IsProbabilityMeasure
        (ulaKernel (fun _ ↦ c) ((m : ℝ) * τ) ∘ₘ μ) := inferInstance
    rw [bind_ulaKernel_const c hτ, bind_ulaKernel_const c hmτ, bind_ulaKernel_const c hsucc,
      Measure.conv_assoc]
    have hS1 : ((2 * ((m : ℝ) * τ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by positivity)
    have hS2 : ((2 * τ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by positivity)
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
      (-(((m : ℝ) * τ) • c)) (-(τ • c)) hS1 hS2]
    congr 2
    · rw [← neg_add, ← add_smul]
      push_cast
      ring_nf
    · rw [← add_smul]
      push_cast
      ring_nf

/-- **Unmarked constant-drift base case for ULA discretization (`L = 0`) under standard Lean
axioms**: when `g` is constant (`g x = c`), `m` steps of `ulaKernel g τ` coincide identically
with `langevinSemigroup g (m * τ)` starting from any probability measure `μ`, so their total
variation distance vanishes. -/
theorem durmusMoulines_ula_langevin_tvDist_const_drift {d : ℕ} (c : Euc(d))
    {τ : ℝ} (hτ : 0 ≤ τ) (μ : Measure (Euc(d))) [IsProbabilityMeasure μ] (m : ℕ) :
    tvDist ((ulaKernel (fun _ ↦ c) τ ^ m : Kernel (Euc(d)) (Euc(d))) ∘ₘ μ)
      ((langevinSemigroup (fun _ ↦ c) ((m : ℝ) * τ)) ∘ₘ μ) ≤ 0 := by
  have h1 := pow_comp_ulaKernel_const c hτ μ m
  have h2 := langevinSemigroup_const c (mul_nonneg (Nat.cast_nonneg m) hτ)
  rw [h1, h2, tvDist_self]

/-- **Drift-coercivity sharpness under standard Lean axioms**: on `EuclideanSpace ℝ (Fin 1)` with
zero drift `g = 0` (`c = ρ = 0`), the overdamped Langevin semigroup admits no invariant probability
measure `π₀`. -/
theorem not_invariant_langevinSemigroup_zero_drift :
    ¬ ∃ π₀ : Measure (Euc(1)), IsProbabilityMeasure π₀ ∧
      ∀ s : ℝ, 0 ≤ s → (langevinSemigroup (0 : Euc(1) → Euc(1)) s) ∘ₘ π₀ = π₀ := by
  rintro ⟨π₀, hprob, hinv⟩
  have hzero : (0 : Euc(1) → Euc(1)) = fun _ ↦ (0 : Euc(1)) := rfl
  have hstep : π₀ = π₀ ∗ multivariateGaussian (0 : Euc(1))
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have h1 := (hinv 1 zero_le_one).symm
    rw [hzero, langevinSemigroup_const (0 : Euc(1)) zero_le_one] at h1
    have h2 := bind_ulaKernel_const (0 : Euc(1)) zero_le_one π₀
    simpa only [smul_zero, neg_zero, mul_one] using h1.trans h2
  have hcf_zero : ∀ r : ℝ, r ≠ 0 →
      charFun π₀ (EuclideanSpace.single (0 : Fin 1) r) = 0 := by
    intro r hr
    let t : Euc(1) := EuclideanSpace.single (0 : Fin 1) r
    have hS : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by positivity)
    have hcf := congrArg (fun m : Measure (Euc(1)) ↦ charFun m t) hstep
    have hinner : ⟪t, (0 : Euc(1))⟫ = 0 := inner_zero_right t
    have hquad :
        dotProduct t.ofLp (Matrix.mulVec ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t.ofLp) =
        2 * r ^ 2 := by
      simp [t, dotProduct, Matrix.mulVec]
      ring
    have hγ : charFun (multivariateGaussian (0 : Euc(1))
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) t =
        Complex.exp (-((r ^ 2 : ℝ) : ℂ)) := by
      rw [charFun_multivariateGaussian hS, hinner]
      change Complex.exp (0 * Complex.I -
        ((dotProduct t.ofLp (Matrix.mulVec ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t.ofLp) : ℝ) :
          ℂ) / 2) = _
      rw [hquad]
      congr 1
      push_cast
      ring
    rw [charFun_conv, hγ] at hcf
    have hne : Complex.exp (-((r ^ 2 : ℝ) : ℂ)) ≠ 1 := by
      intro h1
      have habs := congrArg norm h1
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal, norm_one,
        Real.exp_eq_one_iff] at habs
      have : r = 0 := by nlinarith
      exact hr this
    have hprod : charFun π₀ t * (1 - Complex.exp (-((r ^ 2 : ℝ) : ℂ))) = 0 := by
      linear_combination hcf
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne.symm)
  have htend_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsingle_cont : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i; exact continuous_id)
  have htend_cf : Tendsto (fun n : ℕ ↦ charFun π₀ (EuclideanSpace.single (0 : Fin 1)
      (((n : ℝ) + 1)⁻¹))) atTop (𝓝 (charFun π₀ 0)) := by
    have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by simp
    rw [← h0]
    exact (continuous_charFun.comp hsingle_cont).continuousAt.tendsto.comp htend_r
  have hconst_zero : (fun n : ℕ ↦ charFun π₀ (EuclideanSpace.single (0 : Fin 1)
      (((n : ℝ) + 1)⁻¹))) = fun _ ↦ (0 : ℂ) := by
    ext n
    exact hcf_zero (((n : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity))
  rw [hconst_zero] at htend_cf
  have hlim : (0 : ℂ) = charFun π₀ 0 := tendsto_nhds_unique tendsto_const_nhds htend_cf
  rw [charFun_zero, probReal_univ, Complex.ofReal_one] at hlim
  exact zero_ne_one hlim

/-- **Lyapunov exponent sharpness (`α ≤ c / 2` vs `α > c`) under standard Lean axioms**: on
`EuclideanSpace ℝ (Fin 1)` with potential `U x = √(1 + ‖x‖ ^ 2)` (linear coercivity `c = 1`),
the normalized Gibbs measure `lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))` is a probability
measure, yet `y ↦ Real.exp (2 * U y)` fails to be integrable against it. -/
theorem not_integrable_exp_two_norm_lebesgueDensityMeasure_sqrt :
    let U : Euc(1) → ℝ := fun x ↦ √(1 + ‖x‖ ^ 2)
    Integrable (fun x ↦ Real.exp (-U x)) volume ∧
    ¬ Integrable (fun y ↦ Real.exp (2 * U y))
      (lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))) := by
  intro U
  have hU_cont : Continuous U := by fun_prop
  have hdom : Integrable (fun x : Euc(1) ↦ (2 : ℝ) * (1 + ‖x‖) ^ (-(2 : ℝ))) volume := by
    have hfin : (Module.finrank ℝ (Euc(1)) : ℝ) < (2 : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    exact (integrable_one_add_norm hfin).const_mul 2
  have hU_int : Integrable (fun x : Euc(1) ↦ Real.exp (-U x)) volume := by
    refine hdom.mono' (Real.continuous_exp.comp hU_cont.neg).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnorm_le_U : ‖x‖ ≤ U x := by
      exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hquad_le_exp : (1 + ‖x‖) ^ 2 ≤ 2 * Real.exp ‖x‖ := by
      have hsum := Real.sum_le_exp_of_nonneg (norm_nonneg x) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hsum
      linarith
    have hrpow : (1 + ‖x‖) ^ (-(2 : ℝ)) = ((1 + ‖x‖) ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    calc Real.exp (-U x)
        ≤ Real.exp (-‖x‖) := Real.exp_le_exp.mpr (neg_le_neg hnorm_le_U)
      _ = (Real.exp ‖x‖)⁻¹ := Real.exp_neg ‖x‖
      _ ≤ 2 * ((1 + ‖x‖) ^ 2)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          have hpos : (0 : ℝ) < (1 + ‖x‖) ^ 2 := by positivity
          calc (1 : ℝ) = ((1 + ‖x‖) ^ 2) * ((1 + ‖x‖) ^ 2)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
            _ ≤ (2 * Real.exp ‖x‖) * ((1 + ‖x‖) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right hquad_le_exp (inv_nonneg.mpr hpos.le)
            _ = (2 * ((1 + ‖x‖) ^ 2)⁻¹) * Real.exp ‖x‖ := by ring
      _ = 2 * (1 + ‖x‖) ^ (-(2 : ℝ)) := by rw [hrpow]
  refine ⟨hU_int, fun hint ↦ ?_⟩
  let Z : ℝ := ∫ y : Euc(1), Real.exp (-U y)
  have hZ : 0 < Z :=
    integral_pos_of_continuous_pos (Real.continuous_exp.comp hU_cont.neg)
      (fun _ ↦ Real.exp_pos _) hU_int
  have hmeas_dens : Measurable (fun x : Euc(1) ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-U x))) :=
    (measurable_const.mul (Real.continuous_exp.comp hU_cont.neg).measurable).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(volume : Measure (Euc(1))),
      ENNReal.ofReal (Z⁻¹ * Real.exp (-U x)) < ∞ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [lebesgueDensityMeasure_def, integrable_withDensity_iff hmeas_dens hlt] at hint
  have hnonneg : ∀ x : Euc(1), 0 ≤ Z⁻¹ * Real.exp (-U x) := fun x ↦
    mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le
  have hconst_int : Integrable (fun _ : Euc(1) ↦ Z⁻¹) volume := by
    refine hint.mono' aestronglyMeasurable_const (.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hnonneg x)]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hZ.le)]
    have h1 : Real.exp (2 * U x) * (Z⁻¹ * Real.exp (-U x)) = Z⁻¹ * Real.exp (U x) := by
      have : Real.exp (2 * U x) * Real.exp (-U x) = Real.exp (U x) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination Z⁻¹ * this
    rw [h1]
    have hexp_ge : 1 ≤ Real.exp (U x) := Real.one_le_exp (Real.sqrt_nonneg _)
    calc Z⁻¹ = Z⁻¹ * 1 := (mul_one _).symm
      _ ≤ Z⁻¹ * Real.exp (U x) := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hZ.le)
  have hfin_vol : IsFiniteMeasure (volume : Measure (Euc(1))) :=
    ((integrable_const_iff).mp hconst_int).resolve_left (inv_ne_zero hZ.ne')
  have huniv_top : (volume : Measure (Euc(1))) Set.univ = ∞ := by
    have h1 := (_root_.PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    have h2 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    simp only [Set.preimage_univ] at h1 h2
    calc (volume : Measure (Euc(1))) Set.univ
        = (volume : Measure (Fin 1 → ℝ)) Set.univ := h1.symm
      _ = (volume : Measure ℝ) Set.univ := h2
      _ = ∞ := Real.volume_univ
  exact hfin_vol.measure_univ_lt_top.ne huniv_top

end BaseCasesAndWitnesses

end ProbabilityTheory
