module

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Probability.Distributions.Gaussian.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Prior-Reversible Metropolis–Hastings, Preconditioned Crank–Nicolson, and Blockwise MwG

General measure-space prior-reversible Metropolis–Hastings (Tierney), the preconditioned
Crank–Nicolson (pCN) Gaussian MCMC kernel on real Banach spaces (Cotter–Roberts–Stuart–White), and
coordinate-block / Metropolis-within-Gibbs (MwG) stationarity theorems on product spaces:

1. **Prior-reversible Metropolis–Hastings**: potential-difference acceptance
   `ProbabilityTheory.gibbsAcceptProb`, detailed balance of `acceptRejectKernel` for density tilts
   `μ₀.withDensity L` under `μ₀`-reversible proposals
   (`ProbabilityTheory.isReversible_acceptRejectKernel_withDensity`), and reversibility/invariance
   for `ProbabilityTheory.gibbsPosterior`.
2. **Preconditioned Crank–Nicolson (pCN)**: affine proposal map `ProbabilityTheory.pcnProposalMap`,
   Markov proposal kernel `ProbabilityTheory.pcnProposalKernel`, Banach-space Gaussian reversibility
   `ProbabilityTheory.isReversible_pcnProposalKernel` via dual characteristic functions, and the pCN
   MCMC kernel `ProbabilityTheory.pcnKernel`.
3. **Coordinate-block lifts and Metropolis-within-Gibbs (MwG)**: block/product proposals
   `ProbabilityTheory.blockFirstProposal`, `ProbabilityTheory.blockSecondProposal`, and
   `ProbabilityTheory.jointProductProposal`, product-measure reversibility, two-block MwG scan
   `ProbabilityTheory.mwgKernel`, joint Gibbs kernel `ProbabilityTheory.jointGibbsKernel`, and
   hybrid base-measure density-prior block updates.
4. **Non-vacuity and sharpness witnesses**: positive pCN witness on `gaussianReal 0 1` and negative
   sharpness witness refuting invariance/reversibility of uncentered pCN on `gaussianReal 1 1`.

## Main declarations

* `ProbabilityTheory.gibbsAcceptProb`, `ProbabilityTheory.gibbsAcceptProb_eq_targetRatioAcceptProb`,
  `ProbabilityTheory.isReversible_acceptRejectKernel_withDensity`,
  `ProbabilityTheory.invariant_acceptRejectKernel_withDensity`,
  `ProbabilityTheory.gibbsPosterior_eq_smul_withDensity`,
  `ProbabilityTheory.isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior`,
  `ProbabilityTheory.invariant_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior`.
* `ProbabilityTheory.pcnProposalMap`, `ProbabilityTheory.pcnProposalKernel`,
  `ProbabilityTheory.isReversible_pcnProposalKernel`,
  `ProbabilityTheory.isReversible_pcnProposalKernel_zero`, `ProbabilityTheory.pcnKernel`,
  `ProbabilityTheory.isMarkovKernel_pcnKernel`,
  `ProbabilityTheory.isReversible_pcnKernel_gibbsPosterior`,
  `ProbabilityTheory.invariant_pcnKernel_gibbsPosterior`.
* `ProbabilityTheory.blockFirstProposal`, `ProbabilityTheory.blockSecondProposal`,
  `ProbabilityTheory.jointProductProposal`, `ProbabilityTheory.isReversible_jointProductProposal`,
  `ProbabilityTheory.isReversible_blockFirstProposal`,
  `ProbabilityTheory.isReversible_blockSecondProposal`, `ProbabilityTheory.mwgKernel`,
  `ProbabilityTheory.isMarkovKernel_mwgKernel`,
  `ProbabilityTheory.invariant_mwgKernel_gibbsPosterior`, `ProbabilityTheory.jointGibbsKernel`,
  `ProbabilityTheory.isMarkovKernel_jointGibbsKernel`,
  `ProbabilityTheory.isReversible_jointGibbsKernel_gibbsPosterior`,
  `ProbabilityTheory.invariant_jointGibbsKernel_gibbsPosterior`,
  `ProbabilityTheory.isReversible_blockFirst_withDensity_gibbsPosterior`,
  `ProbabilityTheory.invariant_hybridMwg_gibbsPosterior`.
* `ProbabilityTheory.pcnKernel_gaussianReal_witness`,
  `ProbabilityTheory.not_invariant_pcnProposalKernel_uncentered`,
  `ProbabilityTheory.not_isReversible_pcnProposalKernel_uncentered`.

## References

* Sohail Reddy, *Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo:
  Coupling Stochastic Partial Differential Equation and The Karhunen-Loève Decomposition*,
  arXiv:2503.13830 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PriorReversibleMH

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

section GibbsAcceptProb

variable {Θ : Type*}

/-- The Boltzmann–Gibbs potential-difference acceptance probability
$\alpha_\Phi(\theta, \theta') = \min\bigl(1, \exp(\Phi(\theta) - \Phi(\theta'))\bigr)$
valued in $[0, \infty]$. -/
noncomputable def gibbsAcceptProb (Φ : Θ → ℝ) (θ θ' : Θ) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (Real.exp (Φ θ - Φ θ')))

/-- Definitional unfolding of `ProbabilityTheory.gibbsAcceptProb`. -/
theorem gibbsAcceptProb_def (Φ : Θ → ℝ) :
    gibbsAcceptProb Φ = fun θ θ' ↦ ENNReal.ofReal (min 1 (Real.exp (Φ θ - Φ θ'))) := rfl

@[simp, grind =]
theorem gibbsAcceptProb_apply (Φ : Θ → ℝ) (θ θ' : Θ) :
    gibbsAcceptProb Φ θ θ' = ENNReal.ofReal (min 1 (Real.exp (Φ θ - Φ θ'))) := rfl

/-- For every potential $\Phi$ and states $\theta, \theta'$, the Gibbs acceptance probability is
at most $1$. -/
theorem gibbsAcceptProb_le_one (Φ : Θ → ℝ) (θ θ' : Θ) : gibbsAcceptProb Φ θ θ' ≤ 1 := by
  rw [gibbsAcceptProb_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (min_le_left 1 _)

/-- Every self-transition is accepted with probability $1$ under
`ProbabilityTheory.gibbsAcceptProb`. -/
theorem gibbsAcceptProb_self (Φ : Θ → ℝ) (θ : Θ) : gibbsAcceptProb Φ θ θ = 1 := by
  simp [gibbsAcceptProb_apply]

/-- Shifting $\Phi$ by an additive constant leaves `ProbabilityTheory.gibbsAcceptProb` unchanged. -/
theorem gibbsAcceptProb_add_const (Φ : Θ → ℝ) (c : ℝ) (θ θ' : Θ) :
    gibbsAcceptProb (fun x ↦ Φ x + c) θ θ' = gibbsAcceptProb Φ θ θ' := by
  simp [gibbsAcceptProb_apply]

/-- Joint measurability of `ProbabilityTheory.gibbsAcceptProb` for any measurable potential $\Phi$.
-/
theorem measurable_uncurry_gibbsAcceptProb [MeasurableSpace Θ] {Φ : Θ → ℝ} (hΦ : Measurable Φ) :
    Measurable (Function.uncurry (gibbsAcceptProb Φ)) :=
  ENNReal.measurable_ofReal.comp (measurable_const.min
    (Real.measurable_exp.comp ((hΦ.comp measurable_fst).sub (hΦ.comp measurable_snd))))

/-- Identification of `ProbabilityTheory.gibbsAcceptProb` with
`ProbabilityTheory.targetRatioAcceptProb` for the unnormalized Gibbs likelihood
$L(\theta) = \exp(-\Phi(\theta))$. -/
theorem gibbsAcceptProb_eq_targetRatioAcceptProb (Φ : Θ → ℝ) (θ θ' : Θ) :
    gibbsAcceptProb Φ θ θ' =
      targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) θ θ' := by
  have hpos : 0 < Real.exp (-Φ θ) := Real.exp_pos (-Φ θ)
  have hne : ENNReal.ofReal (Real.exp (-Φ θ)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpos
  rw [targetRatioAcceptProb_of_ne_zero (π := fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) hne,
    ← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ← Real.exp_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, gibbsAcceptProb_apply]

end GibbsAcceptProb

section GeneralPriorReversible

variable {Θ : Type*} [MeasurableSpace Θ]

/-- **General Prior-Reversible Metropolis–Hastings Theorem (Tierney)**: if a finite proposal kernel
$P$ is reversible with respect to a $\sigma$-finite reference measure $\mu_0$ and $L : \Theta \to
[0, \infty]$ is a finite-valued measurable likelihood function, then the accept–reject kernel
`acceptRejectKernel P (targetRatioAcceptProb L)` is reversible with respect to
$\mu_0.\mathrm{withDensity}(L)$. -/
theorem isReversible_acceptRejectKernel_withDensity {P : Kernel Θ Θ} [IsFiniteKernel P]
    {μ₀ : Measure Θ} [SigmaFinite μ₀] (hP_rev : P.IsReversible μ₀) {L : Θ → ℝ≥0∞}
    (hL : Measurable L) (hL_top : ∀ θ, L θ ≠ ⊤) :
    (acceptRejectKernel P (targetRatioAcceptProb L)).IsReversible (μ₀.withDensity L) := by
  have hα : Measurable (Function.uncurry (targetRatioAcceptProb L)) :=
    measurable_uncurry_targetRatioAcceptProb hL
  have hmin_meas : Measurable (fun p : Θ × Θ ↦ min (L p.1) (L p.2)) :=
    (hL.comp measurable_fst).min (hL.comp measurable_snd)
  refine isReversible_acceptRejectKernel_of_accepted hα fun A B hA hB ↦ ?_
  have h_eq : ∀ {S T : Set Θ}, MeasurableSet S → MeasurableSet T →
      (∫⁻ θ in S, ∫⁻ θ' in T, targetRatioAcceptProb L θ θ' ∂(P θ) ∂(μ₀.withDensity L)) =
        ∫⁻ p in S ×ˢ T, min (L p.1) (L p.2) ∂(μ₀ ⊗ₘ P) := fun {S T} hS hT ↦ by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μ₀ hL
      (hα.setLIntegral_kernel_prod_right hT) hS]
    simp only [Pi.mul_apply]
    have hpull :
        (∫⁻ θ in S, L θ * ∫⁻ θ' in T, targetRatioAcceptProb L θ θ' ∂(P θ) ∂μ₀) =
          ∫⁻ θ in S, ∫⁻ θ' in T, min (L θ) (L θ') ∂(P θ) ∂μ₀ := by
      refine lintegral_congr fun θ ↦ ?_
      rw [← lintegral_const_mul (L θ) hα.of_uncurry_left]
      exact lintegral_congr fun θ' ↦ mul_targetRatioAcceptProb_eq_min (hL_top θ)
    rw [hpull, Measure.setLIntegral_compProd (f := fun p : Θ × Θ ↦ min (L p.1) (L p.2))
      hmin_meas hS hT]
  rw [h_eq hA hB, h_eq hB hA]
  have hswap : (μ₀ ⊗ₘ P).map Prod.swap = μ₀ ⊗ₘ P :=
    isReversible_iff_map_swap_compProd.mp hP_rev
  conv_lhs => rw [← hswap]
  rw [setLIntegral_map (hA.prod hB) hmin_meas measurable_swap, preimage_swap_prod]
  exact lintegral_congr fun p ↦ min_comm (L p.2) (L p.1)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of $\mu_0.\mathrm{withDensity}(L)$ under
`acceptRejectKernel P (targetRatioAcceptProb L)` for any $\mu_0$-reversible Markov proposal $P$. -/
theorem invariant_acceptRejectKernel_withDensity {P : Kernel Θ Θ} [IsMarkovKernel P]
    {μ₀ : Measure Θ} [SigmaFinite μ₀] (hP_rev : P.IsReversible μ₀) {L : Θ → ℝ≥0∞}
    (hL : Measurable L) (hL_top : ∀ θ, L θ ≠ ⊤) :
    (acceptRejectKernel P (targetRatioAcceptProb L)).Invariant (μ₀.withDensity L) := by
  have : IsMarkovKernel (acceptRejectKernel P (targetRatioAcceptProb L)) :=
    isMarkovKernel_acceptRejectKernel P (measurable_uncurry_targetRatioAcceptProb hL)
      (targetRatioAcceptProb_le_one L)
  exact (isReversible_acceptRejectKernel_withDensity hP_rev hL hL_top).invariant

/-- Representation of `ProbabilityTheory.gibbsPosterior` as a scalar multiple of the unnormalized
Gibbs tilt $\mu_0.\mathrm{withDensity}(\theta \mapsto \mathrm{ofReal}(\exp(-\Phi(\theta))))$. -/
theorem gibbsPosterior_eq_smul_withDensity (μ₀ : Measure Θ) {Φ : Θ → ℝ} (hΦ : Measurable Φ) :
    gibbsPosterior μ₀ Φ =
      ENNReal.ofReal (gibbsPartition μ₀ Φ)⁻¹ •
        μ₀.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ))) := by
  have hZ_nn : 0 ≤ (gibbsPartition μ₀ Φ)⁻¹ := by
    rw [gibbsPartition_eq_integral]
    exact inv_nonneg.mpr (integral_nonneg fun _ ↦ Real.exp_nonneg _)
  have hL_meas : Measurable (fun θ ↦ ENNReal.ofReal (Real.exp (-Φ θ))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)
  rw [gibbsPosterior_def, weightedGibbsPosterior_def, ← withDensity_smul _ hL_meas]
  refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hZ_nn, ← gibbsDensity_apply,
    gibbsDensity_def]

/-- Detailed balance of the prior-reversible accept–reject kernel with Gibbs acceptance probability
`ProbabilityTheory.gibbsAcceptProb` with respect to `ProbabilityTheory.gibbsPosterior`. -/
theorem isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    {P : Kernel Θ Θ} [IsFiniteKernel P] {μ₀ : Measure Θ} [SigmaFinite μ₀]
    (hP_rev : P.IsReversible μ₀) {Φ : Θ → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel P (gibbsAcceptProb Φ)).IsReversible (gibbsPosterior μ₀ Φ) := by
  have hα : gibbsAcceptProb Φ =
      targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) :=
    funext₂ (gibbsAcceptProb_eq_targetRatioAcceptProb Φ)
  have hL_meas : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)
  rw [hα, gibbsPosterior_eq_smul_withDensity μ₀ hΦ]
  exact isReversible_smul_measure
    (isReversible_acceptRejectKernel_withDensity hP_rev hL_meas fun _ ↦ ENNReal.ofReal_ne_top) _

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of `ProbabilityTheory.gibbsPosterior` under
`acceptRejectKernel P (gibbsAcceptProb Φ)` for any $\mu_0$-reversible Markov proposal $P$. -/
theorem invariant_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    {P : Kernel Θ Θ} [IsMarkovKernel P] {μ₀ : Measure Θ} [SigmaFinite μ₀]
    (hP_rev : P.IsReversible μ₀) {Φ : Θ → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel P (gibbsAcceptProb Φ)).Invariant (gibbsPosterior μ₀ Φ) := by
  have : IsMarkovKernel (acceptRejectKernel P (gibbsAcceptProb Φ)) :=
    isMarkovKernel_acceptRejectKernel P (measurable_uncurry_gibbsAcceptProb hΦ)
      (gibbsAcceptProb_le_one Φ)
  exact (isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior hP_rev hΦ).invariant

end GeneralPriorReversible

end ProbabilityTheory

end PriorReversibleMH

section PreconditionedCrankNicolson

open MeasureTheory Complex
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section PCNMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The affine preconditioned Crank–Nicolson (pCN) proposal map centered at mean $m \in E$ with
step-size parameter $\beta \in \mathbb{R}$:
$(x, \xi) \mapsto m + \sqrt{1 - \beta^2}\,(x - m) + \beta\,(\xi - m)$. -/
noncomputable def pcnProposalMap (β : ℝ) (m x ξ : E) : E :=
  m + √(1 - β ^ 2) • (x - m) + β • (ξ - m)

/-- Definitional unfolding of `ProbabilityTheory.pcnProposalMap`. -/
theorem pcnProposalMap_def (β : ℝ) (m : E) :
    pcnProposalMap β m = fun x ξ ↦ m + √(1 - β ^ 2) • (x - m) + β • (ξ - m) := rfl

@[simp, grind =]
theorem pcnProposalMap_apply (β : ℝ) (m x ξ : E) :
    pcnProposalMap β m x ξ = m + √(1 - β ^ 2) • (x - m) + β • (ξ - m) := rfl

/-- Evaluation of `ProbabilityTheory.pcnProposalMap` at center $m = 0$. -/
theorem pcnProposalMap_zero_mean (β : ℝ) (x ξ : E) :
    pcnProposalMap β 0 x ξ = √(1 - β ^ 2) • x + β • ξ := by simp [pcnProposalMap_apply]

/-- At step size $\beta = 0$, `ProbabilityTheory.pcnProposalMap` returns the current state $x$. -/
theorem pcnProposalMap_zero_step (m x ξ : E) : pcnProposalMap 0 m x ξ = x := by
  simp [pcnProposalMap_apply]

/-- At step size $\beta = 1$, `ProbabilityTheory.pcnProposalMap` returns the fresh draw $\xi$. -/
theorem pcnProposalMap_one_step (m x ξ : E) : pcnProposalMap 1 m x ξ = ξ := by
  simp [pcnProposalMap_apply]

/-- Affine decomposition of `ProbabilityTheory.pcnProposalMap` as a linear combination of $(x, \xi)$
plus a constant mean shift $(1 - \sqrt{1 - \beta^2} - \beta)\,m$. -/
theorem pcnProposalMap_eq_linear_add_const (β : ℝ) (m x ξ : E) :
    pcnProposalMap β m x ξ =
      (√(1 - β ^ 2) • x + β • ξ) + (1 - √(1 - β ^ 2) - β) • m := by
  rw [pcnProposalMap_apply, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]; abel

end PCNMap

section PCNKernelDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- The preconditioned Crank–Nicolson (pCN) proposal transition kernel on $E$ driven by prior
measure $\mu_0$, step size $\beta \in \mathbb{R}$, and center $m \in E$, defined as the pushforward
of $\mathrm{id} \times_k \mathrm{const}(\mu_0)$ along `ProbabilityTheory.pcnProposalMap`. -/
noncomputable def pcnProposalKernel (μ₀ : Measure E) (β : ℝ) (m : E) : Kernel E E :=
  Kernel.map (Kernel.id ×ₖ Kernel.const E μ₀) (fun p ↦ pcnProposalMap β m p.1 p.2)

/-- Definitional unfolding of `ProbabilityTheory.pcnProposalKernel`. -/
theorem pcnProposalKernel_def (μ₀ : Measure E) (β : ℝ) (m : E) :
    pcnProposalKernel μ₀ β m =
      Kernel.map (Kernel.id ×ₖ Kernel.const E μ₀) (fun p ↦ pcnProposalMap β m p.1 p.2) := rfl

/-- The preconditioned Crank–Nicolson (pCN) Metropolis–Hastings kernel on $E$ with Gaussian prior
$\mu_0$, step size $\beta$, center $m$, and misfit potential $\Phi : E \to \mathbb{R}$. -/
noncomputable def pcnKernel (μ₀ : Measure E) (β : ℝ) (m : E) (Φ : E → ℝ) : Kernel E E :=
  acceptRejectKernel (pcnProposalKernel μ₀ β m) (gibbsAcceptProb Φ)

/-- Definitional unfolding of `ProbabilityTheory.pcnKernel`. -/
theorem pcnKernel_def (μ₀ : Measure E) (β : ℝ) (m : E) (Φ : E → ℝ) :
    pcnKernel μ₀ β m Φ = acceptRejectKernel (pcnProposalKernel μ₀ β m) (gibbsAcceptProb Φ) := rfl

end PCNKernelDefs

section PCNContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint continuity of `ProbabilityTheory.pcnProposalMap` on $E \times E$. -/
@[fun_prop]
theorem continuous_pcnProposalMap (β : ℝ) (m : E) :
    Continuous (fun p : E × E ↦ pcnProposalMap β m p.1 p.2) := by
  simp_rw [pcnProposalMap_apply]; fun_prop

end PCNContinuity

section PCNMeasureProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Joint measurability of `ProbabilityTheory.pcnProposalMap` on a second-countable real normed
space. -/
@[fun_prop]
theorem measurable_pcnProposalMap [SecondCountableTopology E] (β : ℝ) (m : E) :
    Measurable (fun p : E × E ↦ pcnProposalMap β m p.1 p.2) :=
  (continuous_pcnProposalMap β m).measurable

@[simp, grind =]
theorem pcnProposalKernel_apply [SecondCountableTopology E] (μ₀ : Measure E) [SFinite μ₀]
    (β : ℝ) (m x : E) :
    pcnProposalKernel μ₀ β m x = μ₀.map (pcnProposalMap β m x) := by
  have hm := measurable_pcnProposalMap (E := E) β m
  rw [pcnProposalKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

/-- For any measure $\mu_0$ on a real normed Borel space, `ProbabilityTheory.pcnProposalKernel` is
an s-finite kernel. -/
instance instIsSFiniteKernelPcnProposalKernel (μ₀ : Measure E) (β : ℝ) (m : E) :
    IsSFiniteKernel (pcnProposalKernel μ₀ β m) :=
  inferInstanceAs (IsSFiniteKernel
    (Kernel.map (Kernel.id ×ₖ Kernel.const E μ₀) (fun p ↦ pcnProposalMap β m p.1 p.2)))

/-- For any probability measure $\mu_0$ on a second-countable real normed space,
`ProbabilityTheory.pcnProposalKernel` is a Markov kernel. -/
instance instIsMarkovKernelPcnProposalKernel [SecondCountableTopology E] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (β : ℝ) (m : E) :
    IsMarkovKernel (pcnProposalKernel μ₀ β m) :=
  Kernel.IsMarkovKernel.map _ (measurable_pcnProposalMap β m)

/-- For any probability measure $\mu_0$ and measurable potential $\Phi$ on a second-countable real
normed space, `ProbabilityTheory.pcnKernel` is a Markov kernel. -/
theorem isMarkovKernel_pcnKernel [SecondCountableTopology E] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (β : ℝ) (m : E) {Φ : E → ℝ} (hΦ : Measurable Φ) :
    IsMarkovKernel (pcnKernel μ₀ β m Φ) :=
  isMarkovKernel_acceptRejectKernel (pcnProposalKernel μ₀ β m)
    (measurable_uncurry_gibbsAcceptProb hΦ) (gibbsAcceptProb_le_one Φ)

private lemma compProd_pcnProposalKernel_eq_map [SecondCountableTopology E] (μ₀ : Measure E)
    [SFinite μ₀] (β : ℝ) (m : E) :
    μ₀ ⊗ₘ pcnProposalKernel μ₀ β m =
      (μ₀.prod μ₀).map (fun p : E × E ↦ (p.1, pcnProposalMap β m p.1 p.2)) := by
  have hT : Measurable (fun p : E × E ↦ (p.1, pcnProposalMap β m p.1 p.2)) :=
    measurable_fst.prodMk (measurable_pcnProposalMap β m)
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hT hs, Measure.prod_apply (hT hs)]
  refine lintegral_congr fun x ↦ ?_
  have hmx : Measurable (pcnProposalMap β m x) :=
    (measurable_pcnProposalMap β m).comp measurable_prodMk_left
  rw [pcnProposalKernel_apply, Measure.map_apply hmx (measurable_prodMk_left hs)]
  rfl

private lemma charFunDual_map_affine_prod [SecondCountableTopology E] [CompleteSpace E]
    (μ₀ : Measure E) [IsGaussian μ₀] (A : (E × E) →L[ℝ] (E × E)) (w : E × E)
    (L : StrongDual ℝ (E × E)) :
    charFunDual ((μ₀.prod μ₀).map (fun p : E × E ↦ A p + w)) L =
      Complex.exp
        ((((L.comp A).comp (.inl ℝ E E) (∫ x, x ∂μ₀) +
            (L.comp A).comp (.inr ℝ E E) (∫ x, x ∂μ₀) + L w : ℝ) : ℂ) * I -
          ((Var[(L.comp A).comp (.inl ℝ E E); μ₀] +
            Var[(L.comp A).comp (.inr ℝ E E); μ₀] : ℝ) : ℂ) / 2) := by
  have hmap : (μ₀.prod μ₀).map (fun p : E × E ↦ A p + w) =
      ((μ₀.prod μ₀).map A).map (· + w) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap, charFunDual_map_add_const, charFunDual_map, charFunDual_prod,
    IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, ← Complex.exp_add, ← Complex.exp_add,
    integral_complex_ofReal, integral_complex_ofReal,
    IsGaussian.integral_dual, IsGaussian.integral_dual]
  congr 1
  simp only [Complex.ofReal_add]
  ring

/-- **Reversibility of the pCN Gaussian proposal kernel (Cotter–Roberts–Stuart–White)**: on any
second-countable real Banach space $E$, for any Gaussian measure $\mu_0$ with mean
$m = \int x\,\mathrm{d}\mu_0(x)$ and any step size $\beta \in [-1, 1]$, the affine pCN proposal
kernel `pcnProposalKernel μ₀ β (∫ x, x ∂μ₀)` is reversible with respect to $\mu_0$. -/
theorem isReversible_pcnProposalKernel [SecondCountableTopology E] [CompleteSpace E]
    {μ₀ : Measure E} [IsGaussian μ₀] {β : ℝ} (hβ : |β| ≤ 1) :
    (pcnProposalKernel μ₀ β (∫ x, x ∂μ₀)).IsReversible μ₀ := by
  set m : E := ∫ x, x ∂μ₀
  set c : ℝ := √(1 - β ^ 2)
  have hβ_sq : β ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg β) hβ 2
    rwa [sq_abs, one_pow] at h1
  have hc_sq : c ^ 2 + β ^ 2 = 1 := by
    dsimp [c]; rw [Real.sq_sqrt (sub_nonneg.mpr hβ_sq)]; ring
  set v : E := (1 - c - β) • m
  let A₁ : (E × E) →L[ℝ] (E × E) :=
    (ContinuousLinearMap.fst ℝ E E).prod
      (c • ContinuousLinearMap.fst ℝ E E + β • ContinuousLinearMap.snd ℝ E E)
  let A₂ : (E × E) →L[ℝ] (E × E) :=
    (c • ContinuousLinearMap.fst ℝ E E + β • ContinuousLinearMap.snd ℝ E E).prod
      (ContinuousLinearMap.fst ℝ E E)
  have hT₁ : (fun p : E × E ↦ (p.1, pcnProposalMap β m p.1 p.2)) =
      fun p : E × E ↦ A₁ p + ((0 : E), v) := by
    funext ⟨x, ξ⟩
    refine Prod.ext (by simp [A₁]) ?_
    simpa [A₁, v, c] using pcnProposalMap_eq_linear_add_const β m x ξ
  have hT₂ : Prod.swap ∘ (fun p : E × E ↦ (p.1, pcnProposalMap β m p.1 p.2)) =
      fun p : E × E ↦ A₂ p + (v, (0 : E)) := by
    funext ⟨x, ξ⟩
    refine Prod.ext ?_ (by simp [A₂])
    simpa [A₂, v, c] using pcnProposalMap_eq_linear_add_const β m x ξ
  refine isReversible_of_map_swap_compProd ?_
  rw [compProd_pcnProposalKernel_eq_map,
    Measure.map_map measurable_swap (measurable_fst.prodMk (measurable_pcnProposalMap β m)),
    hT₂, hT₁]
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_map_affine_prod, charFunDual_map_affine_prod]
  let L₁ : StrongDual ℝ E := L.comp (.inl ℝ E E)
  let L₂ : StrongDual ℝ E := L.comp (.inr ℝ E E)
  have hA₁_l : (L.comp A₁).comp (.inl ℝ E E) = L₁ + c • L₂ := by
    ext x; change L (x, c • x + β • (0 : E)) = L (x, 0) + c * L (0, x)
    have hsplit : (x, c • x + β • (0 : E)) = (x, (0 : E)) + c • ((0 : E), x) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hA₁_r : (L.comp A₁).comp (.inr ℝ E E) = β • L₂ := by
    ext ξ; change L (0, c • (0 : E) + β • ξ) = β * L (0, ξ)
    have hsplit : ((0 : E), c • (0 : E) + β • ξ) = β • ((0 : E), ξ) := by ext <;> simp
    rw [hsplit, map_smul, smul_eq_mul]
  have hA₂_l : (L.comp A₂).comp (.inl ℝ E E) = c • L₁ + L₂ := by
    ext x; change L (c • x + β • (0 : E), x) = c * L (x, 0) + L (0, x)
    have hsplit : (c • x + β • (0 : E), x) = c • (x, (0 : E)) + ((0 : E), x) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  have hA₂_r : (L.comp A₂).comp (.inr ℝ E E) = β • L₁ := by
    ext ξ; change L (c • (0 : E) + β • ξ, 0) = β * L (ξ, 0)
    have hsplit : (c • (0 : E) + β • ξ, (0 : E)) = β • (ξ, (0 : E)) := by ext <;> simp
    rw [hsplit, map_smul, smul_eq_mul]
  have hw₁ : L ((0 : E), v) = (1 - c - β) * L₂ m := by
    have hsplit : ((0 : E), v) = (1 - c - β) • ((0 : E), m) := by ext <;> simp [v]
    rw [hsplit, map_smul, smul_eq_mul]; rfl
  have hw₂ : L (v, (0 : E)) = (1 - c - β) * L₁ m := by
    have hsplit : (v, (0 : E)) = (1 - c - β) • (m, (0 : E)) := by ext <;> simp [v]
    rw [hsplit, map_smul, smul_eq_mul]; rfl
  have hmem₁ : MemLp L₁ 2 μ₀ := IsGaussian.memLp_dual μ₀ L₁ 2 (by simp)
  have hmem₂ : MemLp L₂ 2 μ₀ := IsGaussian.memLp_dual μ₀ L₂ 2 (by simp)
  have hmean_eq :
      (L.comp A₂).comp (.inl ℝ E E) m + (L.comp A₂).comp (.inr ℝ E E) m + L (v, (0 : E)) =
        (L.comp A₁).comp (.inl ℝ E E) m + (L.comp A₁).comp (.inr ℝ E E) m + L ((0 : E), v) := by
    rw [hA₁_l, hA₁_r, hA₂_l, hA₂_r, hw₁, hw₂]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hvar_eq :
      Var[(L.comp A₂).comp (.inl ℝ E E); μ₀] + Var[(L.comp A₂).comp (.inr ℝ E E); μ₀] =
        Var[(L.comp A₁).comp (.inl ℝ E E); μ₀] + Var[(L.comp A₁).comp (.inr ℝ E E); μ₀] := by
    rw [hA₁_l, hA₁_r, hA₂_l, hA₂_r]; simp only [FunLike.coe_add, FunLike.coe_smul]
    rw [variance_add (hmem₁.const_smul c) hmem₂, variance_add hmem₁ (hmem₂.const_smul c),
      variance_smul, variance_smul, variance_smul, variance_smul, covariance_smul_left,
      covariance_smul_right]; grind
  rw [show ∫ x, x ∂μ₀ = m from rfl, hmean_eq, hvar_eq]

/-- Centered specialization of `ProbabilityTheory.isReversible_pcnProposalKernel`: when $\mu_0$ is
a centered Gaussian measure ($\int x\,\mathrm{d}\mu_0(x) = 0$) and $|\beta| \le 1$, the centered
pCN proposal kernel `pcnProposalKernel μ₀ β 0` is reversible with respect to $\mu_0$. -/
theorem isReversible_pcnProposalKernel_zero [SecondCountableTopology E] [CompleteSpace E]
    {μ₀ : Measure E} [IsGaussian μ₀] (hmean : ∫ x, x ∂μ₀ = 0) {β : ℝ} (hβ : |β| ≤ 1) :
    (pcnProposalKernel μ₀ β 0).IsReversible μ₀ := by
  rw [← hmean]; exact isReversible_pcnProposalKernel hβ

/-- Detailed balance of `ProbabilityTheory.pcnKernel` with respect to
`ProbabilityTheory.gibbsPosterior` for any Gaussian prior $\mu_0$ on a second-countable real Banach
space, step size $|\beta| \le 1$, and measurable potential $\Phi$. -/
theorem isReversible_pcnKernel_gibbsPosterior [SecondCountableTopology E] [CompleteSpace E]
    {μ₀ : Measure E} [IsGaussian μ₀] {β : ℝ} (hβ : |β| ≤ 1) {Φ : E → ℝ} (hΦ : Measurable Φ) :
    (pcnKernel μ₀ β (∫ x, x ∂μ₀) Φ).IsReversible (gibbsPosterior μ₀ Φ) :=
  isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_pcnProposalKernel hβ) hΦ

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of `ProbabilityTheory.gibbsPosterior` under
`ProbabilityTheory.pcnKernel` for any Gaussian prior $\mu_0$ on a second-countable real Banach
space, step size $|\beta| \le 1$, and measurable potential $\Phi$. -/
theorem invariant_pcnKernel_gibbsPosterior [SecondCountableTopology E] [CompleteSpace E]
    {μ₀ : Measure E} [IsGaussian μ₀] {β : ℝ} (hβ : |β| ≤ 1) {Φ : E → ℝ} (hΦ : Measurable Φ) :
    (pcnKernel μ₀ β (∫ x, x ∂μ₀) Φ).Invariant (gibbsPosterior μ₀ Φ) := by
  have : IsMarkovKernel (pcnKernel μ₀ β (∫ x, x ∂μ₀) Φ) :=
    isMarkovKernel_pcnKernel μ₀ β (∫ x, x ∂μ₀) hΦ
  exact (isReversible_pcnKernel_gibbsPosterior hβ hΦ).invariant

/-- Centered specialization of `ProbabilityTheory.isReversible_pcnKernel_gibbsPosterior`. -/
theorem isReversible_pcnKernel_zero_gibbsPosterior [SecondCountableTopology E] [CompleteSpace E]
    {μ₀ : Measure E} [IsGaussian μ₀] (hmean : ∫ x, x ∂μ₀ = 0) {β : ℝ} (hβ : |β| ≤ 1)
    {Φ : E → ℝ} (hΦ : Measurable Φ) :
    (pcnKernel μ₀ β 0 Φ).IsReversible (gibbsPosterior μ₀ Φ) := by
  rw [← hmean]; exact isReversible_pcnKernel_gibbsPosterior hβ hΦ

/-- Centered specialization of `ProbabilityTheory.invariant_pcnKernel_gibbsPosterior`. -/
theorem invariant_pcnKernel_zero_gibbsPosterior [SecondCountableTopology E] [CompleteSpace E]
    {μ₀ : Measure E} [IsGaussian μ₀] (hmean : ∫ x, x ∂μ₀ = 0) {β : ℝ} (hβ : |β| ≤ 1)
    {Φ : E → ℝ} (hΦ : Measurable Φ) :
    (pcnKernel μ₀ β 0 Φ).Invariant (gibbsPosterior μ₀ Φ) := by
  rw [← hmean]; exact invariant_pcnKernel_gibbsPosterior hβ hΦ

end PCNMeasureProperties

end ProbabilityTheory

end PreconditionedCrankNicolson

/-! ### Part 3: Coordinate-block lifts, joint proposals, and Metropolis-within-Gibbs (MwG) -/

section BlockwiseMwG

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

section BlockProposals

variable {Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]

/-- Coordinate-block lift of a proposal kernel $P_1$ on $\Theta_1$ to the product space
$\Theta_1 \times \Theta_2$, proposing $\theta_1' \sim P_1(\theta_1, \cdot)$ while holding the
second coordinate fixed via $\delta_{\theta_2}$. -/
noncomputable def blockFirstProposal (P₁ : Kernel Θ₁ Θ₁) : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂) :=
  P₁ ∥ₖ Kernel.id

/-- Definitional unfolding of `ProbabilityTheory.blockFirstProposal`. -/
theorem blockFirstProposal_def (P₁ : Kernel Θ₁ Θ₁) :
    (blockFirstProposal P₁ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) = P₁ ∥ₖ Kernel.id := rfl

@[simp, grind =]
theorem blockFirstProposal_apply (P₁ : Kernel Θ₁ Θ₁) [IsSFiniteKernel P₁] (p : Θ₁ × Θ₂) :
    blockFirstProposal P₁ p = (P₁ p.1).prod (Measure.dirac p.2) := by
  rw [blockFirstProposal_def, Kernel.parallelComp_apply, Kernel.id_apply]

/-- `ProbabilityTheory.blockFirstProposal` is always s-finite. -/
instance instIsSFiniteKernelBlockFirstProposal (P₁ : Kernel Θ₁ Θ₁) :
    IsSFiniteKernel (blockFirstProposal P₁ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) :=
  inferInstanceAs (IsSFiniteKernel (P₁ ∥ₖ Kernel.id))

/-- `ProbabilityTheory.blockFirstProposal` preserves finiteness of proposal kernels. -/
instance instIsFiniteKernelBlockFirstProposal (P₁ : Kernel Θ₁ Θ₁) [IsFiniteKernel P₁] :
    IsFiniteKernel (blockFirstProposal P₁ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) :=
  inferInstanceAs (IsFiniteKernel (P₁ ∥ₖ Kernel.id))

/-- `ProbabilityTheory.blockFirstProposal` preserves the Markov property. -/
instance instIsMarkovKernelBlockFirstProposal (P₁ : Kernel Θ₁ Θ₁) [IsMarkovKernel P₁] :
    IsMarkovKernel (blockFirstProposal P₁ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) :=
  inferInstanceAs (IsMarkovKernel (P₁ ∥ₖ Kernel.id))

/-- Coordinate-block lift of a proposal kernel $P_2$ on $\Theta_2$ to the product space
$\Theta_1 \times \Theta_2$, holding the first coordinate fixed via $\delta_{\theta_1}$ while
proposing $\theta_2' \sim P_2(\theta_2, \cdot)$. -/
noncomputable def blockSecondProposal (P₂ : Kernel Θ₂ Θ₂) : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂) :=
  Kernel.id ∥ₖ P₂

/-- Definitional unfolding of `ProbabilityTheory.blockSecondProposal`. -/
theorem blockSecondProposal_def (P₂ : Kernel Θ₂ Θ₂) :
    (blockSecondProposal P₂ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) = Kernel.id ∥ₖ P₂ := rfl

@[simp, grind =]
theorem blockSecondProposal_apply (P₂ : Kernel Θ₂ Θ₂) [IsSFiniteKernel P₂] (p : Θ₁ × Θ₂) :
    blockSecondProposal P₂ p = (Measure.dirac p.1).prod (P₂ p.2) := by
  rw [blockSecondProposal_def, Kernel.parallelComp_apply, Kernel.id_apply]

/-- `ProbabilityTheory.blockSecondProposal` is always s-finite. -/
instance instIsSFiniteKernelBlockSecondProposal (P₂ : Kernel Θ₂ Θ₂) :
    IsSFiniteKernel (blockSecondProposal P₂ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) :=
  inferInstanceAs (IsSFiniteKernel (Kernel.id ∥ₖ P₂))

/-- `ProbabilityTheory.blockSecondProposal` preserves finiteness of proposal kernels. -/
instance instIsFiniteKernelBlockSecondProposal (P₂ : Kernel Θ₂ Θ₂) [IsFiniteKernel P₂] :
    IsFiniteKernel (blockSecondProposal P₂ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) :=
  inferInstanceAs (IsFiniteKernel (Kernel.id ∥ₖ P₂))

/-- `ProbabilityTheory.blockSecondProposal` preserves the Markov property. -/
instance instIsMarkovKernelBlockSecondProposal (P₂ : Kernel Θ₂ Θ₂) [IsMarkovKernel P₂] :
    IsMarkovKernel (blockSecondProposal P₂ : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂)) :=
  inferInstanceAs (IsMarkovKernel (Kernel.id ∥ₖ P₂))

/-- Independent joint product proposal kernel on $\Theta_1 \times \Theta_2$, sending
$(\theta_1, \theta_2)$ to $P_1(\theta_1, \cdot) \otimes P_2(\theta_2, \cdot)$. -/
noncomputable def jointProductProposal (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂) :
    Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂) :=
  P₁ ∥ₖ P₂

/-- Definitional unfolding of `ProbabilityTheory.jointProductProposal`. -/
theorem jointProductProposal_def (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂) :
    jointProductProposal P₁ P₂ = P₁ ∥ₖ P₂ := rfl

@[simp, grind =]
theorem jointProductProposal_apply (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂)
    [IsSFiniteKernel P₁] [IsSFiniteKernel P₂] (p : Θ₁ × Θ₂) :
    jointProductProposal P₁ P₂ p = (P₁ p.1).prod (P₂ p.2) := by
  rw [jointProductProposal_def, Kernel.parallelComp_apply]

/-- `ProbabilityTheory.jointProductProposal` is always s-finite. -/
instance instIsSFiniteKernelJointProductProposal (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂) :
    IsSFiniteKernel (jointProductProposal P₁ P₂) :=
  inferInstanceAs (IsSFiniteKernel (P₁ ∥ₖ P₂))

/-- `ProbabilityTheory.jointProductProposal` preserves finiteness of proposal kernels. -/
instance instIsFiniteKernelJointProductProposal (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂)
    [IsFiniteKernel P₁] [IsFiniteKernel P₂] :
    IsFiniteKernel (jointProductProposal P₁ P₂) :=
  inferInstanceAs (IsFiniteKernel (P₁ ∥ₖ P₂))

/-- `ProbabilityTheory.jointProductProposal` preserves the Markov property. -/
instance instIsMarkovKernelJointProductProposal (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂)
    [IsMarkovKernel P₁] [IsMarkovKernel P₂] :
    IsMarkovKernel (jointProductProposal P₁ P₂) :=
  inferInstanceAs (IsMarkovKernel (P₁ ∥ₖ P₂))

private lemma isReversible_id_kernel {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) :
    (Kernel.id : Kernel Θ Θ).IsReversible μ := by
  intro A B hA hB
  simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hA]
  rw [lintegral_indicator hB, lintegral_indicator hA, Measure.restrict_restrict hB,
    Measure.restrict_restrict hA, inter_comm]

private def swapMiddle {α β γ δ : Type*} (p : (α × β) × (γ × δ)) : (α × γ) × (β × δ) :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

private lemma measurable_swapMiddle {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    Measurable (swapMiddle : (α × β) × (γ × δ) → (α × γ) × (β × δ)) :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

private lemma compProd_parallelComp_eq_map {P₁ : Kernel Θ₁ Θ₁} {P₂ : Kernel Θ₂ Θ₂}
    [IsSFiniteKernel P₁] [IsSFiniteKernel P₂] {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂}
    [SFinite μ₁] [SFinite μ₂] :
    (μ₁.prod μ₂) ⊗ₘ (P₁ ∥ₖ P₂) =
      ((μ₁ ⊗ₘ P₁).prod (μ₂ ⊗ₘ P₂)).map swapMiddle := by
  have he : Measurable (swapMiddle : (Θ₁ × Θ₁) × (Θ₂ × Θ₂) → (Θ₁ × Θ₂) × (Θ₁ × Θ₂)) :=
    measurable_swapMiddle
  ext s hs
  have hind : Measurable (s.indicator (1 : (Θ₁ × Θ₂) × (Θ₁ × Θ₂) → ℝ≥0∞)) :=
    measurable_const.indicator hs
  have h1 : ((μ₁.prod μ₂) ⊗ₘ (P₁ ∥ₖ P₂)) s =
      ∫⁻ x₁, ∫⁻ x₂, ∫⁻ y₁, ∫⁻ y₂,
        s.indicator 1 ((x₁, x₂), (y₁, y₂)) ∂(P₂ x₂) ∂(P₁ x₁) ∂μ₂ ∂μ₁ := by
    rw [← lintegral_indicator_one hs, Measure.lintegral_compProd hind,
      lintegral_prod _ (hind.lintegral_kernel_prod_right' (κ := P₁ ∥ₖ P₂)).aemeasurable]
    exact lintegral_congr fun x₁ ↦ lintegral_congr fun x₂ ↦
      Kernel.lintegral_parallelComp (x₁, x₂) (hind.comp measurable_prodMk_left)
  have h2 : (((μ₁ ⊗ₘ P₁).prod (μ₂ ⊗ₘ P₂)).map swapMiddle) s =
      ∫⁻ x₁, ∫⁻ y₁, ∫⁻ x₂, ∫⁻ y₂,
        s.indicator 1 ((x₁, x₂), (y₁, y₂)) ∂(P₂ x₂) ∂μ₂ ∂(P₁ x₁) ∂μ₁ := by
    rw [Measure.map_apply he hs, ← lintegral_indicator_one (he hs)]
    have hcomp : (swapMiddle ⁻¹' s).indicator (1 : (Θ₁ × Θ₁) × (Θ₂ × Θ₂) → ℝ≥0∞) =
        fun q ↦ s.indicator 1 (swapMiddle q) := by
      ext q; by_cases hq : swapMiddle q ∈ s <;> simp [hq]
    rw [hcomp,
      lintegral_prod (f := fun q ↦ s.indicator 1 (swapMiddle q)) (hind.comp he).aemeasurable]
    have hinner : ∀ q₁ : Θ₁ × Θ₁,
        (∫⁻ q₂, s.indicator 1 (swapMiddle (q₁, q₂)) ∂(μ₂ ⊗ₘ P₂)) =
          ∫⁻ x₂, ∫⁻ y₂, s.indicator 1 ((q₁.1, x₂), (q₁.2, y₂)) ∂(P₂ x₂) ∂μ₂ := fun q₁ ↦
      Measure.lintegral_compProd ((hind.comp he).comp measurable_prodMk_left)
    simp_rw [hinner]
    have hmeas_q₁ : Measurable (fun q₁ : Θ₁ × Θ₁ ↦
        ∫⁻ x₂, ∫⁻ y₂, s.indicator 1 ((q₁.1, x₂), (q₁.2, y₂)) ∂(P₂ x₂) ∂μ₂) := by
      have hm : Measurable (fun p : (Θ₁ × Θ₁) × (Θ₂ × Θ₂) ↦ s.indicator 1 (swapMiddle p)) :=
        hind.comp he
      simpa only [← hinner] using hm.lintegral_prod_right' (ν := μ₂ ⊗ₘ P₂)
    exact Measure.lintegral_compProd hmeas_q₁
  rw [h1, h2]
  refine lintegral_congr fun x₁ ↦ lintegral_lintegral_swap ?_
  have hg : Measurable (fun r : (Θ₂ × Θ₁) × Θ₂ ↦ s.indicator 1 ((x₁, r.1.1), (r.1.2, r.2))) :=
    hind.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (hg.lintegral_kernel_prod_right' (κ := Kernel.prodMkRight Θ₁ P₂)).aemeasurable

/-- Reversibility of `ProbabilityTheory.jointProductProposal` with respect to $\mu_1 \otimes \mu_2$
whenever each coordinate proposal $P_i$ is reversible with respect to $\mu_i$. -/
theorem isReversible_jointProductProposal {P₁ : Kernel Θ₁ Θ₁} {P₂ : Kernel Θ₂ Θ₂}
    [IsFiniteKernel P₁] [IsFiniteKernel P₂] {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hP₁ : P₁.IsReversible μ₁) (hP₂ : P₂.IsReversible μ₂) :
    (jointProductProposal P₁ P₂).IsReversible (μ₁.prod μ₂) := by
  have he : Measurable (swapMiddle : (Θ₁ × Θ₁) × (Θ₂ × Θ₂) → (Θ₁ × Θ₂) × (Θ₁ × Θ₂)) :=
    measurable_swapMiddle
  have hswap₁ : (μ₁ ⊗ₘ P₁).map Prod.swap = μ₁ ⊗ₘ P₁ := isReversible_iff_map_swap_compProd.mp hP₁
  have hswap₂ : (μ₂ ⊗ₘ P₂).map Prod.swap = μ₂ ⊗ₘ P₂ := isReversible_iff_map_swap_compProd.mp hP₂
  refine isReversible_of_map_swap_compProd ?_
  rw [jointProductProposal_def, compProd_parallelComp_eq_map, Measure.map_map measurable_swap he]
  have hcomm : (Prod.swap ∘ (swapMiddle : (Θ₁ × Θ₁) × (Θ₂ × Θ₂) → (Θ₁ × Θ₂) × (Θ₁ × Θ₂))) =
      swapMiddle ∘ Prod.map Prod.swap Prod.swap := by ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ <;> rfl
  rw [hcomm, ← Measure.map_map he (measurable_swap.prodMap measurable_swap),
    ← Measure.map_prod_map _ _ measurable_swap measurable_swap, hswap₁, hswap₂]

/-- Reversibility of `ProbabilityTheory.blockFirstProposal` on $\mu_1 \otimes \mu_2$. -/
theorem isReversible_blockFirstProposal {P₁ : Kernel Θ₁ Θ₁} [IsFiniteKernel P₁]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hP₁ : P₁.IsReversible μ₁) :
    (blockFirstProposal P₁).IsReversible (μ₁.prod μ₂) :=
  isReversible_jointProductProposal hP₁ (isReversible_id_kernel μ₂)

/-- Reversibility of `ProbabilityTheory.blockSecondProposal` on $\mu_1 \otimes \mu_2$. -/
theorem isReversible_blockSecondProposal {P₂ : Kernel Θ₂ Θ₂} [IsFiniteKernel P₂]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hP₂ : P₂.IsReversible μ₂) :
    (blockSecondProposal P₂).IsReversible (μ₁.prod μ₂) :=
  isReversible_jointProductProposal (isReversible_id_kernel μ₁) hP₂

end BlockProposals

section MwGAndJointKernels

variable {Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]

/-- Detailed balance of the first-block accept–reject update on `gibbsPosterior (μ₁.prod μ₂) Φ`. -/
theorem isReversible_blockFirst_gibbsPosterior {P₁ : Kernel Θ₁ Θ₁} [IsFiniteKernel P₁]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hP₁ : P₁.IsReversible μ₁) {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel (blockFirstProposal P₁) (gibbsAcceptProb Φ)).IsReversible
      (gibbsPosterior (μ₁.prod μ₂) Φ) :=
  isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_blockFirstProposal hP₁) hΦ

/-- Stationarity of `gibbsPosterior (μ₁.prod μ₂) Φ` under the first-block accept–reject update. -/
theorem invariant_blockFirst_gibbsPosterior {P₁ : Kernel Θ₁ Θ₁} [IsMarkovKernel P₁]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hP₁ : P₁.IsReversible μ₁) {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel (blockFirstProposal P₁) (gibbsAcceptProb Φ)).Invariant
      (gibbsPosterior (μ₁.prod μ₂) Φ) :=
  invariant_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_blockFirstProposal hP₁) hΦ

/-- Detailed balance of the second-block accept–reject update on `gibbsPosterior (μ₁.prod μ₂) Φ`. -/
theorem isReversible_blockSecond_gibbsPosterior {P₂ : Kernel Θ₂ Θ₂} [IsFiniteKernel P₂]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hP₂ : P₂.IsReversible μ₂) {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel (blockSecondProposal P₂) (gibbsAcceptProb Φ)).IsReversible
      (gibbsPosterior (μ₁.prod μ₂) Φ) :=
  isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_blockSecondProposal hP₂) hΦ

/-- Stationarity of `gibbsPosterior (μ₁.prod μ₂) Φ` under the second-block accept–reject update. -/
theorem invariant_blockSecond_gibbsPosterior {P₂ : Kernel Θ₂ Θ₂} [IsMarkovKernel P₂]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hP₂ : P₂.IsReversible μ₂) {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    (acceptRejectKernel (blockSecondProposal P₂) (gibbsAcceptProb Φ)).Invariant
      (gibbsPosterior (μ₁.prod μ₂) Φ) :=
  invariant_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_blockSecondProposal hP₂) hΦ

/-- Two-block **Metropolis-within-Gibbs (MwG)** scan kernel on $\Theta_1 \times \Theta_2$: applies
a block-1 accept–reject update followed by a block-2 accept–reject update. -/
noncomputable def mwgKernel (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂)
    (Φ : Θ₁ × Θ₂ → ℝ) : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂) :=
  (acceptRejectKernel (blockSecondProposal P₂) (gibbsAcceptProb Φ)) ∘ₖ
    (acceptRejectKernel (blockFirstProposal P₁) (gibbsAcceptProb Φ))

/-- Definitional unfolding of `ProbabilityTheory.mwgKernel`. -/
theorem mwgKernel_def (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂) (Φ : Θ₁ × Θ₂ → ℝ) :
    mwgKernel P₁ P₂ Φ =
      (acceptRejectKernel (blockSecondProposal P₂) (gibbsAcceptProb Φ)) ∘ₖ
        (acceptRejectKernel (blockFirstProposal P₁) (gibbsAcceptProb Φ)) := rfl

/-- For Markov coordinate proposals $P_1, P_2$ and measurable $\Phi$, `mwgKernel` is Markov. -/
theorem isMarkovKernel_mwgKernel (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂)
    [IsMarkovKernel P₁] [IsMarkovKernel P₂] {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    IsMarkovKernel (mwgKernel P₁ P₂ Φ) := by
  have : IsMarkovKernel (acceptRejectKernel (blockFirstProposal P₁) (gibbsAcceptProb Φ)) :=
    isMarkovKernel_acceptRejectKernel (blockFirstProposal P₁)
      (measurable_uncurry_gibbsAcceptProb hΦ) (gibbsAcceptProb_le_one Φ)
  have : IsMarkovKernel (acceptRejectKernel (blockSecondProposal P₂) (gibbsAcceptProb Φ)) :=
    isMarkovKernel_acceptRejectKernel (blockSecondProposal P₂)
      (measurable_uncurry_gibbsAcceptProb hΦ) (gibbsAcceptProb_le_one Φ)
  rw [mwgKernel_def]; infer_instance

/-- **Stationarity of the two-block Metropolis-within-Gibbs scan**: whenever $P_1$ is reversible
with respect to $\mu_1$ and $P_2$ is reversible with respect to $\mu_2$, `mwgKernel P₁ P₂ Φ` leaves
`gibbsPosterior (μ₁.prod μ₂) Φ` invariant. -/
theorem invariant_mwgKernel_gibbsPosterior {P₁ : Kernel Θ₁ Θ₁} {P₂ : Kernel Θ₂ Θ₂}
    [IsMarkovKernel P₁] [IsMarkovKernel P₂] {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hP₁ : P₁.IsReversible μ₁) (hP₂ : P₂.IsReversible μ₂)
    {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    (mwgKernel P₁ P₂ Φ).Invariant (gibbsPosterior (μ₁.prod μ₂) Φ) :=
  (invariant_blockSecond_gibbsPosterior hP₂ hΦ).comp (invariant_blockFirst_gibbsPosterior hP₁ hΦ)

/-- Joint product-proposal Metropolis–Hastings kernel on $\Theta_1 \times \Theta_2$. -/
noncomputable def jointGibbsKernel (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂)
    (Φ : Θ₁ × Θ₂ → ℝ) : Kernel (Θ₁ × Θ₂) (Θ₁ × Θ₂) :=
  acceptRejectKernel (jointProductProposal P₁ P₂) (gibbsAcceptProb Φ)

/-- Definitional unfolding of `ProbabilityTheory.jointGibbsKernel`. -/
theorem jointGibbsKernel_def (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂) (Φ : Θ₁ × Θ₂ → ℝ) :
    jointGibbsKernel P₁ P₂ Φ =
      acceptRejectKernel (jointProductProposal P₁ P₂) (gibbsAcceptProb Φ) := rfl

/-- For Markov proposals $P_1, P_2$ and measurable $\Phi$, `jointGibbsKernel` is Markov. -/
theorem isMarkovKernel_jointGibbsKernel (P₁ : Kernel Θ₁ Θ₁) (P₂ : Kernel Θ₂ Θ₂)
    [IsMarkovKernel P₁] [IsMarkovKernel P₂] {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    IsMarkovKernel (jointGibbsKernel P₁ P₂ Φ) :=
  isMarkovKernel_acceptRejectKernel (jointProductProposal P₁ P₂)
    (measurable_uncurry_gibbsAcceptProb hΦ) (gibbsAcceptProb_le_one Φ)

/-- Detailed balance of `jointGibbsKernel` with respect to `gibbsPosterior (μ₁.prod μ₂) Φ`. -/
theorem isReversible_jointGibbsKernel_gibbsPosterior {P₁ : Kernel Θ₁ Θ₁} {P₂ : Kernel Θ₂ Θ₂}
    [IsFiniteKernel P₁] [IsFiniteKernel P₂] {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hP₁ : P₁.IsReversible μ₁) (hP₂ : P₂.IsReversible μ₂)
    {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    (jointGibbsKernel P₁ P₂ Φ).IsReversible (gibbsPosterior (μ₁.prod μ₂) Φ) :=
  isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_jointProductProposal hP₁ hP₂) hΦ

/-- Stationarity of `gibbsPosterior (μ₁.prod μ₂) Φ` under `ProbabilityTheory.jointGibbsKernel`. -/
theorem invariant_jointGibbsKernel_gibbsPosterior {P₁ : Kernel Θ₁ Θ₁} {P₂ : Kernel Θ₂ Θ₂}
    [IsMarkovKernel P₁] [IsMarkovKernel P₂] {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hP₁ : P₁.IsReversible μ₁) (hP₂ : P₂.IsReversible μ₂)
    {Φ : Θ₁ × Θ₂ → ℝ} (hΦ : Measurable Φ) :
    (jointGibbsKernel P₁ P₂ Φ).Invariant (gibbsPosterior (μ₁.prod μ₂) Φ) := by
  have : IsMarkovKernel (jointGibbsKernel P₁ P₂ Φ) := isMarkovKernel_jointGibbsKernel P₁ P₂ hΦ
  exact (isReversible_jointGibbsKernel_gibbsPosterior hP₁ hP₂ hΦ).invariant

/-- **Hybrid base-measure block-1 reversibility**: when the first-block prior is a density measure
$\mu_1 = \nu_1.\mathrm{withDensity}(\theta_1 \mapsto \exp(-\Psi_1(\theta_1)))$ over a
$\sigma$-finite base measure $\nu_1$ and $Q_1$ is reversible with respect to $\nu_1$ (such as a
symmetric random-walk proposal on Lebesgue measure), accepting block-1 proposals with the combined
potential $\Psi_1(\theta_1) + \Phi(\theta_1, \theta_2)$ is reversible with respect to the joint
Gibbs posterior `gibbsPosterior (μ₁.prod μ₂) Φ`. -/
theorem isReversible_blockFirst_withDensity_gibbsPosterior {Q₁ : Kernel Θ₁ Θ₁} [IsFiniteKernel Q₁]
    {ν₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite ν₁] [SigmaFinite μ₂]
    (hQ₁ : Q₁.IsReversible ν₁) {Ψ₁ : Θ₁ → ℝ} {Φ : Θ₁ × Θ₂ → ℝ}
    (hΨ₁ : Measurable Ψ₁) (hΦ : Measurable Φ) :
    (acceptRejectKernel (blockFirstProposal Q₁)
        (gibbsAcceptProb (fun p ↦ Ψ₁ p.1 + Φ p))).IsReversible
      (gibbsPosterior
        ((ν₁.withDensity (fun θ₁ ↦ ENNReal.ofReal (Real.exp (-Ψ₁ θ₁)))).prod μ₂) Φ) := by
  let f₁ : Θ₁ → ℝ≥0∞ := fun θ₁ ↦ ENNReal.ofReal (Real.exp (-Ψ₁ θ₁))
  let L : Θ₁ × Θ₂ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (-(Ψ₁ p.1 + Φ p)))
  have hf₁ : Measurable f₁ := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΨ₁.neg)
  have hΦ_exp : Measurable (fun p : Θ₁ × Θ₂ ↦ ENNReal.ofReal (Real.exp (-Φ p))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)
  have hL : Measurable L :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((hΨ₁.comp measurable_fst).add hΦ).neg)
  have hα : gibbsAcceptProb (fun p ↦ Ψ₁ p.1 + Φ p) = targetRatioAcceptProb L :=
    funext₂ (gibbsAcceptProb_eq_targetRatioAcceptProb (fun p ↦ Ψ₁ p.1 + Φ p))
  have hpost :
      gibbsPosterior ((ν₁.withDensity f₁).prod μ₂) Φ =
        ENNReal.ofReal (gibbsPartition ((ν₁.withDensity f₁).prod μ₂) Φ)⁻¹ •
          (ν₁.prod μ₂).withDensity L := by
    rw [gibbsPosterior_eq_smul_withDensity _ hΦ, prod_withDensity_left hf₁,
      ← withDensity_mul (ν₁.prod μ₂) (f := fun z : Θ₁ × Θ₂ ↦ f₁ z.1)
        (hf₁.comp measurable_fst) hΦ_exp]
    congr 1
    refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.mul_apply, f₁, L,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add]
  rw [hα, hpost]
  exact isReversible_smul_measure
    (isReversible_acceptRejectKernel_withDensity (isReversible_blockFirstProposal hQ₁)
      hL (fun _ ↦ ENNReal.ofReal_ne_top)) _

/-- Stationarity of `gibbsPosterior (μ₁.prod μ₂) Φ` under the hybrid base-measure block-1
accept–reject kernel. -/
theorem invariant_blockFirst_withDensity_gibbsPosterior {Q₁ : Kernel Θ₁ Θ₁} [IsMarkovKernel Q₁]
    {ν₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SigmaFinite ν₁] [SigmaFinite μ₂]
    (hQ₁ : Q₁.IsReversible ν₁) {Ψ₁ : Θ₁ → ℝ} {Φ : Θ₁ × Θ₂ → ℝ}
    (hΨ₁ : Measurable Ψ₁) (hΦ : Measurable Φ) :
    (acceptRejectKernel (blockFirstProposal Q₁)
        (gibbsAcceptProb (fun p ↦ Ψ₁ p.1 + Φ p))).Invariant
      (gibbsPosterior
        ((ν₁.withDensity (fun θ₁ ↦ ENNReal.ofReal (Real.exp (-Ψ₁ θ₁)))).prod μ₂) Φ) := by
  have hΨΦ : Measurable (fun p : Θ₁ × Θ₂ ↦ Ψ₁ p.1 + Φ p) :=
    (hΨ₁.comp measurable_fst).add hΦ
  have : IsMarkovKernel (acceptRejectKernel (blockFirstProposal Q₁)
      (gibbsAcceptProb (fun p ↦ Ψ₁ p.1 + Φ p))) :=
    isMarkovKernel_acceptRejectKernel (blockFirstProposal Q₁)
      (measurable_uncurry_gibbsAcceptProb hΨΦ) (gibbsAcceptProb_le_one _)
  exact (isReversible_blockFirst_withDensity_gibbsPosterior hQ₁ hΨ₁ hΦ).invariant

/-- **Hybrid two-block Metropolis-within-Gibbs stationarity**: composing a base-measure-reversible
block-1 update (accepting with $\Psi_1 + \Phi$) with a prior-reversible block-2 update (accepting
with $\Phi$) leaves the joint Gibbs posterior
`gibbsPosterior ((ν₁.withDensity (exp ∘ (-Ψ₁))).prod μ₂) Φ` invariant. -/
theorem invariant_hybridMwg_gibbsPosterior {Q₁ : Kernel Θ₁ Θ₁} {P₂ : Kernel Θ₂ Θ₂}
    [IsMarkovKernel Q₁] [IsMarkovKernel P₂] {ν₁ : Measure Θ₁} {μ₂ : Measure Θ₂}
    [SigmaFinite ν₁] [SigmaFinite μ₂] (hQ₁ : Q₁.IsReversible ν₁) (hP₂ : P₂.IsReversible μ₂)
    {Ψ₁ : Θ₁ → ℝ} {Φ : Θ₁ × Θ₂ → ℝ} (hΨ₁ : Measurable Ψ₁) (hΦ : Measurable Φ) :
    ((acceptRejectKernel (blockSecondProposal P₂) (gibbsAcceptProb Φ)) ∘ₖ
        (acceptRejectKernel (blockFirstProposal Q₁)
          (gibbsAcceptProb (fun p ↦ Ψ₁ p.1 + Φ p)))).Invariant
      (gibbsPosterior
        ((ν₁.withDensity (fun θ₁ ↦ ENNReal.ofReal (Real.exp (-Ψ₁ θ₁)))).prod μ₂) Φ) := by
  have : SigmaFinite (ν₁.withDensity (fun θ₁ ↦ ENNReal.ofReal (Real.exp (-Ψ₁ θ₁)))) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  exact (invariant_blockSecond_gibbsPosterior hP₂ hΦ).comp
    (invariant_blockFirst_withDensity_gibbsPosterior hQ₁ hΨ₁ hΦ)

end MwGAndJointKernels

end ProbabilityTheory

end BlockwiseMwG

section Witnesses

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Positive non-vacuity witness on $\mathbb{R}$: with standard Gaussian prior `gaussianReal 0 1`,
step size $\beta = 1/2$, and quadratic misfit $\Phi(x) = x^2 / 2$, the centered pCN kernel is a
Markov kernel that is reversible and invariant with respect to its Gibbs posterior. -/
theorem pcnKernel_gaussianReal_witness :
    let μ₀ : Measure ℝ := gaussianReal 0 1
    let Φ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    IsMarkovKernel (pcnKernel μ₀ (1 / 2) 0 Φ) ∧
      (pcnKernel μ₀ (1 / 2) 0 Φ).IsReversible (gibbsPosterior μ₀ Φ) ∧
      (pcnKernel μ₀ (1 / 2) 0 Φ).Invariant (gibbsPosterior μ₀ Φ) := by
  intro μ₀ Φ
  have hmean : ∫ x, x ∂μ₀ = 0 := by simp [μ₀]
  have hβ : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hΦ : Measurable Φ := by fun_prop
  exact ⟨isMarkovKernel_pcnKernel μ₀ (1 / 2) 0 hΦ,
    isReversible_pcnKernel_zero_gibbsPosterior hmean hβ hΦ,
    invariant_pcnKernel_zero_gibbsPosterior hmean hβ hΦ⟩

/-- Negative sharpness witness: omitting the mean shift $m = \int x\,\mathrm{d}\mu_0(x)$ breaks
invariance of the pCN proposal kernel; specifically, `pcnProposalKernel (gaussianReal 1 1) (1/2) 0`
is **not** invariant with respect to `gaussianReal 1 1`. -/
theorem not_invariant_pcnProposalKernel_uncentered :
    ¬ (pcnProposalKernel (gaussianReal 1 1) (1 / 2) 0).Invariant (gaussianReal 1 1) := by
  intro hinv
  let μ : Measure ℝ := gaussianReal 1 1
  have hbind : μ.bind (pcnProposalKernel μ (1 / 2) 0) =
      (μ.prod μ).map (fun p : ℝ × ℝ ↦ pcnProposalMap (1 / 2) 0 p.1 p.2) := by
    rw [← Measure.snd_compProd, compProd_pcnProposalKernel_eq_map μ (1 / 2) 0, Measure.snd,
      Measure.map_map measurable_snd
        (measurable_fst.prodMk (measurable_pcnProposalMap (1 / 2) (0 : ℝ)))]; rfl
  have h_eq : ∫ y, y ∂((μ.prod μ).map (fun p : ℝ × ℝ ↦ pcnProposalMap (1 / 2) 0 p.1 p.2)) =
      ∫ y, y ∂μ := by rw [← hbind, hinv.def]
  have h_int_id : Integrable (fun x : ℝ ↦ x) μ := IsGaussian.integrable_id
  have h_int_fst : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod μ) := h_int_id.comp_fst μ
  have h_int_snd : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod μ) := h_int_id.comp_snd μ
  have h_lhs : ∫ y, y ∂((μ.prod μ).map (fun p : ℝ × ℝ ↦ pcnProposalMap (1 / 2) 0 p.1 p.2)) =
      √(1 - (1 / 2 : ℝ) ^ 2) + 1 / 2 := by
    rw [integral_map (f := fun y : ℝ ↦ y) (measurable_pcnProposalMap (1 / 2) (0 : ℝ)).aemeasurable
      aestronglyMeasurable_id]
    simp_rw [pcnProposalMap_zero_mean, smul_eq_mul]
    rw [integral_add (h_int_fst.const_mul _) (h_int_snd.const_mul _),
      integral_const_mul, integral_const_mul, integral_prod _ h_int_fst, integral_prod _ h_int_snd]
    simp [μ]
  have h_rhs : ∫ y, y ∂μ = 1 := by simp [μ]
  rw [h_lhs, h_rhs] at h_eq
  have hsq : (√(1 - (1 / 2 : ℝ) ^ 2)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    congr 1; linarith
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Negative sharpness witness: `pcnProposalKernel (gaussianReal 1 1) (1 / 2) 0` is **not**
reversible with respect to `gaussianReal 1 1`. -/
theorem not_isReversible_pcnProposalKernel_uncentered :
    ¬ (pcnProposalKernel (gaussianReal 1 1) (1 / 2) 0).IsReversible (gaussianReal 1 1) :=
  fun hrev ↦ not_invariant_pcnProposalKernel_uncentered hrev.invariant

end ProbabilityTheory

end Witnesses
