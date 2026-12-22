module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Metropolis–Hastings Kernels, Accept–Reject Transitions, and Normalized Density Measures

This module develops the general measure-space theory of accept–reject and Metropolis–Hastings
Markov transition kernels on arbitrary measurable spaces, together with normalized density target
measures and bridges to `TauCeti.Probability.uniformMeasure` and
`TauCeti.Probability.laplaceMeasure`:

1. **Metropolis–Hastings and symmetric target-ratio acceptance probabilities**: unnormalized
   Metropolis–Hastings ratios `ProbabilityTheory.mhAcceptProb` and symmetric proposal ratios
   `ProbabilityTheory.targetRatioAcceptProb`, pointwise flux detailed balance
   `ProbabilityTheory.flux_balance_mhAcceptProb`, symmetric proposal simplification, real-density
   lifting via `ENNReal.ofReal`, and joint measurability.
2. **General accept–reject transition kernels and auxiliary uniform sampling**: rejection weights
   `ProbabilityTheory.acceptRejectRejectionProb`, s-finite accept–reject kernels
   `ProbabilityTheory.acceptRejectKernel`, setwise evaluation and Lebesgue integration, Markov
   conservation, and pushforward equivalence of the deterministic selection map
   `ProbabilityTheory.acceptRejectStep` against `TauCeti.Probability.uniformMeasure 0 1`.
3. **Proposal density kernels, swap-invariance reversibility, and normalized density measures**:
   reference-measure proposal kernels `ProbabilityTheory.proposalDensityKernel`,
   Metropolis–Hastings kernels `ProbabilityTheory.mhKernel`, coordinate-swap characterization of
   `ProbabilityTheory.Kernel.IsReversible`, detailed balance and stationarity of
   `ProbabilityTheory.mhKernel`, normalized density measures
   `ProbabilityTheory.normalizedDensityMeasure` with Bochner integration formulas, and exact
   identification of normalized two-sided exponential Lebesgue densities with
   `TauCeti.Probability.laplaceMeasure`.

## Main declarations

* `ProbabilityTheory.mhAcceptProb`, `ProbabilityTheory.targetRatioAcceptProb`,
  `ProbabilityTheory.mul_mhAcceptProb_eq_min`, `ProbabilityTheory.flux_balance_mhAcceptProb`,
  `ProbabilityTheory.mul_targetRatioAcceptProb_eq_min`,
  `ProbabilityTheory.mhAcceptProb_eq_targetRatioAcceptProb_of_symm`,
  `ProbabilityTheory.mhAcceptProb_ofReal_toReal`.
* `ProbabilityTheory.acceptRejectRejectionProb`, `ProbabilityTheory.acceptRejectKernel`,
  `ProbabilityTheory.acceptRejectStep`, `ProbabilityTheory.isMarkovKernel_acceptRejectKernel`,
  `ProbabilityTheory.isReversible_acceptRejectKernel_of_accepted`,
  `ProbabilityTheory.map_acceptRejectStep_prod_eq_acceptRejectKernel`.
* `ProbabilityTheory.proposalDensityKernel`, `ProbabilityTheory.mhKernel`,
  `ProbabilityTheory.isMarkovKernel_mhKernel`,
  `ProbabilityTheory.mhKernel_eq_acceptRejectKernel_of_symm`,
  `ProbabilityTheory.mhKernel_const_one_eq_acceptRejectKernel`,
  `ProbabilityTheory.isReversible_of_map_swap_compProd`,
  `ProbabilityTheory.isReversible_iff_map_swap_compProd`,
  `ProbabilityTheory.isReversible_smul_measure`, `ProbabilityTheory.invariant_smul_measure`,
  `ProbabilityTheory.isReversible_mhKernel`, `ProbabilityTheory.invariant_mhKernel`.
* `ProbabilityTheory.normalizedDensityMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure`,
  `ProbabilityTheory.integral_normalizedDensityMeasure`,
  `ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure`,
  `ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure`,
  `ProbabilityTheory.normalizedDensityMeasure_exp_neg_abs_eq_laplaceMeasure`.

## References

* Austin Brown, Galin L. Jones, *Exact Convergence Analysis for Metropolis-Hastings Independence
  Samplers in Wasserstein Distances*, arXiv:2111.10406 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section MetropolisHastingsAcceptance

open scoped ENNReal

namespace ProbabilityTheory

variable {Θ : Type*}

/-- Let $\Theta$ be a state space, $\pi : \Theta \to [0, \infty]$ an unnormalized target density,
and $q : \Theta \to \Theta \to [0, \infty]$ a proposal transition density. The
*Metropolis–Hastings acceptance probability* from $\theta$ to candidate $\theta'$ equals $1$ when
$\pi(\theta)\,q(\theta, \theta') = 0$ and
$\min\bigl(1, (\pi(\theta')\,q(\theta', \theta)) / (\pi(\theta)\,q(\theta, \theta'))\bigr)$
otherwise. -/
noncomputable def mhAcceptProb (π : Θ → ℝ≥0∞) (q : Θ → Θ → ℝ≥0∞) (θ θ' : Θ) : ℝ≥0∞ :=
  if π θ * q θ θ' = 0 then 1 else min 1 ((π θ' * q θ' θ) / (π θ * q θ θ'))

/-- Definitional unfolding of `ProbabilityTheory.mhAcceptProb`. -/
theorem mhAcceptProb_def (π : Θ → ℝ≥0∞) (q : Θ → Θ → ℝ≥0∞) (θ θ' : Θ) :
    mhAcceptProb π q θ θ' =
      if π θ * q θ θ' = 0 then 1 else min 1 ((π θ' * q θ' θ) / (π θ * q θ θ')) := rfl

/-- When the forward flux vanishes ($\pi(\theta)\,q(\theta, \theta') = 0$),
`ProbabilityTheory.mhAcceptProb` equals $1$. -/
@[simp, grind =]
theorem mhAcceptProb_of_mul_eq_zero {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞} {θ θ' : Θ}
    (h0 : π θ * q θ θ' = 0) : mhAcceptProb π q θ θ' = 1 := by simp [mhAcceptProb, h0]

/-- When $\pi(\theta)\,q(\theta, \theta') \neq 0$, `ProbabilityTheory.mhAcceptProb` equals the
truncated Hastings ratio
$\min\bigl(1, (\pi(\theta')\,q(\theta', \theta)) / (\pi(\theta)\,q(\theta, \theta'))\bigr)$. -/
theorem mhAcceptProb_of_mul_ne_zero {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞} {θ θ' : Θ}
    (h0 : π θ * q θ θ' ≠ 0) :
    mhAcceptProb π q θ θ' = min 1 ((π θ' * q θ' θ) / (π θ * q θ θ')) := by
  simp [mhAcceptProb, h0]

/-- For every pair of states $(\theta, \theta')$, the Metropolis–Hastings acceptance probability
is at most $1$. -/
theorem mhAcceptProb_le_one (π : Θ → ℝ≥0∞) (q : Θ → Θ → ℝ≥0∞) (θ θ' : Θ) :
    mhAcceptProb π q θ θ' ≤ 1 := by
  by_cases h0 : π θ * q θ θ' = 0
  · rw [mhAcceptProb_of_mul_eq_zero h0]
  · rw [mhAcceptProb_of_mul_ne_zero h0]; exact min_le_left 1 _

/-- The Metropolis–Hastings acceptance probability is finite everywhere. -/
theorem mhAcceptProb_ne_top (π : Θ → ℝ≥0∞) (q : Θ → Θ → ℝ≥0∞) (θ θ' : Θ) :
    mhAcceptProb π q θ θ' ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mhAcceptProb_le_one π q θ θ')

/-- Whenever $\pi(\theta)\,q(\theta, \theta) \neq \infty$, every self-transition proposal from
$\theta$ to $\theta$ is accepted with probability $1$. -/
theorem mhAcceptProb_self {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞} {θ : Θ} (h_top : π θ * q θ θ ≠ ⊤) :
    mhAcceptProb π q θ θ = 1 := by
  by_cases h0 : π θ * q θ θ = 0
  · exact mhAcceptProb_of_mul_eq_zero h0
  · rw [mhAcceptProb_of_mul_ne_zero h0, ENNReal.div_self h0 h_top, min_self]

/-- Whenever $\pi(\theta)\,q(\theta, \theta') \neq \infty$, the directed Metropolis–Hastings
acceptance flux satisfies $\pi(\theta)\,q(\theta, \theta')\,\alpha_{\mathrm{MH}}(\pi, q)(\theta,
\theta') = \min\bigl(\pi(\theta)\,q(\theta, \theta'), \pi(\theta')\,q(\theta', \theta)\bigr)$. -/
theorem mul_mhAcceptProb_eq_min {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞} {θ θ' : Θ}
    (h_top : π θ * q θ θ' ≠ ⊤) :
    π θ * q θ θ' * mhAcceptProb π q θ θ' = min (π θ * q θ θ') (π θ' * q θ' θ) := by
  by_cases h0 : π θ * q θ θ' = 0
  · simp [h0]
  · rw [mhAcceptProb_of_mul_ne_zero h0]
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ (π θ * q θ θ') * x) :=
      fun _ _ hxy ↦ mul_le_mul_right hxy _
    rw [hmono.map_min, mul_one, ENNReal.mul_div_cancel h0 h_top]

/-- Pointwise Metropolis–Hastings detailed-balance (flux-balance) identity: whenever the forward
and reverse proposal fluxes $\pi(\theta)\,q(\theta, \theta')$ and
$\pi(\theta')\,q(\theta', \theta)$ are finite, the directed acceptance flux is symmetric in
$\theta$ and $\theta'$. -/
theorem flux_balance_mhAcceptProb {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞} {θ θ' : Θ}
    (h₁ : π θ * q θ θ' ≠ ⊤) (h₂ : π θ' * q θ' θ ≠ ⊤) :
    π θ * q θ θ' * mhAcceptProb π q θ θ' = π θ' * q θ' θ * mhAcceptProb π q θ' θ := by
  rw [mul_mhAcceptProb_eq_min h₁, mul_mhAcceptProb_eq_min h₂, min_comm]

/-- For an unnormalized target density $\pi : \Theta \to [0, \infty]$, the *symmetric target-ratio
acceptance probability* from $\theta$ to $\theta'$ equals $1$ when $\pi(\theta) = 0$ and
$\min(1, \pi(\theta') / \pi(\theta))$ otherwise. -/
noncomputable def targetRatioAcceptProb (π : Θ → ℝ≥0∞) (θ θ' : Θ) : ℝ≥0∞ :=
  if π θ = 0 then 1 else min 1 (π θ' / π θ)

/-- Definitional unfolding of `ProbabilityTheory.targetRatioAcceptProb`. -/
theorem targetRatioAcceptProb_def (π : Θ → ℝ≥0∞) (θ θ' : Θ) :
    targetRatioAcceptProb π θ θ' = if π θ = 0 then 1 else min 1 (π θ' / π θ) := rfl

/-- When $\pi(\theta) = 0$, `ProbabilityTheory.targetRatioAcceptProb` equals $1$. -/
@[simp, grind =]
theorem targetRatioAcceptProb_of_eq_zero {π : Θ → ℝ≥0∞} {θ θ' : Θ} (h0 : π θ = 0) :
    targetRatioAcceptProb π θ θ' = 1 := by simp [targetRatioAcceptProb, h0]

/-- When $\pi(\theta) \neq 0$, `ProbabilityTheory.targetRatioAcceptProb` equals
$\min(1, \pi(\theta') / \pi(\theta))$. -/
theorem targetRatioAcceptProb_of_ne_zero {π : Θ → ℝ≥0∞} {θ θ' : Θ} (h0 : π θ ≠ 0) :
    targetRatioAcceptProb π θ θ' = min 1 (π θ' / π θ) := by simp [targetRatioAcceptProb, h0]

/-- The symmetric target-ratio acceptance probability is bounded above by $1$ everywhere. -/
theorem targetRatioAcceptProb_le_one (π : Θ → ℝ≥0∞) (θ θ' : Θ) :
    targetRatioAcceptProb π θ θ' ≤ 1 := by
  by_cases h0 : π θ = 0
  · rw [targetRatioAcceptProb_of_eq_zero h0]
  · rw [targetRatioAcceptProb_of_ne_zero h0]; exact min_le_left 1 _

/-- Whenever $\pi(\theta) \neq \infty$, every self-transition is accepted with probability $1$
under `ProbabilityTheory.targetRatioAcceptProb`. -/
theorem targetRatioAcceptProb_self {π : Θ → ℝ≥0∞} {θ : Θ} (h_top : π θ ≠ ⊤) :
    targetRatioAcceptProb π θ θ = 1 := by
  by_cases h0 : π θ = 0
  · exact targetRatioAcceptProb_of_eq_zero h0
  · rw [targetRatioAcceptProb_of_ne_zero h0, ENNReal.div_self h0 h_top, min_self]

/-- Whenever $\pi(\theta) \neq \infty$, the symmetric target-ratio acceptance flux satisfies
$\pi(\theta)\,\alpha_{\mathrm{sym}}(\pi)(\theta, \theta') = \min(\pi(\theta), \pi(\theta'))$. -/
theorem mul_targetRatioAcceptProb_eq_min {π : Θ → ℝ≥0∞} {θ θ' : Θ} (h_top : π θ ≠ ⊤) :
    π θ * targetRatioAcceptProb π θ θ' = min (π θ) (π θ') := by
  by_cases h0 : π θ = 0
  · simp [h0]
  · rw [targetRatioAcceptProb_of_ne_zero h0]
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ π θ * x) := fun _ _ hxy ↦ mul_le_mul_right hxy (π θ)
    rw [hmono.map_min, mul_one, ENNReal.mul_div_cancel h0 h_top]

/-- Random-walk Metropolis–Hastings simplification: when $q(\theta, \theta') = q(\theta', \theta)$
satisfies $0 < q(\theta, \theta') < \infty$, the Metropolis–Hastings acceptance probability reduces
to `ProbabilityTheory.targetRatioAcceptProb`. -/
theorem mhAcceptProb_eq_targetRatioAcceptProb_of_symm {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞}
    {θ θ' : Θ} (hsymm : q θ θ' = q θ' θ) (hq₀ : 0 < q θ θ') (hq_top : q θ θ' ≠ ⊤) :
    mhAcceptProb π q θ θ' = targetRatioAcceptProb π θ θ' := by
  by_cases hπ : π θ = 0
  · simp [mhAcceptProb, targetRatioAcceptProb, hπ]
  · rw [mhAcceptProb_of_mul_ne_zero (mul_ne_zero hπ hq₀.ne'), targetRatioAcceptProb_of_ne_zero hπ,
      ← hsymm, ENNReal.mul_div_mul_right (π θ') (π θ) hq₀.ne' hq_top]

/-- Compatibility of `ProbabilityTheory.mhAcceptProb` on `ENNReal.ofReal`-lifted real densities
with the real-valued Metropolis–Hastings ratio for nonnegative real weights $\pi$ and $q$. -/
theorem mhAcceptProb_ofReal_toReal {π : Θ → ℝ} {q : Θ → Θ → ℝ} {θ θ' : Θ}
    (hπθ : 0 ≤ π θ) (hπθ' : 0 ≤ π θ') (hq₁ : 0 ≤ q θ θ') (hq₂ : 0 ≤ q θ' θ) :
    (mhAcceptProb (fun x ↦ ENNReal.ofReal (π x)) (fun x y ↦ ENNReal.ofReal (q x y)) θ θ').toReal =
      if π θ * q θ θ' = 0 then 1 else min 1 ((π θ' * q θ' θ) / (π θ * q θ θ')) := by
  have ha : 0 ≤ π θ * q θ θ' := mul_nonneg hπθ hq₁
  have hb : 0 ≤ π θ' * q θ' θ := mul_nonneg hπθ' hq₂
  rw [mhAcceptProb_def, ← ENNReal.ofReal_mul hπθ, ← ENNReal.ofReal_mul hπθ']
  rcases eq_or_lt_of_le ha with h0 | hpos
  · simp [← h0]
  · have hne : ENNReal.ofReal (π θ * q θ θ') ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpos
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
      ite_eq_right_iff.mpr fun h ↦ (ne_of_gt hpos h).elim, ← ENNReal.ofReal_div_of_pos hpos,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
      ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg hb ha))]

/-- Joint measurability of `ProbabilityTheory.mhAcceptProb` when $\pi$ is measurable and $q$ is
jointly measurable. -/
theorem measurable_uncurry_mhAcceptProb [MeasurableSpace Θ] {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞}
    (hπ : Measurable π) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (mhAcceptProb π q)) := by
  have hfwd : Measurable (fun p : Θ × Θ ↦ π p.1 * q p.1 p.2) := (hπ.comp measurable_fst).mul hq
  have hrev : Measurable (fun p : Θ × Θ ↦ π p.2 * q p.2 p.1) :=
    (hπ.comp measurable_snd).mul (hq.comp measurable_swap)
  exact Measurable.ite (hfwd (measurableSet_singleton 0)) measurable_const
    (measurable_const.min (hrev.div hfwd))

/-- Joint measurability of `ProbabilityTheory.targetRatioAcceptProb` when $\pi$ is measurable. -/
theorem measurable_uncurry_targetRatioAcceptProb [MeasurableSpace Θ] {π : Θ → ℝ≥0∞}
    (hπ : Measurable π) : Measurable (Function.uncurry (targetRatioAcceptProb π)) :=
  Measurable.ite ((hπ.comp measurable_fst) (measurableSet_singleton 0)) measurable_const
    (measurable_const.min ((hπ.comp measurable_snd).div (hπ.comp measurable_fst)))

end ProbabilityTheory

end MetropolisHastingsAcceptance

section AcceptRejectKernel

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Given a proposal kernel $P : \mathrm{Kernel}\,\Theta\,\Theta$ and an acceptance-probability
function $\alpha : \Theta \to \Theta \to [0, \infty]$, the *rejection weight* at state
$\theta \in \Theta$ is $\int_{\Theta} \bigl(1 - \alpha(\theta, \theta')\bigr)\,P(\theta,
\mathrm{d}\theta')$. -/
noncomputable def acceptRejectRejectionProb (P : Kernel Θ Θ) (α : Θ → Θ → ℝ≥0∞) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ θ', (1 - α θ θ') ∂(P θ)

/-- Pointwise evaluation of `ProbabilityTheory.acceptRejectRejectionProb`. -/
@[simp, grind =]
theorem acceptRejectRejectionProb_apply (P : Kernel Θ Θ) (α : Θ → Θ → ℝ≥0∞) (θ : Θ) :
    acceptRejectRejectionProb P α θ = ∫⁻ θ', (1 - α θ θ') ∂(P θ) := rfl

/-- Measurability of `ProbabilityTheory.acceptRejectRejectionProb` for an s-finite proposal kernel
$P$ and a jointly measurable acceptance probability $\alpha$. -/
theorem measurable_acceptRejectRejectionProb (P : Kernel Θ Θ) [IsSFiniteKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) :
    Measurable (acceptRejectRejectionProb P α) :=
  (measurable_const.sub hα).lintegral_kernel_prod_right

/-- When $P$ is a Markov kernel and $\alpha(\theta, \theta') \le 1$ for all $\theta'$, the
rejection weight equals $1 - \int_\Theta \alpha(\theta, \theta')\,P(\theta, \mathrm{d}\theta')$. -/
theorem acceptRejectRejectionProb_eq_one_sub (P : Kernel Θ Θ) [IsMarkovKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (θ : Θ) (hle : ∀ θ', α θ θ' ≤ 1) :
    acceptRejectRejectionProb P α θ = 1 - ∫⁻ θ', α θ θ' ∂(P θ) := by
  have hsum : (∫⁻ θ', α θ θ' ∂(P θ)) + acceptRejectRejectionProb P α θ = 1 := by
    rw [acceptRejectRejectionProb_apply, ← lintegral_add_left hα.of_uncurry_left]
    have hpt : (fun θ' ↦ α θ θ' + (1 - α θ θ')) = fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun θ' ↦ add_tsub_cancel_of_le (hle θ')
    rw [hpt, lintegral_const, measure_univ, mul_one]
  have hfin : (∫⁻ θ', α θ θ' ∂(P θ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hle).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  rw [← hsum, ENNReal.add_sub_cancel_left hfin]

/-- The general *accept–reject transition kernel* associated with a proposal kernel
$P : \mathrm{Kernel}\,\Theta\,\Theta$ and an acceptance-probability function
$\alpha : \Theta \to \Theta \to [0, \infty]$: when $P$ is s-finite and $\alpha$ is jointly
measurable, from state $\theta$ a candidate $\theta'$ drawn from $P(\theta, \cdot)$ is accepted
with weight $\alpha(\theta, \theta')$ while rejected mass stays at $\theta$ via $\delta_\theta$
(and $0$ otherwise). -/
noncomputable def acceptRejectKernel (P : Kernel Θ Θ) (α : Θ → Θ → ℝ≥0∞) : Kernel Θ Θ :=
  @dite _ (IsSFiniteKernel P ∧ Measurable (Function.uncurry α)) (Classical.propDecidable _)
    (fun h ↦ @Kernel.withDensity Θ Θ _ _ P h.1 α +
      Kernel.withDensity Kernel.id (fun θ _ ↦ acceptRejectRejectionProb P α θ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `ProbabilityTheory.acceptRejectKernel`. -/
theorem acceptRejectKernel_def (P : Kernel Θ Θ) (α : Θ → Θ → ℝ≥0∞) :
    acceptRejectKernel P α =
      @dite _ (IsSFiniteKernel P ∧ Measurable (Function.uncurry α)) (Classical.propDecidable _)
        (fun h ↦ @Kernel.withDensity Θ Θ _ _ P h.1 α +
          Kernel.withDensity Kernel.id (fun θ _ ↦ acceptRejectRejectionProb P α θ))
        (fun _ ↦ 0) := rfl

/-- Explicit decomposition of `ProbabilityTheory.acceptRejectKernel` as the sum of its accepted
density kernel and on-site rejection kernel when $P$ is s-finite and $\alpha$ is jointly
measurable. -/
@[grind =]
theorem acceptRejectKernel_eq (P : Kernel Θ Θ) [hP : IsSFiniteKernel P] {α : Θ → Θ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) :
    acceptRejectKernel P α =
      Kernel.withDensity P α +
        Kernel.withDensity Kernel.id (fun θ _ ↦ acceptRejectRejectionProb P α θ) := by
  rw [acceptRejectKernel_def]; exact dite_eq_left ⟨hP, hα⟩

/-- When $\alpha$ is not jointly measurable, `ProbabilityTheory.acceptRejectKernel` defaults to the
zero kernel. -/
@[simp]
theorem acceptRejectKernel_of_not_measurable (P : Kernel Θ Θ) {α : Θ → Θ → ℝ≥0∞}
    (hα : ¬ Measurable (Function.uncurry α)) : acceptRejectKernel P α = 0 := by
  rw [acceptRejectKernel_def]; exact dite_eq_right fun h ↦ hα h.2

/-- At each state $\theta \in \Theta$, a jointly measurable acceptance function $\alpha$ over an
s-finite kernel $P$ induces the measure decomposition
$K_{\mathrm{AR}}(P, \alpha)(\theta) = P(\theta).\mathrm{withDensity}(\alpha(\theta, \cdot)) +
r(P, \alpha)(\theta)\,\delta_\theta$. -/
@[simp, grind =]
theorem acceptRejectKernel_apply (P : Kernel Θ Θ) [IsSFiniteKernel P] {α : Θ → Θ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) (θ : Θ) :
    acceptRejectKernel P α θ =
      (P θ).withDensity (α θ) + acceptRejectRejectionProb P α θ • Measure.dirac θ := by
  have hr : Measurable (Function.uncurry fun x (_ : Θ) ↦ acceptRejectRejectionProb P α x) :=
    (measurable_acceptRejectRejectionProb P hα).comp measurable_fst
  rw [acceptRejectKernel_eq P hα, add_apply, Kernel.withDensity_apply P hα θ,
    Kernel.withDensity_apply Kernel.id hr θ, Kernel.id_apply]
  congr 1; ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Evaluation of `ProbabilityTheory.acceptRejectKernel` on any measurable set $s \subseteq \Theta$:
$K_{\mathrm{AR}}(P, \alpha)(\theta, s) = \int_s \alpha(\theta, \theta')\,P(\theta,
\mathrm{d}\theta') + \mathbf{1}_s(\theta)\,r(P, \alpha)(\theta)$. -/
theorem acceptRejectKernel_apply' (P : Kernel Θ Θ) [IsSFiniteKernel P] {α : Θ → Θ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) (θ : Θ) {s : Set Θ} (hs : MeasurableSet s) :
    acceptRejectKernel P α θ s =
      (∫⁻ θ' in s, α θ θ' ∂(P θ)) + s.indicator 1 θ * ∫⁻ θ', (1 - α θ θ') ∂(P θ) := by
  rw [acceptRejectKernel_apply P hα θ, add_apply, withDensity_apply _ hs, smul_apply,
    Measure.dirac_apply' θ hs, smul_eq_mul, mul_comm, acceptRejectRejectionProb_apply]

/-- Lebesgue integration of a measurable nonnegative function $f : \Theta \to [0, \infty]$ against
`ProbabilityTheory.acceptRejectKernel` at state $\theta$. -/
theorem lintegral_acceptRejectKernel (P : Kernel Θ Θ) [IsSFiniteKernel P] {α : Θ → Θ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) {f : Θ → ℝ≥0∞} (hf : Measurable f) (θ : Θ) :
    ∫⁻ θ', f θ' ∂(acceptRejectKernel P α θ) =
      (∫⁻ θ', α θ θ' * f θ' ∂(P θ)) + acceptRejectRejectionProb P α θ * f θ := by
  rw [acceptRejectKernel_apply P hα θ, lintegral_add_measure,
    lintegral_withDensity_eq_lintegral_mul _ hα.of_uncurry_left hf,
    lintegral_smul_measure, lintegral_dirac' θ hf, smul_eq_mul]; rfl

/-- Almost-everywhere congruence of `ProbabilityTheory.acceptRejectKernel` in the acceptance
probability $\alpha$ under each proposal distribution $P(\theta, \cdot)$. -/
theorem acceptRejectKernel_congr_ae (P : Kernel Θ Θ) [IsSFiniteKernel P]
    {α β : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α))
    (hβ : Measurable (Function.uncurry β)) (hfg : ∀ θ, α θ =ᵐ[P θ] β θ) :
    acceptRejectKernel P α = acceptRejectKernel P β := by
  ext θ s hs
  rw [acceptRejectKernel_apply' P hα θ hs, acceptRejectKernel_apply' P hβ θ hs]
  congr 1
  · exact lintegral_congr_ae (ae_restrict_of_ae (hfg θ))
  · congr 1
    exact lintegral_congr_ae ((hfg θ).mono fun _ hθ' ↦ congrArg (1 - ·) hθ')

/-- When every candidate is accepted with probability $1$, the accept–reject kernel recovers the
proposal kernel $P$. -/
@[simp]
theorem acceptRejectKernel_one (P : Kernel Θ Θ) [IsSFiniteKernel P] :
    acceptRejectKernel P 1 = P := by
  have hrej : (fun θ (_ : Θ) ↦ acceptRejectRejectionProb P 1 θ) = 0 := by
    ext θ _; simp [acceptRejectRejectionProb]
  rw [acceptRejectKernel_eq P measurable_const, Kernel.withDensity_one, hrej,
    Kernel.withDensity_zero, add_zero]

/-- When every candidate of a Markov proposal kernel $P$ is rejected ($\alpha = 0$), the
accept–reject kernel reduces to the identity Dirac kernel `ProbabilityTheory.Kernel.id`. -/
@[simp]
theorem acceptRejectKernel_zero (P : Kernel Θ Θ) [IsMarkovKernel P] :
    acceptRejectKernel P 0 = Kernel.id := by
  have hrej : (fun θ (_ : Θ) ↦ acceptRejectRejectionProb P 0 θ) = 1 := by
    ext θ _; simp [acceptRejectRejectionProb]
  rw [acceptRejectKernel_eq P measurable_const, Kernel.withDensity_zero, hrej,
    Kernel.withDensity_one, zero_add]

/-- For any Markov proposal kernel $P$ and measurable acceptance-probability function $\alpha$
satisfying $\alpha(\theta, \theta') \le 1$ everywhere, `ProbabilityTheory.acceptRejectKernel` is
a Markov kernel. -/
theorem isMarkovKernel_acceptRejectKernel (P : Kernel Θ Θ) [IsMarkovKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hle : ∀ θ θ', α θ θ' ≤ 1) :
    IsMarkovKernel (acceptRejectKernel P α) := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  rw [acceptRejectKernel_apply' P hα θ MeasurableSet.univ, Measure.restrict_univ,
    indicator_univ, Pi.one_apply, one_mul, ← lintegral_add_left hα.of_uncurry_left]
  have hpt : (fun θ' ↦ α θ θ' + (1 - α θ θ')) = fun _ ↦ (1 : ℝ≥0∞) :=
    funext fun θ' ↦ add_tsub_cancel_of_le (hle θ θ')
  rw [hpt, lintegral_const, measure_univ, mul_one]

/-- Detailed-balance criterion for `ProbabilityTheory.acceptRejectKernel`: because the on-site
rejection term is automatically symmetric, `acceptRejectKernel P α` is reversible with respect
to $\mu$ whenever the accepted transition flux is symmetric on measurable rectangles. -/
theorem isReversible_acceptRejectKernel_of_accepted {P : Kernel Θ Θ} [IsSFiniteKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) {μ : Measure Θ}
    (hacc : ∀ ⦃A B : Set Θ⦄, MeasurableSet A → MeasurableSet B →
      ∫⁻ θ in A, ∫⁻ θ' in B, α θ θ' ∂(P θ) ∂μ =
        ∫⁻ θ in B, ∫⁻ θ' in A, α θ θ' ∂(P θ) ∂μ) :
    (acceptRejectKernel P α).IsReversible μ := by
  intro A B hA hB
  simp_rw [acceptRejectKernel_apply' P hα _ hB, acceptRejectKernel_apply' P hα _ hA]
  rw [lintegral_add_left (hα.setLIntegral_kernel_prod_right hB),
    lintegral_add_left (hα.setLIntegral_kernel_prod_right hA), hacc hA hB]
  congr 1
  have hind : ∀ S : Set Θ,
      (fun θ ↦ S.indicator (1 : Θ → ℝ≥0∞) θ * ∫⁻ θ', (1 - α θ θ') ∂(P θ)) =
        S.indicator (fun θ ↦ ∫⁻ θ', (1 - α θ θ') ∂(P θ)) := fun S ↦ by
    ext θ; by_cases h : θ ∈ S <;> simp [h]
  rw [hind B, hind A, lintegral_indicator hB, lintegral_indicator hA,
    Measure.restrict_restrict hB, Measure.restrict_restrict hA, inter_comm]

end ProbabilityTheory

end AcceptRejectKernel

section AcceptRejectUniformStep

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

private lemma uniformMeasure_zero_one_ofReal_le {a : ℝ≥0∞} (ha : a ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 {u : ℝ | ENNReal.ofReal u ≤ a} = a := by
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have hset : {u : ℝ | ENNReal.ofReal u ≤ a} ∩ Ioc (0 : ℝ) 1 = Ioc 0 a.toReal := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    refine ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, (ENNReal.ofReal_le_iff_le_toReal ha_top).mp h1⟩,
      fun ⟨h0, h2⟩ ↦ ⟨(ENNReal.ofReal_le_iff_le_toReal ha_top).mpr h2, h0,
        h2.trans (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha)⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    hset, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal ha_top]

variable {Θ : Type*}

/-- The deterministic *accept–reject selection map* from current state $\theta \in \Theta$: given a
proposed state–uniform pair $(\theta', u) \in \Theta \times \mathbb{R}$, returns $\theta'$ if
$\mathrm{ofReal}(u) \le \alpha(\theta, \theta')$ and retains $\theta$ otherwise. -/
noncomputable def acceptRejectStep (α : Θ → Θ → ℝ≥0∞) (θ : Θ) (p : Θ × ℝ) : Θ :=
  if ENNReal.ofReal p.2 ≤ α θ p.1 then p.1 else θ

/-- Pointwise evaluation of `ProbabilityTheory.acceptRejectStep`. -/
@[simp, grind =]
theorem acceptRejectStep_apply (α : Θ → Θ → ℝ≥0∞) (θ : Θ) (p : Θ × ℝ) :
    acceptRejectStep α θ p = if ENNReal.ofReal p.2 ≤ α θ p.1 then p.1 else θ := rfl

variable [MeasurableSpace Θ]

/-- Measurability of `ProbabilityTheory.acceptRejectStep` at a fixed state $\theta \in \Theta$
when $\alpha$ is jointly measurable. -/
theorem measurable_acceptRejectStep {α : Θ → Θ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) (θ : Θ) : Measurable (acceptRejectStep α θ) :=
  Measurable.ite
    (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd)
      (hα.of_uncurry_left.comp measurable_fst))
    measurable_fst measurable_const

/-- Joint measurability of `ProbabilityTheory.acceptRejectStep` in $(\theta, (\theta', u))$ when
$\alpha$ is jointly measurable. -/
theorem measurable_uncurry_acceptRejectStep {α : Θ → Θ → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) :
    Measurable (fun q : Θ × (Θ × ℝ) ↦ acceptRejectStep α q.1 q.2) :=
  Measurable.ite
    (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
      (hα.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    (measurable_fst.comp measurable_snd) measurable_fst

/-- Equivalence between `ProbabilityTheory.acceptRejectKernel` and two-step uniform
auxiliary-variable sampling: pushing forward $P(\theta, \cdot) \otimes \mathrm{Unif}(0, 1)$
(modeled by `TauCeti.Probability.uniformMeasure 0 1`) along `ProbabilityTheory.acceptRejectStep`
yields $K_{\mathrm{AR}}(P, \alpha)(\theta)$. -/
theorem map_acceptRejectStep_prod_eq_acceptRejectKernel (P : Kernel Θ Θ) [IsMarkovKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α))
    (hle : ∀ θ θ', α θ θ' ≤ 1) (θ : Θ) :
    Measure.map (acceptRejectStep α θ) ((P θ).prod (TauCeti.Probability.uniformMeasure 0 1)) =
      acceptRejectKernel P α θ := by
  ext s hs
  have hm := measurable_acceptRejectStep hα θ
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), acceptRejectKernel_apply' P hα θ hs]
  by_cases hθ : θ ∈ s
  · rw [indicator_of_mem hθ, Pi.one_apply, one_mul, ← lintegral_indicator hs,
      ← lintegral_add_left (hα.of_uncurry_left.indicator hs)]
    refine lintegral_congr fun θ' ↦ ?_
    by_cases hθ' : θ' ∈ s
    · have hpre : Prod.mk θ' ⁻¹' (acceptRejectStep α θ ⁻¹' s) = univ := by
        ext u; simp only [mem_preimage, acceptRejectStep, mem_univ, iff_true]
        split_ifs <;> assumption
      rw [hpre, measure_univ, indicator_of_mem hθ', add_tsub_cancel_of_le (hle θ θ')]
    · have hpre : Prod.mk θ' ⁻¹' (acceptRejectStep α θ ⁻¹' s) =
          {u : ℝ | ENNReal.ofReal u ≤ α θ θ'}ᶜ := by
        ext u; simp only [mem_preimage, acceptRejectStep, mem_compl_iff, mem_ofPred_eq]
        by_cases hu : ENNReal.ofReal u ≤ α θ θ' <;> simp [hu, hθ, hθ']
      have hmeas_u : MeasurableSet {u : ℝ | ENNReal.ofReal u ≤ α θ θ'} :=
        measurableSet_le ENNReal.measurable_ofReal measurable_const
      rw [hpre, measure_compl hmeas_u (measure_ne_top _ _), measure_univ,
        uniformMeasure_zero_one_ofReal_le (hle θ θ'), indicator_of_notMem hθ', zero_add]
  · rw [indicator_of_notMem hθ, zero_mul, add_zero, ← lintegral_indicator hs]
    refine lintegral_congr fun θ' ↦ ?_
    by_cases hθ' : θ' ∈ s
    · have hpre : Prod.mk θ' ⁻¹' (acceptRejectStep α θ ⁻¹' s) =
          {u : ℝ | ENNReal.ofReal u ≤ α θ θ'} := by
        ext u; simp only [mem_preimage, acceptRejectStep, mem_ofPred_eq]
        by_cases hu : ENNReal.ofReal u ≤ α θ θ' <;> simp [hu, hθ, hθ']
      rw [hpre, uniformMeasure_zero_one_ofReal_le (hle θ θ'), indicator_of_mem hθ']
    · have hpre : Prod.mk θ' ⁻¹' (acceptRejectStep α θ ⁻¹' s) = ∅ := by
        ext u; simp only [mem_preimage, acceptRejectStep, mem_empty_iff_false, iff_false]
        split_ifs <;> assumption
      rw [hpre, measure_empty, indicator_of_notMem hθ']

/-- Kernel-level uniform auxiliary-variable representation: mapping the product kernel
$\mathrm{id} \times_k (P \times_k \mathrm{const}(\mathrm{Unif}(0, 1)))$ by
`ProbabilityTheory.acceptRejectStep` recovers `ProbabilityTheory.acceptRejectKernel`. -/
theorem map_acceptRejectStep_kernel_eq (P : Kernel Θ Θ) [IsMarkovKernel P]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hle : ∀ θ θ', α θ θ' ≤ 1) :
    Kernel.map (Kernel.id ×ₖ (P ×ₖ Kernel.const Θ (TauCeti.Probability.uniformMeasure 0 1)))
        (fun q ↦ acceptRejectStep α q.1 q.2) = acceptRejectKernel P α := by
  ext θ : 1
  have hm := measurable_uncurry_acceptRejectStep hα
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  exact map_acceptRejectStep_prod_eq_acceptRejectKernel P hα hle θ

end ProbabilityTheory

end AcceptRejectUniformStep

section SwapInvarianceAndScaling

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Θ : Type*} [MeasurableSpace Θ]

/-- For any s-finite kernel $\kappa$ and s-finite measure $\mu$, coordinate-swap invariance of the
composition-product measure $\mu \otimes_m \kappa$ implies `ProbabilityTheory.Kernel.IsReversible`.
-/
theorem isReversible_of_map_swap_compProd {κ : Kernel Θ Θ} [IsSFiniteKernel κ]
    {μ : Measure Θ} [SFinite μ] (hswap : (μ ⊗ₘ κ).map Prod.swap = μ ⊗ₘ κ) :
    κ.IsReversible μ := by
  intro A B hA hB
  rw [← Measure.compProd_apply_prod hA hB, ← hswap,
    Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
    Measure.compProd_apply_prod hB hA]

private lemma map_swap_compProd_of_isReversible {κ : Kernel Θ Θ} [IsFiniteKernel κ]
    {μ : Measure Θ} [SigmaFinite μ] (hrev : κ.IsReversible μ) :
    (μ ⊗ₘ κ).map Prod.swap = μ ⊗ₘ κ := by
  have hF : (μ ⊗ₘ κ).FiniteSpanningSetsIn
      (image2 (· ×ˢ ·) {s : Set Θ | MeasurableSet s} {t : Set Θ | MeasurableSet t}) := by
    refine ⟨fun n ↦ spanningSets μ n ×ˢ spanningSets μ n,
      fun n ↦ ⟨spanningSets μ n, measurableSet_spanningSets μ n, spanningSets μ n,
        measurableSet_spanningSets μ n, rfl⟩, fun n ↦ ?_, ?_⟩
    · rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n)
        (measurableSet_spanningSets μ n)]
      calc ∫⁻ x in spanningSets μ n, κ x (spanningSets μ n) ∂μ
        _ ≤ ∫⁻ _ in spanningSets μ n, κ.bound ∂μ :=
          lintegral_mono fun x ↦
            (measure_mono (subset_univ _)).trans (Kernel.measure_le_bound _ _ _)
        _ = κ.bound * μ (spanningSets μ n) := by simp [MeasureTheory.lintegral_const]
        _ < ⊤ := ENNReal.mul_lt_top (Kernel.bound_lt_top κ) (measure_spanningSets_lt_top μ n)
    · ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_univ, iff_true]
      obtain ⟨i, hi⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : x ∈ _)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial : y ∈ _)
      exact ⟨max i j, monotone_spanningSets μ (le_max_left i j) hi,
        monotone_spanningSets μ (le_max_right i j) hj⟩
  refine (hF.ext generateFrom_prod.symm isPiSystem_prod ?_).symm
  rintro _ ⟨A, hA, B, hB, rfl⟩
  rw [Measure.map_apply measurable_swap (hA.prod hB), preimage_swap_prod,
    Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA, hrev hA hB]

/-- Characterization of `ProbabilityTheory.Kernel.IsReversible` for any finite kernel $\kappa$ and
$\sigma$-finite measure $\mu$ as coordinate-swap invariance of $\mu \otimes_m \kappa$ on
$\Theta \times \Theta$. -/
theorem isReversible_iff_map_swap_compProd {κ : Kernel Θ Θ} [IsFiniteKernel κ]
    {μ : Measure Θ} [SigmaFinite μ] :
    κ.IsReversible μ ↔ (μ ⊗ₘ κ).map Prod.swap = μ ⊗ₘ κ :=
  ⟨map_swap_compProd_of_isReversible, isReversible_of_map_swap_compProd⟩

/-- Reversibility of a kernel is preserved under scalar multiplication of the measure. -/
theorem isReversible_smul_measure {κ : Kernel Θ Θ} {μ : Measure Θ}
    (h : κ.IsReversible μ) (c : ℝ≥0∞) : κ.IsReversible (c • μ) := by
  intro A B hA hB
  rw [Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
    lintegral_smul_measure, h hA hB]

/-- Invariance of a measure under a kernel is preserved under scalar multiplication. -/
theorem invariant_smul_measure {κ : Kernel Θ Θ} {μ : Measure Θ}
    (h : κ.Invariant μ) (c : ℝ≥0∞) : κ.Invariant (c • μ) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable κ), lintegral_smul_measure,
    ← Measure.bind_apply hs (Kernel.aemeasurable κ), h.def, smul_apply]

end ProbabilityTheory

end SwapInvarianceAndScaling

section MetropolisHastingsKernel

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Given an s-finite reference measure $\nu$ on $\Theta$ and a transition density
$q : \Theta \to \Theta \to [0, \infty]$, the *proposal density kernel* sends each state
$\theta \in \Theta$ to $\nu.\mathrm{withDensity}(q(\theta, \cdot))$ when $q$ is jointly measurable
(and $0$ otherwise). -/
noncomputable def proposalDensityKernel (ν : Measure Θ) [SFinite ν]
    (q : Θ → Θ → ℝ≥0∞) : Kernel Θ Θ :=
  Kernel.withDensity (Kernel.const Θ ν) q

/-- Definitional unfolding of `ProbabilityTheory.proposalDensityKernel`. -/
theorem proposalDensityKernel_def (ν : Measure Θ) [SFinite ν] (q : Θ → Θ → ℝ≥0∞) :
    proposalDensityKernel ν q = Kernel.withDensity (Kernel.const Θ ν) q := rfl

/-- Pointwise evaluation of `ProbabilityTheory.proposalDensityKernel` for jointly measurable $q$.
-/
@[simp, grind =]
theorem proposalDensityKernel_apply (ν : Measure Θ) [SFinite ν] {q : Θ → Θ → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (θ : Θ) :
    proposalDensityKernel ν q θ = ν.withDensity (q θ) := by
  rw [proposalDensityKernel, Kernel.withDensity_apply _ hq θ, Kernel.const_apply]

/-- Setwise evaluation of `ProbabilityTheory.proposalDensityKernel` for jointly measurable $q$. -/
theorem proposalDensityKernel_apply' (ν : Measure Θ) [SFinite ν] {q : Θ → Θ → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (θ : Θ) (s : Set Θ) :
    proposalDensityKernel ν q θ s = ∫⁻ θ' in s, q θ θ' ∂ν := by
  rw [proposalDensityKernel, Kernel.withDensity_apply' _ hq θ s, Kernel.const_apply]

/-- For the constant unit proposal density $q \equiv 1$, `ProbabilityTheory.proposalDensityKernel`
reduces to the constant kernel `ProbabilityTheory.Kernel.const`. -/
@[simp]
theorem proposalDensityKernel_const_one (ν : Measure Θ) [SFinite ν] :
    proposalDensityKernel ν (fun _ _ ↦ 1) = Kernel.const Θ ν := by
  rw [proposalDensityKernel_def, Kernel.withDensity_one']

/-- For any finite-valued transition density $q$ over an s-finite reference measure $\nu$,
`ProbabilityTheory.proposalDensityKernel` is an s-finite kernel. -/
theorem isSFiniteKernel_proposalDensityKernel (ν : Measure Θ) [SFinite ν]
    {q : Θ → Θ → ℝ≥0∞} (hq_top : ∀ θ θ', q θ θ' ≠ ⊤) :
    IsSFiniteKernel (proposalDensityKernel ν q) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const Θ ν) hq_top

/-- When $q : \Theta \to \Theta \to [0, \infty]$ is jointly measurable and integrates to $1$
against $\nu$ for every starting state $\theta$, `ProbabilityTheory.proposalDensityKernel` is a
Markov kernel. -/
theorem isMarkovKernel_proposalDensityKernel (ν : Measure Θ) [SFinite ν]
    {q : Θ → Θ → ℝ≥0∞} (hq : Measurable (Function.uncurry q)) (hprob : ∀ θ, ∫⁻ θ', q θ θ' ∂ν = 1) :
    IsMarkovKernel (proposalDensityKernel ν q) := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  rw [proposalDensityKernel_apply' ν hq θ univ, Measure.restrict_univ, hprob θ]

/-- The measure-space *Metropolis–Hastings transition kernel* with reference measure $\nu$,
unnormalized target density $\pi : \Theta \to [0, \infty]$, and proposal density
$q : \Theta \to \Theta \to [0, \infty]$. -/
noncomputable def mhKernel (ν : Measure Θ) [SFinite ν] (π : Θ → ℝ≥0∞)
    (q : Θ → Θ → ℝ≥0∞) : Kernel Θ Θ :=
  acceptRejectKernel (proposalDensityKernel ν q) (mhAcceptProb π q)

/-- Definitional unfolding of `ProbabilityTheory.mhKernel`. -/
theorem mhKernel_def (ν : Measure Θ) [SFinite ν] (π : Θ → ℝ≥0∞) (q : Θ → Θ → ℝ≥0∞) :
    mhKernel ν π q = acceptRejectKernel (proposalDensityKernel ν q) (mhAcceptProb π q) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.mhKernel` as the sum of its accepted density
measure and on-site rejection Dirac mass. -/
@[simp, grind =]
theorem mhKernel_apply (ν : Measure Θ) [SFinite ν] {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞}
    (hπ : Measurable π) (hq : Measurable (Function.uncurry q))
    (hq_top : ∀ θ θ', q θ θ' ≠ ⊤) (θ : Θ) :
    mhKernel ν π q θ =
      (ν.withDensity (q θ)).withDensity (mhAcceptProb π q θ) +
        acceptRejectRejectionProb (proposalDensityKernel ν q) (mhAcceptProb π q) θ •
          Measure.dirac θ := by
  have : IsSFiniteKernel (proposalDensityKernel ν q) :=
    isSFiniteKernel_proposalDensityKernel ν hq_top
  rw [mhKernel_def, acceptRejectKernel_apply _ (measurable_uncurry_mhAcceptProb hπ hq) θ,
    proposalDensityKernel_apply ν hq θ]

/-- For any measurable target density $\pi$ and normalized measurable proposal density $q$ over
an s-finite reference measure $\nu$, `ProbabilityTheory.mhKernel` is a Markov kernel. -/
theorem isMarkovKernel_mhKernel (ν : Measure Θ) [SFinite ν] {π : Θ → ℝ≥0∞}
    {q : Θ → Θ → ℝ≥0∞} (hπ : Measurable π) (hq : Measurable (Function.uncurry q))
    (hprob : ∀ θ, ∫⁻ θ', q θ θ' ∂ν = 1) : IsMarkovKernel (mhKernel ν π q) := by
  have : IsMarkovKernel (proposalDensityKernel ν q) :=
    isMarkovKernel_proposalDensityKernel ν hq hprob
  exact isMarkovKernel_acceptRejectKernel _ (measurable_uncurry_mhAcceptProb hπ hq)
    (mhAcceptProb_le_one π q)

/-- Kernel-level Random-Walk Metropolis–Hastings identity: for any symmetric finite measurable
proposal density $q(\theta, \theta') = q(\theta', \theta)$, `ProbabilityTheory.mhKernel` coincides
globally with the accept–reject kernel driven by `ProbabilityTheory.targetRatioAcceptProb`. -/
theorem mhKernel_eq_acceptRejectKernel_of_symm (ν : Measure Θ) [SFinite ν]
    {π : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞} (hπ : Measurable π)
    (hq : Measurable (Function.uncurry q)) (hsymm : ∀ θ θ', q θ θ' = q θ' θ)
    (hq_top : ∀ θ θ', q θ θ' ≠ ⊤) :
    mhKernel ν π q = acceptRejectKernel (proposalDensityKernel ν q) (targetRatioAcceptProb π) := by
  have : IsSFiniteKernel (proposalDensityKernel ν q) :=
    isSFiniteKernel_proposalDensityKernel ν hq_top
  refine acceptRejectKernel_congr_ae _ (measurable_uncurry_mhAcceptProb hπ hq)
    (measurable_uncurry_targetRatioAcceptProb hπ) fun θ ↦ ?_
  rw [proposalDensityKernel_apply ν hq θ, Filter.EventuallyEq, ae_iff]
  have hsub : {θ' : Θ | ¬ mhAcceptProb π q θ θ' = targetRatioAcceptProb π θ θ'} ⊆
      {θ' : Θ | q θ θ' = 0} := fun θ' hne ↦ by
    by_contra hq₀
    exact hne (mhAcceptProb_eq_targetRatioAcceptProb_of_symm (hsymm θ θ')
      (pos_iff_ne_zero.mpr hq₀) (hq_top θ θ'))
  have hmeas0 : MeasurableSet {θ' : Θ | q θ θ' = 0} :=
    hq.of_uncurry_left (measurableSet_singleton 0)
  refine measure_mono_null hsub ?_
  rw [withDensity_apply _ hmeas0]
  exact (setLIntegral_eq_zero_iff hmeas0 hq.of_uncurry_left).mpr (ae_of_all ν fun _ hx ↦ hx)

/-- When the proposal density is identically $1$, `ProbabilityTheory.mhKernel` coincides with the
accept–reject kernel driven by `ProbabilityTheory.Kernel.const` and
`ProbabilityTheory.targetRatioAcceptProb`. -/
theorem mhKernel_const_one_eq_acceptRejectKernel (ν : Measure Θ) [SFinite ν] {π : Θ → ℝ≥0∞}
    (hπ : Measurable π) :
    mhKernel ν π (fun _ _ ↦ 1) =
      acceptRejectKernel (Kernel.const Θ ν) (targetRatioAcceptProb π) := by
  rw [mhKernel_eq_acceptRejectKernel_of_symm ν hπ measurable_const (fun _ _ ↦ rfl)
    (fun _ _ ↦ ENNReal.one_ne_top), proposalDensityKernel_const_one]

/-- Detailed balance (reversibility) of `ProbabilityTheory.mhKernel` with respect to the
unnormalized target measure $\nu.\mathrm{withDensity}(\pi)$ over any $\sigma$-finite reference
measure $\nu$. -/
theorem isReversible_mhKernel (ν : Measure Θ) [SigmaFinite ν] {π : Θ → ℝ≥0∞}
    {q : Θ → Θ → ℝ≥0∞} (hπ : Measurable π) (hq : Measurable (Function.uncurry q))
    (hπ_top : ∀ θ, π θ ≠ ⊤) (hq_top : ∀ θ θ', q θ θ' ≠ ⊤) :
    (mhKernel ν π q).IsReversible (ν.withDensity π) := by
  have : IsSFiniteKernel (proposalDensityKernel ν q) :=
    isSFiniteKernel_proposalDensityKernel ν hq_top
  have hα := measurable_uncurry_mhAcceptProb hπ hq
  rw [mhKernel_def]
  refine isReversible_acceptRejectKernel_of_accepted hα fun A B hA hB ↦ ?_
  have h_inner : ∀ (S : Set Θ) (hS : MeasurableSet S) (θ : Θ),
      (∫⁻ θ' in S, mhAcceptProb π q θ θ' ∂(proposalDensityKernel ν q θ)) =
        ∫⁻ θ' in S, q θ θ' * mhAcceptProb π q θ θ' ∂ν := fun S hS θ ↦ by
    rw [proposalDensityKernel_apply ν hq θ,
      setLIntegral_withDensity_eq_setLIntegral_mul ν hq.of_uncurry_left hα.of_uncurry_left hS]
    rfl
  simp_rw [h_inner B hB, h_inner A hA]
  have hm_int : ∀ (S : Set Θ),
      Measurable (fun θ ↦ ∫⁻ θ' in S, q θ θ' * mhAcceptProb π q θ θ' ∂ν) :=
    fun S ↦ (hq.mul hα).lintegral_prod_right' (ν := ν.restrict S)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hπ (hm_int B) hA,
    setLIntegral_withDensity_eq_setLIntegral_mul ν hπ (hm_int A) hB]
  simp only [Pi.mul_apply]
  have hpull : ∀ (S T : Set Θ),
      (∫⁻ θ in S, π θ * ∫⁻ θ' in T, q θ θ' * mhAcceptProb π q θ θ' ∂ν ∂ν) =
        ∫⁻ θ in S, ∫⁻ θ' in T, π θ * q θ θ' * mhAcceptProb π q θ θ' ∂ν ∂ν := fun S T ↦
    lintegral_congr fun θ ↦ by
      have hm_prod : Measurable (fun θ' ↦ q θ θ' * mhAcceptProb π q θ θ') :=
        hq.of_uncurry_left.mul hα.of_uncurry_left
      rw [← lintegral_const_mul (π θ) hm_prod]
      exact lintegral_congr fun θ' ↦ (mul_assoc _ _ _).symm
  rw [hpull A B, hpull B A]
  have hswap_eq :
      (∫⁻ θ in A, ∫⁻ θ' in B, π θ * q θ θ' * mhAcceptProb π q θ θ' ∂ν ∂ν) =
        ∫⁻ θ in A, ∫⁻ θ' in B, π θ' * q θ' θ * mhAcceptProb π q θ' θ ∂ν ∂ν :=
    lintegral_congr fun θ ↦ lintegral_congr fun θ' ↦
      flux_balance_mhAcceptProb (ENNReal.mul_ne_top (hπ_top θ) (hq_top θ θ'))
        (ENNReal.mul_ne_top (hπ_top θ') (hq_top θ' θ))
  rw [hswap_eq]
  exact lintegral_lintegral_swap
    ((((hπ.comp measurable_snd).mul (hq.comp measurable_swap)).mul
      (hα.comp measurable_swap)).aemeasurable)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of the unnormalized target measure
$\nu.\mathrm{withDensity}(\pi)$ under `ProbabilityTheory.mhKernel`. -/
theorem invariant_mhKernel (ν : Measure Θ) [SigmaFinite ν] {π : Θ → ℝ≥0∞}
    {q : Θ → Θ → ℝ≥0∞} (hπ : Measurable π) (hq : Measurable (Function.uncurry q))
    (hπ_top : ∀ θ, π θ ≠ ⊤) (hq_top : ∀ θ θ', q θ θ' ≠ ⊤)
    (hprob : ∀ θ, ∫⁻ θ', q θ θ' ∂ν = 1) :
    (mhKernel ν π q).Invariant (ν.withDensity π) := by
  have : IsMarkovKernel (mhKernel ν π q) := isMarkovKernel_mhKernel ν hπ hq hprob
  exact (isReversible_mhKernel ν hπ hq hπ_top hq_top).invariant

end ProbabilityTheory

end MetropolisHastingsKernel

section NormalizedDensityMeasure

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

section General

variable {α : Type*} [MeasurableSpace α]

/-- Given a reference measure $\mu$ on $\alpha$ and an unnormalized density
$p : \alpha \to [0, \infty]$, the *normalized density measure* rescales
$\mu.\mathrm{withDensity}(p)$ by $\bigl(\int_\alpha p\,\mathrm{d}\mu\bigr)^{-1}$. -/
noncomputable def normalizedDensityMeasure (μ : Measure α) (p : α → ℝ≥0∞) : Measure α :=
  (∫⁻ x, p x ∂μ)⁻¹ • μ.withDensity p

/-- Definitional unfolding of `ProbabilityTheory.normalizedDensityMeasure`. -/
@[grind =]
theorem normalizedDensityMeasure_def (μ : Measure α) (p : α → ℝ≥0∞) :
    normalizedDensityMeasure μ p = (∫⁻ x, p x ∂μ)⁻¹ • μ.withDensity p := rfl

/-- Evaluation of `ProbabilityTheory.normalizedDensityMeasure` on a measurable set
$s \subseteq \alpha$. -/
@[simp, grind =]
theorem normalizedDensityMeasure_apply (μ : Measure α) (p : α → ℝ≥0∞) {s : Set α}
    (hs : MeasurableSet s) :
    normalizedDensityMeasure μ p s = (∫⁻ x, p x ∂μ)⁻¹ * ∫⁻ x in s, p x ∂μ := by
  rw [normalizedDensityMeasure_def, smul_apply, withDensity_apply _ hs, smul_eq_mul]

/-- Real-valued set evaluation of `ProbabilityTheory.normalizedDensityMeasure` on a measurable
set $s \subseteq \alpha$. -/
theorem normalizedDensityMeasure_real_apply (μ : Measure α) (p : α → ℝ≥0∞) {s : Set α}
    (hs : MeasurableSet s) :
    (normalizedDensityMeasure μ p).real s =
      (∫⁻ x in s, p x ∂μ).toReal / (∫⁻ x, p x ∂μ).toReal := by
  rw [Measure.real, normalizedDensityMeasure_apply μ p hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

/-- Whenever $0 < \int_\alpha p\,\mathrm{d}\mu < \infty$,
`ProbabilityTheory.normalizedDensityMeasure` is a probability measure. -/
theorem isProbabilityMeasure_normalizedDensityMeasure {μ : Measure α} {p : α → ℝ≥0∞}
    (hpos : 0 < ∫⁻ x, p x ∂μ) (htop : ∫⁻ x, p x ∂μ ≠ ⊤) :
    IsProbabilityMeasure (normalizedDensityMeasure μ p) :=
  ⟨by rw [normalizedDensityMeasure_apply μ p MeasurableSet.univ, Measure.restrict_univ,
        ENNReal.inv_mul_cancel hpos.ne' htop]⟩

/-- Lower Lebesgue integral of a measurable nonnegative function against
`ProbabilityTheory.normalizedDensityMeasure`. -/
theorem lintegral_normalizedDensityMeasure (μ : Measure α) {p : α → ℝ≥0∞} (hp : Measurable p)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(normalizedDensityMeasure μ p) =
      (∫⁻ x, p x ∂μ)⁻¹ * ∫⁻ x, p x * f x ∂μ := by
  rw [normalizedDensityMeasure_def, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul μ hp hf, smul_eq_mul]; rfl

/-- Bochner integrability characterization for `ProbabilityTheory.normalizedDensityMeasure` when
$0 < \int_\alpha p\,\mathrm{d}\mu < \infty$ and $p$ is measurable. -/
theorem integrable_normalizedDensityMeasure_iff {μ : Measure α} {p : α → ℝ≥0∞}
    (hp : Measurable p) (hpos : 0 < ∫⁻ x, p x ∂μ) (htop : ∫⁻ x, p x ∂μ ≠ ⊤) {f : α → ℝ} :
    Integrable f (normalizedDensityMeasure μ p) ↔
      Integrable (fun x ↦ (p x).toReal * f x) μ := by
  rw [normalizedDensityMeasure_def,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hpos.ne'),
    integrable_withDensity_iff_integrable_smul' hp (ae_lt_top hp htop)]
  simp only [smul_eq_mul]

/-- Bochner expectation formula under `ProbabilityTheory.normalizedDensityMeasure` for a
measurable density $p$ with $\int_\alpha p\,\mathrm{d}\mu \neq \infty$. -/
theorem integral_normalizedDensityMeasure (μ : Measure α) {p : α → ℝ≥0∞} (hp : Measurable p)
    (htop : ∫⁻ x, p x ∂μ ≠ ⊤) (f : α → ℝ) :
    ∫ x, f x ∂(normalizedDensityMeasure μ p) =
      (∫ x, (p x).toReal * f x ∂μ) / (∫⁻ x, p x ∂μ).toReal := by
  by_cases hzero : ∫⁻ x, p x ∂μ = 0
  · have hwd : μ.withDensity p = 0 := by
      rw [withDensity_congr_ae ((lintegral_eq_zero_iff hp).mp hzero), withDensity_zero]
    rw [normalizedDensityMeasure_def, hwd, smul_zero, integral_zero_measure, hzero,
      ENNReal.toReal_zero, div_zero]
  · rw [normalizedDensityMeasure_def, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul hp (ae_lt_top hp htop),
      ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div]
    simp only [smul_eq_mul]

/-- Detailed balance of `ProbabilityTheory.mhKernel` with respect to
`ProbabilityTheory.normalizedDensityMeasure` over any $\sigma$-finite reference measure $\mu$. -/
theorem isReversible_mhKernel_normalizedDensityMeasure (μ : Measure α) [SigmaFinite μ]
    {p : α → ℝ≥0∞} {q : α → α → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable (Function.uncurry q)) (hp_top : ∀ x, p x ≠ ⊤)
    (hq_top : ∀ x y, q x y ≠ ⊤) :
    (mhKernel μ p q).IsReversible (normalizedDensityMeasure μ p) :=
  isReversible_smul_measure (isReversible_mhKernel μ hp hq hp_top hq_top) _

/-- Stationarity of `ProbabilityTheory.normalizedDensityMeasure` under
`ProbabilityTheory.mhKernel`. -/
theorem invariant_mhKernel_normalizedDensityMeasure (μ : Measure α) [SigmaFinite μ]
    {p : α → ℝ≥0∞} {q : α → α → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable (Function.uncurry q)) (hp_top : ∀ x, p x ≠ ⊤)
    (hq_top : ∀ x y, q x y ≠ ⊤) (hprob : ∀ x, ∫⁻ y, q x y ∂μ = 1) :
    (mhKernel μ p q).Invariant (normalizedDensityMeasure μ p) :=
  invariant_smul_measure (invariant_mhKernel μ hp hq hp_top hq_top hprob) _

end General

/-- Normalizing the unnormalized two-sided exponential density
$x \mapsto \exp(-|x - \mu_0| / b)$ against Lebesgue measure on $\mathbb{R}$ recovers
`TauCeti.Probability.laplaceMeasure` with location $\mu_0$ and scale $b > 0$. -/
theorem normalizedDensityMeasure_exp_neg_abs_eq_laplaceMeasure (μ₀ : ℝ) {b : ℝ} (hb : 0 < b) :
    normalizedDensityMeasure volume (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-|x - μ₀| / b))) =
      TauCeti.Probability.laplaceMeasure μ₀ b := by
  let p : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-|x - μ₀| / b))
  have hb2 : 0 < 2 * b := by positivity
  have hpdf : ∀ x : ℝ, TauCeti.Probability.laplacePDF μ₀ b x =
      ENNReal.ofReal ((2 * b)⁻¹) * p x := fun x ↦ by
    rw [TauCeti.Probability.laplacePDF_of_pos hb, ENNReal.ofReal_mul (inv_nonneg.mpr hb2.le)]
  have hp_meas : Measurable p := by fun_prop
  have hZ : ∫⁻ x : ℝ, p x = ENNReal.ofReal (2 * b) := by
    have h1 := TauCeti.Probability.lintegral_laplacePDF_eq_one hb μ₀
    simp_rw [hpdf] at h1
    rw [lintegral_const_mul _ hp_meas] at h1
    calc ∫⁻ x : ℝ, p x
      _ = ENNReal.ofReal (2 * b) * (ENNReal.ofReal ((2 * b)⁻¹) * ∫⁻ x : ℝ, p x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hb2.le, mul_inv_cancel₀ hb2.ne',
          ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (2 * b) := by rw [h1, mul_one]
  rw [normalizedDensityMeasure_def, TauCeti.Probability.laplaceMeasure_eq_withDensity, hZ,
    ← ENNReal.ofReal_inv_of_pos hb2, ← withDensity_smul _ hp_meas]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, hpdf]

end ProbabilityTheory

end NormalizedDensityMeasure
