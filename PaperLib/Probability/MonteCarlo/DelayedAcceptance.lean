module

public import PaperLib.Probability.MonteCarlo.MetropolisHastings

/-!
# Two-Stage Christen–Fox Delayed-Acceptance Markov Chain Monte Carlo

When evaluating a fine-resolution unnormalized target density
$\widetilde{\pi} : \Theta \to [0, \infty]$ at every Markov chain Monte Carlo proposal is
computationally expensive, Christen and Fox's two-stage Delayed-Acceptance scheme first screens
candidates through an inexpensive Stage-1 kernel $K_1$ reversible with respect to a surrogate
measure $\widehat{\mu}(\mathrm{d}\theta) = \widehat{\pi}(\theta)\,\nu(\mathrm{d}\theta)$, and
evaluates $\widetilde{\pi}$ only on proposals accepted by $K_1$:

1. **Stage-2 Delayed-Acceptance ratios, effective Stage-1 density, and Delayed-Acceptance kernel**:
   the Stage-2 acceptance probability `ProbabilityTheory.delayedAcceptanceProb`, the effective
   Stage-1 off-diagonal proposal density `ProbabilityTheory.effectiveStageOneDensity`, and the
   two-stage Delayed-Acceptance transition kernel `ProbabilityTheory.delayedAcceptanceKernel`.
2. **Cross-balance identities and Stage-2 proposal cancellation**: unit bounds, self-density
   reduction `ProbabilityTheory.delayedAcceptanceProb_self_density`, pointwise cross-balance
   `ProbabilityTheory.mul_delayedAcceptanceProb_eq_min` and
   `ProbabilityTheory.cross_balance_delayedAcceptanceProb`, importance-weight balance
   `ProbabilityTheory.div_mul_delayedAcceptanceProb_comm`, and exact cancellation of the Stage-1
   effective density inside the Stage-2 Metropolis–Hastings ratio
   `ProbabilityTheory.mhAcceptProb_effectiveStageOneDensity_eq_delayedAcceptanceProb`.
3. **Christen–Fox kernel-level reversibility, stationarity, and continuum witnesses**:
   self-density identity `ProbabilityTheory.delayedAcceptanceKernel_self_density`, Markov
   preservation `ProbabilityTheory.isMarkovKernel_delayedAcceptanceKernel`, detailed balance
   `ProbabilityTheory.isReversible_delayedAcceptanceKernel` and stationarity
   `ProbabilityTheory.invariant_delayedAcceptanceKernel` under $\nu$-almost-everywhere support
   domination $\widehat{\pi}(\theta) = 0 \implies \widetilde{\pi}(\theta) = 0$, rescaled and
   `ProbabilityTheory.normalizedDensityMeasure` variants, specialization to
   `ProbabilityTheory.mhKernel`, a continuum witness on $\mathbb{R}$ over
   `TauCeti.Probability.uniformMeasure 0 1`, and a counterexample demonstrating the sharpness of
   the support-domination hypothesis.

## Main declarations

* `ProbabilityTheory.delayedAcceptanceProb`, `ProbabilityTheory.effectiveStageOneDensity`,
  `ProbabilityTheory.delayedAcceptanceKernel`.
* `ProbabilityTheory.delayedAcceptanceProb_le_one`,
  `ProbabilityTheory.delayedAcceptanceProb_self_density`,
  `ProbabilityTheory.mul_delayedAcceptanceProb_eq_min`,
  `ProbabilityTheory.cross_balance_delayedAcceptanceProb`,
  `ProbabilityTheory.div_mul_delayedAcceptanceProb_comm`,
  `ProbabilityTheory.mhAcceptProb_effectiveStageOneDensity_eq_delayedAcceptanceProb`.
* `ProbabilityTheory.delayedAcceptanceKernel_self_density`,
  `ProbabilityTheory.isMarkovKernel_delayedAcceptanceKernel`,
  `ProbabilityTheory.isReversible_delayedAcceptanceKernel`,
  `ProbabilityTheory.invariant_delayedAcceptanceKernel`,
  `ProbabilityTheory.isReversible_delayedAcceptanceKernel_smul`,
  `ProbabilityTheory.invariant_delayedAcceptanceKernel_smul`,
  `ProbabilityTheory.isReversible_delayedAcceptanceKernel_normalizedDensityMeasure`,
  `ProbabilityTheory.invariant_delayedAcceptanceKernel_normalizedDensityMeasure`,
  `ProbabilityTheory.isReversible_delayedAcceptanceKernel_mhKernel`,
  `ProbabilityTheory.invariant_delayedAcceptanceKernel_mhKernel`.
* `ProbabilityTheory.continuumWitnessTargetDensity`,
  `ProbabilityTheory.continuum_delayedAcceptanceKernel_witness`,
  `ProbabilityTheory.not_isReversible_delayedAcceptanceKernel_dirac_zero_density`.

## References

* Sohail Reddy, *Hierarchical Gaussian Random Fields for Multilevel Markov Chain Monte Carlo:
  Coupling Stochastic Partial Differential Equation and The Karhunen-Loève Decomposition*,
  arXiv:2503.13830 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section DelayedAcceptanceRatio

open scoped ENNReal

namespace ProbabilityTheory

variable {Θ : Type*}

/-- Let $\widehat{\pi}, \widetilde{\pi} : \Theta \to [0, \infty]$ be surrogate and fine-resolution
unnormalized target densities on $\Theta$. The *Stage-2 Delayed-Acceptance probability* from current
state $\theta$ to Stage-1 accepted candidate $\theta'$ equals $1$ when
$\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta') = 0$ and
$\min\bigl(1, (\widetilde{\pi}(\theta')\,\widehat{\pi}(\theta)) /
(\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta'))\bigr)$ otherwise. -/
noncomputable def delayedAcceptanceProb (πHat πTilde : Θ → ℝ≥0∞) (θ θ' : Θ) : ℝ≥0∞ :=
  if πTilde θ * πHat θ' = 0 then 1 else min 1 ((πTilde θ' * πHat θ) / (πTilde θ * πHat θ'))

/-- Definitional unfolding of `ProbabilityTheory.delayedAcceptanceProb`. -/
theorem delayedAcceptanceProb_def (πHat πTilde : Θ → ℝ≥0∞) (θ θ' : Θ) :
    delayedAcceptanceProb πHat πTilde θ θ' =
      if πTilde θ * πHat θ' = 0 then 1
      else min 1 ((πTilde θ' * πHat θ) / (πTilde θ * πHat θ')) := rfl

/-- When the forward cross-product vanishes ($\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta') = 0$),
`ProbabilityTheory.delayedAcceptanceProb` equals $1$. -/
@[simp, grind =]
theorem delayedAcceptanceProb_of_mul_eq_zero {πHat πTilde : Θ → ℝ≥0∞} {θ θ' : Θ}
    (h0 : πTilde θ * πHat θ' = 0) : delayedAcceptanceProb πHat πTilde θ θ' = 1 := by
  simp [delayedAcceptanceProb, h0]

/-- When $\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta') \neq 0$, the Stage-2
Delayed-Acceptance probability equals
$\min\bigl(1, (\widetilde{\pi}(\theta')\,\widehat{\pi}(\theta)) /
(\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta'))\bigr)$. -/
theorem delayedAcceptanceProb_of_mul_ne_zero {πHat πTilde : Θ → ℝ≥0∞} {θ θ' : Θ}
    (h0 : πTilde θ * πHat θ' ≠ 0) :
    delayedAcceptanceProb πHat πTilde θ θ' =
      min 1 ((πTilde θ' * πHat θ) / (πTilde θ * πHat θ')) := by
  simp [delayedAcceptanceProb, h0]

/-- Joint measurability of `ProbabilityTheory.delayedAcceptanceProb` on $\Theta \times \Theta$ when
both $\widehat{\pi}$ and $\widetilde{\pi}$ are measurable. -/
theorem measurable_uncurry_delayedAcceptanceProb [MeasurableSpace Θ] {πHat πTilde : Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde) :
    Measurable (Function.uncurry (delayedAcceptanceProb πHat πTilde)) := by
  have hfwd : Measurable (fun p : Θ × Θ ↦ πTilde p.1 * πHat p.2) :=
    (hTilde.comp measurable_fst).mul (hHat.comp measurable_snd)
  have hrev : Measurable (fun p : Θ × Θ ↦ πTilde p.2 * πHat p.1) :=
    (hTilde.comp measurable_snd).mul (hHat.comp measurable_fst)
  exact Measurable.ite (hfwd (measurableSet_singleton 0)) measurable_const
    (measurable_const.min (hrev.div hfwd))

/-- The *effective Stage-1 off-diagonal density*
$q_{\mathrm{eff}}(\widehat{\pi}, q)(\theta, \theta') =
q(\theta, \theta')\,\alpha_{\mathrm{MH}}(\widehat{\pi}, q)(\theta, \theta')$ induced by a raw
proposal density $q : \Theta \to \Theta \to [0, \infty]$ and Stage-1 surrogate density
$\widehat{\pi} : \Theta \to [0, \infty]$. -/
noncomputable def effectiveStageOneDensity (πHat : Θ → ℝ≥0∞) (q : Θ → Θ → ℝ≥0∞) (θ θ' : Θ) :
    ℝ≥0∞ :=
  q θ θ' * mhAcceptProb πHat q θ θ'

/-- Pointwise evaluation of `ProbabilityTheory.effectiveStageOneDensity`. -/
@[simp, grind =]
theorem effectiveStageOneDensity_apply (πHat : Θ → ℝ≥0∞) (q : Θ → Θ → ℝ≥0∞) (θ θ' : Θ) :
    effectiveStageOneDensity πHat q θ θ' = q θ θ' * mhAcceptProb πHat q θ θ' := rfl

/-- For all states $\theta, \theta' \in \Theta$, the Stage-2 Delayed-Acceptance probability is at
most $1$. -/
theorem delayedAcceptanceProb_le_one (πHat πTilde : Θ → ℝ≥0∞) (θ θ' : Θ) :
    delayedAcceptanceProb πHat πTilde θ θ' ≤ 1 := by
  by_cases h0 : πTilde θ * πHat θ' = 0
  · rw [delayedAcceptanceProb_of_mul_eq_zero h0]
  · rw [delayedAcceptanceProb_of_mul_ne_zero h0]; exact min_le_left 1 _

/-- The Stage-2 Delayed-Acceptance probability is finite everywhere. -/
theorem delayedAcceptanceProb_ne_top (πHat πTilde : Θ → ℝ≥0∞) (θ θ' : Θ) :
    delayedAcceptanceProb πHat πTilde θ θ' ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (delayedAcceptanceProb_le_one πHat πTilde θ θ')

/-- Whenever $\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta) \neq \infty$, every self-transition
from $\theta$ to $\theta$ has Stage-2 Delayed-Acceptance probability $1$. -/
theorem delayedAcceptanceProb_self {πHat πTilde : Θ → ℝ≥0∞} {θ : Θ}
    (h_top : πTilde θ * πHat θ ≠ ⊤) :
    delayedAcceptanceProb πHat πTilde θ θ = 1 := by
  by_cases h0 : πTilde θ * πHat θ = 0
  · exact delayedAcceptanceProb_of_mul_eq_zero h0
  · rw [delayedAcceptanceProb_of_mul_ne_zero h0, ENNReal.div_self h0 h_top, min_self]

/-- When the Stage-2 target density coincides with a finite Stage-1 surrogate density
$\widehat{\pi}$, the Stage-2 Delayed-Acceptance probability is identically $1$. -/
theorem delayedAcceptanceProb_self_density {πHat : Θ → ℝ≥0∞} (hHat_top : ∀ θ, πHat θ ≠ ⊤)
    (θ θ' : Θ) : delayedAcceptanceProb πHat πHat θ θ' = 1 := by
  by_cases h0 : πHat θ * πHat θ' = 0
  · exact delayedAcceptanceProb_of_mul_eq_zero h0
  · have h_top : πHat θ * πHat θ' ≠ ⊤ := ENNReal.mul_ne_top (hHat_top θ) (hHat_top θ')
    rw [delayedAcceptanceProb_of_mul_ne_zero h0, mul_comm (πHat θ') (πHat θ),
      ENNReal.div_self h0 h_top, min_self]

/-- Forward cross-product minimum identity: whenever
$\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta') \neq \infty$, one has
$\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta')\,\alpha_{\mathrm{DA}}(\widehat{\pi},
\widetilde{\pi})(\theta, \theta') = \min\bigl(\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta'),
\widetilde{\pi}(\theta')\,\widehat{\pi}(\theta)\bigr)$. -/
theorem mul_delayedAcceptanceProb_eq_min {πHat πTilde : Θ → ℝ≥0∞} {θ θ' : Θ}
    (h_top : πTilde θ * πHat θ' ≠ ⊤) :
    πTilde θ * πHat θ' * delayedAcceptanceProb πHat πTilde θ θ' =
      min (πTilde θ * πHat θ') (πTilde θ' * πHat θ) := by
  by_cases h0 : πTilde θ * πHat θ' = 0
  · simp [h0]
  · rw [delayedAcceptanceProb_of_mul_ne_zero h0]
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ (πTilde θ * πHat θ') * x) :=
      fun _ _ hxy ↦ mul_le_mul_right hxy _
    rw [hmono.map_min, mul_one, ENNReal.mul_div_cancel h0 h_top]

/-- Symmetric cross-balance identity for `ProbabilityTheory.delayedAcceptanceProb` whenever both
cross-products $\widetilde{\pi}(\theta)\,\widehat{\pi}(\theta')$ and
$\widetilde{\pi}(\theta')\,\widehat{\pi}(\theta)$ are finite. -/
theorem cross_balance_delayedAcceptanceProb {πHat πTilde : Θ → ℝ≥0∞} {θ θ' : Θ}
    (h₁ : πTilde θ * πHat θ' ≠ ⊤) (h₂ : πTilde θ' * πHat θ ≠ ⊤) :
    πTilde θ * πHat θ' * delayedAcceptanceProb πHat πTilde θ θ' =
      πTilde θ' * πHat θ * delayedAcceptanceProb πHat πTilde θ' θ := by
  rw [mul_delayedAcceptanceProb_eq_min h₁, mul_delayedAcceptanceProb_eq_min h₂, min_comm]

/-- Importance-weight balance: when $0 < \widehat{\pi}(\theta), \widehat{\pi}(\theta') < \infty$
and $\widetilde{\pi}(\theta), \widetilde{\pi}(\theta') < \infty$, the importance ratio
$w(x) = \widetilde{\pi}(x) / \widehat{\pi}(x)$ satisfies
$w(\theta)\,\alpha_{\mathrm{DA}}(\widehat{\pi}, \widetilde{\pi})(\theta, \theta') =
w(\theta')\,\alpha_{\mathrm{DA}}(\widehat{\pi}, \widetilde{\pi})(\theta', \theta)$. -/
theorem div_mul_delayedAcceptanceProb_comm {πHat πTilde : Θ → ℝ≥0∞} {θ θ' : Θ}
    (hHat₀ : 0 < πHat θ) (hHat_top : πHat θ ≠ ⊤)
    (hHat₀' : 0 < πHat θ') (hHat_top' : πHat θ' ≠ ⊤)
    (hTilde_top : πTilde θ ≠ ⊤) (hTilde_top' : πTilde θ' ≠ ⊤) :
    (πTilde θ / πHat θ) * delayedAcceptanceProb πHat πTilde θ θ' =
      (πTilde θ' / πHat θ') * delayedAcceptanceProb πHat πTilde θ' θ := by
  have hprod_ne_zero : πHat θ * πHat θ' ≠ 0 := mul_ne_zero hHat₀.ne' hHat₀'.ne'
  have hprod_ne_top : πHat θ * πHat θ' ≠ ⊤ := ENNReal.mul_ne_top hHat_top hHat_top'
  have hcross := cross_balance_delayedAcceptanceProb
    (ENNReal.mul_ne_top hTilde_top hHat_top') (ENNReal.mul_ne_top hTilde_top' hHat_top)
  have hcancel : ∀ (a b c d : ℝ≥0∞), a ≠ 0 → a ≠ ⊤ →
      (a * b) * ((c / a) * d) = c * b * d := by
    intro a b c d ha0 hat
    calc (a * b) * ((c / a) * d)
        = (c / a * a) * b * d := by ring
      _ = c * b * d := by rw [ENNReal.div_mul_cancel ha0 hat]
  refine (ENNReal.mul_right_inj hprod_ne_zero hprod_ne_top).mp ?_
  rw [hcancel (πHat θ) (πHat θ') (πTilde θ) _ hHat₀.ne' hHat_top,
    mul_comm (πHat θ) (πHat θ'),
    hcancel (πHat θ') (πHat θ) (πTilde θ') _ hHat₀'.ne' hHat_top', hcross]

/-- Stage-2 proposal cancellation: whenever the Stage-1 effective flux
$\widehat{\pi}(\theta)\,q_{\mathrm{eff}}(\widehat{\pi}, q)(\theta, \theta')$ is strictly positive
and $\widehat{\pi}(\theta), \widehat{\pi}(\theta'), q(\theta, \theta'), q(\theta', \theta) <
\infty$, the Metropolis–Hastings acceptance probability for target $\widetilde{\pi}$ with proposal
density $q_{\mathrm{eff}}(\widehat{\pi}, q)$ equals `ProbabilityTheory.delayedAcceptanceProb`
without re-evaluating $q$. -/
theorem mhAcceptProb_effectiveStageOneDensity_eq_delayedAcceptanceProb
    {πHat πTilde : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞} {θ θ' : Θ}
    (hflux_pos : 0 < πHat θ * effectiveStageOneDensity πHat q θ θ')
    (hHat_top : πHat θ ≠ ⊤) (hHat_top' : πHat θ' ≠ ⊤)
    (hq_top : q θ θ' ≠ ⊤) (hq_top' : q θ' θ ≠ ⊤) :
    mhAcceptProb πTilde (effectiveStageOneDensity πHat q) θ θ' =
      delayedAcceptanceProb πHat πTilde θ θ' := by
  have hHat_ne_zero : πHat θ ≠ 0 := left_ne_zero_of_mul hflux_pos.ne'
  have hqeff_ne_zero : effectiveStageOneDensity πHat q θ θ' ≠ 0 :=
    right_ne_zero_of_mul hflux_pos.ne'
  have hflux_bal : πHat θ * effectiveStageOneDensity πHat q θ θ' =
      πHat θ' * effectiveStageOneDensity πHat q θ' θ := by
    simp only [effectiveStageOneDensity_apply, ← mul_assoc]
    exact flux_balance_mhAcceptProb (ENNReal.mul_ne_top hHat_top hq_top)
      (ENNReal.mul_ne_top hHat_top' hq_top')
  have hflux_pos' : 0 < πHat θ' * effectiveStageOneDensity πHat q θ' θ :=
    hflux_bal ▸ hflux_pos
  have hHat_ne_zero' : πHat θ' ≠ 0 := left_ne_zero_of_mul hflux_pos'.ne'
  have hqeff_top : effectiveStageOneDensity πHat q θ θ' ≠ ⊤ := by
    rw [effectiveStageOneDensity_apply]
    exact ENNReal.mul_ne_top hq_top (mhAcceptProb_ne_top πHat q θ θ')
  have hflux_top : πHat θ * effectiveStageOneDensity πHat q θ θ' ≠ ⊤ :=
    ENNReal.mul_ne_top hHat_top hqeff_top
  by_cases hTilde0 : πTilde θ = 0
  · simp [hTilde0]
  · have hm1 : πTilde θ * effectiveStageOneDensity πHat q θ θ' ≠ 0 :=
      mul_ne_zero hTilde0 hqeff_ne_zero
    have hm2 : πTilde θ * πHat θ' ≠ 0 := mul_ne_zero hTilde0 hHat_ne_zero'
    rw [mhAcceptProb_of_mul_ne_zero hm1, delayedAcceptanceProb_of_mul_ne_zero hm2]
    congr 1
    have hnum : πTilde θ' * effectiveStageOneDensity πHat q θ' θ * (πHat θ * πHat θ') =
        (πTilde θ' * πHat θ) * (πHat θ' * effectiveStageOneDensity πHat q θ' θ) := by ring
    have hden : πTilde θ * effectiveStageOneDensity πHat q θ θ' * (πHat θ * πHat θ') =
        (πTilde θ * πHat θ') * (πHat θ * effectiveStageOneDensity πHat q θ θ') := by ring
    have hprod_ne_zero : πHat θ * πHat θ' ≠ 0 := mul_ne_zero hHat_ne_zero hHat_ne_zero'
    have hprod_ne_top : πHat θ * πHat θ' ≠ ⊤ := ENNReal.mul_ne_top hHat_top hHat_top'
    rw [← ENNReal.mul_div_mul_right _ _ hprod_ne_zero hprod_ne_top, hnum, hden, ← hflux_bal,
      ENNReal.mul_div_mul_right _ _ hflux_pos.ne' hflux_top]

end ProbabilityTheory

end DelayedAcceptanceRatio

section ChristenFoxKernel

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Given a Stage-1 transition kernel $K_1 : \mathrm{Kernel}\,\Theta\,\Theta$, a Stage-1 surrogate
density $\widehat{\pi} : \Theta \to [0, \infty]$, and a Stage-2 target density
$\widetilde{\pi} : \Theta \to [0, \infty]$, the *Delayed-Acceptance transition kernel* screens
proposals from $K_1$ with `ProbabilityTheory.delayedAcceptanceProb`:
$K_{\mathrm{DA}}(K_1, \widehat{\pi}, \widetilde{\pi}) =
K_{\mathrm{AR}}(K_1, \alpha_{\mathrm{DA}}(\widehat{\pi}, \widetilde{\pi}))$. -/
noncomputable def delayedAcceptanceKernel (K₁ : Kernel Θ Θ) (πHat πTilde : Θ → ℝ≥0∞) :
    Kernel Θ Θ :=
  acceptRejectKernel K₁ (delayedAcceptanceProb πHat πTilde)

/-- Definitional unfolding of `ProbabilityTheory.delayedAcceptanceKernel`. -/
theorem delayedAcceptanceKernel_def (K₁ : Kernel Θ Θ) (πHat πTilde : Θ → ℝ≥0∞) :
    delayedAcceptanceKernel K₁ πHat πTilde =
      acceptRejectKernel K₁ (delayedAcceptanceProb πHat πTilde) := rfl

/-- Measure decomposition of `ProbabilityTheory.delayedAcceptanceKernel` at state
$\theta \in \Theta$ when $K_1$ is s-finite and $\widehat{\pi}, \widetilde{\pi}$ are measurable. -/
@[simp, grind =]
theorem delayedAcceptanceKernel_apply (K₁ : Kernel Θ Θ) [IsSFiniteKernel K₁]
    {πHat πTilde : Θ → ℝ≥0∞} (hHat : Measurable πHat) (hTilde : Measurable πTilde) (θ : Θ) :
    delayedAcceptanceKernel K₁ πHat πTilde θ =
      (K₁ θ).withDensity (delayedAcceptanceProb πHat πTilde θ) +
        acceptRejectRejectionProb K₁ (delayedAcceptanceProb πHat πTilde) θ • Measure.dirac θ :=
  acceptRejectKernel_apply K₁ (measurable_uncurry_delayedAcceptanceProb hHat hTilde) θ

/-- Evaluation of `ProbabilityTheory.delayedAcceptanceKernel` on any measurable set
$s \subseteq \Theta$. -/
theorem delayedAcceptanceKernel_apply' (K₁ : Kernel Θ Θ) [IsSFiniteKernel K₁]
    {πHat πTilde : Θ → ℝ≥0∞} (hHat : Measurable πHat) (hTilde : Measurable πTilde) (θ : Θ)
    {s : Set Θ} (hs : MeasurableSet s) :
    delayedAcceptanceKernel K₁ πHat πTilde θ s =
      (∫⁻ θ' in s, delayedAcceptanceProb πHat πTilde θ θ' ∂(K₁ θ)) +
        s.indicator 1 θ * ∫⁻ θ', (1 - delayedAcceptanceProb πHat πTilde θ θ') ∂(K₁ θ) :=
  acceptRejectKernel_apply' K₁ (measurable_uncurry_delayedAcceptanceProb hHat hTilde) θ hs

/-- When the Stage-2 target density equals a finite Stage-1 density $\widehat{\pi}$, the
Delayed-Acceptance kernel reduces to the Stage-1 kernel $K_1$. -/
theorem delayedAcceptanceKernel_self_density (K₁ : Kernel Θ Θ) [IsSFiniteKernel K₁]
    {πHat : Θ → ℝ≥0∞} (hHat_top : ∀ θ, πHat θ ≠ ⊤) :
    delayedAcceptanceKernel K₁ πHat πHat = K₁ := by
  have h1 : delayedAcceptanceProb πHat πHat = 1 := by
    ext θ θ'; exact delayedAcceptanceProb_self_density hHat_top θ θ'
  rw [delayedAcceptanceKernel_def, h1, acceptRejectKernel_one]

/-- For any Stage-1 Markov kernel $K_1$ and measurable densities $\widehat{\pi}, \widetilde{\pi}$,
`ProbabilityTheory.delayedAcceptanceKernel` is a Markov kernel. -/
theorem isMarkovKernel_delayedAcceptanceKernel (K₁ : Kernel Θ Θ) [IsMarkovKernel K₁]
    {πHat πTilde : Θ → ℝ≥0∞} (hHat : Measurable πHat) (hTilde : Measurable πTilde) :
    IsMarkovKernel (delayedAcceptanceKernel K₁ πHat πTilde) :=
  isMarkovKernel_acceptRejectKernel K₁ (measurable_uncurry_delayedAcceptanceProb hHat hTilde)
    (delayedAcceptanceProb_le_one πHat πTilde)

/-- Christen–Fox kernel-level detailed balance: if $\nu$ is $\sigma$-finite, $\widehat{\pi}$ and
$\widetilde{\pi}$ are measurable and finite everywhere, $K_1$ is a finite kernel reversible with
respect to $\nu.\mathrm{withDensity}(\widehat{\pi})$, and $\widehat{\pi}(\theta) = 0 \implies
\widetilde{\pi}(\theta) = 0$ holds $\nu$-almost everywhere, then
`ProbabilityTheory.delayedAcceptanceKernel` is reversible with respect to
$\nu.\mathrm{withDensity}(\widetilde{\pi})$. -/
theorem isReversible_delayedAcceptanceKernel (ν : Measure Θ) [SigmaFinite ν]
    (K₁ : Kernel Θ Θ) [IsFiniteKernel K₁] {πHat πTilde : Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hrev : K₁.IsReversible (ν.withDensity πHat))
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) :
    (delayedAcceptanceKernel K₁ πHat πTilde).IsReversible (ν.withDensity πTilde) := by
  let μHat := ν.withDensity πHat
  have : SigmaFinite μHat := SigmaFinite.withDensity_of_ne_top' hHat_top
  let w : Θ → ℝ≥0∞ := πTilde / πHat
  have hw_meas : Measurable w := hTilde.div hHat
  have hμTilde : ν.withDensity πTilde = μHat.withDensity w := by
    rw [← withDensity_mul ν hHat hw_meas]
    refine withDensity_congr_ae ?_
    filter_upwards [hdom] with θ hθ
    simp only [w, Pi.mul_apply, Pi.div_apply]
    by_cases h0 : πHat θ = 0
    · simp [h0, hθ h0]
    · exact (ENNReal.mul_div_cancel h0 (hHat_top θ)).symm
  let α := delayedAcceptanceProb πHat πTilde
  have hα : Measurable (Function.uncurry α) := measurable_uncurry_delayedAcceptanceProb hHat hTilde
  have hm_prod : Measurable (fun p : Θ × Θ ↦ w p.1 * α p.1 p.2) :=
    (hw_meas.comp measurable_fst).mul hα
  have hswap := (isReversible_iff_map_swap_compProd (κ := K₁) (μ := μHat)).mp hrev
  have hae_fst : ∀ᵐ p ∂(μHat ⊗ₘ K₁), 0 < πHat p.1 :=
    Measure.ae_compProd_of_ae_fst K₁ (measurableSet_lt measurable_const hHat) <|
      (ae_withDensity_iff hHat).mpr (ae_of_all ν fun _ h0 ↦ pos_iff_ne_zero.mpr h0)
  have hae_snd : ∀ᵐ p ∂(μHat ⊗ₘ K₁), 0 < πHat p.2 :=
    (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_lt measurable_const (hHat.comp measurable_fst))).mp (hswap.symm ▸ hae_fst)
  rw [hμTilde, delayedAcceptanceKernel_def]
  refine isReversible_acceptRejectKernel_of_accepted hα fun A B hA hB ↦ ?_
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μHat hw_meas
        (hα.setLIntegral_kernel_prod_right hB) hA,
    setLIntegral_withDensity_eq_setLIntegral_mul μHat hw_meas
        (hα.setLIntegral_kernel_prod_right hA) hB]
  simp only [Pi.mul_apply]
  have hpull : ∀ (S T : Set Θ), MeasurableSet S → MeasurableSet T →
      (∫⁻ θ in S, w θ * ∫⁻ θ' in T, α θ θ' ∂(K₁ θ) ∂μHat) =
        ∫⁻ p in S ×ˢ T, w p.1 * α p.1 p.2 ∂(μHat ⊗ₘ K₁) := fun S T hS hT ↦ by
    rw [Measure.setLIntegral_compProd hm_prod hS hT]
    exact lintegral_congr fun θ ↦ (lintegral_const_mul (w θ) hα.of_uncurry_left).symm
  rw [hpull A B hA hB, hpull B A hB hA]
  nth_rw 2 [← hswap]
  rw [setLIntegral_map (hB.prod hA) hm_prod measurable_swap, preimage_swap_prod]
  refine setLIntegral_congr_fun_ae (hA.prod hB) ?_
  filter_upwards [hae_fst, hae_snd] with p hp1 hp2 _
  exact div_mul_delayedAcceptanceProb_comm hp1 (hHat_top p.1) hp2 (hHat_top p.2)
    (hTilde_top p.1) (hTilde_top p.2)

/-- Stationarity (`ProbabilityTheory.Kernel.Invariant`) of
$\nu.\mathrm{withDensity}(\widetilde{\pi})$ under `ProbabilityTheory.delayedAcceptanceKernel` when
$K_1$ is a Markov kernel reversible with
respect to $\nu.\mathrm{withDensity}(\widehat{\pi})$ and $\widehat{\pi} = 0 \implies
\widetilde{\pi} = 0$ holds $\nu$-almost everywhere. -/
theorem invariant_delayedAcceptanceKernel (ν : Measure Θ) [SigmaFinite ν]
    (K₁ : Kernel Θ Θ) [IsMarkovKernel K₁] {πHat πTilde : Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hrev : K₁.IsReversible (ν.withDensity πHat))
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) :
    (delayedAcceptanceKernel K₁ πHat πTilde).Invariant (ν.withDensity πTilde) := by
  have : IsMarkovKernel (delayedAcceptanceKernel K₁ πHat πTilde) :=
    isMarkovKernel_delayedAcceptanceKernel K₁ hHat hTilde
  exact (isReversible_delayedAcceptanceKernel ν K₁ hHat hTilde hHat_top hTilde_top hrev
    hdom).invariant

/-- Detailed balance of `ProbabilityTheory.delayedAcceptanceKernel` with respect to any scalar
multiple $c \cdot \nu.\mathrm{withDensity}(\widetilde{\pi})$. -/
theorem isReversible_delayedAcceptanceKernel_smul (ν : Measure Θ) [SigmaFinite ν]
    (K₁ : Kernel Θ Θ) [IsFiniteKernel K₁] {πHat πTilde : Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hrev : K₁.IsReversible (ν.withDensity πHat))
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) (c : ℝ≥0∞) :
    (delayedAcceptanceKernel K₁ πHat πTilde).IsReversible (c • ν.withDensity πTilde) :=
  isReversible_smul_measure
    (isReversible_delayedAcceptanceKernel ν K₁ hHat hTilde hHat_top hTilde_top hrev hdom) c

/-- Stationarity of any scalar multiple $c \cdot \nu.\mathrm{withDensity}(\widetilde{\pi})$ under
`ProbabilityTheory.delayedAcceptanceKernel` when $K_1$ is Markov. -/
theorem invariant_delayedAcceptanceKernel_smul (ν : Measure Θ) [SigmaFinite ν]
    (K₁ : Kernel Θ Θ) [IsMarkovKernel K₁] {πHat πTilde : Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hrev : K₁.IsReversible (ν.withDensity πHat))
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) (c : ℝ≥0∞) :
    (delayedAcceptanceKernel K₁ πHat πTilde).Invariant (c • ν.withDensity πTilde) :=
  invariant_smul_measure
    (invariant_delayedAcceptanceKernel ν K₁ hHat hTilde hHat_top hTilde_top hrev hdom) c

/-- Detailed balance of `ProbabilityTheory.delayedAcceptanceKernel` with respect to
`ProbabilityTheory.normalizedDensityMeasure` $\pi_{\nu, \widetilde{\pi}}$. -/
theorem isReversible_delayedAcceptanceKernel_normalizedDensityMeasure (ν : Measure Θ)
    [SigmaFinite ν] (K₁ : Kernel Θ Θ) [IsFiniteKernel K₁] {πHat πTilde : Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hrev : K₁.IsReversible (ν.withDensity πHat))
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) :
    (delayedAcceptanceKernel K₁ πHat πTilde).IsReversible (normalizedDensityMeasure ν πTilde) := by
  rw [normalizedDensityMeasure_def]
  exact isReversible_delayedAcceptanceKernel_smul ν K₁ hHat hTilde hHat_top hTilde_top hrev hdom _

/-- Stationarity of `ProbabilityTheory.normalizedDensityMeasure` $\pi_{\nu, \widetilde{\pi}}$ under
`ProbabilityTheory.delayedAcceptanceKernel` when $K_1$ is Markov. -/
theorem invariant_delayedAcceptanceKernel_normalizedDensityMeasure (ν : Measure Θ)
    [SigmaFinite ν] (K₁ : Kernel Θ Θ) [IsMarkovKernel K₁] {πHat πTilde : Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hrev : K₁.IsReversible (ν.withDensity πHat))
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) :
    (delayedAcceptanceKernel K₁ πHat πTilde).Invariant (normalizedDensityMeasure ν πTilde) := by
  rw [normalizedDensityMeasure_def]
  exact invariant_delayedAcceptanceKernel_smul ν K₁ hHat hTilde hHat_top hTilde_top hrev hdom _

/-- Specialization of Markov preservation to two-stage Delayed-Acceptance Metropolis–Hastings with
Stage-1 kernel $K_1 = K_{\mathrm{MH}}(\nu, \widehat{\pi}, q)$. -/
theorem isMarkovKernel_delayedAcceptanceKernel_mhKernel (ν : Measure Θ) [SFinite ν]
    {πHat πTilde : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hq : Measurable (Function.uncurry q)) (hprob : ∀ θ, ∫⁻ θ', q θ θ' ∂ν = 1) :
    IsMarkovKernel (delayedAcceptanceKernel (mhKernel ν πHat q) πHat πTilde) := by
  have : IsMarkovKernel (mhKernel ν πHat q) := isMarkovKernel_mhKernel ν hHat hq hprob
  exact isMarkovKernel_delayedAcceptanceKernel (mhKernel ν πHat q) hHat hTilde

/-- Detailed balance of two-stage Delayed-Acceptance Metropolis–Hastings with Stage-1 kernel
$K_{\mathrm{MH}}(\nu, \widehat{\pi}, q)$ when $q$ integrates to $1$ against $\nu$ and
$\widehat{\pi} = 0 \implies \widetilde{\pi} = 0$ holds $\nu$-almost everywhere. -/
theorem isReversible_delayedAcceptanceKernel_mhKernel (ν : Measure Θ) [SigmaFinite ν]
    {πHat πTilde : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hq : Measurable (Function.uncurry q))
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hq_top : ∀ θ θ', q θ θ' ≠ ⊤) (hprob : ∀ θ, ∫⁻ θ', q θ θ' ∂ν = 1)
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) :
    (delayedAcceptanceKernel (mhKernel ν πHat q) πHat πTilde).IsReversible
      (ν.withDensity πTilde) := by
  have : IsMarkovKernel (mhKernel ν πHat q) := isMarkovKernel_mhKernel ν hHat hq hprob
  exact isReversible_delayedAcceptanceKernel ν (mhKernel ν πHat q) hHat hTilde hHat_top
    hTilde_top (isReversible_mhKernel ν hHat hq hHat_top hq_top) hdom

/-- Stationarity of $\nu.\mathrm{withDensity}(\widetilde{\pi})$ under two-stage Delayed-Acceptance
Metropolis–Hastings with Stage-1 kernel $K_{\mathrm{MH}}(\nu, \widehat{\pi}, q)$. -/
theorem invariant_delayedAcceptanceKernel_mhKernel (ν : Measure Θ) [SigmaFinite ν]
    {πHat πTilde : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞}
    (hHat : Measurable πHat) (hTilde : Measurable πTilde)
    (hq : Measurable (Function.uncurry q))
    (hHat_top : ∀ θ, πHat θ ≠ ⊤) (hTilde_top : ∀ θ, πTilde θ ≠ ⊤)
    (hq_top : ∀ θ θ', q θ θ' ≠ ⊤) (hprob : ∀ θ, ∫⁻ θ', q θ θ' ∂ν = 1)
    (hdom : ∀ᵐ θ ∂ν, πHat θ = 0 → πTilde θ = 0) :
    (delayedAcceptanceKernel (mhKernel ν πHat q) πHat πTilde).Invariant
      (ν.withDensity πTilde) := by
  have : IsMarkovKernel (mhKernel ν πHat q) := isMarkovKernel_mhKernel ν hHat hq hprob
  exact invariant_delayedAcceptanceKernel ν (mhKernel ν πHat q) hHat hTilde hHat_top
    hTilde_top (isReversible_mhKernel ν hHat hq hHat_top hq_top) hdom

end ProbabilityTheory

end ChristenFoxKernel

section ContinuumWitnesses

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-- Piecewise constant target density
$\widetilde{\pi}(x) = \mathbf{1}_{(-\infty, 1/2]}(x) + 2\,\mathbf{1}_{(1/2, \infty)}(x)$ on
$\mathbb{R}$ for the continuum Delayed-Acceptance witness. -/
noncomputable def continuumWitnessTargetDensity (x : ℝ) : ℝ≥0∞ :=
  (Iic (1 / 2 : ℝ)).indicator 1 x + (Ioi (1 / 2 : ℝ)).indicator 2 x

/-- Definitional unfolding of `ProbabilityTheory.continuumWitnessTargetDensity`. -/
theorem continuumWitnessTargetDensity_def (x : ℝ) :
    continuumWitnessTargetDensity x =
      (Iic (1 / 2 : ℝ)).indicator 1 x + (Ioi (1 / 2 : ℝ)).indicator 2 x := rfl

/-- On $(-\infty, 1 / 2]$, `ProbabilityTheory.continuumWitnessTargetDensity` equals $1$. -/
@[simp, grind =]
theorem continuumWitnessTargetDensity_of_le {x : ℝ} (hx : x ≤ 2⁻¹) :
    continuumWitnessTargetDensity x = 1 := by
  have hmem : x ∈ Iic (1 / 2 : ℝ) := by simpa [one_div] using hx
  have hnot : x ∉ Ioi (1 / 2 : ℝ) := not_lt.mpr hmem
  rw [continuumWitnessTargetDensity_def, indicator_of_mem hmem, indicator_of_notMem hnot,
    Pi.one_apply, add_zero]

/-- On $(1 / 2, \infty)$, `ProbabilityTheory.continuumWitnessTargetDensity` equals $2$. -/
@[simp, grind =]
theorem continuumWitnessTargetDensity_of_gt {x : ℝ} (hx : 2⁻¹ < x) :
    continuumWitnessTargetDensity x = 2 := by
  have hmem : x ∈ Ioi (1 / 2 : ℝ) := by simpa [one_div] using hx
  have hnot : x ∉ Iic (1 / 2 : ℝ) := not_le.mpr hmem
  rw [continuumWitnessTargetDensity_def, indicator_of_notMem hnot, indicator_of_mem hmem,
    Pi.ofNat_apply, zero_add]

private lemma measurable_continuumWitnessTargetDensity :
    Measurable continuumWitnessTargetDensity :=
  (measurable_const.indicator measurableSet_Iic).add
    (measurable_const.indicator measurableSet_Ioi)

private lemma continuumWitnessTargetDensity_ne_top (x : ℝ) :
    continuumWitnessTargetDensity x ≠ ⊤ := by
  rcases le_or_gt x 2⁻¹ with hx | hx <;> simp [hx]

private lemma uniformMeasure_zero_one_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb), Real.volume_Ioc]

/-- Continuum Delayed-Acceptance witness on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$ with reference
measure $\nu = \mathrm{Unif}(0, 1)$ (`TauCeti.Probability.uniformMeasure 0 1`), surrogate density
$\widehat{\pi} \equiv 1$, target density `ProbabilityTheory.continuumWitnessTargetDensity`, and
independent Stage-1 kernel $K_1(x, \cdot) = \mathrm{Unif}(0, 1)$: the Delayed-Acceptance kernel is
a Markov kernel reversible and invariant with respect to
$\nu.\mathrm{withDensity}(\widetilde{\pi})$, distinct from `ProbabilityTheory.Kernel.id`, and
distinct from $K_1$. -/
theorem continuum_delayedAcceptanceKernel_witness :
    let ν := TauCeti.Probability.uniformMeasure 0 1
    let πHat : ℝ → ℝ≥0∞ := fun _ ↦ 1
    let πTilde := continuumWitnessTargetDensity
    let K₁ : Kernel ℝ ℝ := Kernel.const ℝ ν
    IsMarkovKernel (delayedAcceptanceKernel K₁ πHat πTilde) ∧
      (delayedAcceptanceKernel K₁ πHat πTilde).IsReversible (ν.withDensity πTilde) ∧
      (delayedAcceptanceKernel K₁ πHat πTilde).Invariant (ν.withDensity πTilde) ∧
      delayedAcceptanceKernel K₁ πHat πTilde ≠ Kernel.id ∧
      delayedAcceptanceKernel K₁ πHat πTilde ≠ K₁ := by
  dsimp only
  let ν := TauCeti.Probability.uniformMeasure 0 1
  let πHat : ℝ → ℝ≥0∞ := fun _ ↦ 1
  let πTilde := continuumWitnessTargetDensity
  let K₁ : Kernel ℝ ℝ := Kernel.const ℝ ν
  have hHat : Measurable πHat := measurable_const
  have hTilde : Measurable πTilde := measurable_continuumWitnessTargetDensity
  have hHat_top : ∀ x, πHat x ≠ ⊤ := fun _ ↦ ENNReal.one_ne_top
  have hTilde_top : ∀ x, πTilde x ≠ ⊤ := continuumWitnessTargetDensity_ne_top
  have hrev₁ : K₁.IsReversible (ν.withDensity πHat) := by
    intro A B _ _
    have hwd : ν.withDensity πHat = ν := withDensity_one
    rw [hwd]
    simp only [K₁, Kernel.const_apply, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact mul_comm _ _
  have hdom : ∀ᵐ x ∂ν, πHat x = 0 → πTilde x = 0 :=
    ae_of_all ν fun _ h0 ↦ absurd h0 one_ne_zero
  refine ⟨isMarkovKernel_delayedAcceptanceKernel K₁ hHat hTilde,
    isReversible_delayedAcceptanceKernel ν K₁ hHat hTilde hHat_top hTilde_top hrev₁ hdom,
    invariant_delayedAcceptanceKernel ν K₁ hHat hTilde hHat_top hTilde_top hrev₁ hdom,
    ?_, ?_⟩
  · intro hid
    have h0 := congrArg (fun κ : Kernel ℝ ℝ ↦ κ 0 (Ioc (1 / 2 : ℝ) 1)) hid
    rw [delayedAcceptanceKernel_apply' K₁ hHat hTilde 0 measurableSet_Ioc, Kernel.const_apply,
      Kernel.id_apply, Measure.dirac_apply' 0 measurableSet_Ioc] at h0
    have hnot0 : (0 : ℝ) ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h.1]
    rw [indicator_of_notMem hnot0, zero_mul, add_zero] at h0
    have hcongr : ∫⁻ y in Ioc (1 / 2 : ℝ) 1, delayedAcceptanceProb πHat πTilde 0 y ∂ν =
        ∫⁻ _ in Ioc (1 / 2 : ℝ) 1, (1 : ℝ≥0∞) ∂ν := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hy_gt : 2⁻¹ < y := by simpa [one_div] using hy.1
      have hne : πTilde 0 * πHat y ≠ 0 := by simp [πTilde, πHat]
      rw [delayedAcceptanceProb_of_mul_ne_zero hne]
      simp [πTilde, πHat, continuumWitnessTargetDensity_of_gt hy_gt]
    rw [hcongr, setLIntegral_one, uniformMeasure_zero_one_Ioc (by norm_num) le_rfl] at h0
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / 2) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' h0
  · intro heq
    have h1 := congrArg (fun κ : Kernel ℝ ℝ ↦ κ 1 (Ioc (0 : ℝ) (1 / 2))) heq
    rw [delayedAcceptanceKernel_apply' K₁ hHat hTilde 1 measurableSet_Ioc,
      Kernel.const_apply] at h1
    have hnot1 : (1 : ℝ) ∉ Ioc (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
    rw [indicator_of_notMem hnot1, zero_mul, add_zero] at h1
    have hcongr : ∫⁻ y in Ioc (0 : ℝ) (1 / 2), delayedAcceptanceProb πHat πTilde 1 y ∂ν =
        ∫⁻ _ in Ioc (0 : ℝ) (1 / 2), ((1 : ℝ≥0∞) / 2) ∂ν := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hy_le : y ≤ 2⁻¹ := by simpa [one_div] using hy.2
      have hne : πTilde 1 * πHat y ≠ 0 := by
        simp [πTilde, πHat, continuumWitnessTargetDensity_of_gt (by norm_num : (2⁻¹ : ℝ) < 1)]
      rw [delayedAcceptanceProb_of_mul_ne_zero hne]
      simp [πTilde, πHat, continuumWitnessTargetDensity_of_gt (by norm_num : (2⁻¹ : ℝ) < 1),
        continuumWitnessTargetDensity_of_le hy_le]
    rw [hcongr, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      uniformMeasure_zero_one_Ioc le_rfl (by norm_num)] at h1
    have hhalf : ENNReal.ofReal (1 / 2 - 0 : ℝ) = (1 : ℝ≥0∞) / 2 := by
      rw [sub_zero, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
    rw [hhalf] at h1
    have h1_real := congrArg ENNReal.toReal h1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] at h1_real
    norm_num at h1_real

/-- Every transition kernel is vacuously reversible with respect to the zero density measure
$\nu.\mathrm{withDensity}(0) = 0$. -/
theorem isReversible_const_dirac_zero_density :
    (Kernel.const ℝ (Measure.dirac (0 : ℝ))).IsReversible
      ((TauCeti.Probability.uniformMeasure 0 1).withDensity (0 : ℝ → ℝ≥0∞)) := by
  intro A B _ _
  simp

/-- Sharpness of support domination in Christen–Fox Delayed-Acceptance MCMC: on $\mathbb{R}$ with
$\nu = \mathrm{Unif}(0, 1)$, Stage-1 kernel $K_0(x, \cdot) = \delta_0$, $\widehat{\pi}_0 \equiv 0$,
and $\widetilde{\pi}_0 \equiv 1$, $K_0$ is reversible with respect to
$\nu.\mathrm{withDensity}(\widehat{\pi}_0)$, whereas
`ProbabilityTheory.delayedAcceptanceKernel` fails reversibility with respect to
$\nu.\mathrm{withDensity}(\widetilde{\pi}_0) = \nu$. -/
theorem not_isReversible_delayedAcceptanceKernel_dirac_zero_density :
    ¬ (delayedAcceptanceKernel (Kernel.const ℝ (Measure.dirac (0 : ℝ)))
        (0 : ℝ → ℝ≥0∞) (1 : ℝ → ℝ≥0∞)).IsReversible
        ((TauCeti.Probability.uniformMeasure 0 1).withDensity (1 : ℝ → ℝ≥0∞)) := by
  let ν := TauCeti.Probability.uniformMeasure 0 1
  let K₀ : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac (0 : ℝ))
  have hprob1 : delayedAcceptanceProb (0 : ℝ → ℝ≥0∞) (1 : ℝ → ℝ≥0∞) = 1 := by
    ext x y; simp [delayedAcceptanceProb]
  intro hrev
  rw [delayedAcceptanceKernel_def, hprob1, acceptRejectKernel_one, withDensity_one] at hrev
  have hAB := hrev (A := Icc (0 : ℝ) (1 / 4)) (B := Icc (1 / 2 : ℝ) 1)
    measurableSet_Icc measurableSet_Icc
  have h0B : Measure.dirac (0 : ℝ) (Icc (1 / 2 : ℝ) 1) = 0 := by
    have hnot : (0 : ℝ) ∉ Icc (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h.1]
    rw [Measure.dirac_apply' 0 measurableSet_Icc, indicator_of_notMem hnot]
  have h0A : Measure.dirac (0 : ℝ) (Icc (0 : ℝ) (1 / 4)) = 1 := by
    have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
    rw [Measure.dirac_apply' 0 measurableSet_Icc, indicator_of_mem hmem, Pi.one_apply]
  simp only [Kernel.const_apply, h0B, h0A, lintegral_zero, setLIntegral_one] at hAB
  have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Icc (1 / 2 : ℝ) 1 := Ioc_subset_Icc_self
  have hpos : 0 < ν (Icc (1 / 2 : ℝ) 1) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [uniformMeasure_zero_one_Ioc (by norm_num) le_rfl]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos.ne hAB

end ProbabilityTheory

end ContinuumWitnesses
