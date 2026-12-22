module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import PaperLib.Statistics.Bayesian.MisspecifiedLikelihood
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Generalized Gibbs Posteriors, Hellinger Metric, and Linearization Stability

Generalized weighted Boltzmann–Gibbs posteriors on general measurable spaces, the Hellinger metric
on finite measures, Radon–Nikodym density bridges over $\sigma$-finite reference measures,
quantitative first-order Hellinger Taylor linearization around surrogate potentials, and Stuart's
$L^2$ partition and posterior stability bounds.

## Main declarations

* `InformationTheory.hellingerDist`, `InformationTheory.hellingerDist_eq_zero_iff`,
  `InformationTheory.hellingerDist_triangle`: Hellinger distance $d_{\mathrm{H}}(\pi, \pi')$ on
  `Measure Θ` built on `InformationTheory.hellingerSq`, with metric definiteness, mass bounds, and
  triangle inequality on finite measures.
* `ProbabilityTheory.weightedGibbsLikelihood`, `ProbabilityTheory.weightedGibbsPartition`,
  `ProbabilityTheory.gibbsPartition`, `ProbabilityTheory.weightedGibbsDensity`,
  `ProbabilityTheory.gibbsDensity`, `ProbabilityTheory.weightedGibbsPosterior`,
  `ProbabilityTheory.gibbsPosterior`, `ProbabilityTheory.densityHellingerSq`,
  `ProbabilityTheory.gibbsLinearizedHellingerSq`, `ProbabilityTheory.quadMisfitPotential`.
* `ProbabilityTheory.integrable_weightedGibbsLikelihood`,
  `ProbabilityTheory.weightedGibbsPartition_pos`,
  `ProbabilityTheory.isProbabilityMeasure_weightedGibbsPosterior`,
  `ProbabilityTheory.weightedGibbsPosterior_add_const`,
  `ProbabilityTheory.hellingerSq_withDensity_ofReal`,
  `ProbabilityTheory.hellingerDist_withDensity_ofReal`.
* `ProbabilityTheory.densityHellingerSq_weightedGibbsDensity_eq`,
  `ProbabilityTheory.abs_densityHellingerSq_sub_gibbsLinearizedHellingerSq_le`,
  `ProbabilityTheory.abs_weightedGibbsPartition_sub_le`,
  `ProbabilityTheory.sqrt_densityHellingerSq_weightedGibbsDensity_le`,
  `ProbabilityTheory.tendsto_weightedGibbsPartition_and_densityHellingerSq`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section PrivateL2Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma sqrt_integral_add_sq_le {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    √(∫ x, (f x + g x) ^ 2 ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ) := by
  have hfm : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf).mpr hf2
  have hgm : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg).mpr hg2
  have hfg : Integrable (fun x ↦ f x * g x) μ := hfm.integrable_mul hgm
  have hf2g2 : Integrable (fun x ↦ f x ^ 2 + g x ^ 2) μ := hf2.add hg2
  have hcs : |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    have h := Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfm hgm)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  have h_le : ∫ x, (f x + g x) ^ 2 ∂μ ≤ (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
    rw [show (fun x ↦ (f x + g x) ^ 2) = fun x ↦ (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) from
        funext fun _ ↦ by ring,
      integral_add hf2g2 (hfg.const_mul 2), integral_add hf2 hg2, integral_const_mul, add_sq,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith [le_abs_self (∫ x, f x * g x ∂μ)]
  exact (Real.sqrt_le_sqrt h_le).trans
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le

end PrivateL2Helpers

/-! ### Measure Hellinger distance and metric structure -/

namespace InformationTheory

section HellingerDist

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The Hellinger distance $d_{\mathrm{H}}(\pi, \pi') = \sqrt{H^2(\pi, \pi')}$ between measures
`π` and `π'`, defined as the square root of `InformationTheory.hellingerSq`. -/
noncomputable def hellingerDist (π π' : Measure Θ) : ℝ := √(hellingerSq π π')

/-- Unfolding equation for `InformationTheory.hellingerDist`. -/
theorem hellingerDist_def (π π' : Measure Θ) : hellingerDist π π' = √(hellingerSq π π') := by rfl

/-- The Hellinger distance from a measure to itself is zero. -/
@[simp, grind =]
theorem hellingerDist_self (π : Measure Θ) : hellingerDist π π = 0 := by simp [hellingerDist_def]

/-- Symmetry of the Hellinger distance. -/
theorem hellingerDist_comm (π π' : Measure Θ) : hellingerDist π π' = hellingerDist π' π := by
  rw [hellingerDist_def, hellingerDist_def, hellingerSq_comm]

/-- Hellinger distance is always nonnegative. -/
theorem hellingerDist_nonneg (π π' : Measure Θ) : 0 ≤ hellingerDist π π' := Real.sqrt_nonneg _

/-- Squaring `InformationTheory.hellingerDist` recovers `InformationTheory.hellingerSq`. -/
@[simp, grind =]
theorem sq_hellingerDist (π π' : Measure Θ) : hellingerDist π π' ^ 2 = hellingerSq π π' :=
  Real.sq_sqrt (hellingerSq_nonneg π π')

/-- For finite measures `π` and `π'`, `hellingerSq π π' ≤ π.real univ + π'.real univ`. -/
theorem hellingerSq_le_add_measureReal_univ (π π' : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteMeasure π'] :
    hellingerSq π π' ≤ π.real univ + π'.real univ := by
  linarith [hellingerAffinity_nonneg π π', hellingerSq_eq_add_sub_two_mul_hellingerAffinity π π']

/-- For finite measures `π` and `π'`, `hellingerDist π π' ≤ √(π.real univ + π'.real univ)`. -/
theorem hellingerDist_le_sqrt_add_measureReal_univ (π π' : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteMeasure π'] :
    hellingerDist π π' ≤ √(π.real univ + π'.real univ) :=
  Real.sqrt_le_sqrt (hellingerSq_le_add_measureReal_univ π π')

/-- For probability measures `π` and `π'`, `hellingerDist π π' ≤ √2`. -/
theorem hellingerDist_le_sqrt_two (π π' : Measure Θ)
    [IsProbabilityMeasure π] [IsProbabilityMeasure π'] : hellingerDist π π' ≤ √2 :=
  Real.sqrt_le_sqrt (hellingerSq_le_two π π')

/-- For finite measures `π` and `π'`, `hellingerDist π π' = 0` if and only if `π = π'`. -/
@[simp, grind =]
theorem hellingerDist_eq_zero_iff {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π'] :
    hellingerDist π π' = 0 ↔ π = π' := by
  rw [hellingerDist_def, Real.sqrt_eq_zero (hellingerSq_nonneg π π'), hellingerSq_eq_zero_iff]

/-- **Triangle inequality for Hellinger distance** on finite measures. -/
theorem hellingerDist_triangle (π π' π'' : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteMeasure π'] [IsFiniteMeasure π''] :
    hellingerDist π π'' ≤ hellingerDist π π' + hellingerDist π' π'' := by
  set ξ := π + π' + π''
  have hπξ : π ≪ ξ := (Measure.AbsolutelyContinuous.rfl.add_right π').add_right π''
  have hπ'ξ : π' ≪ ξ := (Measure.AbsolutelyContinuous.rfl.add_right' π).add_right π''
  have hπ''ξ : π'' ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' (π + π')
  set u : Θ → ℝ := fun θ ↦ √((π.rnDeriv ξ θ).toReal)
  set v : Θ → ℝ := fun θ ↦ √((π'.rnDeriv ξ θ).toReal)
  set w : Θ → ℝ := fun θ ↦ √((π''.rnDeriv ξ θ).toReal)
  have hu : AEStronglyMeasurable u ξ := Measurable.aestronglyMeasurable (by fun_prop)
  have hv : AEStronglyMeasurable v ξ := Measurable.aestronglyMeasurable (by fun_prop)
  have hw : AEStronglyMeasurable w ξ := Measurable.aestronglyMeasurable (by fun_prop)
  have hsub : ∀ {a b : Measure Θ} [IsFiniteMeasure a] [IsFiniteMeasure b],
      Integrable (fun θ ↦ (√((a.rnDeriv ξ θ).toReal) - √((b.rnDeriv ξ θ).toReal)) ^ 2) ξ := by
    intro a b _ _
    refine ((Measure.integrable_toReal_rnDeriv (μ := a)).add
      (Measure.integrable_toReal_rnDeriv (μ := b))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with θ
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _), sub_sq,
      Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    linarith [mul_nonneg (Real.sqrt_nonneg (a.rnDeriv ξ θ).toReal)
      (Real.sqrt_nonneg (b.rnDeriv ξ θ).toReal)]
  rw [hellingerDist_def, hellingerDist_def, hellingerDist_def,
    hellingerSq_eq_integral_of_ac hπξ hπ''ξ, hellingerSq_eq_integral_of_ac hπξ hπ'ξ,
    hellingerSq_eq_integral_of_ac hπ'ξ hπ''ξ,
    show (fun θ ↦ (u θ - w θ) ^ 2) = fun θ ↦ ((u θ - v θ) + (v θ - w θ)) ^ 2 from
      funext fun _ ↦ by ring]
  exact sqrt_integral_add_sq_le (hu.sub hv) (hv.sub hw) hsub hsub

end HellingerDist

end InformationTheory

/-! ### Weighted Gibbs posteriors, density Hellinger discrepancy, and quadratic misfit -/

namespace ProbabilityTheory

section PureDefs

variable {Θ ι : Type*}

/-- The unnormalized weighted Gibbs likelihood $L_{A, \Phi}(\theta) = A(\theta)\exp(-\Phi(\theta))$
associated with prefactor `A` and potential `Φ`. -/
noncomputable def weightedGibbsLikelihood (A Φ : Θ → ℝ) (θ : Θ) : ℝ := A θ * Real.exp (-Φ θ)

/-- Unfolding equation for `ProbabilityTheory.weightedGibbsLikelihood`. -/
theorem weightedGibbsLikelihood_def (A Φ : Θ → ℝ) :
    weightedGibbsLikelihood A Φ = fun θ ↦ A θ * Real.exp (-Φ θ) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.weightedGibbsLikelihood`. -/
@[simp, grind =]
theorem weightedGibbsLikelihood_apply (A Φ : Θ → ℝ) (θ : Θ) :
    weightedGibbsLikelihood A Φ θ = A θ * Real.exp (-Φ θ) := by rfl

/-- The finite-dimensional quadratic Gaussian misfit potential
$\Phi_{\beta, y, G}(\theta) = \beta(\theta) \sum_{j \in \iota} (y_j - G(\theta)_j)^2$. -/
def quadMisfitPotential [Fintype ι] (β : Θ → ℝ) (y : ι → ℝ) (G : Θ → ι → ℝ) (θ : Θ) : ℝ :=
  β θ * ∑ j, (y j - G θ j) ^ 2

/-- Unfolding equation for `ProbabilityTheory.quadMisfitPotential`. -/
theorem quadMisfitPotential_def [Fintype ι] (β : Θ → ℝ) (y : ι → ℝ) (G : Θ → ι → ℝ) :
    quadMisfitPotential β y G = fun θ ↦ β θ * ∑ j, (y j - G θ j) ^ 2 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.quadMisfitPotential`. -/
@[simp, grind =]
theorem quadMisfitPotential_apply [Fintype ι] (β : Θ → ℝ) (y : ι → ℝ) (G : Θ → ι → ℝ) (θ : Θ) :
    quadMisfitPotential β y G θ = β θ * ∑ j, (y j - G θ j) ^ 2 := by rfl

end PureDefs

section TopologicalContinuity

variable {Θ : Type*} [TopologicalSpace Θ]

/-- Continuity of `ProbabilityTheory.weightedGibbsLikelihood` when `A` and `Φ` are continuous. -/
@[fun_prop]
theorem continuous_weightedGibbsLikelihood {A Φ : Θ → ℝ} (hA : Continuous A) (hΦ : Continuous Φ) :
    Continuous (weightedGibbsLikelihood A Φ) := by rw [weightedGibbsLikelihood_def]; fun_prop

end TopologicalContinuity

section MeasureDefs

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Measurability of `ProbabilityTheory.weightedGibbsLikelihood` when `A` and `Φ` are measurable.
-/
@[fun_prop]
theorem measurable_weightedGibbsLikelihood {A Φ : Θ → ℝ} (hA : Measurable A) (hΦ : Measurable Φ) :
    Measurable (weightedGibbsLikelihood A Φ) := by rw [weightedGibbsLikelihood_def]; fun_prop

/-- The weighted Gibbs partition function
$Z_{\psi_0}(A, \Phi) = \int_\Theta A(\theta)\exp(-\Phi(\theta))\,\mathrm{d}\psi_0(\theta)$. -/
noncomputable def weightedGibbsPartition (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) : ℝ :=
  ∫ θ, weightedGibbsLikelihood A Φ θ ∂ψ₀

/-- Unfolding equation for `ProbabilityTheory.weightedGibbsPartition`. -/
theorem weightedGibbsPartition_def (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) :
    weightedGibbsPartition ψ₀ A Φ = ∫ θ, weightedGibbsLikelihood A Φ θ ∂ψ₀ := by rfl

/-- The unweighted Gibbs partition function $Z_{\psi_0}(\Phi) = Z_{\psi_0}(1, \Phi)$. -/
noncomputable def gibbsPartition (ψ₀ : Measure Θ) (Φ : Θ → ℝ) : ℝ :=
  weightedGibbsPartition ψ₀ (fun _ ↦ 1) Φ

/-- Unfolding equation for `ProbabilityTheory.gibbsPartition`. -/
theorem gibbsPartition_def (ψ₀ : Measure Θ) (Φ : Θ → ℝ) :
    gibbsPartition ψ₀ Φ = weightedGibbsPartition ψ₀ (fun _ ↦ 1) Φ := by rfl

/-- Integral representation $Z_{\psi_0}(\Phi) = \int_\Theta \exp(-\Phi(\theta))\,\mathrm{d}\psi_0$
of `ProbabilityTheory.gibbsPartition`. -/
theorem gibbsPartition_eq_integral (ψ₀ : Measure Θ) (Φ : Θ → ℝ) :
    gibbsPartition ψ₀ Φ = ∫ θ, Real.exp (-Φ θ) ∂ψ₀ := by
  simp [gibbsPartition_def, weightedGibbsPartition_def]

/-- The normalized weighted Gibbs posterior density
$f_{A, \Phi}(\theta) = Z_{\psi_0}(A, \Phi)^{-1} L_{A, \Phi}(\theta)$ (with $0^{-1} = 0$). -/
noncomputable def weightedGibbsDensity (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) (θ : Θ) : ℝ :=
  (weightedGibbsPartition ψ₀ A Φ)⁻¹ * weightedGibbsLikelihood A Φ θ

/-- Unfolding equation for `ProbabilityTheory.weightedGibbsDensity`. -/
theorem weightedGibbsDensity_def (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) :
    weightedGibbsDensity ψ₀ A Φ =
      fun θ ↦ (weightedGibbsPartition ψ₀ A Φ)⁻¹ * weightedGibbsLikelihood A Φ θ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.weightedGibbsDensity`. -/
@[simp, grind =]
theorem weightedGibbsDensity_apply (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) (θ : Θ) :
    weightedGibbsDensity ψ₀ A Φ θ =
      (weightedGibbsPartition ψ₀ A Φ)⁻¹ * weightedGibbsLikelihood A Φ θ := by rfl

/-- Measurability of `ProbabilityTheory.weightedGibbsDensity` when `A` and `Φ` are measurable. -/
@[fun_prop]
theorem measurable_weightedGibbsDensity (ψ₀ : Measure Θ) {A Φ : Θ → ℝ}
    (hA : Measurable A) (hΦ : Measurable Φ) :
    Measurable (weightedGibbsDensity ψ₀ A Φ) := by rw [weightedGibbsDensity_def]; fun_prop

/-- Continuity of `ProbabilityTheory.weightedGibbsDensity` when `A` and `Φ` are continuous. -/
@[fun_prop]
theorem continuous_weightedGibbsDensity [TopologicalSpace Θ] (ψ₀ : Measure Θ) {A Φ : Θ → ℝ}
    (hA : Continuous A) (hΦ : Continuous Φ) :
    Continuous (weightedGibbsDensity ψ₀ A Φ) := by rw [weightedGibbsDensity_def]; fun_prop

/-- The unweighted normalized Gibbs posterior density $f_\Phi = f_{1, \Phi}$. -/
noncomputable def gibbsDensity (ψ₀ : Measure Θ) (Φ : Θ → ℝ) (θ : Θ) : ℝ :=
  weightedGibbsDensity ψ₀ (fun _ ↦ 1) Φ θ

/-- Unfolding equation for `ProbabilityTheory.gibbsDensity`. -/
theorem gibbsDensity_def (ψ₀ : Measure Θ) (Φ : Θ → ℝ) :
    gibbsDensity ψ₀ Φ = weightedGibbsDensity ψ₀ (fun _ ↦ 1) Φ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gibbsDensity`. -/
@[simp, grind =]
theorem gibbsDensity_apply (ψ₀ : Measure Θ) (Φ : Θ → ℝ) (θ : Θ) :
    gibbsDensity ψ₀ Φ θ = (gibbsPartition ψ₀ Φ)⁻¹ * Real.exp (-Φ θ) := by
  simp [gibbsDensity_def, gibbsPartition_def]

/-- Measurability of `ProbabilityTheory.gibbsDensity` when `Φ` is measurable. -/
@[fun_prop]
theorem measurable_gibbsDensity (ψ₀ : Measure Θ) {Φ : Θ → ℝ} (hΦ : Measurable Φ) :
    Measurable (gibbsDensity ψ₀ Φ) := by rw [gibbsDensity_def]; fun_prop

/-- The weighted Gibbs posterior measure $\mu_{A, \Phi}$ with density
`ENNReal.ofReal (weightedGibbsDensity ψ₀ A Φ θ)` relative to $\psi_0$. -/
noncomputable def weightedGibbsPosterior (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) : Measure Θ :=
  ψ₀.withDensity (fun θ ↦ ENNReal.ofReal (weightedGibbsDensity ψ₀ A Φ θ))

/-- Unfolding equation for `ProbabilityTheory.weightedGibbsPosterior`. -/
theorem weightedGibbsPosterior_def (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) :
    weightedGibbsPosterior ψ₀ A Φ =
      ψ₀.withDensity (fun θ ↦ ENNReal.ofReal (weightedGibbsDensity ψ₀ A Φ θ)) := by rfl

/-- Evaluation of `ProbabilityTheory.weightedGibbsPosterior` on a measurable set. -/
theorem weightedGibbsPosterior_apply (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) {s : Set Θ}
    (hs : MeasurableSet s) :
    weightedGibbsPosterior ψ₀ A Φ s =
      ∫⁻ θ in s, ENNReal.ofReal (weightedGibbsDensity ψ₀ A Φ θ) ∂ψ₀ :=
  withDensity_apply _ hs

/-- The unweighted Gibbs posterior measure $\mu_\Phi = \mu_{1, \Phi}$ relative to $\psi_0$. -/
noncomputable def gibbsPosterior (ψ₀ : Measure Θ) (Φ : Θ → ℝ) : Measure Θ :=
  weightedGibbsPosterior ψ₀ (fun _ ↦ 1) Φ

/-- Unfolding equation for `ProbabilityTheory.gibbsPosterior`. -/
theorem gibbsPosterior_def (ψ₀ : Measure Θ) (Φ : Θ → ℝ) :
    gibbsPosterior ψ₀ Φ = weightedGibbsPosterior ψ₀ (fun _ ↦ 1) Φ := by rfl

/-- Evaluation of `ProbabilityTheory.gibbsPosterior` on a measurable set. -/
theorem gibbsPosterior_apply (ψ₀ : Measure Θ) (Φ : Θ → ℝ) {s : Set Θ} (hs : MeasurableSet s) :
    gibbsPosterior ψ₀ Φ s = ∫⁻ θ in s, ENNReal.ofReal (gibbsDensity ψ₀ Φ θ) ∂ψ₀ :=
  withDensity_apply _ hs

/-- Half-integral squared Hellinger discrepancy between real density functions $p$ and $q$ relative
to $\psi_0$: $H^2_{\psi_0}(p, q) = \frac{1}{2}\int_\Theta (\sqrt{p(\theta)} - \sqrt{q(\theta)})^2
\,\mathrm{d}\psi_0(\theta)$. -/
noncomputable def densityHellingerSq (ψ₀ : Measure Θ) (p q : Θ → ℝ) : ℝ :=
  (1 / 2) * ∫ θ, (√(p θ) - √(q θ)) ^ 2 ∂ψ₀

/-- Unfolding equation for `ProbabilityTheory.densityHellingerSq`. -/
theorem densityHellingerSq_def (ψ₀ : Measure Θ) (p q : Θ → ℝ) :
    densityHellingerSq ψ₀ p q = (1 / 2) * ∫ θ, (√(p θ) - √(q θ)) ^ 2 ∂ψ₀ := by rfl

/-- The density Hellinger discrepancy from a density to itself is zero. -/
@[simp, grind =]
theorem densityHellingerSq_self (ψ₀ : Measure Θ) (p : Θ → ℝ) :
    densityHellingerSq ψ₀ p p = 0 := by simp [densityHellingerSq_def]

/-- Symmetry of `ProbabilityTheory.densityHellingerSq`. -/
theorem densityHellingerSq_comm (ψ₀ : Measure Θ) (p q : Θ → ℝ) :
    densityHellingerSq ψ₀ p q = densityHellingerSq ψ₀ q p := by
  rw [densityHellingerSq_def, densityHellingerSq_def]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Nonnegativity of `ProbabilityTheory.densityHellingerSq`. -/
theorem densityHellingerSq_nonneg (ψ₀ : Measure Θ) (p q : Θ → ℝ) :
    0 ≤ densityHellingerSq ψ₀ p q :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The first-order linearized squared Gibbs Hellinger discrepancy
$H^2_{\mathrm{lin}}(A, \Phi, \widehat{\Phi}) = \frac{1}{2}\int_\Theta \bigl(\sqrt{\widehat{Z}/Z}
(1 + \frac{1}{2}(\widehat{\Phi}(\theta) - \Phi(\theta))) - 1\bigr)^2
f_{A, \widehat{\Phi}}(\theta)\,\mathrm{d}\psi_0(\theta)$. -/
noncomputable def gibbsLinearizedHellingerSq (ψ₀ : Measure Θ) (A Φ Φhat : Θ → ℝ) : ℝ :=
  (1 / 2) * ∫ θ,
    (√(weightedGibbsPartition ψ₀ A Φhat / weightedGibbsPartition ψ₀ A Φ) *
      (1 + (1 / 2) * (Φhat θ - Φ θ)) - 1) ^ 2 *
      weightedGibbsDensity ψ₀ A Φhat θ ∂ψ₀

/-- Unfolding equation for `ProbabilityTheory.gibbsLinearizedHellingerSq`. -/
theorem gibbsLinearizedHellingerSq_def (ψ₀ : Measure Θ) (A Φ Φhat : Θ → ℝ) :
    gibbsLinearizedHellingerSq ψ₀ A Φ Φhat =
      (1 / 2) * ∫ θ,
        (√(weightedGibbsPartition ψ₀ A Φhat / weightedGibbsPartition ψ₀ A Φ) *
          (1 + (1 / 2) * (Φhat θ - Φ θ)) - 1) ^ 2 *
          weightedGibbsDensity ψ₀ A Φhat θ ∂ψ₀ := by rfl

end MeasureDefs

/-! ### Gibbs normalization, shift invariance, and density Hellinger bridge -/

section NormalizationAndBridge

variable {Θ : Type*} [MeasurableSpace Θ]

/-- If `A` is integrable against `ψ₀` and `Φ` is `ψ₀`-almost everywhere strongly measurable and
bounded below `ψ₀`-almost everywhere by `c`, then `weightedGibbsLikelihood A Φ` is integrable. -/
theorem integrable_weightedGibbsLikelihood {ψ₀ : Measure Θ} {A Φ : Θ → ℝ} {c : ℝ}
    (hA : Integrable A ψ₀) (hΦ_meas : AEStronglyMeasurable Φ ψ₀)
    (hΦ_bdd : ∀ᵐ θ ∂ψ₀, c ≤ Φ θ) :
    Integrable (weightedGibbsLikelihood A Φ) ψ₀ := by
  refine (hA.norm.const_mul (Real.exp (-c))).mono'
    (hA.aestronglyMeasurable.mul (Real.continuous_exp.comp_aestronglyMeasurable hΦ_meas.neg)) ?_
  filter_upwards [hΦ_bdd] with θ hθ
  rw [weightedGibbsLikelihood_apply, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hθ)) (norm_nonneg _)

/-- On a nonzero measure space `ψ₀`, if `A > 0` `ψ₀`-almost everywhere and
`weightedGibbsLikelihood A Φ` is integrable, then `weightedGibbsPartition ψ₀ A Φ > 0`. -/
theorem weightedGibbsPartition_pos {ψ₀ : Measure Θ} [NeZero ψ₀] {A Φ : Θ → ℝ}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hL : Integrable (weightedGibbsLikelihood A Φ) ψ₀) :
    0 < weightedGibbsPartition ψ₀ A Φ := by
  rw [weightedGibbsPartition_def]
  have hnn : 0 ≤ᵐ[ψ₀] weightedGibbsLikelihood A Φ :=
    hA_pos.mono fun θ hθ ↦ mul_nonneg hθ.le (Real.exp_nonneg _)
  refine (integral_pos_iff_support_of_nonneg_ae hnn hL).mpr ?_
  have hsupp : ∀ᵐ θ ∂ψ₀, θ ∈ Function.support (weightedGibbsLikelihood A Φ) :=
    hA_pos.mono fun θ hθ ↦ mul_ne_zero hθ.ne' (Real.exp_ne_zero _)
  have h_eq : ψ₀ (Function.support (weightedGibbsLikelihood A Φ)) = ψ₀ univ :=
    measure_congr (ae_eq_univ.mpr hsupp)
  rw [h_eq]; exact pos_iff_ne_zero.mpr (NeZero.ne (ψ₀ univ))

/-- On a nonzero measure space `ψ₀`, if `A > 0` `ψ₀`-almost everywhere and
`weightedGibbsLikelihood A Φ` is integrable, then `weightedGibbsPosterior ψ₀ A Φ` is a probability
measure. -/
theorem isProbabilityMeasure_weightedGibbsPosterior {ψ₀ : Measure Θ} [NeZero ψ₀] {A Φ : Θ → ℝ}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hL : Integrable (weightedGibbsLikelihood A Φ) ψ₀) :
    IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A Φ) := by
  have hZ_pos : 0 < weightedGibbsPartition ψ₀ A Φ := weightedGibbsPartition_pos hA_pos hL
  have hf_int : Integrable (weightedGibbsDensity ψ₀ A Φ) ψ₀ :=
    hL.const_mul (weightedGibbsPartition ψ₀ A Φ)⁻¹
  have hf_nn : 0 ≤ᵐ[ψ₀] weightedGibbsDensity ψ₀ A Φ :=
    hA_pos.mono fun θ hθ ↦
      mul_nonneg (inv_nonneg.mpr hZ_pos.le) (mul_nonneg hθ.le (Real.exp_nonneg _))
  refine ⟨?_⟩
  rw [weightedGibbsPosterior_apply ψ₀ A Φ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, weightedGibbsDensity_def,
    integral_const_mul, ← weightedGibbsPartition_def, inv_mul_cancel₀ hZ_pos.ne',
    ENNReal.ofReal_one]

/-- Unweighted specialization: on a nonzero measure space `ψ₀`, if `exp (-Φ)` is integrable, then
`gibbsPartition ψ₀ Φ > 0`. -/
theorem gibbsPartition_pos {ψ₀ : Measure Θ} [NeZero ψ₀] {Φ : Θ → ℝ}
    (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) ψ₀) : 0 < gibbsPartition ψ₀ Φ :=
  weightedGibbsPartition_pos (ae_of_all _ fun _ ↦ zero_lt_one)
    (by simpa [weightedGibbsLikelihood_def] using hL)

/-- Unweighted specialization: on a nonzero measure space `ψ₀`, if `exp (-Φ)` is integrable, then
`gibbsPosterior ψ₀ Φ` is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior {ψ₀ : Measure Θ} [NeZero ψ₀] {Φ : Θ → ℝ}
    (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) ψ₀) :
    IsProbabilityMeasure (gibbsPosterior ψ₀ Φ) :=
  isProbabilityMeasure_weightedGibbsPosterior (ae_of_all _ fun _ ↦ zero_lt_one)
    (by simpa [weightedGibbsLikelihood_def] using hL)

/-- Shifting `Φ` by an additive constant `c` scales `weightedGibbsPartition` by `exp (-c)`. -/
theorem weightedGibbsPartition_add_const (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) (c : ℝ) :
    weightedGibbsPartition ψ₀ A (fun θ ↦ Φ θ + c) =
      Real.exp (-c) * weightedGibbsPartition ψ₀ A Φ := by
  have hL : weightedGibbsLikelihood A (fun θ ↦ Φ θ + c) =
      fun θ ↦ Real.exp (-c) * weightedGibbsLikelihood A Φ θ := by
    ext θ; simp only [weightedGibbsLikelihood_apply, neg_add, Real.exp_add]; ring
  rw [weightedGibbsPartition_def, hL, integral_const_mul, ← weightedGibbsPartition_def]

/-- Shifting `Φ` by an additive constant `c` leaves `weightedGibbsDensity` invariant. -/
theorem weightedGibbsDensity_add_const (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) (c : ℝ) :
    weightedGibbsDensity ψ₀ A (fun θ ↦ Φ θ + c) = weightedGibbsDensity ψ₀ A Φ := by
  ext θ
  rw [weightedGibbsDensity_apply, weightedGibbsPartition_add_const, weightedGibbsLikelihood_apply,
    neg_add, Real.exp_add, mul_inv, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
  have hexp : Real.exp (-c) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]

/-- Shifting `Φ` by an additive constant `c` leaves `weightedGibbsPosterior` invariant. -/
theorem weightedGibbsPosterior_add_const (ψ₀ : Measure Θ) (A Φ : Θ → ℝ) (c : ℝ) :
    weightedGibbsPosterior ψ₀ A (fun θ ↦ Φ θ + c) = weightedGibbsPosterior ψ₀ A Φ := by
  rw [weightedGibbsPosterior_def, weightedGibbsDensity_add_const, ← weightedGibbsPosterior_def]

/-- **Radon–Nikodym density formula for `hellingerSq`**: for any `σ`-finite reference measure `ν₀`
and `ν₀`-almost-everywhere measurable nonnegative functions `p, q : Θ → ℝ`, the measure-level
squared Hellinger distance between `p ν₀` and `q ν₀` equals `∫ θ, (√(p θ) - √(q θ)) ^ 2 ∂ν₀`. -/
theorem hellingerSq_withDensity_ofReal {ν₀ : Measure Θ} [SigmaFinite ν₀]
    {p q : Θ → ℝ} (hp : AEMeasurable p ν₀) (hq : AEMeasurable q ν₀)
    (hp_nn : 0 ≤ᵐ[ν₀] p) (hq_nn : 0 ≤ᵐ[ν₀] q) :
    hellingerSq (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (p θ)))
      (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (q θ))) =
      ∫ θ, (√(p θ) - √(q θ)) ^ 2 ∂ν₀ := by
  let fp : Θ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (hp.mk p θ)
  let fq : Θ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (hq.mk q θ)
  have hfp_meas : Measurable fp := hp.measurable_mk.ennreal_ofReal
  have hfq_meas : Measurable fq := hq.measurable_mk.ennreal_ofReal
  have hμ_eq : ν₀.withDensity (fun θ ↦ ENNReal.ofReal (p θ)) = ν₀.withDensity fp :=
    withDensity_congr_ae (hp.ae_eq_mk.mono fun _ h ↦ by dsimp [fp]; rw [h])
  have hν_eq : ν₀.withDensity (fun θ ↦ ENNReal.ofReal (q θ)) = ν₀.withDensity fq :=
    withDensity_congr_ae (hq.ae_eq_mk.mono fun _ h ↦ by dsimp [fq]; rw [h])
  rw [hμ_eq, hν_eq, hellingerSq_def]
  set μ : Measure Θ := ν₀.withDensity fp; set ν : Measure Θ := ν₀.withDensity fq
  set w : Θ → ℝ≥0∞ := fp + fq
  have hw_meas : Measurable w := hfp_meas.add hfq_meas
  have hw_lt : ∀ θ, w θ < ∞ :=
    fun _ ↦ ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hρ_eq : μ + ν = ν₀.withDensity w := (withDensity_add_left hfp_meas fq).symm
  have : SigmaFinite μ :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have : SigmaFinite ν :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have : SigmaFinite (μ + ν) := by
    rw [hρ_eq]; exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun θ ↦ (hw_lt θ).ne)
  have hchain_μ := Measure.rnDeriv_mul_rnDeriv (μ := μ) (ν := μ + ν) (κ := ν₀)
    (Measure.AbsolutelyContinuous.rfl.add_right ν)
  have hchain_ν := Measure.rnDeriv_mul_rnDeriv (μ := ν) (ν := μ + ν) (κ := ν₀)
    (Measure.AbsolutelyContinuous.rfl.add_right' μ)
  have hrn_ρ : (μ + ν).rnDeriv ν₀ =ᵐ[ν₀] w := by
    rw [hρ_eq]; exact Measure.rnDeriv_withDensity ν₀ hw_meas
  conv_lhs => rw [hρ_eq, integral_withDensity_eq_integral_toReal_smul hw_meas (ae_of_all _ hw_lt)]
  refine integral_congr_ae ?_
  filter_upwards [hchain_μ, hchain_ν, Measure.rnDeriv_withDensity ν₀ hfp_meas,
    Measure.rnDeriv_withDensity ν₀ hfq_meas, hrn_ρ, hp.ae_eq_mk, hq.ae_eq_mk, hp_nn, hq_nn]
    with θ hcμ hcν hμ₀ hν₀ hρ₀ hp_mk hq_mk hp0 hq0
  rw [← hρ_eq, smul_eq_mul]
  have hp_prod : (μ.rnDeriv (μ + ν) θ).toReal * (w θ).toReal = p θ := by
    have h1 : (μ.rnDeriv (μ + ν) θ * (μ + ν).rnDeriv ν₀ θ).toReal = (fp θ).toReal := by
      rw [Pi.mul_apply] at hcμ; rw [hcμ, hμ₀]
    rw [ENNReal.toReal_mul, hρ₀] at h1; rw [h1]; dsimp [fp]
    rw [← hp_mk, ENNReal.toReal_ofReal hp0]
  have hq_prod : (ν.rnDeriv (μ + ν) θ).toReal * (w θ).toReal = q θ := by
    have h1 : (ν.rnDeriv (μ + ν) θ * (μ + ν).rnDeriv ν₀ θ).toReal = (fq θ).toReal := by
      rw [Pi.mul_apply] at hcν; rw [hcν, hν₀]
    rw [ENNReal.toReal_mul, hρ₀] at h1; rw [h1]; dsimp [fq]
    rw [← hq_mk, ENNReal.toReal_ofReal hq0]
  calc (w θ).toReal * (√((μ.rnDeriv (μ + ν) θ).toReal) - √((ν.rnDeriv (μ + ν) θ).toReal)) ^ 2
      = (√((w θ).toReal) *
          (√((μ.rnDeriv (μ + ν) θ).toReal) - √((ν.rnDeriv (μ + ν) θ).toReal))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    _ = (√(p θ) - √(q θ)) ^ 2 := by
          rw [mul_sub, ← Real.sqrt_mul ENNReal.toReal_nonneg,
            ← Real.sqrt_mul ENNReal.toReal_nonneg, mul_comm (w θ).toReal, mul_comm (w θ).toReal,
            hp_prod, hq_prod]

/-- Under a `σ`-finite reference measure `ν₀` and `ν₀`-almost-everywhere measurable nonnegative
densities `p, q`, `hellingerSq (p ν₀) (q ν₀) = 2 * densityHellingerSq ν₀ p q`. -/
theorem hellingerSq_withDensity_ofReal_eq_two_mul_densityHellingerSq
    {ν₀ : Measure Θ} [SigmaFinite ν₀] {p q : Θ → ℝ}
    (hp : AEMeasurable p ν₀) (hq : AEMeasurable q ν₀)
    (hp_nn : 0 ≤ᵐ[ν₀] p) (hq_nn : 0 ≤ᵐ[ν₀] q) :
    hellingerSq (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (p θ)))
      (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (q θ))) = 2 * densityHellingerSq ν₀ p q := by
  rw [hellingerSq_withDensity_ofReal hp hq hp_nn hq_nn, densityHellingerSq_def]; ring

/-- Under a `σ`-finite reference measure `ν₀` and `ν₀`-almost-everywhere measurable nonnegative
densities `p, q`, `hellingerDist (p ν₀) (q ν₀) = √(2 * densityHellingerSq ν₀ p q)`. -/
theorem hellingerDist_withDensity_ofReal {ν₀ : Measure Θ} [SigmaFinite ν₀]
    {p q : Θ → ℝ} (hp : AEMeasurable p ν₀) (hq : AEMeasurable q ν₀)
    (hp_nn : 0 ≤ᵐ[ν₀] p) (hq_nn : 0 ≤ᵐ[ν₀] q) :
    hellingerDist (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (p θ)))
      (ν₀.withDensity (fun θ ↦ ENNReal.ofReal (q θ))) = √(2 * densityHellingerSq ν₀ p q) := by
  rw [hellingerDist_def, hellingerSq_withDensity_ofReal_eq_two_mul_densityHellingerSq hp hq
    hp_nn hq_nn]

end NormalizationAndBridge

/-! ### Prefactor cancellation, Taylor linearization, and Stuart stability -/

section ScalarExpBounds

private lemma exp_neg_sub_exp_neg_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b - a := by
  have h1 : (a - b + 1) * Real.exp (-a) ≤ Real.exp (-b) :=
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - b)) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  exact (show Real.exp (-a) - Real.exp (-b) ≤ (b - a) * Real.exp (-a) by linarith).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr hab) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact exp_neg_sub_exp_neg_le_of_le ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact exp_neg_sub_exp_neg_le_of_le hb hba

private lemma abs_exp_neg_half_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a / 2) - Real.exp (-b / 2)| ≤ |a - b| / 2 := by
  have h := abs_exp_neg_sub_exp_neg_le (a := a / 2) (b := b / 2) (by positivity) (by positivity)
  rwa [show -(a / 2) = -a / 2 by ring, show -(b / 2) = -b / 2 by ring, ← sub_div, abs_div,
    abs_two] at h

end ScalarExpBounds

section LinearizationAndStuart

variable {Θ : Type*} [MeasurableSpace Θ]

/-- **Prefactor cancellation in weighted Gibbs Hellinger discrepancy**: whenever `A ≥ 0`
`ψ₀`-almost everywhere (in particular `A > 0` `ψ₀`-almost everywhere) and both partition functions
`Z` and `Zhat` are strictly positive, the prefactor `A` cancels inside `f_{A, Φ} / f_{A, Φhat}`. -/
theorem densityHellingerSq_weightedGibbsDensity_eq {ψ₀ : Measure Θ} {A Φ Φhat : Θ → ℝ}
    (hA : 0 ≤ᵐ[ψ₀] A) (hZ : 0 < weightedGibbsPartition ψ₀ A Φ)
    (hZhat : 0 < weightedGibbsPartition ψ₀ A Φhat) :
    densityHellingerSq ψ₀ (weightedGibbsDensity ψ₀ A Φ) (weightedGibbsDensity ψ₀ A Φhat) =
      (1 / 2) * ∫ θ,
        (√(weightedGibbsPartition ψ₀ A Φhat / weightedGibbsPartition ψ₀ A Φ) *
          Real.exp ((Φhat θ - Φ θ) / 2) - 1) ^ 2 *
          weightedGibbsDensity ψ₀ A Φhat θ ∂ψ₀ := by
  rw [densityHellingerSq_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [hA] with θ (hAθ : 0 ≤ A θ)
  set Z := weightedGibbsPartition ψ₀ A Φ; set Zhat := weightedGibbsPartition ψ₀ A Φhat
  have hfhat_nn : 0 ≤ weightedGibbsDensity ψ₀ A Φhat θ :=
    mul_nonneg (inv_nonneg.mpr hZhat.le) (mul_nonneg hAθ (Real.exp_nonneg _))
  have hc_nn : 0 ≤ √(Zhat / Z) * Real.exp ((Φhat θ - Φ θ) / 2) := by positivity
  have h_ratio : weightedGibbsDensity ψ₀ A Φ θ =
      (√(Zhat / Z) * Real.exp ((Φhat θ - Φ θ) / 2)) ^ 2 * weightedGibbsDensity ψ₀ A Φhat θ := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hZhat.le hZ.le), ← Real.exp_natCast_mul,
      show (2 : ℕ) * ((Φhat θ - Φ θ) / 2) = Φhat θ - Φ θ by ring,
      weightedGibbsDensity_apply, weightedGibbsDensity_apply,
      weightedGibbsLikelihood_apply, weightedGibbsLikelihood_apply]
    have hexp : Real.exp (Φhat θ - Φ θ) * Real.exp (-Φhat θ) = Real.exp (-Φ θ) := by
      rw [← Real.exp_add]; ring_nf
    have hZ_ne : Z ≠ 0 := hZ.ne'; have hZhat_ne : Zhat ≠ 0 := hZhat.ne'
    calc Z⁻¹ * (A θ * Real.exp (-Φ θ))
        = (Zhat / Z) * Zhat⁻¹ * A θ * (Real.exp (Φhat θ - Φ θ) * Real.exp (-Φhat θ)) := by
            rw [hexp]; field_simp [hZ_ne, hZhat_ne]
      _ = Zhat / Z * Real.exp (Φhat θ - Φ θ) * (Zhat⁻¹ * (A θ * Real.exp (-Φhat θ))) := by ring
  rw [h_ratio, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_nn]
  nth_rw 2 [← one_mul √(weightedGibbsDensity ψ₀ A Φhat θ)]
  rw [← sub_mul, mul_pow, Real.sq_sqrt hfhat_nn]

/-- **Quantitative first-order Taylor linearization of Gibbs Hellinger discrepancy**: on a nonzero
measure space `ψ₀` with `A > 0` `ψ₀`-almost everywhere and integrable likelihoods and fourth-moment
exponential remainder, `|H^2_{ψ₀}(f_{A, Φ}, f_{A, Φhat}) - H^2_{lin}(A, Φ, Φhat)| ≤
(1 / 2) * R ^ 2 + √(2 * H^2_{lin}(A, Φ, Φhat)) * R`. -/
theorem abs_densityHellingerSq_sub_gibbsLinearizedHellingerSq_le
    {ψ₀ : Measure Θ} [NeZero ψ₀] {A Φ Φhat : Θ → ℝ}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ)
    (hL : Integrable (weightedGibbsLikelihood A Φ) ψ₀)
    (hLhat : Integrable (weightedGibbsLikelihood A Φhat) ψ₀)
    (hΔ_meas : AEStronglyMeasurable (fun θ ↦ Φhat θ - Φ θ) ψ₀)
    (hlin_int : Integrable (fun θ ↦
      (√(weightedGibbsPartition ψ₀ A Φhat / weightedGibbsPartition ψ₀ A Φ) *
        (1 + (1 / 2) * (Φhat θ - Φ θ)) - 1) ^ 2 *
        weightedGibbsDensity ψ₀ A Φhat θ) ψ₀)
    (hrem_int : Integrable (fun θ ↦
      (Φhat θ - Φ θ) ^ 4 * Real.exp |Φhat θ - Φ θ| *
        weightedGibbsDensity ψ₀ A Φhat θ) ψ₀) :
    let R := (√(weightedGibbsPartition ψ₀ A Φhat / weightedGibbsPartition ψ₀ A Φ) / 8) *
      √(∫ θ, (Φhat θ - Φ θ) ^ 4 * Real.exp |Φhat θ - Φ θ| *
        weightedGibbsDensity ψ₀ A Φhat θ ∂ψ₀)
    |densityHellingerSq ψ₀ (weightedGibbsDensity ψ₀ A Φ) (weightedGibbsDensity ψ₀ A Φhat) -
        gibbsLinearizedHellingerSq ψ₀ A Φ Φhat| ≤
      (1 / 2) * R ^ 2 + √(2 * gibbsLinearizedHellingerSq ψ₀ A Φ Φhat) * R := by
  intro R
  have hZ : 0 < weightedGibbsPartition ψ₀ A Φ := weightedGibbsPartition_pos hA_pos hL
  have hZhat : 0 < weightedGibbsPartition ψ₀ A Φhat := weightedGibbsPartition_pos hA_pos hLhat
  set c := √(weightedGibbsPartition ψ₀ A Φhat / weightedGibbsPartition ψ₀ A Φ)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  set fhat := weightedGibbsDensity ψ₀ A Φhat
  have hfhat_nn : 0 ≤ᵐ[ψ₀] fhat := hA_pos.mono fun θ hθ ↦
    mul_nonneg (inv_nonneg.mpr hZhat.le) (mul_nonneg hθ.le (Real.exp_nonneg _))
  set w : Θ → ℝ := fun θ ↦ √(fhat θ)
  have hw_meas : AEStronglyMeasurable w ψ₀ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hLhat.const_mul _).aestronglyMeasurable
  set X : Θ → ℝ := fun θ ↦ (c * Real.exp ((Φhat θ - Φ θ) / 2) - 1) * w θ
  set Y : Θ → ℝ := fun θ ↦ (c * (1 + (1 / 2) * (Φhat θ - Φ θ)) - 1) * w θ
  have hX_meas : AEStronglyMeasurable X ψ₀ :=
    (((Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (x / 2))
      (by fun_prop) hΔ_meas).const_mul c).sub aestronglyMeasurable_const).mul hw_meas
  have hY_meas : AEStronglyMeasurable Y ψ₀ :=
    (((aestronglyMeasurable_const.add (hΔ_meas.const_mul (1 / 2))).const_mul c).sub
      aestronglyMeasurable_const).mul hw_meas
  have hY2_eq : (fun θ ↦ Y θ ^ 2) =ᵐ[ψ₀] fun θ ↦
      (c * (1 + (1 / 2) * (Φhat θ - Φ θ)) - 1) ^ 2 * fhat θ :=
    hfhat_nn.mono fun θ hθ ↦ by dsimp [Y, w]; rw [mul_pow, Real.sq_sqrt hθ]
  have hY2_int : Integrable (fun θ ↦ Y θ ^ 2) ψ₀ := hlin_int.congr hY2_eq.symm
  have hdiff_bound : ∀ᵐ θ ∂ψ₀, (X θ - Y θ) ^ 2 ≤
      (c ^ 2 / 64) * ((Φhat θ - Φ θ) ^ 4 * Real.exp |Φhat θ - Φ θ| * fhat θ) := by
    filter_upwards [hfhat_nn] with θ (hθ : 0 ≤ fhat θ)
    have h_abs : |X θ - Y θ| ≤
        (c / 8) * (Φhat θ - Φ θ) ^ 2 * Real.exp (|Φhat θ - Φ θ| / 2) * w θ := by
      rw [show X θ - Y θ = c * (Real.exp ((Φhat θ - Φ θ) / 2) - 1 - (Φhat θ - Φ θ) / 2) * w θ by
          dsimp [X, Y]; ring,
        abs_mul, abs_mul, abs_of_nonneg hc_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
      have he := abs_exp_sub_one_sub_le ((Φhat θ - Φ θ) / 2)
      rw [abs_div, abs_two] at he
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc_nn)
        (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    rw [sq_abs] at hsq; refine hsq.trans_eq ?_
    have hexp2 : Real.exp (|Φhat θ - Φ θ| / 2) ^ 2 = Real.exp |Φhat θ - Φ θ| := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    calc ((c / 8) * (Φhat θ - Φ θ) ^ 2 * Real.exp (|Φhat θ - Φ θ| / 2) * w θ) ^ 2
        = (c ^ 2 / 64) * (Φhat θ - Φ θ) ^ 4 * Real.exp (|Φhat θ - Φ θ| / 2) ^ 2 * w θ ^ 2 := by ring
      _ = (c ^ 2 / 64) * ((Φhat θ - Φ θ) ^ 4 * Real.exp |Φhat θ - Φ θ| * fhat θ) := by
          rw [hexp2, Real.sq_sqrt hθ]; ring
  have hXY_meas : AEStronglyMeasurable (fun θ ↦ X θ - Y θ) ψ₀ := hX_meas.sub hY_meas
  have hXY2_int : Integrable (fun θ ↦ (X θ - Y θ) ^ 2) ψ₀ := by
    refine (hrem_int.const_mul (c ^ 2 / 64)).mono' (hXY_meas.pow 2) ?_
    filter_upwards [hdiff_bound] with θ hθ; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hXY_le_R2 : ∫ θ, (X θ - Y θ) ^ 2 ∂ψ₀ ≤ R ^ 2 := by
    have h1 := integral_mono_ae hXY2_int (hrem_int.const_mul (c ^ 2 / 64)) hdiff_bound
    rw [integral_const_mul] at h1; refine h1.trans_eq ?_
    have hrem_nn : 0 ≤ᵐ[ψ₀] fun θ ↦ (Φhat θ - Φ θ) ^ 4 * Real.exp |Φhat θ - Φ θ| * fhat θ :=
      hfhat_nn.mono fun θ (hθ : 0 ≤ fhat θ) ↦
        mul_nonneg (mul_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _) (Real.exp_nonneg _)) hθ
    dsimp [R, c, fhat]; rw [mul_pow, Real.sq_sqrt (integral_nonneg_of_ae hrem_nn)]; ring
  have hsqrt_XY_le_R : √(∫ θ, (X θ - Y θ) ^ 2 ∂ψ₀) ≤ R :=
    (Real.sqrt_le_sqrt hXY_le_R2).trans (Real.sqrt_sq (by dsimp [R]; positivity)).le
  have hX2_eq : (fun θ ↦ X θ ^ 2) =ᵐ[ψ₀] fun θ ↦
      (c * Real.exp ((Φhat θ - Φ θ) / 2) - 1) ^ 2 * fhat θ :=
    hfhat_nn.mono fun θ hθ ↦ by dsimp [X, w]; rw [mul_pow, Real.sq_sqrt hθ]
  have hY_l2 : MemLp Y 2 ψ₀ := (memLp_two_iff_integrable_sq hY_meas).mpr hY2_int
  have hXY_l2 : MemLp (fun θ ↦ X θ - Y θ) 2 ψ₀ :=
    (memLp_two_iff_integrable_sq hXY_meas).mpr hXY2_int
  have hYXY_int : Integrable (fun θ ↦ Y θ * (X θ - Y θ)) ψ₀ := hY_l2.integrable_mul hXY_l2
  have hX2_int : Integrable (fun θ ↦ X θ ^ 2) ψ₀ := by
    rw [show (fun θ ↦ X θ ^ 2) = fun θ ↦ ((X θ - Y θ) ^ 2 + Y θ ^ 2) + 2 * (Y θ * (X θ - Y θ)) from
      funext fun _ ↦ by ring]
    exact (hXY2_int.add hY2_int).add (hYXY_int.const_mul 2)
  conv_lhs =>
    rw [densityHellingerSq_weightedGibbsDensity_eq (hA_pos.mono fun _ h ↦ h.le) hZ hZhat,
      gibbsLinearizedHellingerSq_def, ← integral_congr_ae hX2_eq, ← integral_congr_ae hY2_eq,
      ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
      ← integral_sub hX2_int hY2_int,
      show (fun θ ↦ X θ ^ 2 - Y θ ^ 2) = fun θ ↦ (X θ - Y θ) ^ 2 + 2 * (Y θ * (X θ - Y θ)) from
        funext fun _ ↦ by ring,
      integral_add hXY2_int (hYXY_int.const_mul 2), integral_const_mul]
  have h_abs := (abs_add_le (∫ θ, (X θ - Y θ) ^ 2 ∂ψ₀) (2 * ∫ θ, Y θ * (X θ - Y θ) ∂ψ₀)).trans_eq
    (by rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul, abs_two])
  have hcs : |∫ θ, Y θ * (X θ - Y θ) ∂ψ₀| ≤
      √(∫ θ, Y θ ^ 2 ∂ψ₀) * √(∫ θ, (X θ - Y θ) ^ 2 ∂ψ₀) := by
    have h := Real.sqrt_le_sqrt
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hY_l2 hXY_l2)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
  have hcs' : √(∫ θ, Y θ ^ 2 ∂ψ₀) * √(∫ θ, (X θ - Y θ) ^ 2 ∂ψ₀) ≤
      √(2 * gibbsLinearizedHellingerSq ψ₀ A Φ Φhat) * R := by
    rw [show ∫ θ, Y θ ^ 2 ∂ψ₀ = 2 * gibbsLinearizedHellingerSq ψ₀ A Φ Φhat by
      rw [gibbsLinearizedHellingerSq_def, ← integral_congr_ae hY2_eq]; ring]
    exact mul_le_mul_of_nonneg_left hsqrt_XY_le_R (Real.sqrt_nonneg _)
  linarith

/-- **Stuart's partition stability**: for `ψ₀`-almost-everywhere nonnegative prefactor `A` and
potentials `Φ, Φhat`, `|Z_{ψ₀}(A, Φ) - Z_{ψ₀}(A, Φhat)| ≤
√(∫ A ∂ψ₀) * √(∫ A * (Φ - Φhat)^2 ∂ψ₀)`. -/
theorem abs_weightedGibbsPartition_sub_le {ψ₀ : Measure Θ} {A Φ Φhat : Θ → ℝ}
    (hA_nn : 0 ≤ᵐ[ψ₀] A) (hΦ_nn : 0 ≤ᵐ[ψ₀] Φ) (hΦhat_nn : 0 ≤ᵐ[ψ₀] Φhat)
    (hΦ_meas : AEStronglyMeasurable Φ ψ₀) (hΦhat_meas : AEStronglyMeasurable Φhat ψ₀)
    (hA_int : Integrable A ψ₀)
    (hAΦ2_int : Integrable (fun θ ↦ A θ * (Φ θ - Φhat θ) ^ 2) ψ₀) :
    |weightedGibbsPartition ψ₀ A Φ - weightedGibbsPartition ψ₀ A Φhat| ≤
      √(∫ θ, A θ ∂ψ₀) * √(∫ θ, A θ * (Φ θ - Φhat θ) ^ 2 ∂ψ₀) := by
  have hL := integrable_weightedGibbsLikelihood hA_int hΦ_meas hΦ_nn
  have hLhat := integrable_weightedGibbsLikelihood hA_int hΦhat_meas hΦhat_nn
  set u : Θ → ℝ := fun θ ↦ √(A θ); set v : Θ → ℝ := fun θ ↦ √(A θ) * |Φ θ - Φhat θ|
  have hu_meas : AEStronglyMeasurable u ψ₀ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hA_int.aestronglyMeasurable
  have hv_meas : AEStronglyMeasurable v ψ₀ := hu_meas.mul (hΦ_meas.sub hΦhat_meas).norm
  have hu2_eq : (fun θ ↦ u θ ^ 2) =ᵐ[ψ₀] A := hA_nn.mono fun θ hθ ↦ Real.sq_sqrt hθ
  have hv2_eq : (fun θ ↦ v θ ^ 2) =ᵐ[ψ₀] fun θ ↦ A θ * (Φ θ - Φhat θ) ^ 2 :=
    hA_nn.mono fun θ hθ ↦ by dsimp [v]; rw [mul_pow, Real.sq_sqrt hθ, sq_abs]
  have hu_l2 : MemLp u 2 ψ₀ := (memLp_two_iff_integrable_sq hu_meas).mpr (hA_int.congr hu2_eq.symm)
  have hv_l2 : MemLp v 2 ψ₀ :=
    (memLp_two_iff_integrable_sq hv_meas).mpr (hAΦ2_int.congr hv2_eq.symm)
  have h_pt : ∀ᵐ θ ∂ψ₀,
      |weightedGibbsLikelihood A Φ θ - weightedGibbsLikelihood A Φhat θ| ≤ |u θ * v θ| := by
    filter_upwards [hA_nn, hΦ_nn, hΦhat_nn] with θ (hAθ : 0 ≤ A θ) hΦθ hΦhatθ
    rw [weightedGibbsLikelihood_apply, weightedGibbsLikelihood_apply, ← mul_sub, abs_mul,
      abs_of_nonneg hAθ, show |u θ * v θ| = A θ * |Φ θ - Φhat θ| by
        dsimp [u, v]
        rw [← mul_assoc, Real.mul_self_sqrt hAθ, abs_mul, abs_of_nonneg hAθ, abs_abs]]
    exact mul_le_mul_of_nonneg_left (abs_exp_neg_sub_exp_neg_le hΦθ hΦhatθ) hAθ
  calc |weightedGibbsPartition ψ₀ A Φ - weightedGibbsPartition ψ₀ A Φhat|
      = |∫ θ, weightedGibbsLikelihood A Φ θ - weightedGibbsLikelihood A Φhat θ ∂ψ₀| := by
          rw [weightedGibbsPartition_def, weightedGibbsPartition_def, integral_sub hL hLhat]
    _ ≤ ∫ θ, |u θ * v θ| ∂ψ₀ := abs_integral_le_integral_abs.trans
          (integral_mono_ae (hL.sub hLhat).norm (hu_l2.integrable_mul hv_l2).norm h_pt)
    _ ≤ √(∫ θ, A θ ∂ψ₀) * √(∫ θ, A θ * (Φ θ - Φhat θ) ^ 2 ∂ψ₀) := by
          rw [← integral_congr_ae hu2_eq, ← integral_congr_ae hv2_eq]
          have h := Real.sqrt_le_sqrt
            (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_l2.norm hv_l2.norm)
          rw [Real.sqrt_sq (integral_nonneg fun _ ↦ by positivity),
            Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h
          simpa only [Real.norm_eq_abs, ← abs_mul, sq_abs] using h

/-- **Stuart's weighted Gibbs Hellinger stability**: for any nonzero reference measure `ψ₀` (in
particular any probability measure), `A > 0` `ψ₀`-almost everywhere, and `ψ₀`-almost-everywhere
nonnegative potentials `Φ, Φhat`, the root density Hellinger discrepancy is Lipschitz in the
`A`-weighted $L^2(\psi_0)$ potential error. -/
theorem sqrt_densityHellingerSq_weightedGibbsDensity_le
    {ψ₀ : Measure Θ} [NeZero ψ₀] {A Φ Φhat : Θ → ℝ}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hΦ_nn : 0 ≤ᵐ[ψ₀] Φ) (hΦhat_nn : 0 ≤ᵐ[ψ₀] Φhat)
    (hΦ_meas : AEStronglyMeasurable Φ ψ₀) (hΦhat_meas : AEStronglyMeasurable Φhat ψ₀)
    (hA_int : Integrable A ψ₀)
    (hAΦ2_int : Integrable (fun θ ↦ A θ * (Φ θ - Φhat θ) ^ 2) ψ₀) :
    let Z := weightedGibbsPartition ψ₀ A Φ
    √(densityHellingerSq ψ₀ (weightedGibbsDensity ψ₀ A Φ) (weightedGibbsDensity ψ₀ A Φhat)) ≤
      (1 / √2) * (1 / (2 * √Z) + √(∫ θ, A θ ∂ψ₀) / Z) *
        √(∫ θ, A θ * (Φ θ - Φhat θ) ^ 2 ∂ψ₀) := by
  intro Z
  have hA_nn : 0 ≤ᵐ[ψ₀] A := hA_pos.mono fun _ h ↦ h.le
  have hL := integrable_weightedGibbsLikelihood hA_int hΦ_meas hΦ_nn
  have hLhat := integrable_weightedGibbsLikelihood hA_int hΦhat_meas hΦhat_nn
  have hZ_pos : 0 < Z := weightedGibbsPartition_pos hA_pos hL
  set Zhat := weightedGibbsPartition ψ₀ A Φhat
  have hZhat_pos : 0 < Zhat := weightedGibbsPartition_pos hA_pos hLhat
  set T₁ : Θ → ℝ := fun θ ↦ (1 / √Z) * √(A θ) * (Real.exp (-Φ θ / 2) - Real.exp (-Φhat θ / 2))
  set T₂ : Θ → ℝ := fun θ ↦ (1 / √Z - 1 / √Zhat) * √(A θ) * Real.exp (-Φhat θ / 2)
  have he_Φ : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ θ / 2)) ψ₀ :=
    Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop) hΦ_meas
  have he_Φhat : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φhat θ / 2)) ψ₀ :=
    Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
      hΦhat_meas
  have hT₁_meas : AEStronglyMeasurable T₁ ψ₀ :=
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hA_int.aestronglyMeasurable).const_mul _).mul
      (he_Φ.sub he_Φhat)
  have hT₂_meas : AEStronglyMeasurable T₂ ψ₀ :=
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hA_int.aestronglyMeasurable).const_mul _).mul
      he_Φhat
  have hT₁_bound : ∀ᵐ θ ∂ψ₀, T₁ θ ^ 2 ≤ (1 / (4 * Z)) * (A θ * (Φ θ - Φhat θ) ^ 2) := by
    filter_upwards [hA_nn, hΦ_nn, hΦhat_nn] with θ (hAθ : 0 ≤ A θ) hΦθ hΦhatθ
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_exp_neg_half_sub_le hΦθ hΦhatθ) 2
    rw [sq_abs, div_pow, sq_abs] at hsq
    dsimp [T₁]; rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hZ_pos.le, Real.sq_sqrt hAθ]
    exact (mul_le_mul_of_nonneg_left (by linarith :
      (Real.exp (-Φ θ / 2) - Real.exp (-Φhat θ / 2)) ^ 2 ≤ (Φ θ - Φhat θ) ^ 2 / 4)
      (mul_nonneg (by positivity) hAθ)).trans_eq (by ring)
  have hT₁_int : Integrable (fun θ ↦ T₁ θ ^ 2) ψ₀ := by
    refine (hAΦ2_int.const_mul (1 / (4 * Z))).mono' (hT₁_meas.pow 2) ?_
    filter_upwards [hT₁_bound] with θ hθ; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hT₁_sqrt : √(∫ θ, T₁ θ ^ 2 ∂ψ₀) ≤
      (1 / (2 * √Z)) * √(∫ θ, A θ * (Φ θ - Φhat θ) ^ 2 ∂ψ₀) := by
    have h1 := integral_mono_ae hT₁_int (hAΦ2_int.const_mul (1 / (4 * Z))) hT₁_bound
    rw [integral_const_mul] at h1; refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hT₂_eq : (fun θ ↦ T₂ θ ^ 2) =ᵐ[ψ₀]
      fun θ ↦ (1 / √Z - 1 / √Zhat) ^ 2 * weightedGibbsLikelihood A Φhat θ := by
    filter_upwards [hA_nn] with θ (hAθ : 0 ≤ A θ)
    dsimp [T₂]
    rw [weightedGibbsLikelihood_apply, mul_pow, mul_pow, Real.sq_sqrt hAθ, ← Real.exp_natCast_mul,
      show (2 : ℕ) * (-Φhat θ / 2) = -Φhat θ by ring, mul_assoc]
  have hT₂_int : Integrable (fun θ ↦ T₂ θ ^ 2) ψ₀ := (hLhat.const_mul _).congr hT₂_eq.symm
  have hT₂_sqrt : √(∫ θ, T₂ θ ^ 2 ∂ψ₀) ≤
      (√(∫ θ, A θ ∂ψ₀) / Z) * √(∫ θ, A θ * (Φ θ - Φhat θ) ^ 2 ∂ψ₀) := by
    rw [integral_congr_ae hT₂_eq, integral_const_mul, ← weightedGibbsPartition_def,
      show (1 / √Z - 1 / √Zhat) ^ 2 * Zhat = ((√Zhat - √Z) / √Z) ^ 2 by
        have h1 : √Z ≠ 0 := (Real.sqrt_pos.mpr hZ_pos).ne'
        have h2 : √Zhat ≠ 0 := (Real.sqrt_pos.mpr hZhat_pos).ne'
        have h3 : √Zhat ^ 2 = Zhat := Real.sq_sqrt hZhat_pos.le
        field_simp [h1, h2]; nlinarith,
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hZ_pos)]
    have h_sqrt_diff : |√Zhat - √Z| ≤ |Z - Zhat| / √Z := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hZ_pos),
        show |Z - Zhat| = |√Zhat - √Z| * (√Zhat + √Z) by
          rw [abs_sub_comm Z Zhat, ← abs_of_pos (add_pos (Real.sqrt_pos.mpr hZhat_pos)
            (Real.sqrt_pos.mpr hZ_pos)), ← abs_mul]
          congr 1; nlinarith [Real.sq_sqrt hZ_pos.le, Real.sq_sqrt hZhat_pos.le]]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_pos.mpr hZhat_pos]) (abs_nonneg _)
    calc |√Zhat - √Z| / √Z
        ≤ (|Z - Zhat| / √Z) / √Z := div_le_div_of_nonneg_right h_sqrt_diff (Real.sqrt_nonneg _)
      _ = |Z - Zhat| / Z := by rw [div_div, ← sq, Real.sq_sqrt hZ_pos.le]
      _ ≤ (√(∫ θ, A θ ∂ψ₀) / Z) * √(∫ θ, A θ * (Φ θ - Φhat θ) ^ 2 ∂ψ₀) := by
          rw [mul_comm, ← mul_div_assoc, mul_comm]
          exact div_le_div_of_nonneg_right
            (abs_weightedGibbsPartition_sub_le hA_nn hΦ_nn hΦhat_nn hΦ_meas hΦhat_meas
              hA_int hAΦ2_int) hZ_pos.le
  have h_decomp : (fun θ ↦ (√(weightedGibbsDensity ψ₀ A Φ θ) -
        √(weightedGibbsDensity ψ₀ A Φhat θ)) ^ 2) =ᵐ[ψ₀] fun θ ↦ (T₁ θ + T₂ θ) ^ 2 := by
    filter_upwards [hA_nn] with θ (hAθ : 0 ≤ A θ)
    have hexp_half : ∀ x : ℝ, √(Real.exp (-x)) = Real.exp (-x / 2) := fun x ↦ by
      rw [← Real.sqrt_sq (Real.exp_nonneg (-x / 2)), ← Real.exp_natCast_mul]; congr 2; ring
    have hf1 : √(weightedGibbsDensity ψ₀ A Φ θ) =
        (1 / √Z) * √(A θ) * Real.exp (-Φ θ / 2) := by
      rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply,
        Real.sqrt_mul (inv_nonneg.mpr hZ_pos.le), Real.sqrt_inv, Real.sqrt_mul hAθ,
        hexp_half, one_div, mul_assoc]
    have hf2 : √(weightedGibbsDensity ψ₀ A Φhat θ) =
        (1 / √Zhat) * √(A θ) * Real.exp (-Φhat θ / 2) := by
      rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply,
        Real.sqrt_mul (inv_nonneg.mpr hZhat_pos.le), Real.sqrt_inv, Real.sqrt_mul hAθ,
        hexp_half, one_div, mul_assoc]
    rw [hf1, hf2]; dsimp [T₁, T₂]; ring
  rw [densityHellingerSq_def, integral_congr_ae h_decomp,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / 2), Real.sqrt_div zero_le_one, Real.sqrt_one]
  exact (mul_le_mul_of_nonneg_left (sqrt_integral_add_sq_le hT₁_meas hT₂_meas hT₁_int hT₂_int)
    (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hT₁_sqrt hT₂_sqrt) (by positivity)).trans_eq (by ring))

/-- **Filter convergence of partition functions and Gibbs Hellinger discrepancies**: when
`∫ θ, A θ * (Φ θ - Φs k θ) ^ 2 ∂ψ₀ → 0` along a filter `l`, both
`weightedGibbsPartition ψ₀ A (Φs k)` converges to `weightedGibbsPartition ψ₀ A Φ` and
`densityHellingerSq ψ₀ (weightedGibbsDensity ψ₀ A Φ) (weightedGibbsDensity ψ₀ A (Φs k))` converges
to `0`. -/
theorem tendsto_weightedGibbsPartition_and_densityHellingerSq
    {κ : Type*} {l : Filter κ} {ψ₀ : Measure Θ} [NeZero ψ₀]
    {A Φ : Θ → ℝ} {Φs : κ → Θ → ℝ}
    (hA_pos : ∀ᵐ θ ∂ψ₀, 0 < A θ) (hA_int : Integrable A ψ₀)
    (hΦ_nn : 0 ≤ᵐ[ψ₀] Φ) (hΦ_meas : AEStronglyMeasurable Φ ψ₀)
    (hΦs_nn : ∀ᶠ k in l, 0 ≤ᵐ[ψ₀] Φs k)
    (hΦs_meas : ∀ᶠ k in l, AEStronglyMeasurable (Φs k) ψ₀)
    (hAΦs_int : ∀ᶠ k in l, Integrable (fun θ ↦ A θ * (Φ θ - Φs k θ) ^ 2) ψ₀)
    (h_tendsto : Tendsto (fun k ↦ ∫ θ, A θ * (Φ θ - Φs k θ) ^ 2 ∂ψ₀) l (𝓝 0)) :
    Tendsto (fun k ↦ weightedGibbsPartition ψ₀ A (Φs k)) l (𝓝 (weightedGibbsPartition ψ₀ A Φ)) ∧
      Tendsto (fun k ↦ densityHellingerSq ψ₀ (weightedGibbsDensity ψ₀ A Φ)
        (weightedGibbsDensity ψ₀ A (Φs k))) l (𝓝 0) := by
  have hsqrt_tendsto : Tendsto (fun k ↦ √(∫ θ, A θ * (Φ θ - Φs k θ) ^ 2 ∂ψ₀)) l (𝓝 0) := by
    rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp h_tendsto
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hsqrt_tendsto.const_mul √(∫ θ, A θ ∂ψ₀))
    filter_upwards [hΦs_nn, hΦs_meas, hAΦs_int] with k hk_nn hk_meas hk_int
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_weightedGibbsPartition_sub_le (hA_pos.mono fun _ h ↦ h.le) hΦ_nn hk_nn
      hΦ_meas hk_meas hA_int hk_int
  · let C := (1 / √2) * (1 / (2 * √(weightedGibbsPartition ψ₀ A Φ)) +
      √(∫ θ, A θ ∂ψ₀) / weightedGibbsPartition ψ₀ A Φ)
    have hC_tend : Tendsto (fun k ↦ (C * √(∫ θ, A θ * (Φ θ - Φs k θ) ^ 2 ∂ψ₀)) ^ 2) l (𝓝 0) := by
      simpa using (hsqrt_tendsto.const_mul C).pow 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ densityHellingerSq_nonneg _ _ _) ?_ hC_tend
    filter_upwards [hΦs_nn, hΦs_meas, hAΦs_int] with k hk_nn hk_meas hk_int
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sqrt_densityHellingerSq_weightedGibbsDensity_le hA_pos hΦ_nn hk_nn hΦ_meas hk_meas
        hA_int hk_int) 2
    rwa [Real.sq_sqrt (densityHellingerSq_nonneg _ _ _)] at hsq

end LinearizationAndStuart

end ProbabilityTheory
