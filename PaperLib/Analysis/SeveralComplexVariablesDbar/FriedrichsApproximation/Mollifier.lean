module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.DomainMollifier
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace

/-!
# Friedrichs Mollifier Commutator Estimates for Weighted `L²` `(0, 1)`-Forms

Convolution smoothing of compactly supported cutoffs `χ • g` of distributionally `∂̄`-closed
weighted `L²` `(0, 1)`-forms with weak `ϑ_φ`-divergence `θ`, establishing the Friedrichs
commutator identities and passing Hörmander's weighted `L²` a priori inequality through the
mollification limit (`Complex.cutoff_friedrichs_weighted_l2_estimate`).

## Main declarations

* `Complex.cutoff_friedrichs_weighted_l2_estimate`: weighted `L²` integrability and
  Hörmander–Friedrichs commutator estimate for `χ • g` with any smooth compactly supported real
  cutoff `χ`.
-/

public section

open ComplexConjugate ContinuousLinearMap Filter Finset MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal NNReal Pointwise Topology

namespace Complex

section MollifierLemmas
variable {ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
  {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] [DecidableEq ι]

/-- **Cutoff Friedrichs mollifier weighted `L²` inequality**: for any smooth compactly supported
real cutoff `χ`, multiplying a weighted `L²` distributionally `∂̄`-closed `(0, 1)`-form `g` with
weak `ϑ_φ`-divergence `θ` by `χ` satisfies the Hörmander–Friedrichs commutator estimate. -/
theorem cutoff_friedrichs_weighted_l2_estimate {φ c : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : Continuous c) (hc_pos : ∀ z, 0 < c z)
    (hlevi : ∀ z v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_mem : ∀ j, MemLp (g j) 2 (expWeightMeasure μ φ))
    (hθ_mem : MemLp θ 2 (expWeightMeasure μ φ)) (hg_closed : IsWeakDelBarClosedOn μ univ g)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ) :
    Integrable (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) μ ∧
      ∫ z, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z, ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
                conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
              Real.exp (-φ z) ∂μ +
          ∫ z, ‖(χ z : ℂ) * θ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ := by
  have hν : expWeightMeasure (μ.restrict univ) (univ.indicator φ) = expWeightMeasure μ φ := by
    rw [Measure.restrict_univ, indicator_univ]
  have hg_mem' (j : ι) : MemLp (g j) 2 (expWeightMeasure (μ.restrict univ) (univ.indicator φ)) :=
    hν ▸ hg_mem j
  have hθ_mem' : MemLp θ 2 (expWeightMeasure (μ.restrict univ) (univ.indicator φ)) :=
    hν ▸ hθ_mem
  have hθ_cpt : MemLp θ 2 (μ.restrict (tsupport χ)) :=
    memLp_restrict_of_memLp_expWeightMeasure_restrict isOpen_univ hχ_cpt (subset_univ _)
      hφ.continuous.continuousOn hθ_mem'
  have hχθ_mem : MemLp (fun z ↦ (χ z : ℂ) * θ z) 2 μ :=
    (memLp_mul_compact_of_memLp_restrict hχ_cpt hθ_cpt
      (ofRealCLM.contDiff.comp hχ_sm).continuous
      fun _ hz ↦ by simp [image_eq_zero_of_notMem_tsupport hz]).1
  have hdiv' :
      ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ univ →
        ∑ j : ι, ∫ z in univ, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
            Real.exp (-φ z) ∂μ =
          ∫ z in univ, conj (w z) * θ z * Real.exp (-φ z) ∂μ := by
    intro w hw hwc _
    simp only [setIntegral_univ]
    exact hg_div w hw hwc
  simpa only [integrableOn_univ, setIntegral_univ] using
    cutoff_friedrichs_weighted_l2_estimate_on isOpen_univ (hφ.contDiffOn) hc.continuousOn
      (fun z _ ↦ hc_pos z) (fun z _ v ↦ hlevi z v) hg_mem' hg_closed hχ_sm hχ_cpt
      (subset_univ _) hχθ_mem hdiv'

end MollifierLemmas

end Complex
