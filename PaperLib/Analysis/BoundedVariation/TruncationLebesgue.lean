module

public import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Ball
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.LineSection
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Analysis.BoundedVariation.Lattice
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Lebesgue Decomposition of BV Truncations and Stampacchia Vanishing

For a locally integrable function `u : E → ℝ` of locally finite distributional variation on an open
set `Ω` of a finite-dimensional real inner product space `E` equipped with an additive Haar measure
`μ`, this module establishes the measure-level coarea and Lebesgue-decomposition theory of scalar
truncations `max (u ·) t`, `min (u ·) t`, and `max (min (u ·) t₂) t₁`, proves Stampacchia's
level-set vanishing theorem for `TauCeti.acDerivativeDensity`, derives the exact vector and scalar
truncation and band formulas for `TauCeti.variationMeasure`, and constructs an explicit
one-dimensional jump-ramp witness separating absolutely continuous and jump contributions.

## Main declarations

* `MeasureTheory.Measure.singularPart_mono`, `MeasureTheory.Measure.withDensity_rnDeriv_mono`,
  `MeasureTheory.Measure.rnDeriv_mono`: monotonicity of `Measure.singularPart` and `Measure.rnDeriv`
  under measure inequalities `μ₁ ≤ μ₂`.
* `TauCeti.variationMeasure_const`, `TauCeti.variationMeasure_neg`,
  `TauCeti.variationMeasure_add_const`, `TauCeti.variationMeasure_sub_const`,
  `TauCeti.polarDensity_neg`, `TauCeti.polarDensity_add_const`, `TauCeti.polarDensity_sub_const`,
  `TauCeti.acDerivativeDensity_neg`, `TauCeti.acDerivativeDensity_add_const`,
  `TauCeti.acDerivativeDensity_sub_const`, `TauCeti.acDerivativeDensity_add`: shift/reflection
  equivariance and additivity of `TauCeti.acDerivativeDensity`.
* `TauCeti.variationMeasure_max_const_eq_restrict_bind`,
  `TauCeti.variationMeasure_min_const_eq_restrict_bind`,
  `TauCeti.variationMeasure_max_const_apply_eq_lintegral`,
  `TauCeti.variationMeasure_min_const_apply_eq_lintegral`,
  `TauCeti.variationMeasure_max_min_const_apply_eq_lintegral`,
  `TauCeti.variationMeasure_max_const_add_min_const`,
  `TauCeti.variationMeasure_max_min_const_add_max_const`,
  `TauCeti.variationMeasure_max_const_antitone`, `TauCeti.variationMeasure_min_const_mono`:
  coarea disintegration, exact measure additivity, band splitting, and monotonicity of truncated
  variation measures.
* `TauCeti.singularPart_variationMeasure_max_const_add_min_const`,
  `TauCeti.singularPart_variationMeasure_max_min_const_add_max_const`,
  `TauCeti.singularPart_variationMeasure_max_const_antitone`,
  `TauCeti.rnDeriv_variationMeasure_max_const_add_min_const`,
  `TauCeti.acDerivativeDensity_max_const_add_min_const`,
  `TauCeti.acDerivativeDensity_max_min_const_add_max_const`: additivity and monotonicity of the
  Lebesgue decomposition under scalar truncations.
* `TauCeti.not_hasDensityAt_zero_of_mem_reducedBoundary`,
  `TauCeti.mem_essentialBoundary_of_mem_reducedBoundary`,
  `TauCeti.notMem_reducedBoundary_of_hasDensityAt_one_of_disjoint`,
  `TauCeti.disjoint_essentialInterior_reducedBoundary`: dimension-free exclusion of reduced-boundary
  points from density-one loci of disjoint sets.
* `TauCeti.ae_acDerivativeDensity_eq_zero_of_eq`,
  `TauCeti.ae_acDerivativeDensity_eq_zero_on_levelSet`, `TauCeti.acDerivativeDensity_max_const_ae`,
  `TauCeti.acDerivativeDensity_min_const_ae`, `TauCeti.acDerivativeDensity_max_min_const_ae`,
  `TauCeti.variationMeasure_max_const_apply_eq_setLIntegral_add_singularPart`,
  `TauCeti.setLIntegral_band_add_singularPart_add_variationMeasure_eq`,
  `TauCeti.setLIntegral_band_enorm_acDerivativeDensity_eq_sub`,
  `TauCeti.setLIntegral_band_enorm_acDerivativeDensity_le_sub`: Stampacchia's level-set vanishing
  theorem and exact absolutely continuous truncation and band formulas.
* `TauCeti.bvJumpRamp`, `TauCeti.memBV_bvJumpRamp`, `TauCeti.acDerivativeDensity_bvJumpRamp_ae`,
  `TauCeti.singularPart_bvJumpRamp_univ`, `TauCeti.singularPart_max_one_bvJumpRamp_univ`,
  `TauCeti.exists_memBV_ac_and_singular_truncation_witness`: explicit one-dimensional BV jump-ramp
  witness with non-vanishing AC and jump parts.

## References

* Vincenzo Amato, Andrea Gentile, Carlo Nitsch, Cristina Trombetti, *On the gradient
  rearrangement of functions*, arXiv:2302.11332 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory TopologicalSpace Filter Metric Set TestFunction Module
open scoped Topology ENNReal NNReal RealInnerProductSpace Distributions

namespace MeasureTheory.Measure

section LebesgueMonotonicity

variable {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}

/-- If `μ₁ ≤ μ₂` both admit Lebesgue decompositions relative to `ν`, then the singular part is
monotone: `μ₁.singularPart ν ≤ μ₂.singularPart ν`. -/
theorem singularPart_mono (ν : Measure α) [HaveLebesgueDecomposition μ₁ ν]
    [HaveLebesgueDecomposition μ₂ ν] (h : μ₁ ≤ μ₂) :
    μ₁.singularPart ν ≤ μ₂.singularPart ν := by
  let h₁ := mutuallySingular_singularPart μ₁ ν
  let h₂ := mutuallySingular_singularPart μ₂ ν
  let S : Set α := h₁.nullSetᶜ ∪ h₂.nullSetᶜ
  have hνS : ν S = 0 := measure_union_null h₁.measure_compl_nullSet h₂.measure_compl_nullSet
  have hSc : Sᶜ = h₁.nullSet ∩ h₂.nullSet := by simp [S]
  rw [singularPart_eq_restrict (measure_mono_null (hSc ▸ inter_subset_left) h₁.measure_nullSet) hνS,
    singularPart_eq_restrict (measure_mono_null (hSc ▸ inter_subset_right) h₂.measure_nullSet) hνS]
  exact restrict_mono Subset.rfl h

/-- If `μ₁ ≤ μ₂` both admit Lebesgue decompositions relative to `ν`, then the absolutely continuous
part is monotone: `ν.withDensity (μ₁.rnDeriv ν) ≤ ν.withDensity (μ₂.rnDeriv ν)`. -/
theorem withDensity_rnDeriv_mono (ν : Measure α) [HaveLebesgueDecomposition μ₁ ν]
    [HaveLebesgueDecomposition μ₂ ν] (h : μ₁ ≤ μ₂) :
    ν.withDensity (μ₁.rnDeriv ν) ≤ ν.withDensity (μ₂.rnDeriv ν) := by
  let h₁ := mutuallySingular_singularPart μ₁ ν
  let h₂ := mutuallySingular_singularPart μ₂ ν
  let S : Set α := h₁.nullSetᶜ ∪ h₂.nullSetᶜ
  have hνS : ν S = 0 := measure_union_null h₁.measure_compl_nullSet h₂.measure_compl_nullSet
  have hSc : Sᶜ = h₁.nullSet ∩ h₂.nullSet := by simp [S]
  have hac_eq {μ : Measure α} [HaveLebesgueDecomposition μ ν] (hμS : μ.singularPart ν Sᶜ = 0) :
      ν.withDensity (μ.rnDeriv ν) = μ.restrict Sᶜ := by
    have hwdS : ν.withDensity (μ.rnDeriv ν) S = 0 := withDensity_absolutelyContinuous ν _ hνS
    conv_rhs => rw [← singularPart_add_rnDeriv μ ν]
    rw [restrict_add, restrict_eq_zero.mpr hμS, zero_add,
      restrict_eq_self_of_ae_mem (by simpa [ae_iff] using hwdS)]
  rw [hac_eq (measure_mono_null (hSc ▸ inter_subset_left) h₁.measure_nullSet),
    hac_eq (measure_mono_null (hSc ▸ inter_subset_right) h₂.measure_nullSet)]
  exact restrict_mono Subset.rfl h

/-- If `μ₁ ≤ μ₂` both admit Lebesgue decompositions relative to a `σ`-finite measure `ν`, then
`μ₁.rnDeriv ν ≤ᵐ[ν] μ₂.rnDeriv ν`. -/
theorem rnDeriv_mono (ν : Measure α) [HaveLebesgueDecomposition μ₁ ν]
    [HaveLebesgueDecomposition μ₂ ν] [SigmaFinite ν] (h : μ₁ ≤ μ₂) :
    μ₁.rnDeriv ν ≤ᵐ[ν] μ₂.rnDeriv ν := by
  have hwd := withDensity_rnDeriv_mono ν h
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_rnDeriv μ₁ ν) fun s hs _ ↦ ?_
  simpa only [withDensity_apply _ hs] using hwd s

end LebesgueMonotonicity

end MeasureTheory.Measure

namespace TauCeti

section ShiftsAndAdditivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {u v : E → ℝ}

/-- The variation measure of `-u` equals the variation measure of `u`. -/
@[simp]
theorem variationMeasure_neg : variationMeasure μ Ω (-u) = variationMeasure μ Ω u :=
  variationMeasure_congr ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩
    fun _ _ ↦ totalVariationOn_neg

/-- **Additivity of the absolutely continuous derivative density.** For `u` and `v` locally
integrable with locally finite variation on `Ω` and any `σ`-finite measure `ν` on `Ω`,
`acDerivativeDensity μ Ω (u + v) ν =ᵐ[ν] acDerivativeDensity μ Ω u ν + acDerivativeDensity μ Ω v ν`.
-/
theorem acDerivativeDensity_add (hu : LocallyIntegrableOn u Ω μ)
    (hufin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (hv : LocallyIntegrableOn v Ω μ)
    (hvfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U v ≠ ∞)
    (ν : Measure Ω) [SigmaFinite ν] :
    acDerivativeDensity μ Ω (u + v) ν =ᵐ[ν]
      acDerivativeDensity μ Ω u ν + acDerivativeDensity μ Ω v ν := by
  have := Ω.isOpen.locallyCompactSpace
  have huv_fin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (u + v) ≠ ∞ := fun K hK hKΩ ↦ by
    obtain ⟨U₁, hKU₁, hU₁⟩ := hufin K hK hKΩ
    obtain ⟨U₂, hKU₂, hU₂⟩ := hvfin K hK hKΩ
    refine ⟨U₁ ⊓ U₂ ⊓ Ω, subset_inter (subset_inter hKU₁ hKU₂) hKΩ, ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr
        ⟨ne_top_of_le_ne_top hU₁ (totalVariationOn_mono (inf_le_left.trans inf_le_left)),
         ne_top_of_le_ne_top hU₂ (totalVariationOn_mono (inf_le_left.trans inf_le_right))⟩)
      (totalVariationOn_add_le (hu.mono_set inf_le_right))⟩
  let ξ₁ := (variationMeasure μ Ω u).singularPart ν
  let ξ₂ := (variationMeasure μ Ω v).singularPart ν
  let ξ := ξ₁ + ξ₂
  have hξ₁_ac : ξ₁ ≪ ξ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hξ₂_ac : ξ₂ ≪ ξ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hτ₁ : LocallyIntegrable (polarDensity μ Ω u) ξ₁ :=
    locallyIntegrable_polarDensity.mono_measure (Measure.singularPart_le _ _)
  have hτ₂ : LocallyIntegrable (polarDensity μ Ω v) ξ₂ :=
    locallyIntegrable_polarDensity.mono_measure (Measure.singularPart_le _ _)
  let τ : Ω → E := fun x ↦
    (ξ₁.rnDeriv ξ x).toReal • polarDensity μ Ω u x + (ξ₂.rnDeriv ξ x).toReal • polarDensity μ Ω v x
  have hτ := (locallyIntegrable_toReal_rnDeriv_smul hξ₁_ac hτ₁).add
    (locallyIntegrable_toReal_rnDeriv_smul hξ₂_ac hτ₂)
  have hξ_sing : ξ ⟂ₘ ν :=
    (Measure.mutuallySingular_singularPart _ _).add_left (Measure.mutuallySingular_singularPart _ _)
  have hg := (locallyIntegrable_acDerivativeDensity hu hufin ν).add
    (locallyIntegrable_acDerivativeDensity hv hvfin ν)
  refine (ae_eq_acDerivativeDensity (hu.add hv) huv_fin ν hg hτ hξ_sing fun φ ↦ ?_).symm
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (by simpa using TestFunction.integrable_smul (divergenceCLM φ) hu)
      (by simpa using TestFunction.integrable_smul (divergenceCLM φ) hv),
    integral_divergenceCLM_mul_eq_neg_integral_inner_acDerivativeDensity_sub_singularPart
      hu hufin ν,
    integral_divergenceCLM_mul_eq_neg_integral_inner_acDerivativeDensity_sub_singularPart
      hv hvfin ν]
  have hac_add : ∫ x, ⟪φ x, acDerivativeDensity μ Ω u ν x + acDerivativeDensity μ Ω v ν x⟫ ∂ν =
      (∫ x, ⟪φ x, acDerivativeDensity μ Ω u ν x⟫ ∂ν) +
        ∫ x, ⟪φ x, acDerivativeDensity μ Ω v ν x⟫ ∂ν := by
    simp_rw [inner_add_right]
    exact integral_add
      (φ.integrable_inner_subtype (locallyIntegrable_acDerivativeDensity hu hufin ν))
      (φ.integrable_inner_subtype (locallyIntegrable_acDerivativeDensity hv hvfin ν))
  have hsing_add : ∫ x : Ω, ⟪φ x, τ x⟫ ∂ξ =
      (∫ x : Ω, ⟪φ x, polarDensity μ Ω u x⟫ ∂ξ₁) + ∫ x : Ω, ⟪φ x, polarDensity μ Ω v x⟫ ∂ξ₂ := by
    simp_rw [τ, inner_add_right]
    rw [integral_add
        (φ.integrable_inner_subtype (locallyIntegrable_toReal_rnDeriv_smul hξ₁_ac hτ₁))
        (φ.integrable_inner_subtype (locallyIntegrable_toReal_rnDeriv_smul hξ₂_ac hτ₂))]
    simp_rw [inner_smul_right]
    rw [integral_toReal_rnDeriv_mul hξ₁_ac, integral_toReal_rnDeriv_mul hξ₂_ac]
  rw [hac_add, hsing_add]; ring

variable [μ.IsAddHaarMeasure]

/-- Subtracting a constant leaves `TauCeti.totalVariationOn` unchanged against additive Haar `μ`. -/
@[simp]
theorem totalVariationOn_sub_const (c : ℝ) :
    totalVariationOn μ Ω (fun x ↦ u x - c) = totalVariationOn μ Ω u := by
  simpa only [sub_eq_add_neg] using totalVariationOn_add_const (μ := μ) (Ω := Ω) (u := u) (-c)

/-- Every constant function has zero variation measure against an additive Haar measure `μ`. -/
@[simp]
theorem variationMeasure_const (c : ℝ) : variationMeasure μ Ω (fun _ : E ↦ c) = 0 :=
  (eq_variationMeasure ((locallyIntegrable_const c).locallyIntegrableOn _)
    (fun _ _ hKΩ ↦ ⟨Ω, hKΩ, by simp⟩) fun _ _ ↦ by simp).symm

/-- Adding a constant leaves `TauCeti.variationMeasure` unchanged against an additive Haar `μ`. -/
@[simp]
theorem variationMeasure_add_const (c : ℝ) :
    variationMeasure μ Ω (fun x ↦ u x + c) = variationMeasure μ Ω u := by
  have hc : LocallyIntegrableOn (fun _ : E ↦ c) Ω μ :=
    (locallyIntegrable_const c).locallyIntegrableOn _
  refine variationMeasure_congr ⟨fun h ↦ ?_, fun h ↦ h.add hc⟩ fun _ _ ↦
    totalVariationOn_add_const c
  exact (locallyIntegrableOn_congr (ae_of_all _ fun x ↦ add_sub_cancel_right (u x) c)).mp (h.sub hc)

/-- Subtracting a constant leaves `TauCeti.variationMeasure` unchanged against additive Haar `μ`. -/
@[simp]
theorem variationMeasure_sub_const (c : ℝ) :
    variationMeasure μ Ω (fun x ↦ u x - c) = variationMeasure μ Ω u := by
  simpa only [sub_eq_add_neg] using variationMeasure_add_const (μ := μ) (Ω := Ω) (u := u) (-c)

/-- Negating `u` negates `TauCeti.polarDensity` `|Du|`-almost everywhere. -/
theorem polarDensity_neg :
    polarDensity μ Ω (-u) =ᵐ[variationMeasure μ Ω u] -polarDensity μ Ω u := by
  simpa only [zero_sub, Pi.neg_def] using polarDensity_const_sub (μ := μ) (Ω := Ω) (u := u) 0

/-- Adding a constant leaves `TauCeti.polarDensity` unchanged `|Du|`-almost everywhere. -/
theorem polarDensity_add_const (c : ℝ) :
    polarDensity μ Ω (fun x ↦ u x + c) =ᵐ[variationMeasure μ Ω u] polarDensity μ Ω u := by
  have h1 := polarDensity_const_sub (μ := μ) (Ω := Ω) (u := -u) c
  have hfun : (fun x ↦ c - (-u) x) = fun x ↦ u x + c := by ext x; simp [sub_neg_eq_add, add_comm]
  rw [hfun, variationMeasure_neg] at h1
  filter_upwards [h1, polarDensity_neg (μ := μ) (Ω := Ω) (u := u)] with x hx1 hx2
  simp [hx1, hx2]

/-- Subtracting a constant leaves `TauCeti.polarDensity` unchanged `|Du|`-almost everywhere. -/
theorem polarDensity_sub_const (c : ℝ) :
    polarDensity μ Ω (fun x ↦ u x - c) =ᵐ[variationMeasure μ Ω u] polarDensity μ Ω u := by
  simpa only [sub_eq_add_neg] using polarDensity_add_const (μ := μ) (Ω := Ω) (u := u) (-c)

/-- `TauCeti.acDerivativeDensity` of a constant function vanishes `ν`-almost everywhere. -/
theorem acDerivativeDensity_const (c : ℝ) (ν : Measure Ω) :
    acDerivativeDensity μ Ω (fun _ : E ↦ c) ν =ᵐ[ν] 0 := by
  filter_upwards [Measure.rnDeriv_zero ν] with x hx
  simp [acDerivativeDensity_def, variationMeasure_const, hx]

/-- Negating `u` negates `TauCeti.acDerivativeDensity` `ν`-almost everywhere. -/
theorem acDerivativeDensity_neg (ν : Measure Ω) :
    acDerivativeDensity μ Ω (-u) ν =ᵐ[ν] -acDerivativeDensity μ Ω u ν := by
  filter_upwards [Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ν)
    (ae_iff.mp (polarDensity_neg (μ := μ) (Ω := Ω) (u := u)))] with x hx
  rw [acDerivativeDensity_def, Pi.neg_apply, acDerivativeDensity_def, variationMeasure_neg]
  by_cases hzero : (variationMeasure μ Ω u).rnDeriv ν x = 0
  · simp [hzero]
  · rw [not_imp_comm.mp hx hzero, Pi.neg_apply, smul_neg]

/-- Adding a constant leaves `TauCeti.acDerivativeDensity` unchanged `ν`-almost everywhere. -/
theorem acDerivativeDensity_add_const (c : ℝ) (ν : Measure Ω) :
    acDerivativeDensity μ Ω (fun x ↦ u x + c) ν =ᵐ[ν] acDerivativeDensity μ Ω u ν := by
  filter_upwards [Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ν)
    (ae_iff.mp (polarDensity_add_const (μ := μ) (Ω := Ω) (u := u) c))] with x hx
  rw [acDerivativeDensity_def, acDerivativeDensity_def, variationMeasure_add_const]
  by_cases hzero : (variationMeasure μ Ω u).rnDeriv ν x = 0
  · simp [hzero]
  · rw [not_imp_comm.mp hx hzero]

/-- Subtracting a constant leaves `TauCeti.acDerivativeDensity` unchanged `ν`-almost everywhere. -/
theorem acDerivativeDensity_sub_const (c : ℝ) (ν : Measure Ω) :
    acDerivativeDensity μ Ω (fun x ↦ u x - c) ν =ᵐ[ν] acDerivativeDensity μ Ω u ν := by
  simpa only [sub_eq_add_neg] using acDerivativeDensity_add_const (μ := μ) (Ω := Ω) (u := u) (-c) ν

end ShiftsAndAdditivity

section TruncationVariationMeasure

private lemma fun_max_max {α : Type*} (f : α → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (fun x ↦ max (max (f x) t₁) t₂) = fun x ↦ max (f x) t₂ := by
  ext x; exact (max_assoc (f x) t₁ t₂).trans (by rw [max_eq_right ht])

private lemma fun_min_max {α : Type*} (f : α → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (fun x ↦ min (max (f x) t₁) t₂) = fun x ↦ max (min (f x) t₂) t₁ := by
  ext x; rcases le_total (f x) t₁ with hle | hge
  · rw [max_eq_right hle, min_eq_left ht, min_eq_left (hle.trans ht), max_eq_right hle]
  · rcases le_total (f x) t₂ with hle₂ | hge₂
    · rw [max_eq_left hge, min_eq_left hle₂, max_eq_left hge]
    · rw [max_eq_left (ht.trans hge₂), min_eq_right hge₂, max_eq_left ht]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u : E → ℝ}

private lemma exists_totalVariationOn_ne_top_of_le {f : E → ℝ}
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (hle : ∀ W : Opens E, W ≤ Ω → totalVariationOn μ W f ≤ totalVariationOn μ W u) :
    ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U f ≠ ∞ :=
  fun K hK hKΩ ↦
    let ⟨U, hKU, hU⟩ := hfin K hK hKΩ
    ⟨U ⊓ Ω, subset_inter hKU hKΩ, ne_top_of_le_ne_top
      (ne_top_of_le_ne_top hU (totalVariationOn_mono inf_le_left)) (hle _ inf_le_right)⟩

variable [μ.IsAddHaarMeasure]

private lemma locallyIntegrableOn_max_const (hu : LocallyIntegrableOn u Ω μ) (t : ℝ) :
    LocallyIntegrableOn (fun x ↦ max (u x) t) Ω μ := hu.sup (locallyIntegrableOn_const t)

private lemma locallyIntegrableOn_min_const (hu : LocallyIntegrableOn u Ω μ) (t : ℝ) :
    LocallyIntegrableOn (fun x ↦ min (u x) t) Ω μ := hu.inf (locallyIntegrableOn_const t)

variable [BorelSpace E]

/-- Truncating a BV function below at `t ≥ 0` and subtracting `t` preserves `TauCeti.MemBV` on
arbitrary open domains (including domains of infinite volume). -/
theorem MemBV.max_const_sub_const (hu : MemBV μ Ω u) {t : ℝ} (ht : 0 ≤ t) :
    MemBV μ Ω (fun x ↦ max (u x) t - t) :=
  hu.comp_lipschitz (g := fun y ↦ max y t - t) (C := 1)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_sub_right, id_eq] using (LipschitzWith.id.max_const t).dist_le_mul x y)
    (sub_eq_zero.mpr (max_eq_right ht))

/-- Truncating a BV function above at `t ≤ 0` and subtracting `t` preserves `TauCeti.MemBV` on
arbitrary open domains (including domains of infinite volume). -/
theorem MemBV.min_const_sub_const (hu : MemBV μ Ω u) {t : ℝ} (ht : t ≤ 0) :
    MemBV μ Ω (fun x ↦ min (u x) t - t) :=
  hu.comp_lipschitz (g := fun y ↦ min y t - t) (C := 1)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_sub_right, id_eq] using (LipschitzWith.id.min_const t).dist_le_mul x y)
    (sub_eq_zero.mpr (min_eq_right ht))

/-- On an open domain of finite measure `μ Ω ≠ ∞`, lower truncation preserves `TauCeti.MemBV`. -/
theorem MemBV.max_const (hu : MemBV μ Ω u) (hΩ : μ (Ω : Set E) ≠ ∞) (t : ℝ) :
    MemBV μ Ω (fun x ↦ max (u x) t) :=
  hu.sup (memBV_iff.mpr ⟨integrableOn_const hΩ, by simp⟩)

/-- On an open domain of finite measure `μ Ω ≠ ∞`, upper truncation preserves `TauCeti.MemBV`. -/
theorem MemBV.min_const (hu : MemBV μ Ω u) (hΩ : μ (Ω : Set E) ≠ ∞) (t : ℝ) :
    MemBV μ Ω (fun x ↦ min (u x) t) :=
  hu.inf (memBV_iff.mpr ⟨integrableOn_const hΩ, by simp⟩)

private lemma exists_totalVariationOn_max_const_ne_top (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (t : ℝ) : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ max (u x) t) ≠ ∞ :=
  exists_totalVariationOn_ne_top_of_le hfin fun _ hWΩ ↦
    le_add_self.trans_eq (totalVariationOn_min_const_add_max_const (hu.mono_set hWΩ) t)

private lemma exists_totalVariationOn_min_const_ne_top (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (t : ℝ) : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (fun x ↦ min (u x) t) ≠ ∞ :=
  exists_totalVariationOn_ne_top_of_le hfin fun _ hWΩ ↦
    le_self_add.trans_eq (totalVariationOn_min_const_add_max_const (hu.mono_set hWΩ) t)

variable (hu : LocallyIntegrableOn u Ω μ)
  (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)

include hu hfin

/-- **Coarea disintegration of lower-truncated variation measures.** Truncating `u` below at `t`
restricts the coarea measure superposition to `[t, ∞)` (equivalently `(t, ∞)`). -/
theorem variationMeasure_max_const_eq_restrict_bind (t : ℝ) :
    variationMeasure μ Ω (fun x ↦ max (u x) t) =
      (volume.restrict (Ici t)).bind fun ξ ↦ variationMeasure μ Ω ({x | ξ < u x}.indicator 1) := by
  have hmax := locallyIntegrableOn_max_const hu t
  rw [variationMeasure_eq_bind hmax (exists_totalVariationOn_max_const_ne_top hu hfin t)]
  ext s hs
  rw [Measure.bind_apply hs (measurable_variationMeasure_indicator_setOf_lt
      hmax.aestronglyMeasurable.aemeasurable).aemeasurable,
    Measure.bind_apply hs (measurable_variationMeasure_indicator_setOf_lt
      hu.aestronglyMeasurable.aemeasurable).aemeasurable.restrict,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun ξ ↦ ?_
  by_cases hξ : t ≤ ξ
  · rw [indicator_of_mem hξ, show {x | ξ < max (u x) t} = {x | ξ < u x} by
      ext x; simp [lt_max_iff, not_lt.mpr hξ]]
  · rw [indicator_of_notMem hξ, show {x | ξ < max (u x) t} = univ by
      ext x; simp [(lt_of_not_ge hξ).trans_le (le_max_right _ _)], indicator_univ]
    simp [Pi.one_def]

/-- **Coarea disintegration of upper-truncated variation measures.** Truncating `u` above at `t`
restricts the coarea measure superposition to `(-∞, t)`. -/
theorem variationMeasure_min_const_eq_restrict_bind (t : ℝ) :
    variationMeasure μ Ω (fun x ↦ min (u x) t) =
      (volume.restrict (Iio t)).bind fun ξ ↦ variationMeasure μ Ω ({x | ξ < u x}.indicator 1) := by
  have hmin := locallyIntegrableOn_min_const hu t
  rw [variationMeasure_eq_bind hmin (exists_totalVariationOn_min_const_ne_top hu hfin t)]
  ext s hs
  rw [Measure.bind_apply hs (measurable_variationMeasure_indicator_setOf_lt
      hmin.aestronglyMeasurable.aemeasurable).aemeasurable,
    Measure.bind_apply hs (measurable_variationMeasure_indicator_setOf_lt
      hu.aestronglyMeasurable.aemeasurable).aemeasurable.restrict,
    ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun ξ ↦ ?_
  by_cases hξ : ξ < t
  · rw [indicator_of_mem hξ, show {x | ξ < min (u x) t} = {x | ξ < u x} by
      ext x; simp [lt_min_iff, hξ]]
  · rw [indicator_of_notMem hξ, show {x | ξ < min (u x) t} = ∅ by ext x; simp [lt_min_iff, hξ],
      indicator_empty]
    simp

/-- **Coarea formula on Borel sets for lower truncations.** On every measurable `s ⊆ Ω`,
`|D max(u, t)|(s) = ∫_{ξ > t} |D 1_{u > ξ}|(s) dξ`. -/
theorem variationMeasure_max_const_apply_eq_lintegral (t : ℝ) {s : Set Ω} (hs : MeasurableSet s) :
    variationMeasure μ Ω (fun x ↦ max (u x) t) s =
      ∫⁻ ξ in Ioi t, variationMeasure μ Ω ({x | ξ < u x}.indicator 1) s := by
  rw [variationMeasure_max_const_eq_restrict_bind hu hfin t,
    Measure.bind_apply hs (measurable_variationMeasure_indicator_setOf_lt
      hu.aestronglyMeasurable.aemeasurable).aemeasurable.restrict, restrict_Ioi_eq_restrict_Ici]

/-- **Coarea formula on Borel sets for upper truncations.** On every measurable `s ⊆ Ω`,
`|D min(u, t)|(s) = ∫_{ξ < t} |D 1_{u > ξ}|(s) dξ`. -/
theorem variationMeasure_min_const_apply_eq_lintegral (t : ℝ) {s : Set Ω} (hs : MeasurableSet s) :
    variationMeasure μ Ω (fun x ↦ min (u x) t) s =
      ∫⁻ ξ in Iio t, variationMeasure μ Ω ({x | ξ < u x}.indicator 1) s := by
  rw [variationMeasure_min_const_eq_restrict_bind hu hfin t,
    Measure.bind_apply hs (measurable_variationMeasure_indicator_setOf_lt
      hu.aestronglyMeasurable.aemeasurable).aemeasurable.restrict]

/-- **Exact additivity of variation measures for scalar truncations.** At every level `t : ℝ`,
`|D max(u, t)| + |D min(u, t)| = |Du|` as measures on `Ω`. -/
theorem variationMeasure_max_const_add_min_const (t : ℝ) :
    variationMeasure μ Ω (fun x ↦ max (u x) t) + variationMeasure μ Ω (fun x ↦ min (u x) t) =
      variationMeasure μ Ω u := by
  ext s hs
  rw [add_apply, variationMeasure_max_const_apply_eq_lintegral hu hfin t hs,
    variationMeasure_min_const_apply_eq_lintegral hu hfin t hs, restrict_Ioi_eq_restrict_Ici,
    variationMeasure_apply_eq_lintegral hu hfin hs, add_comm, ← compl_Iio]
  exact lintegral_add_compl _ measurableSet_Iio

/-- **Band splitting of truncated variation measures.** Whenever `t₁ ≤ t₂`,
`|D max(min(u, t₂), t₁)| + |D max(u, t₂)| = |D max(u, t₁)|` as measures on `Ω`. -/
theorem variationMeasure_max_min_const_add_max_const {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    variationMeasure μ Ω (fun x ↦ max (min (u x) t₂) t₁) +
      variationMeasure μ Ω (fun x ↦ max (u x) t₂) =
        variationMeasure μ Ω (fun x ↦ max (u x) t₁) := by
  have h1 := variationMeasure_max_const_add_min_const (locallyIntegrableOn_max_const hu t₁)
    (exists_totalVariationOn_max_const_ne_top hu hfin t₁) t₂
  rwa [fun_max_max u ht, fun_min_max u ht, add_comm] at h1

/-- **Coarea formula on Borel sets for band truncations.** On every measurable `s ⊆ Ω` and for all
`t₁, t₂ : ℝ`, `|D max(min(u, t₂), t₁)|(s) = ∫_{t₁ < ξ ≤ t₂} |D 1_{u > ξ}|(s) dξ`. -/
theorem variationMeasure_max_min_const_apply_eq_lintegral (t₁ t₂ : ℝ) {s : Set Ω}
    (hs : MeasurableSet s) :
    variationMeasure μ Ω (fun x ↦ max (min (u x) t₂) t₁) s =
      ∫⁻ ξ in Ioc t₁ t₂, variationMeasure μ Ω ({x | ξ < u x}.indicator 1) s := by
  rcases lt_or_ge t₁ t₂ with ht | ht
  · rw [variationMeasure_max_const_apply_eq_lintegral (locallyIntegrableOn_min_const hu t₂)
        (exists_totalVariationOn_min_const_ne_top hu hfin t₂) t₁ hs,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ξ ↦ ?_
    by_cases hξ₁ : t₁ < ξ
    · by_cases hξ₂ : ξ < t₂
      · rw [indicator_of_mem (s := Ioi t₁) hξ₁, indicator_of_mem (s := Ioo t₁ t₂) ⟨hξ₁, hξ₂⟩,
          show {x | ξ < min (u x) t₂} = {x | ξ < u x} by ext x; simp [lt_min_iff, hξ₂]]
      · rw [indicator_of_mem (s := Ioi t₁) hξ₁,
          indicator_of_notMem (s := Ioo t₁ t₂) (fun h ↦ hξ₂ h.2),
          show {x | ξ < min (u x) t₂} = ∅ by ext x; simp [lt_min_iff, hξ₂], indicator_empty]
        simp
    · simp [hξ₁]
  · simp [show (fun x ↦ max (min (u x) t₂) t₁) = fun _ ↦ t₁ by
      ext x; exact max_eq_right ((min_le_right _ _).trans ht), Ioc_eq_empty_of_le ht]

/-- Lower truncation cannot increase the variation measure. -/
theorem variationMeasure_max_const_le (t : ℝ) :
    variationMeasure μ Ω (fun x ↦ max (u x) t) ≤ variationMeasure μ Ω u := by
  rw [← variationMeasure_max_const_add_min_const hu hfin t]
  exact Measure.le_add_right le_rfl

/-- Upper truncation cannot increase the variation measure. -/
theorem variationMeasure_min_const_le (t : ℝ) :
    variationMeasure μ Ω (fun x ↦ min (u x) t) ≤ variationMeasure μ Ω u := by
  rw [← variationMeasure_max_const_add_min_const hu hfin t]
  exact Measure.le_add_left le_rfl

/-- Band truncation `max (min (u ·) t₂) t₁` cannot increase the variation measure. -/
theorem variationMeasure_max_min_const_le (t₁ t₂ : ℝ) :
    variationMeasure μ Ω (fun x ↦ max (min (u x) t₂) t₁) ≤ variationMeasure μ Ω u :=
  (variationMeasure_max_const_le (locallyIntegrableOn_min_const hu t₂)
    (exists_totalVariationOn_min_const_ne_top hu hfin t₂) t₁).trans
    (variationMeasure_min_const_le hu hfin t₂)

/-- Lower-truncated variation measures are antitone in the threshold `t₁ ≤ t₂`. -/
theorem variationMeasure_max_const_antitone {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    variationMeasure μ Ω (fun x ↦ max (u x) t₂) ≤ variationMeasure μ Ω (fun x ↦ max (u x) t₁) := by
  rw [← variationMeasure_max_min_const_add_max_const hu hfin ht]
  exact Measure.le_add_left le_rfl

/-- Upper-truncated variation measures are monotone in the threshold `t₁ ≤ t₂`. -/
theorem variationMeasure_min_const_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    variationMeasure μ Ω (fun x ↦ min (u x) t₁) ≤ variationMeasure μ Ω (fun x ↦ min (u x) t₂) := by
  have h1 := variationMeasure_max_const_antitone (u := -u) hu.neg
    (fun K hK hKΩ ↦ by simpa only [totalVariationOn_neg] using hfin K hK hKΩ) (neg_le_neg ht)
  have hneg (t : ℝ) : (fun x ↦ max ((-u) x) (-t)) = -(fun x ↦ min (u x) t) := by
    ext x; simp [max_neg_neg]
  rwa [hneg t₁, hneg t₂, variationMeasure_neg, variationMeasure_neg] at h1

end TruncationVariationMeasure

section TruncationLebesgueDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u : E → ℝ}
  (hu : LocallyIntegrableOn u Ω μ)
  (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
  (ν : Measure Ω) [SigmaFinite ν]

include hu hfin

/-- **Exact additivity of singular parts under scalar truncation.** -/
theorem singularPart_variationMeasure_max_const_add_min_const (t : ℝ) :
    (variationMeasure μ Ω (fun x ↦ max (u x) t)).singularPart ν +
      (variationMeasure μ Ω (fun x ↦ min (u x) t)).singularPart ν =
        (variationMeasure μ Ω u).singularPart ν := by
  have := Ω.isOpen.locallyCompactSpace
  rw [← Measure.singularPart_add, variationMeasure_max_const_add_min_const hu hfin t]

/-- **Band splitting of singular parts (`t₁ ≤ t₂`).** -/
theorem singularPart_variationMeasure_max_min_const_add_max_const {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (variationMeasure μ Ω (fun x ↦ max (min (u x) t₂) t₁)).singularPart ν +
      (variationMeasure μ Ω (fun x ↦ max (u x) t₂)).singularPart ν =
        (variationMeasure μ Ω (fun x ↦ max (u x) t₁)).singularPart ν := by
  have := Ω.isOpen.locallyCompactSpace
  rw [← Measure.singularPart_add, variationMeasure_max_min_const_add_max_const hu hfin ht]

/-- Lower truncation cannot increase the singular part of the variation measure. -/
theorem singularPart_variationMeasure_max_const_le (t : ℝ) :
    (variationMeasure μ Ω (fun x ↦ max (u x) t)).singularPart ν ≤
      (variationMeasure μ Ω u).singularPart ν :=
  have := Ω.isOpen.locallyCompactSpace
  Measure.singularPart_mono ν (variationMeasure_max_const_le hu hfin t)

/-- Upper truncation cannot increase the singular part of the variation measure. -/
theorem singularPart_variationMeasure_min_const_le (t : ℝ) :
    (variationMeasure μ Ω (fun x ↦ min (u x) t)).singularPart ν ≤
      (variationMeasure μ Ω u).singularPart ν :=
  have := Ω.isOpen.locallyCompactSpace
  Measure.singularPart_mono ν (variationMeasure_min_const_le hu hfin t)

/-- Band truncation cannot increase the singular part of the variation measure. -/
theorem singularPart_variationMeasure_max_min_const_le (t₁ t₂ : ℝ) :
    (variationMeasure μ Ω (fun x ↦ max (min (u x) t₂) t₁)).singularPart ν ≤
      (variationMeasure μ Ω u).singularPart ν :=
  have := Ω.isOpen.locallyCompactSpace
  Measure.singularPart_mono ν (variationMeasure_max_min_const_le hu hfin t₁ t₂)

/-- Antitonicity of the singular part of `|D max(u, t)|` in the threshold `t₁ ≤ t₂`. -/
theorem singularPart_variationMeasure_max_const_antitone {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (variationMeasure μ Ω (fun x ↦ max (u x) t₂)).singularPart ν ≤
      (variationMeasure μ Ω (fun x ↦ max (u x) t₁)).singularPart ν :=
  have := Ω.isOpen.locallyCompactSpace
  Measure.singularPart_mono ν (variationMeasure_max_const_antitone hu hfin ht)

/-- Monotonicity of the singular part of `|D min(u, t)|` in the threshold `t₁ ≤ t₂`. -/
theorem singularPart_variationMeasure_min_const_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (variationMeasure μ Ω (fun x ↦ min (u x) t₁)).singularPart ν ≤
      (variationMeasure μ Ω (fun x ↦ min (u x) t₂)).singularPart ν :=
  have := Ω.isOpen.locallyCompactSpace
  Measure.singularPart_mono ν (variationMeasure_min_const_mono hu hfin ht)

/-- **Radon–Nikodym additivity under scalar truncation.** Relative to any `σ`-finite `ν` on `Ω`,
`d|D max(u, t)|/dν + d|D min(u, t)|/dν =ᵐ[ν] d|Du|/dν`. -/
theorem rnDeriv_variationMeasure_max_const_add_min_const (t : ℝ) :
    (variationMeasure μ Ω (fun x ↦ max (u x) t)).rnDeriv ν +
      (variationMeasure μ Ω (fun x ↦ min (u x) t)).rnDeriv ν =ᵐ[ν]
        (variationMeasure μ Ω u).rnDeriv ν := by
  have := Ω.isOpen.locallyCompactSpace
  rw [← variationMeasure_max_const_add_min_const hu hfin t]
  exact (Measure.rnDeriv_add' _ _ ν).symm

/-- **Vector-valued `acDerivativeDensity` additivity under scalar truncation.** -/
theorem acDerivativeDensity_max_const_add_min_const (t : ℝ) :
    acDerivativeDensity μ Ω (fun x ↦ max (u x) t) ν +
      acDerivativeDensity μ Ω (fun x ↦ min (u x) t) ν =ᵐ[ν] acDerivativeDensity μ Ω u ν := by
  have hsum : (fun x ↦ max (u x) t) + (fun x ↦ min (u x) t) = fun x ↦ u x + t := by
    ext x; exact max_add_min (u x) t
  have hadd := acDerivativeDensity_add (locallyIntegrableOn_max_const hu t)
    (exists_totalVariationOn_max_const_ne_top hu hfin t) (locallyIntegrableOn_min_const hu t)
    (exists_totalVariationOn_min_const_ne_top hu hfin t) ν
  rw [hsum] at hadd
  exact hadd.symm.trans (acDerivativeDensity_add_const t ν)

/-- **Vector-valued `acDerivativeDensity` band splitting (`t₁ ≤ t₂`).** -/
theorem acDerivativeDensity_max_min_const_add_max_const {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    acDerivativeDensity μ Ω (fun x ↦ max (min (u x) t₂) t₁) ν +
      acDerivativeDensity μ Ω (fun x ↦ max (u x) t₂) ν =ᵐ[ν]
        acDerivativeDensity μ Ω (fun x ↦ max (u x) t₁) ν := by
  have h1 := acDerivativeDensity_max_const_add_min_const (locallyIntegrableOn_max_const hu t₁)
    (exists_totalVariationOn_max_const_ne_top hu hfin t₁) ν t₂
  rwa [fun_max_max u ht, fun_min_max u ht, add_comm] at h1

end TruncationLebesgueDecomposition

section DensityOneReducedBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {S A : Set E} {x : E}

private lemma not_hasDensityAt_zero_of_mem_reducedBoundary_volume_dim_one (h1 : finrank ℝ E = 1)
    (hx : x ∈ reducedBoundary volume Ω S) : ¬ HasDensityAt volume S x 0 := by
  let S' := S ∩ Ω
  have hx' : x ∈ reducedBoundary volume Ω S' := by rwa [reducedBoundary_inter_opens]
  have hS' : NullMeasurableSet S' volume := nullMeasurableSet_inter_of_mem_reducedBoundary hx
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  have ht1 := tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one h1 hx'
  have hev_half : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      variationMeasure volume Ω (S'.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x ρ) :=
    ht1.eventually (Ici_mem_nhds (by norm_cast; norm_num))
  have hev_est := eventually_variationMeasure_closedBall_le_mul_enorm_setIntegral hx' one_lt_two
  obtain ⟨r₁, hr₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hev_half.and (hev_est.and (Ioo_mem_nhdsGT hr₀)))
  let m : ℝ → ℝ := fun ρ ↦ (volume : Measure E).real (S' ∩ ball x ρ)
  have hm_mono : Monotone m := monotone_measureReal_inter_ball volume S' x
  have hae_deriv : ∀ᵐ ρ, ρ ∈ Ioo 0 r₁ → m ρ ^ (1 - (1 : ℝ)) ≤ 4 * deriv m ρ := by
    filter_upwards [ae_enorm_setIntegral_polarDensity_closedBall_le (Ω := Ω) hS' x] with ρ hderiv hρ
    obtain ⟨hge, hle, hρ₀⟩ := hsub₁ hρ
    have hcbΩ : closedBall x ρ ⊆ Ω := (closedBall_subset_closedBall hρ₀.2.le).trans hr₀Ω
    have h2 := hge.trans (hle.trans (mul_le_mul_right (hderiv hcbΩ) _))
    have hsplit : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0) * ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      norm_cast; norm_num
    have h4 : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (deriv m ρ) :=
      (ENNReal.mul_le_mul_iff_right (by norm_cast) ENNReal.coe_ne_top).mp (hsplit ▸ h2)
    have h4r : (4⁻¹ : ℝ) ≤ deriv m ρ := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hm_mono.deriv_nonneg] at h4
      exact_mod_cast h4
    rw [sub_self, Real.rpow_zero]
    linarith
  have hev_vol : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (r ^ finrank ℝ E) ≤ 4 * volume (S ∩ ball x r) := by
    filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
    have hode := mul_le_mul_rpow_of_rpow_one_sub_le_mul_deriv hr.1.le (hm_mono.monotoneOn _)
      measureReal_nonneg (fun ρ hρ ↦ ENNReal.toReal_pos (measure_inter_ball_pos hx' hρ.1).ne'
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)))
      (by positivity) (hae_deriv.mono fun ρ hρ hρr ↦ hρ ⟨hρr.1, hρr.2.trans hr.2⟩)
    rw [one_mul, Real.rpow_one] at hode
    have hfin_ball : volume (S' ∩ ball x r) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hbΩ : ball x r ⊆ Ω :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (hsub₁ hr).2.2.2.le)).trans hr₀Ω
    have hSS' : S' ∩ ball x r = S ∩ ball x r :=
      inter_assoc S Ω _ |>.trans (congrArg (S ∩ ·) (inter_eq_right.mpr hbΩ))
    rw [h1, pow_one, ← hSS', ← ofReal_measureReal hfin_ball,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hode
  exact not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball
    (by norm_num) hev_vol

/-- At every point of `TauCeti.reducedBoundary μ Ω S` (in *any* finite dimension `dim E ≥ 0`), `S`
cannot have `μ`-density `0`. -/
theorem not_hasDensityAt_zero_of_mem_reducedBoundary (hx : x ∈ reducedBoundary μ Ω S) :
    ¬ HasDensityAt μ S x 0 := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos
  · rw [reducedBoundary_eq_empty_of_finrank_eq_zero h0] at hx
    exact False.elim hx
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · rw [reducedBoundary_eq_volume] at hx
    intro h0
    have hμ := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E)
    set c : ℝ≥0 := Measure.addHaarScalarFactor μ (volume : Measure E)
    have hc0 : (c : ℝ≥0∞) ≠ 0 := fun hc ↦
      (measure_ball_pos μ (0 : E) one_pos).ne' (by simp [hμ, ENNReal.smul_def, hc])
    refine not_hasDensityAt_zero_of_mem_reducedBoundary_volume_dim_one h1.symm hx ?_
    rw [hasDensityAt_iff] at h0 ⊢
    refine h0.congr' ?_
    filter_upwards with r
    rw [hμ]
    simp only [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_div_mul_left _ _ hc0 ENNReal.coe_ne_top
  · exact fun h0 ↦
      (mem_essentialBoundary.mp (reducedBoundary_subset_essentialBoundary hn2 hx)).2
        (mem_essentialExterior.mpr h0)

/-- **Reduced-boundary exclusion at density-one points.** If `S` is disjoint from `A ∩ Ω` and `A`
has `μ`-density `1` at `x` (`HasDensityAt μ A x 1`), then `x ∉ reducedBoundary μ Ω S`. No
measurability assumption on `A` or `S` is needed. -/
theorem notMem_reducedBoundary_of_hasDensityAt_one_of_disjoint
    (hdisj : Disjoint S (A ∩ Ω)) (hdens : HasDensityAt μ A x 1) :
    x ∉ reducedBoundary μ Ω S := by
  intro hx
  have hS' : NullMeasurableSet (S ∩ Ω) μ := nullMeasurableSet_inter_of_mem_reducedBoundary hx
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  have hsub : ∀ r ∈ Ioo 0 r₀, A ∩ closedBall x r ⊆ (S ∩ Ω)ᶜ ∩ closedBall x r := by
    intro r hr y ⟨hyA, hyB⟩
    exact ⟨fun ⟨hyS, _⟩ ↦ disjoint_left.mp hdisj hyS
      ⟨hyA, hr₀Ω (closedBall_subset_closedBall hr.2.le hyB)⟩, hyB⟩
  have h1c : HasDensityAt μ (S ∩ Ω)ᶜ x 1 := by
    rw [hasDensityAt_iff] at hdens ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdens tendsto_const_nhds ?_
      (.of_forall fun r ↦ measure_inter_div_le_one _ (closedBall x r))
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact ENNReal.div_le_div_right (measure_mono (hsub r hr)) _
  have h0S' : HasDensityAt μ (S ∩ Ω) x 0 := by
    simpa using h1c.compl hS'.compl (Metric.eventually_measure_closedBall_ne_zero_ne_top μ x)
  have hx' : x ∈ reducedBoundary μ Ω (S ∩ Ω) := by rwa [reducedBoundary_inter_opens]
  exact not_hasDensityAt_zero_of_mem_reducedBoundary hx' h0S'

/-- At every point of `TauCeti.reducedBoundary μ Ω S` (in *any* finite dimension `dim E ≥ 0`), `S`
cannot have `μ`-density `1`. -/
theorem not_hasDensityAt_one_of_mem_reducedBoundary (hx : x ∈ reducedBoundary μ Ω S) :
    ¬ HasDensityAt μ S x 1 := fun h1 ↦
  notMem_reducedBoundary_of_hasDensityAt_one_of_disjoint disjoint_compl_left h1
    (by rwa [reducedBoundary_compl, reducedBoundary_inter_opens])

/-- **Dimension-free inclusion of the reduced boundary in the essential boundary.** In *every*
finite dimension `dim E ≥ 0` (removing the `2 ≤ finrank ℝ E` hypothesis of
`TauCeti.reducedBoundary_subset_essentialBoundary`), every `x ∈ reducedBoundary μ Ω S` belongs to
`essentialBoundary μ S`. -/
theorem mem_essentialBoundary_of_mem_reducedBoundary (hx : x ∈ reducedBoundary μ Ω S) :
    x ∈ essentialBoundary μ S :=
  mem_essentialBoundary.mpr ⟨by simpa using not_hasDensityAt_one_of_mem_reducedBoundary hx,
    by simpa using not_hasDensityAt_zero_of_mem_reducedBoundary hx⟩

/-- If `S` and `A` are disjoint subsets of `E`, then `essentialInterior μ A` is disjoint from
`reducedBoundary μ Ω S`. -/
theorem disjoint_essentialInterior_reducedBoundary (hdisj : Disjoint S A) :
    Disjoint (essentialInterior μ A) (reducedBoundary μ Ω S) :=
  disjoint_left.mpr fun _ hxA ↦ notMem_reducedBoundary_of_hasDensityAt_one_of_disjoint
    (hdisj.mono_right inter_subset_left) (mem_essentialInterior.mp hxA)

end DensityOneReducedBoundary

section StampacchiaAndACTruncation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E} {u : E → ℝ}

private lemma comp_subtype_coe_ae_eq {v : E → ℝ} (h : u =ᵐ[μ.restrict Ω] v) :
    (fun x : Ω ↦ u x) =ᵐ[μ.comap Subtype.val] fun x : Ω ↦ v x := by
  have hsub : {x : Ω | ¬ u x = v x} ⊆ Subtype.val ⁻¹' ({y : E | u y ≠ v y} ∩ Ω) :=
    fun x hx ↦ ⟨hx, x.property⟩
  refine ae_iff.mpr (le_antisymm (((measure_mono hsub).trans
    (Measure.comap_preimage_le measurable_subtypeVal μ _)).trans_eq ?_) bot_le)
  rw [← Measure.restrict_apply' Ω.isOpen.measurableSet]
  exact ae_iff.mp h

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma aemeasurable_comp_subtype_coe (hu : LocallyIntegrableOn u Ω μ) :
    AEMeasurable (fun x : Ω ↦ u x) (μ.comap Subtype.val) :=
  let hum := hu.aestronglyMeasurable.aemeasurable
  ⟨fun x ↦ hum.mk u x, hum.measurable_mk.comp measurable_subtypeVal,
    comp_subtype_coe_ae_eq hum.ae_eq_mk⟩

private lemma setLIntegral_enorm_of_ae_indicator {f : E → ℝ} {p s : Set Ω}
    (hp : NullMeasurableSet p ((μ.comap Subtype.val).restrict s))
    (hae : acDerivativeDensity μ Ω f (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
      p.indicator (acDerivativeDensity μ Ω u (μ.comap Subtype.val))) :
    ∫⁻ x in s, ‖acDerivativeDensity μ Ω f (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val =
      ∫⁻ x in s ∩ p, ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val := by
  rw [lintegral_congr_ae ((ae_restrict_of_ae hae).mono fun x hx ↦ by
      rw [hx, eNorm_indicator_eq_indicator_eNorm]),
    setLIntegral_indicator₀ _ hp, inter_comm]

variable [μ.IsAddHaarMeasure]

section LocBV

variable (hu : LocallyIntegrableOn u Ω μ)
  (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)

include hu hfin

/-- **Sublevel vanishing of lower-truncated `acDerivativeDensity`.** Almost everywhere on `Ω` with
respect to `μ.comap Subtype.val`, `u x ≤ t` implies
`acDerivativeDensity μ Ω (max u t) (μ.comap Subtype.val) x = 0`. -/
theorem ae_acDerivativeDensity_max_const_eq_zero_of_le (t : ℝ) :
    ∀ᵐ x : Ω ∂μ.comap Subtype.val, u x ≤ t →
      acDerivativeDensity μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) x = 0 := by
  have := Ω.isOpen.locallyCompactSpace
  let ν₀ : Measure Ω := μ.comap Subtype.val
  let hum := hu.aestronglyMeasurable.aemeasurable
  let v : E → ℝ := hum.mk u
  have huv : u =ᵐ[μ.restrict Ω] v := hum.ae_eq_mk
  have hv : LocallyIntegrableOn v Ω μ := hu.congr huv
  have hvfin := exists_totalVariationOn_ne_top_of_le hfin fun _ hWΩ ↦
    (totalVariationOn_congr_ae (ae_restrict_of_ae_restrict_of_subset hWΩ huv)).symm.le
  let A : Set E := {y ∈ (Ω : Set E) | v y ≤ t}
  have hAm : MeasurableSet A :=
    Ω.isOpen.measurableSet.inter (measurableSet_le hum.measurable_mk measurable_const)
  let B : Set E := A \ toMeasurable μ (A \ essentialInterior μ A)
  have hBm : MeasurableSet B := hAm.diff (measurableSet_toMeasurable μ _)
  have hB_sub : B ⊆ essentialInterior μ A := fun y ⟨hyA, hyN⟩ ↦
    of_not_not fun hyE ↦ hyN (subset_toMeasurable μ _ ⟨hyA, hyE⟩)
  have hae_AB : ∀ᵐ x : Ω ∂ν₀, (x : E) ∉ A \ B := by
    rw [ae_iff]; push Not
    refine le_antisymm ((Measure.comap_preimage_le measurable_subtypeVal μ (A \ B)).trans ?_)
      bot_le
    refine (measure_mono (s := A \ B) fun y ⟨hyA, hyB⟩ ↦
      of_not_not fun hyN ↦ hyB ⟨hyA, hyN⟩).trans_eq ?_
    exact (measure_toMeasurable _).trans
      (ae_eq_set.mp (essentialInterior_ae_eq hAm.nullMeasurableSet)).2
  have hvarB : variationMeasure μ Ω (fun y ↦ max (v y) t) (((↑) : Ω → E) ⁻¹' B) = 0 := by
    rw [variationMeasure_max_const_apply_eq_lintegral hv hvfin t (measurable_subtypeVal hBm)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : t < ξ)
    have hdisj : Disjoint {y : E | ξ < v y} A :=
      disjoint_left.mpr fun y hyξ ⟨_, hyt⟩ ↦ not_lt_of_ge hyt (hξ.trans hyξ)
    exact measure_mono_null (fun z hz ↦ disjoint_left.mp
      (disjoint_essentialInterior_reducedBoundary hdisj) (hB_sub hz))
      (ae_iff.mp ae_mem_reducedBoundary)
  have hacB : ∀ᵐ x : Ω ∂ν₀, (x : E) ∈ B →
      acDerivativeDensity μ Ω (fun y ↦ max (v y) t) ν₀ x = 0 := by
    have hsplit := lintegral_enorm_acDerivativeDensity_add_singularPart
      (locallyIntegrableOn_max_const hv t) (exists_totalVariationOn_max_const_ne_top hv hvfin t)
      ν₀ (((↑) : Ω → E) ⁻¹' B)
    have hae : ∀ᵐ x : Ω ∂ν₀.restrict (((↑) : Ω → E) ⁻¹' B),
        ‖acDerivativeDensity μ Ω (fun y ↦ max (v y) t) ν₀ x‖ₑ = 0 :=
      (lintegral_eq_zero_iff (measurable_acDerivativeDensity ν₀).eNorm).mp
        (nonpos_iff_eq_zero.mp (le_self_add.trans_eq (hsplit.trans hvarB)))
    rw [ae_restrict_iff' (measurable_subtypeVal hBm)] at hae
    filter_upwards [hae] with x hx hxB using eNorm_eq_zero.mp (hx hxB)
  filter_upwards [acDerivativeDensity_congr_ae (ν := ν₀) (huv.sup EventuallyEq.rfl), hacB,
    hae_AB, comp_subtype_coe_ae_eq huv] with x hcongr hxB hxAB hxuv hle
  exact hcongr.trans (hxB (of_not_not fun hxBn ↦ hxAB ⟨⟨x.property, hxuv ▸ hle⟩, hxBn⟩))

/-- **Superlevel vanishing of upper-truncated `acDerivativeDensity`.** Almost everywhere on `Ω`
with respect to `μ.comap Subtype.val`, `t ≤ u x` implies
`acDerivativeDensity μ Ω (min u t) (μ.comap Subtype.val) x = 0`. -/
theorem ae_acDerivativeDensity_min_const_eq_zero_of_ge (t : ℝ) :
    ∀ᵐ x : Ω ∂μ.comap Subtype.val, t ≤ u x →
      acDerivativeDensity μ Ω (fun y ↦ min (u y) t) (μ.comap Subtype.val) x = 0 := by
  rw [show (fun y ↦ min (u y) t) = -fun y ↦ max ((-u) y) (-t) by ext y; simp [max_neg_neg]]
  filter_upwards [acDerivativeDensity_neg (μ := μ) (Ω := Ω) (u := fun y ↦ max ((-u) y) (-t))
      (μ.comap Subtype.val),
    ae_acDerivativeDensity_max_const_eq_zero_of_le (u := -u) hu.neg
      (fun K hK hKΩ ↦ by simpa only [totalVariationOn_neg] using hfin K hK hKΩ) (-t)]
    with x hxneg hxmax hle
  rw [hxneg, Pi.neg_apply, hxmax (neg_le_neg hle), neg_zero]

/-- **Stampacchia's level-set vanishing theorem for BV functions.** For every level `t : ℝ`,
`acDerivativeDensity μ Ω u (μ.comap Subtype.val) x = 0` at `μ.comap Subtype.val`-almost every
`x : Ω` where `u x = t`. -/
theorem ae_acDerivativeDensity_eq_zero_of_eq (t : ℝ) :
    ∀ᵐ x : Ω ∂μ.comap Subtype.val,
      u x = t → acDerivativeDensity μ Ω u (μ.comap Subtype.val) x = 0 := by
  have := Ω.isOpen.locallyCompactSpace
  filter_upwards [acDerivativeDensity_max_const_add_min_const hu hfin (μ.comap Subtype.val) t,
    ae_acDerivativeDensity_max_const_eq_zero_of_le hu hfin t,
    ae_acDerivativeDensity_min_const_eq_zero_of_ge hu hfin t] with x hsum hmax hmin hxt
  rw [← hsum, Pi.add_apply, hmax hxt.le, hmin hxt.ge, add_zero]

/-- **Stampacchia's theorem in restricted-measure form.** -/
theorem ae_acDerivativeDensity_eq_zero_on_levelSet (t : ℝ) :
    ∀ᵐ x : Ω ∂(μ.comap Subtype.val).restrict {x : Ω | u x = t},
      acDerivativeDensity μ Ω u (μ.comap Subtype.val) x = 0 :=
  (ae_restrict_iff'₀ ((aemeasurable_comp_subtype_coe hu).nullMeasurableSet_preimage
    (measurableSet_singleton t))).mpr (ae_acDerivativeDensity_eq_zero_of_eq hu hfin t)

/-- **Exact vector AC truncation formula for `max (u ·) t`.** -/
theorem acDerivativeDensity_max_const_ae (t : ℝ) :
    acDerivativeDensity μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
      {x : Ω | t < u x}.indicator (acDerivativeDensity μ Ω u (μ.comap Subtype.val)) := by
  have := Ω.isOpen.locallyCompactSpace
  filter_upwards [acDerivativeDensity_max_const_add_min_const hu hfin (μ.comap Subtype.val) t,
    ae_acDerivativeDensity_max_const_eq_zero_of_le hu hfin t,
    ae_acDerivativeDensity_min_const_eq_zero_of_ge hu hfin t] with x hsum hmax hmin
  by_cases hlt : t < u x
  · rw [indicator_of_mem hlt, ← hsum, Pi.add_apply, hmin hlt.le, add_zero]
  · rw [indicator_of_notMem hlt, hmax (le_of_not_gt hlt)]

/-- **Exact vector AC truncation formula for `min (u ·) t`.** -/
theorem acDerivativeDensity_min_const_ae (t : ℝ) :
    acDerivativeDensity μ Ω (fun y ↦ min (u y) t) (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
      {x : Ω | u x < t}.indicator (acDerivativeDensity μ Ω u (μ.comap Subtype.val)) := by
  have := Ω.isOpen.locallyCompactSpace
  filter_upwards [acDerivativeDensity_max_const_add_min_const hu hfin (μ.comap Subtype.val) t,
    ae_acDerivativeDensity_max_const_eq_zero_of_le hu hfin t,
    ae_acDerivativeDensity_min_const_eq_zero_of_ge hu hfin t] with x hsum hmax hmin
  by_cases hlt : u x < t
  · rw [indicator_of_mem hlt, ← hsum, Pi.add_apply, hmax hlt.le, zero_add]
  · rw [indicator_of_notMem hlt, hmin (le_of_not_gt hlt)]

/-- **Exact vector AC band-truncation formula.** For all `t₁, t₂ : ℝ`,
`acDerivativeDensity μ Ω (max (min u t₂) t₁) (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
  {t₁ < u ≤ t₂}.indicator (acDerivativeDensity u)`. -/
theorem acDerivativeDensity_max_min_const_ae (t₁ t₂ : ℝ) :
    acDerivativeDensity μ Ω (fun y ↦ max (min (u y) t₂) t₁)
        (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
      {x : Ω | t₁ < u x ∧ u x ≤ t₂}.indicator
        (acDerivativeDensity μ Ω u (μ.comap Subtype.val)) := by
  filter_upwards [acDerivativeDensity_max_const_ae (locallyIntegrableOn_min_const hu t₂)
      (exists_totalVariationOn_min_const_ne_top hu hfin t₂) t₁,
    acDerivativeDensity_min_const_ae hu hfin t₂,
    ae_acDerivativeDensity_eq_zero_of_eq hu hfin t₂] with x h1 h2 heq2
  rw [h1]
  by_cases hm : t₁ < min (u x) t₂
  · obtain ⟨hu1, ht12⟩ := lt_min_iff.mp hm
    rw [indicator_of_mem hm, h2]
    rcases lt_trichotomy (u x) t₂ with hlt | heq | hgt
    · simp [hu1, hlt, hlt.le]
    · simp [ht12, heq, heq2 heq]
    · simp [hu1, not_lt_of_gt hgt, not_le_of_gt hgt]
  · have hnot : x ∉ {y : Ω | t₁ < u y ∧ u y ≤ t₂} := fun ⟨h1', h2'⟩ ↦
      hm (lt_min h1' (h1'.trans_le h2'))
    rw [indicator_of_notMem hm, indicator_of_notMem hnot]

/-- **Scalar Radon–Nikodym truncation formula for `max (u ·) t`.** -/
theorem rnDeriv_variationMeasure_max_const_ae (t : ℝ) :
    (variationMeasure μ Ω (fun y ↦ max (u y) t)).rnDeriv
        (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
      {x : Ω | t < u x}.indicator fun x ↦ ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ := by
  filter_upwards [(ae_enorm_acDerivativeDensity_eq_rnDeriv (locallyIntegrableOn_max_const hu t)
      (exists_totalVariationOn_max_const_ne_top hu hfin t) (μ.comap Subtype.val)).symm,
    acDerivativeDensity_max_const_ae hu hfin t] with x hrn hac
  rw [hrn, hac, eNorm_indicator_eq_indicator_eNorm]

/-- **Scalar Radon–Nikodym truncation formula for `min (u ·) t`.** -/
theorem rnDeriv_variationMeasure_min_const_ae (t : ℝ) :
    (variationMeasure μ Ω (fun y ↦ min (u y) t)).rnDeriv
        (μ.comap Subtype.val) =ᵐ[μ.comap Subtype.val]
      {x : Ω | u x < t}.indicator fun x ↦ ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ := by
  filter_upwards [(ae_enorm_acDerivativeDensity_eq_rnDeriv (locallyIntegrableOn_min_const hu t)
      (exists_totalVariationOn_min_const_ne_top hu hfin t) (μ.comap Subtype.val)).symm,
    acDerivativeDensity_min_const_ae hu hfin t] with x hrn hac
  rw [hrn, hac, eNorm_indicator_eq_indicator_eNorm]

/-- **Set-integral truncation formula for `‖acDerivativeDensity‖ₑ`.** -/
theorem setLIntegral_enorm_acDerivativeDensity_max_const (t : ℝ) (s : Set Ω) :
    ∫⁻ x in s,
        ‖acDerivativeDensity μ Ω (fun y ↦ max (u y) t) (μ.comap Subtype.val) x‖ₑ
          ∂μ.comap Subtype.val =
      ∫⁻ x in s ∩ {x : Ω | t < u x},
        ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val :=
  setLIntegral_enorm_of_ae_indicator
    (nullMeasurableSet_lt aemeasurable_const (aemeasurable_comp_subtype_coe hu).restrict)
    (acDerivativeDensity_max_const_ae hu hfin t)

/-- **Set-integral band formula for `‖acDerivativeDensity‖ₑ`.** -/
theorem setLIntegral_enorm_acDerivativeDensity_max_min_const (t₁ t₂ : ℝ) (s : Set Ω) :
    ∫⁻ x in s,
        ‖acDerivativeDensity μ Ω (fun y ↦ max (min (u y) t₂) t₁) (μ.comap Subtype.val) x‖ₑ
          ∂μ.comap Subtype.val =
      ∫⁻ x in s ∩ {x : Ω | t₁ < u x ∧ u x ≤ t₂},
        ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val :=
  setLIntegral_enorm_of_ae_indicator
    ((nullMeasurableSet_lt aemeasurable_const (aemeasurable_comp_subtype_coe hu).restrict).inter
      (nullMeasurableSet_le (aemeasurable_comp_subtype_coe hu).restrict aemeasurable_const))
    (acDerivativeDensity_max_min_const_ae hu hfin t₁ t₂)

/-- **Exact Lebesgue decomposition of `|D max(u, t)|` on arbitrary subsets `s ⊆ Ω`.** -/
theorem variationMeasure_max_const_apply_eq_setLIntegral_add_singularPart (t : ℝ) (s : Set Ω) :
    variationMeasure μ Ω (fun y ↦ max (u y) t) s =
      (∫⁻ x in s ∩ {x : Ω | t < u x},
          ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val) +
        (variationMeasure μ Ω (fun y ↦ max (u y) t)).singularPart (μ.comap Subtype.val) s := by
  have := Ω.isOpen.locallyCompactSpace
  rw [← lintegral_enorm_acDerivativeDensity_add_singularPart (locallyIntegrableOn_max_const hu t)
    (exists_totalVariationOn_max_const_ne_top hu hfin t) (μ.comap Subtype.val) s,
    setLIntegral_enorm_acDerivativeDensity_max_const hu hfin t s]

/-- **Global total-variation decomposition for `max (u ·) t` on `Ω`.** -/
theorem totalVariationOn_max_const_eq_setLIntegral_add_singularPart (t : ℝ) :
    totalVariationOn μ Ω (fun y ↦ max (u y) t) =
      (∫⁻ x in {x : Ω | t < u x},
          ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val) +
        (variationMeasure μ Ω (fun y ↦ max (u y) t)).singularPart (μ.comap Subtype.val) univ := by
  rw [← variationMeasure_univ (locallyIntegrableOn_max_const hu t)
    (exists_totalVariationOn_max_const_ne_top hu hfin t),
    variationMeasure_max_const_apply_eq_setLIntegral_add_singularPart hu hfin t univ, univ_inter]

/-- **Exact AC and singular band identity (`t₁ ≤ t₂`, unconditional additive form).** -/
theorem setLIntegral_band_add_singularPart_add_variationMeasure_eq {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (s : Set Ω) :
    (∫⁻ x in s ∩ {x : Ω | t₁ < u x ∧ u x ≤ t₂},
        ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val) +
      (variationMeasure μ Ω (fun y ↦ max (min (u y) t₂) t₁)).singularPart (μ.comap Subtype.val) s +
      variationMeasure μ Ω (fun y ↦ max (u y) t₂) s =
        variationMeasure μ Ω (fun y ↦ max (u y) t₁) s := by
  have := Ω.isOpen.locallyCompactSpace
  rw [← setLIntegral_enorm_acDerivativeDensity_max_min_const hu hfin t₁ t₂ s,
    lintegral_enorm_acDerivativeDensity_add_singularPart
      (locallyIntegrableOn_max_const (locallyIntegrableOn_min_const hu t₂) t₁)
      (exists_totalVariationOn_max_const_ne_top (locallyIntegrableOn_min_const hu t₂)
        (exists_totalVariationOn_min_const_ne_top hu hfin t₂) t₁) (μ.comap Subtype.val) s]
  exact congrArg (fun m : Measure Ω ↦ m s) (variationMeasure_max_min_const_add_max_const hu hfin ht)

/-- **Exact AC and singular band identity (`t₁ ≤ t₂`, subtractive form).** Whenever
`variationMeasure μ Ω (max u t₂) s ≠ ∞`, the variation drop `|D max(u, t₁)|(s) - |D max(u, t₂)|(s)`
equals the AC integral over `s ∩ {t₁ < u ≤ t₂}` plus the singular drop. -/
theorem setLIntegral_band_enorm_acDerivativeDensity_eq_sub {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {s : Set Ω}
    (hsfin : variationMeasure μ Ω (fun y ↦ max (u y) t₂) s ≠ ∞) :
    (∫⁻ x in s ∩ {x : Ω | t₁ < u x ∧ u x ≤ t₂},
        ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val) +
      ((variationMeasure μ Ω (fun y ↦ max (u y) t₁)).singularPart (μ.comap Subtype.val) s -
        (variationMeasure μ Ω (fun y ↦ max (u y) t₂)).singularPart (μ.comap Subtype.val) s) =
      variationMeasure μ Ω (fun y ↦ max (u y) t₁) s -
        variationMeasure μ Ω (fun y ↦ max (u y) t₂) s := by
  have := Ω.isOpen.locallyCompactSpace
  let ν₀ : Measure Ω := μ.comap Subtype.val
  have hsing := congrArg (fun m : Measure Ω ↦ m s)
    (singularPart_variationMeasure_max_min_const_add_max_const hu hfin ν₀ ht)
  rw [← ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hsfin (Measure.singularPart_le _ _ s)) hsing]
  exact ENNReal.eq_sub_of_add_eq hsfin
    (setLIntegral_band_add_singularPart_add_variationMeasure_eq hu hfin ht s)

/-- **AC band inequality (`t₁ ≤ t₂`).** Whenever `variationMeasure μ Ω (max u t₂) s ≠ ∞`, the AC
energy in the level band `{t₁ < u ≤ t₂}` on `s` is bounded by the truncated variation drop. -/
theorem setLIntegral_band_enorm_acDerivativeDensity_le_sub {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {s : Set Ω}
    (hsfin : variationMeasure μ Ω (fun y ↦ max (u y) t₂) s ≠ ∞) :
    ∫⁻ x in s ∩ {x : Ω | t₁ < u x ∧ u x ≤ t₂},
        ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val ≤
      variationMeasure μ Ω (fun y ↦ max (u y) t₁) s -
        variationMeasure μ Ω (fun y ↦ max (u y) t₂) s :=
  le_self_add.trans_eq (setLIntegral_band_enorm_acDerivativeDensity_eq_sub hu hfin ht hsfin)

end LocBV

/-- **Global AC band inequality for `u ∈ BV(Ω, μ)`.** -/
theorem MemBV.setLIntegral_band_enorm_acDerivativeDensity_le_totalVariationOn_sub
    (hu : MemBV μ Ω u) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ∫⁻ x in {x : Ω | t₁ < u x ∧ u x ≤ t₂},
        ‖acDerivativeDensity μ Ω u (μ.comap Subtype.val) x‖ₑ ∂μ.comap Subtype.val ≤
      totalVariationOn μ Ω (fun y ↦ max (u y) t₁) -
        totalVariationOn μ Ω (fun y ↦ max (u y) t₂) := by
  have hloc := hu.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hu.totalVariationOn_lt_top.ne⟩
  have ht₂_fin : variationMeasure μ Ω (fun y ↦ max (u y) t₂) univ ≠ ∞ :=
    ne_top_of_le_ne_top ((variationMeasure_univ hloc hfin).trans_lt hu.totalVariationOn_lt_top).ne
      (variationMeasure_max_const_le hloc hfin t₂ univ)
  simpa only [univ_inter, variationMeasure_univ (locallyIntegrableOn_max_const hloc _)
    (exists_totalVariationOn_max_const_ne_top hloc hfin _)] using
    setLIntegral_band_enorm_acDerivativeDensity_le_sub hloc hfin ht ht₂_fin

end StampacchiaAndACTruncation

section JumpRampWitness

/-- Explicit one-dimensional BV jump-ramp function `w(x) = 1_{(0, 1)}(x) (x + 1)` on `ℝ`, combining
constant slope `1` on `(0, 1)` with jump discontinuities of heights `1` at `0` and `2` at `1`. -/
def bvJumpRamp (x : ℝ) : ℝ := (Ioo (0 : ℝ) 1).indicator (fun y ↦ y + 1) x

/-- Defining formula for `TauCeti.bvJumpRamp`. -/
theorem bvJumpRamp_def (x : ℝ) :
    bvJumpRamp x = (Ioo (0 : ℝ) 1).indicator (fun y ↦ y + 1) x := (rfl)

@[simp, grind =]
theorem bvJumpRamp_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : bvJumpRamp x = x + 1 :=
  indicator_of_mem hx _

@[simp, grind =]
theorem bvJumpRamp_of_notMem_Ioo {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : bvJumpRamp x = 0 :=
  indicator_of_notMem hx _

private lemma perimeter_superlevel_bvJumpRamp (ξ : ℝ) :
    perimeter volume (⊤ : Opens ℝ) {x | ξ < bvJumpRamp x} =
      (Ico (0 : ℝ) 2).indicator (fun _ ↦ (2 : ℝ≥0∞)) ξ := by
  rcases lt_or_ge ξ 0 with hξ0 | hξ0
  · have hset : {x | ξ < bvJumpRamp x} = univ := by
      ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [bvJumpRamp_of_mem_Ioo hx]; linarith [hx.1]
      · simpa [hx] using hξ0
    rw [hset, perimeter_univ, indicator_of_notMem (s := Ico (0 : ℝ) 2) (fun h ↦ hξ0.not_ge h.1)]
  rcases lt_or_ge ξ 2 with hξ2 | hξ2
  · have hset : {x | ξ < bvJumpRamp x} = Ioo (max (ξ - 1) 0) 1 := by
      ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [mem_ofPred_eq, bvJumpRamp_of_mem_Ioo hx, mem_Ioo, max_lt_iff]
        exact ⟨fun h ↦ ⟨⟨by linarith, hx.1⟩, hx.2⟩, fun ⟨⟨h, _⟩, _⟩ ↦ by linarith⟩
      · have hx' : x ∉ Ioo (max (ξ - 1) 0) 1 :=
          fun ⟨h1, h2⟩ ↦ hx ⟨(le_max_right _ _).trans_lt h1, h2⟩
        simp [hx, hx', not_lt.mpr hξ0]
    rw [hset, Real.perimeter_Ioo (max_lt (by linarith) zero_lt_one),
      indicator_of_mem (s := Ico (0 : ℝ) 2) ⟨hξ0, hξ2⟩]
  · have hset : {x | ξ < bvJumpRamp x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [bvJumpRamp_of_mem_Ioo hx]; linarith [hx.2]
      · rw [bvJumpRamp_of_notMem_Ioo hx]; linarith
    rw [hset, perimeter_empty, indicator_of_notMem (s := Ico (0 : ℝ) 2) (fun h ↦ h.2.not_ge hξ2)]

/-- `TauCeti.bvJumpRamp` is integrable on `ℝ` and has total variation `4`. -/
theorem memBV_bvJumpRamp : MemBV volume (⊤ : Opens ℝ) bvJumpRamp := by
  have hint : Integrable bvJumpRamp :=
    (((continuous_id.add continuous_const).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  refine memBV_iff.mpr ⟨hint.integrableOn, ?_⟩
  rw [totalVariationOn_eq_lintegral_perimeter hint.integrableOn.locallyIntegrableOn]
  simp_rw [perimeter_superlevel_bvJumpRamp]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
  exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top

/-- For every threshold `t ∈ [0, 2]`, `|D max(bvJumpRamp, t)|(ℝ) = 2 (2 - t)`. -/
theorem totalVariationOn_max_const_bvJumpRamp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    totalVariationOn volume (⊤ : Opens ℝ) (fun x ↦ max (bvJumpRamp x) t) =
      2 * ENNReal.ofReal (2 - t) := by
  rw [totalVariationOn_max_const_eq_lintegral_perimeter
    memBV_bvJumpRamp.integrableOn.locallyIntegrableOn t]
  simp_rw [perimeter_superlevel_bvJumpRamp]
  have hI : Ico (0 : ℝ) 2 ∩ Ici t = Ico t 2 := by
    ext ξ; simp only [mem_inter_iff, mem_Ico, mem_Ici]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans h1, h2⟩, h1⟩⟩
  rw [setLIntegral_indicator measurableSet_Ico, hI, setLIntegral_const, Real.volume_Ico]

/-- The total variation of `TauCeti.bvJumpRamp` on `ℝ` equals `4`. -/
@[simp]
theorem totalVariationOn_bvJumpRamp : totalVariationOn volume (⊤ : Opens ℝ) bvJumpRamp = 4 := by
  have h0 : (fun x ↦ max (bvJumpRamp x) 0) = bvJumpRamp := by
    ext x; refine max_eq_left ?_
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [bvJumpRamp_of_mem_Ioo hx]; linarith [hx.1]
    · simp [hx]
  rw [← h0, totalVariationOn_max_const_bvJumpRamp ⟨le_rfl, by norm_num⟩]; norm_num

private lemma bvJumpRamp_hfin : ∀ K, IsCompact K → K ⊆ ((⊤ : Opens ℝ) : Set ℝ) →
    ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U bvJumpRamp ≠ ∞ :=
  fun _ _ hK ↦ ⟨⊤, hK, memBV_bvJumpRamp.totalVariationOn_lt_top.ne⟩

private def opensTopEquivReal : (⊤ : Opens ℝ) ≃ᵐ ℝ :=
  ⟨⟨Subtype.val, fun x ↦ ⟨x, trivial⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩,
    measurable_subtypeVal, measurable_id.subtype_mk⟩

private lemma measurePreserving_opensTopEquivReal :
    MeasurePreserving opensTopEquivReal ((volume : Measure ℝ).comap Subtype.val) volume :=
  ⟨opensTopEquivReal.measurable, by
    change Measure.map opensTopEquivReal (volume.comap opensTopEquivReal) = volume
    rw [opensTopEquivReal.measurableEmbedding.map_comap, opensTopEquivReal.surjective.range_eq,
      Measure.restrict_univ]⟩

/-- The absolutely continuous derivative density of `TauCeti.bvJumpRamp` equals `1_{(0, 1)}` almost
everywhere on `ℝ`. -/
theorem acDerivativeDensity_bvJumpRamp_ae :
    acDerivativeDensity volume (⊤ : Opens ℝ) bvJumpRamp
        (volume.comap Subtype.val) =ᵐ[volume.comap Subtype.val]
      fun x : (⊤ : Opens ℝ) ↦ (Ioo (0 : ℝ) 1).indicator 1 (x : ℝ) := by
  let Ω₀ : Opens ℝ := ⊤
  have := Ω₀.isOpen.locallyCompactSpace
  let ν₀ : Measure Ω₀ := (volume : Measure ℝ).comap Subtype.val
  let p₀ : Ω₀ := ⟨0, trivial⟩
  let p₁ : Ω₀ := ⟨1, trivial⟩
  let ξ : Measure Ω₀ := Measure.dirac p₀ + (Measure.dirac p₁ + Measure.dirac p₁)
  let τ : Ω₀ → ℝ := fun x ↦ if (x : ℝ) = 0 then 1 else -1
  let g : Ω₀ → ℝ := fun x ↦ (Ioo (0 : ℝ) 1).indicator 1 (x : ℝ)
  have hg : LocallyIntegrable g ν₀ :=
    (locallyIntegrable_const (1 : ℝ)).indicator (measurable_subtypeVal measurableSet_Ioo)
  have hτ_meas : Measurable τ := Measurable.ite (measurable_subtypeVal (measurableSet_singleton 0))
    measurable_const measurable_const
  have hτ : LocallyIntegrable τ ξ :=
    (Integrable.of_bound hτ_meas.aestronglyMeasurable 1
      (.of_forall fun x ↦ by dsimp [τ]; split_ifs <;> norm_num)).locallyIntegrable
  have hm01 : MeasurableSet ({p₀, p₁} : Set Ω₀) := (measurableSet_singleton p₁).insert p₀
  have hξ : ξ ⟂ₘ ν₀ := ⟨({p₀, p₁} : Set Ω₀)ᶜ, hm01.compl,
    by simp [ξ, Measure.dirac_apply' _ hm01.compl], by
      rw [compl_compl]
      refine le_antisymm (((measure_mono (t := opensTopEquivReal ⁻¹' {0, 1}) ?_).trans_eq
        (measurePreserving_opensTopEquivReal.measure_preimage
          ((measurableSet_singleton 1).insert 0).nullMeasurableSet)).trans_eq ?_) bot_le
      · rintro x (rfl | rfl) <;> simp [opensTopEquivReal, p₀, p₁]
      · rw [insert_eq]; exact measure_union_null (measure_singleton 0) (measure_singleton 1)⟩
  refine (ae_eq_acDerivativeDensity memBV_bvJumpRamp.integrableOn.locallyIntegrableOn
    bvJumpRamp_hfin ν₀ hg hτ hξ fun φ ↦ ?_).symm
  have hlhs : ∫ x, divergenceCLM φ x * bvJumpRamp x =
      2 * φ 1 - φ 0 - ∫ x in Ioo (0 : ℝ) 1, φ x := by
    simp_rw [bvJumpRamp_def, divergenceCLM_apply_eq_deriv, ← indicator_mul_right]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hprod : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ φ y * (y + 1)) (deriv φ x * (x + 1) + φ x) x := fun x _ ↦ by
      simpa using (φ.contDiff.differentiable (by simp) x).hasDerivAt.fun_mul
        ((hasDerivAt_id x).add_const 1)
    have hint1 : IntervalIntegrable (fun x ↦ deriv φ x * (x + 1)) volume 0 1 :=
      ((φ.contDiff.continuous_deriv (by simp)).mul
        (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable φ volume 0 1 := φ.contDiff.continuous.intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc ⊢
    linarith
  have hrhs1 : ∫ x : Ω₀, ⟪φ x, g x⟫ ∂ν₀ = ∫ x in Ioo (0 : ℝ) 1, φ x := by
    rw [← integral_indicator measurableSet_Ioo,
      ← measurePreserving_opensTopEquivReal.integral_comp opensTopEquivReal.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1 <;> simp [g, opensTopEquivReal, hx]
  have hrhs2 : ∫ x : Ω₀, ⟪φ x, τ x⟫ ∂ξ = φ 0 - 2 * φ 1 := by
    have hfin_prod (x : Ω₀) : ‖τ x‖ₑ * ‖φ x‖ₑ < ∞ := ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
    have hi0 : Integrable (fun x : Ω₀ ↦ ⟪φ x, τ x⟫) (Measure.dirac p₀) :=
      integrable_dirac (by simpa [real_inner_comm] using hfin_prod p₀)
    have hi1 : Integrable (fun x : Ω₀ ↦ ⟪φ x, τ x⟫) (Measure.dirac p₁) :=
      integrable_dirac (by simpa [real_inner_comm] using hfin_prod p₁)
    rw [integral_add_measure hi0 (hi1.add_measure hi1), integral_add_measure hi1 hi1,
      integral_dirac, integral_dirac]
    simp [τ, p₀, p₁]; ring
  rw [hlhs, hrhs1, hrhs2]; ring

private lemma comap_preimage_Ioo_zero_one :
    (volume.comap (Subtype.val : (⊤ : Opens ℝ) → ℝ))
      (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' Ioo 0 1) = 1 :=
  (measurePreserving_opensTopEquivReal.measure_preimage
    measurableSet_Ioo.nullMeasurableSet).trans (by norm_num [Real.volume_Ioo])

private lemma enorm_acDerivativeDensity_bvJumpRamp_ae :
    (fun x : (⊤ : Opens ℝ) ↦
      ‖acDerivativeDensity volume (⊤ : Opens ℝ) bvJumpRamp (volume.comap Subtype.val) x‖ₑ) =ᵐ[
      volume.comap Subtype.val]
      (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' Ioo 0 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
  filter_upwards [acDerivativeDensity_bvJumpRamp_ae] with x hx
  rw [hx]; by_cases h : (x : ℝ) ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma lintegral_enorm_acDerivativeDensity_bvJumpRamp :
    ∫⁻ x : (⊤ : Opens ℝ),
        ‖acDerivativeDensity volume (⊤ : Opens ℝ) bvJumpRamp (volume.comap Subtype.val) x‖ₑ
          ∂volume.comap Subtype.val = 1 := by
  rw [lintegral_congr_ae enorm_acDerivativeDensity_bvJumpRamp_ae,
    lintegral_indicator (measurable_subtypeVal measurableSet_Ioo), setLIntegral_one,
    comap_preimage_Ioo_zero_one]

private lemma setLIntegral_gt_one_enorm_acDerivativeDensity_bvJumpRamp :
    ∫⁻ x in {x : (⊤ : Opens ℝ) | 1 < bvJumpRamp x},
        ‖acDerivativeDensity volume (⊤ : Opens ℝ) bvJumpRamp (volume.comap Subtype.val) x‖ₑ
          ∂volume.comap Subtype.val = 1 := by
  have hset : {x : (⊤ : Opens ℝ) | 1 < bvJumpRamp x} = ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' Ioo 0 1 := by
    ext x; by_cases hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1
    · simp [hx, hx.1]
    · simp [hx]
  rw [hset, lintegral_congr_ae (ae_restrict_of_ae enorm_acDerivativeDensity_bvJumpRamp_ae),
    setLIntegral_indicator (measurable_subtypeVal measurableSet_Ioo), inter_self, setLIntegral_one,
    comap_preimage_Ioo_zero_one]

/-- The singular part of `|D bvJumpRamp|` on `ℝ` has total mass `3` (`1` at `0` plus `2` at `1`). -/
theorem singularPart_bvJumpRamp_univ :
    (variationMeasure volume (⊤ : Opens ℝ) bvJumpRamp).singularPart
      (volume.comap Subtype.val) univ = 3 := by
  have hloc := memBV_bvJumpRamp.integrableOn.locallyIntegrableOn
  have hdec := lintegral_enorm_acDerivativeDensity_add_singularPart hloc bvJumpRamp_hfin
    (volume.comap Subtype.val) univ
  rw [Measure.restrict_univ, lintegral_enorm_acDerivativeDensity_bvJumpRamp,
    variationMeasure_univ hloc bvJumpRamp_hfin, totalVariationOn_bvJumpRamp, add_comm] at hdec
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp
    (hdec.trans (by norm_num : (3 : ℝ≥0∞) + 1 = 4).symm)

/-- Truncating `TauCeti.bvJumpRamp` below at `t = 1` preserves the entire AC mass (`= 1`) while
strictly reducing the singular jump mass from `3` to `1`. -/
theorem singularPart_max_one_bvJumpRamp_univ :
    (variationMeasure volume (⊤ : Opens ℝ) (fun x ↦ max (bvJumpRamp x) 1)).singularPart
      (volume.comap Subtype.val) univ = 1 := by
  have hdec := totalVariationOn_max_const_eq_setLIntegral_add_singularPart
    memBV_bvJumpRamp.integrableOn.locallyIntegrableOn bvJumpRamp_hfin 1
  rw [totalVariationOn_max_const_bvJumpRamp ⟨zero_le_one, one_le_two⟩,
    setLIntegral_gt_one_enorm_acDerivativeDensity_bvJumpRamp, show (2 : ℝ) - 1 = 1 by norm_num,
    ENNReal.ofReal_one, mul_one, add_comm] at hdec
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp
    (hdec.symm.trans (by norm_num : (1 : ℝ≥0∞) + 1 = 2).symm)

/-- **Combined non-vacuity and jump-loss witness.** There exists `w ∈ BV(ℝ)` with strictly positive
AC derivative mass and strictly positive singular jump mass such that truncating at `t = 1` keeps
the full AC mass nonzero while strictly decreasing the singular part (`1 < 3`). -/
theorem exists_memBV_ac_and_singular_truncation_witness :
    ∃ w : ℝ → ℝ, MemBV volume (⊤ : Opens ℝ) w ∧
      ∫⁻ x in {x : (⊤ : Opens ℝ) | 1 < w x},
          ‖acDerivativeDensity volume (⊤ : Opens ℝ) w (volume.comap Subtype.val) x‖ₑ
            ∂volume.comap Subtype.val ≠ 0 ∧
      (variationMeasure volume (⊤ : Opens ℝ) (fun x ↦ max (w x) 1)).singularPart
          (volume.comap Subtype.val) univ ≠ 0 ∧
      (variationMeasure volume (⊤ : Opens ℝ) (fun x ↦ max (w x) 1)).singularPart
          (volume.comap Subtype.val) univ <
        (variationMeasure volume (⊤ : Opens ℝ) w).singularPart
          (volume.comap Subtype.val) univ := by
  refine ⟨bvJumpRamp, memBV_bvJumpRamp, ?_, ?_, ?_⟩
  · rw [setLIntegral_gt_one_enorm_acDerivativeDensity_bvJumpRamp]; exact one_ne_zero
  · rw [singularPart_max_one_bvJumpRamp_univ]; exact one_ne_zero
  · rw [singularPart_max_one_bvJumpRamp_univ, singularPart_bvJumpRamp_univ]; norm_num

end JumpRampWitness

end TauCeti
