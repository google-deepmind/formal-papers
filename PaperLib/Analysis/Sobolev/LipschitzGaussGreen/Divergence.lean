module

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# Gauss–Green Divergence Inequalities, Exact Ball Identities, and Global `C¹` Radial Fields

This module establishes the Gauss–Green divergence inequality on bounded Lipschitz domains, exact
Gauss–Green and radial divergence equalities on Euclidean balls, and global `C¹` regularity and
divergence bounds for radial vector fields on `ℝ^d`:

1. **Gauss–Green divergence inequality on bounded Lipschitz domains**: combining
   `HasLocallyFinitePerimeterOn` from `PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic` with
   `HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal` (in
   `PaperLib.Geometry.MeasureTheory`) yields
   `|∫_Ω tr(Dφ)| ≤ ∫_{∂Ω} ‖φ‖ dμHE` (and its signed and surface-measure counterparts) for all `C¹`
   vector fields `φ` on bounded Lipschitz domains.
2. **Exact ball Gauss–Green and radial divergence equalities**: on open balls `ball c R`,
   `∫_{ball c R} tr(Dφ) = ∫_{sphere c R} ⟪φ y, R⁻¹ • (y - c)⟫`, and for radial `ψ ∈ C¹([0, R])`
   with `ψ 0 = 0`, `∫_{ball 0 R} (ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖))` equals both
   `∫_{sphere 0 R} ψ(R) dμHE[d - 1]` and `∫ x, ψ ‖x‖ ∂euclideanSurfaceMeasure (ball 0 R)`.
3. **Global `C¹` radial vector fields (`TauCeti.radialVectorField`)**: for `ψ ∈ C¹([0, ∞))`
   satisfying `ψ 0 = 0` and `derivWithin ψ (Set.Ici 0) 0 = 0`, `x ↦ (ψ ‖x‖ / ‖x‖) • x` (vanishing
   at `0`) is globally `C¹`, has divergence `ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖)` for `x ≠ 0`, and
   satisfies `∫_Ω (ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖)) ≤ ∫_{∂Ω} |ψ(‖x‖)| dσ_Ω` on bounded Lipschitz
   domains `Ω ⊆ ℝ^d`.

## Main declarations

* `Set.IsLipschitzDomainWith.abs_integral_trace_fderiv_le_frontier`,
  `Set.IsLipschitzDomainWith.integral_trace_fderiv_le_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.abs_integral_trace_fderiv_le_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_le_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_le_euclideanSurfaceMeasure`.
* `TauCeti.setIntegral_ball_trace_fderiv_eq_sphere`,
  `TauCeti.setIntegral_ball_radial_divergence_eq_sphere`,
  `TauCeti.setIntegral_ball_radial_divergence_eq_euclideanSurfaceMeasure`.
* `TauCeti.radialVectorField`, `TauCeti.radialVectorField_def`, `TauCeti.radialVectorField_zero`,
  `TauCeti.radialVectorField_of_ne_zero`, `TauCeti.norm_radialVectorField`,
  `TauCeti.contDiff_radialVectorField`, `TauCeti.trace_fderiv_radialVectorField`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_radial_divergence_le_euclideanSurfaceMeasure`.

## References

* Matthias Rambausek, Joachim Schöberl, *Curing spurious magneto-mechanical coupling in soft
  non-magnetic materials*, arXiv:2209.15349 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Gauss–Green Divergence Inequalities on Product Lipschitz Domains -/

section ProductGaussGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gauss–Green divergence inequality (absolute-value form) on bounded Lipschitz domains.**
For every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` and every `C¹` vector field
`φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)`,
`|∫ x in Ω, tr(Dφ x)| ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1]`. -/
theorem _root_.Set.IsLipschitzDomainWith.abs_integral_trace_fderiv_le_frontier
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hφ : ContDiff ℝ 1 φ) :
    |∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ φ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))| ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] := by
  let W := WithLp 2 (ℝ × E)
  let rb := reducedBoundary volume (⊤ : Opens W) Ω
  let ν := outerNormal volume (⊤ : Opens W) Ω
  let k := finrank ℝ W - 1
  obtain ⟨hΩopen, -⟩ := (Set.isLipschitzDomainWith_iff ..).1 hΩ
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ := hKc.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let φ' : W → W := fun x ↦ χ x • φ x
  have hφ' : ContDiff ℝ 1 φ' := (hχ.of_le (by simp)).smul hφ
  have h_eq_on : ∀ x ∈ closure Ω, φ' =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
    simp [φ', show χ y = 1 from interior_subset hy]
  have hGG :=
    (hΩ.hasLocallyFinitePerimeterOn hb).integral_trace_fderiv_eq_integral_inner_outerNormal
      hφ' hχc.smul_right (subset_univ _)
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ x : W →ₗ[ℝ] W) =
      ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ' x : W →ₗ[ℝ] W) :=
    setIntegral_congr_fun hΩopen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq]
  have hRHS : ∫ y in rb, ⟪φ' y, ν y⟫_ℝ ∂μHE[k] = ∫ y in rb, ⟪φ y, ν y⟫_ℝ ∂μHE[k] :=
    setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [(h_eq_on y (frontier_subset_closure (reducedBoundary_subset_frontier hy))).eq_of_nhds]
  change |∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ x : W →ₗ[ℝ] W)| ≤
    ∫ y in frontier Ω, ‖φ y‖ ∂μHE[k]
  rw [hLHS, hGG, hRHS]
  have hfr_cpt : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hb.closure.subset frontier_subset_closure)
  obtain ⟨y₀, hM_bound⟩ := hfr_cpt.exists_bound_of_continuousOn hφ.continuous.norm.continuousOn
  have hint_fr : IntegrableOn (fun y ↦ ‖φ y‖) (frontier Ω) μHE[k] :=
    Measure.integrableOn_of_bounded (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb).ne
      hφ.continuous.norm.aestronglyMeasurable (M := y₀)
      ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun y hy ↦ by
        simpa using hM_bound y hy)
  have hint_rb : IntegrableOn (fun y ↦ ‖φ y‖) rb μHE[k] :=
    hint_fr.mono_set reducedBoundary_subset_frontier
  have hint_in : IntegrableOn (fun y ↦ ⟪φ y, ν y⟫_ℝ) rb μHE[k] := by
    have hcongr : EqOn (fun y ↦ ⟪φ y, ν y⟫_ℝ)
        (fun y ↦ ⟪φ y, outerNormalBorel volume (⊤ : Opens W) Ω y⟫_ℝ) rb := fun y hy ↦ by
      dsimp only [ν]; rw [outerNormalBorel_of_mem hy]
    rw [integrableOn_congr_fun hcongr measurableSet_reducedBoundary_measurability]
    refine hint_rb.mono' ((continuous_inner.measurable.comp
      (hφ.continuous.measurable.prodMk measurable_outerNormalBorel)).aestronglyMeasurable
      |>.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
    rw [outerNormalBorel_of_mem hy]
    simpa [Real.norm_eq_abs, norm_outerNormal hy] using
      abs_real_inner_le_norm (φ y) (outerNormal volume (⊤ : Opens W) Ω y)
  rw [← Real.norm_eq_abs]
  calc ‖∫ y in rb, ⟪φ y, ν y⟫_ℝ ∂μHE[k]‖
      ≤ ∫ y in rb, ‖⟪φ y, ν y⟫_ℝ‖ ∂μHE[k] := norm_integral_le_integral_norm _
    _ ≤ ∫ y in rb, ‖φ y‖ ∂μHE[k] :=
        setIntegral_mono_on hint_in.norm hint_rb measurableSet_reducedBoundary_measurability
          fun y hy ↦ by
          dsimp only [ν]
          simpa [Real.norm_eq_abs, norm_outerNormal hy] using
            abs_real_inner_le_norm (φ y) (outerNormal volume (⊤ : Opens W) Ω y)
    _ ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[k] :=
        setIntegral_mono_set hint_fr (Eventually.of_forall fun _ ↦ norm_nonneg _)
          reducedBoundary_subset_frontier.eventuallySubset

/-- **Gauss–Green divergence inequality on bounded Lipschitz domains.** For every bounded
Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` and every `C¹` vector field `φ`,
`∫ x in Ω, tr(Dφ x) ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1]`. -/
theorem _root_.Set.IsLipschitzDomainWith.integral_trace_fderiv_le_frontier
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ φ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] :=
  (le_abs_self _).trans (hΩ.abs_integral_trace_fderiv_le_frontier hb hφ)

end ProductGaussGreen

end TauCeti

namespace MeasureTheory

/-! ### 2. Transport to Euclidean Bounded Lipschitz Domains -/

section EuclideanGaussGreen

open TauCeti TauCeti.PDE

private lemma trace_fderiv_conj_linearIsometryEquiv_euc {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (e : F ≃ₗᵢ[ℝ] G) (f : F → F) (hf : Differentiable ℝ f) (w : G) :
    LinearMap.trace ℝ G (fderiv ℝ (fun z ↦ e (f (e.symm z))) w : G →ₗ[ℝ] G) =
      LinearMap.trace ℝ F (fderiv ℝ f (e.symm w) : F →ₗ[ℝ] F) := by
  have hf_at : HasFDerivAt (fun z ↦ e (f (e.symm z)))
      (e.toContinuousLinearMap.comp
        ((fderiv ℝ f (e.symm w)).comp e.symm.toContinuousLinearMap)) w :=
    e.toContinuousLinearMap.hasFDerivAt.comp w
      ((hf (e.symm w)).hasFDerivAt.comp w e.symm.toContinuousLinearMap.hasFDerivAt)
  let b := stdOrthonormalBasis ℝ F
  rw [hf_at.fderiv, LinearMap.trace_eq_sum_inner _ (b.map e), LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [OrthonormalBasis.map_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  change ⟪e (b i), e ((fderiv ℝ f (e.symm w)) (e.symm (e (b i))))⟫_ℝ = _
  rw [e.symm_apply_apply, e.inner_map_map]

/-- **Euclidean Gauss–Green divergence inequality (absolute-value form).** For every bounded
Lipschitz domain `Ω ⊆ ℝ^d` and every `C¹` vector field `φ : ℝ^d → ℝ^d`,
`|∫ x in Ω, tr(Dφ x)| ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.abs_integral_trace_fderiv_le_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    |∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1] := by
  let X := EuclideanSpace ℝ (Fin d)
  let Y := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := euclideanSplitEquiv hd
  let me := e.toHomeomorph.toMeasurableEquiv
  let ψ : Y → Y := fun z ↦ e (φ (e.symm z))
  have hψ : ContDiff ℝ 1 ψ := e.contDiff.comp (hφ.comp e.symm.contDiff)
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X) =
      ∫ z in e '' Ω, LinearMap.trace ℝ Y (fderiv ℝ ψ z : Y →ₗ[ℝ] Y) := by
    have hmp : MeasurePreserving me volume volume := measurePreserving_euclideanSplitEquiv hd
    rw [show (e '' Ω) = me '' Ω from rfl, hmp.setIntegral_image_emb me.measurableEmbedding]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    have htr := trace_fderiv_conj_linearIsometryEquiv_euc e φ (hφ.differentiable one_ne_zero) (e x)
    rw [e.symm_apply_apply] at htr; exact htr.symm
  have hdim : finrank ℝ Y - 1 = d - 1 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hRHS : ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1] =
      ∫ w in frontier (e '' Ω), ‖ψ w‖ ∂μHE[finrank ℝ Y - 1] := by
    have himg : frontier (e '' Ω) = me '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
    have hmp : MeasurePreserving me μHE[d - 1] μHE[d - 1] :=
      e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (d - 1)
    rw [hdim, himg, hmp.setIntegral_image_emb me.measurableEmbedding]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
    change ‖φ x‖ = ‖ψ (e x)‖; simp [ψ, e.norm_map, e.symm_apply_apply]
  change |∫ x in Ω, LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X)| ≤ _
  rw [hLHS, hRHS]
  exact hLD.abs_integral_trace_fderiv_le_frontier hbdd hψ

/-- **Euclidean Gauss–Green divergence inequality.** For every bounded Lipschitz domain `Ω ⊆ ℝ^d`
and every `C¹` vector field `φ : ℝ^d → ℝ^d`,
`∫ x in Ω, tr(Dφ x) ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_le_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1] :=
  (le_abs_self _).trans (hΩ.abs_integral_trace_fderiv_le_frontier hφ)

/-- **Euclidean Gauss–Green divergence inequality against
`TauCeti.PDE.euclideanSurfaceMeasure`.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_le_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≤
      ∫ y, ‖φ y‖ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  simpa only [TauCeti.PDE.euclideanSurfaceMeasure_def] using
    hΩ.integral_trace_fderiv_le_frontier hφ

end EuclideanGaussGreen

end MeasureTheory

namespace TauCeti

/-! ### 3. Exact Ball Gauss–Green and Radial Divergence Equalities -/

section BallGaussGreen

/-- **Exact Gauss–Green divergence theorem on open Euclidean balls.** In any finite-dimensional
real inner product space `E` with `1 ≤ finrank ℝ E`, for every `c : E`, `0 < R`, and every `C¹`
vector field `φ : E → E`,
`∫ x in ball c R, tr(Dφ x) = ∫ y in sphere c R, ⟪φ y, R⁻¹ • (y - c)⟫ ∂μHE[finrank ℝ E - 1]`. -/
theorem setIntegral_ball_trace_fderiv_eq_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (_h1 : 1 ≤ finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R) {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in ball c R, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ y in sphere c R, ⟪φ y, R⁻¹ • (y - c)⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
  rw [setIntegral_ball_trace_fderiv c hR.le (fun x _ ↦ hφ.contDiffAt),
    setIntegral_sphere_eq_smul_integral_toSphere c hR, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  simp [inv_smul_smul₀ hR.ne']

private lemma abs_radial_div_le {d : ℕ} (hd : 0 < d) {R M r : ℝ} (hr : r ∈ Ioo 0 R)
    {ψ : ℝ → ℝ} (hM : |derivWithin ψ (Icc 0 R) r| ≤ M) (hlip : |ψ r| ≤ M * r) :
    |deriv ψ r + (((d : ℝ) - 1) / r) * ψ r| ≤ M + ((d : ℝ) - 1) * M := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have h1 : |deriv ψ r| ≤ M := by rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  have h2 : |(((d : ℝ) - 1) / r) * ψ r| ≤ ((d : ℝ) - 1) * M := calc
    |(((d : ℝ) - 1) / r) * ψ r| = (((d : ℝ) - 1) / r) * |ψ r| := by
      rw [abs_mul, abs_div, abs_of_nonneg hd1, abs_of_pos hr.1]
    _ ≤ (((d : ℝ) - 1) / r) * (M * r) := mul_le_mul_of_nonneg_left hlip (div_nonneg hd1 hr.1.le)
    _ = ((d : ℝ) - 1) * M := by field_simp [hr.1.ne']
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma integrableOn_radial_div {d : ℕ} (hd : 0 < d) {R M : ℝ}
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 R))
    (hderiv_cont : ContinuousOn (derivWithin ψ (Icc 0 R)) (Icc 0 R))
    (hM_bound : ∀ r ∈ Icc 0 R, |derivWithin ψ (Icc 0 R) r| ≤ M)
    (hψ_lip : ∀ r ∈ Icc 0 R, |ψ r| ≤ M * r) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖)
      (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  let X := EuclideanSpace ℝ (Fin d)
  have hNontriv : Nontrivial X := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  let f : X → ℝ := fun x ↦ deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖
  let S : Set X := ball 0 R \ {0}
  have hmeas_diff : MeasurableSet S := measurableSet_ball.diff (measurableSet_singleton 0)
  have hnorm_mem : MapsTo norm S (Icc 0 R) := fun x hx ↦
    ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx.1).le⟩
  have hf_cont : ContinuousOn f S := ContinuousOn.add
    ((hderiv_cont.comp continuous_norm.continuousOn hnorm_mem).congr fun x hx ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds (norm_pos_iff.2 (by simpa using hx.2))
        (mem_ball_zero_iff.1 hx.1))).symm)
    (ContinuousOn.mul (ContinuousOn.div continuousOn_const continuous_norm.continuousOn
      fun x hx ↦ norm_ne_zero_iff.2 (by simpa using hx.2))
      (hψ.continuousOn.comp continuous_norm.continuousOn hnorm_mem))
  have h_ind_int : IntegrableOn (S.indicator f) (ball (0 : X) R) := by
    refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
      ((aestronglyMeasurable_indicator_iff hmeas_diff).2 (hf_cont.aestronglyMeasurable hmeas_diff))
      (M := max (M + ((d : ℝ) - 1) * M) 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    by_cases hx0 : x = 0
    · rw [Set.indicator_of_notMem (by simp [S, hx0]), norm_zero]; positivity
    · rw [Set.indicator_of_mem (mem_sdiff_singleton.2 ⟨hx, hx0⟩), Real.norm_eq_abs]
      have hr : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx⟩
      exact (abs_radial_div_le hd hr (hM_bound ‖x‖ (Ioo_subset_Icc_self hr))
        (hψ_lip ‖x‖ (Ioo_subset_Icc_self hr))).trans (le_max_left _ _)
  have hae_ne : ∀ᵐ x ∂(volume : Measure X), x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  refine h_ind_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae_ne] with x hx hne
  exact Set.indicator_of_mem (mem_sdiff_singleton.2 ⟨hx, hne⟩) f

/-- **Exact radial divergence equality on Euclidean balls.** For `0 < d`, `0 < R`, and any
`ψ ∈ C¹([0, R])` with `ψ 0 = 0`,
`∫ x in ball (0 : ℝ^d) R, (ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖)) = ∫ _ in sphere 0 R, ψ R ∂μHE[d - 1]`.
-/
theorem setIntegral_ball_radial_divergence_eq_sphere
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 R)) (hψ0 : ψ 0 = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) =
      ∫ _ in sphere (0 : EuclideanSpace ℝ (Fin d)) R, ψ R ∂μHE[d - 1] := by
  let X := EuclideanSpace ℝ (Fin d)
  have hNontriv : Nontrivial X := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  let f : X → ℝ := fun x ↦ deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖
  have hderiv_cont : ContinuousOn (derivWithin ψ (Icc 0 R)) (Icc 0 R) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hderiv_cont.norm).isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hM_bound : ∀ r ∈ Icc 0 R, |derivWithin ψ (Icc 0 R) r| ≤ M := fun r hr ↦ by
    have hmem : ‖derivWithin ψ (Icc 0 R) r‖ ∈ closedBall (0 : ℝ) M₀ := hM₀ (mem_image_of_mem _ hr)
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left _ _)
  have hψ_lip : ∀ r ∈ Icc 0 R, |ψ r| ≤ M * r := fun r hr ↦ by
    have hmv := (convex_Icc 0 R).norm_image_sub_le_of_norm_derivWithin_le
      (hψ.differentiableOn one_ne_zero) (fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hM_bound x hx) (left_mem_Icc.2 hR.le) hr
    simpa [hψ0, Real.norm_eq_abs, abs_of_nonneg hr.1] using hmv
  have hf_int : IntegrableOn f (ball (0 : X) R) :=
    integrableOn_radial_div hd hψ hderiv_cont hM_bound hψ_lip
  rw [show (∫ x in ball (0 : X) R, (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖)) =
      ∫ x in ball (0 : X) R, f x from rfl, setIntegral_ball_eq_integral_Ioo_setIntegral_sphere 0 R
      hf_int]
  simp only [X, finrank_euclideanSpace_fin]
  let c₀ : ℝ := (d : ℝ) * volume.real (ball (0 : X) 1)
  have hsphere : ∀ r ∈ Ioo 0 R,
      ∫ y in sphere (0 : X) r, f y ∂μHE[d - 1] =
        (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * (c₀ * r ^ (d - 1)) := fun r hr ↦ by
    have hcongr : EqOn f (fun _ ↦ deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) (sphere (0 : X) r) :=
      fun y hy ↦ by simp [f, show ‖y‖ = r by simpa using hy]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, setIntegral_const, smul_eq_mul,
      mul_comm, measureReal_def, show d - 1 = finrank ℝ X - 1 from by simp [X],
      euclideanHausdorffMeasure_sphere (0 : X) hr.1, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.1.le]
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere]
  have hIoo : ∫ r in Ioo 0 R, (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * (c₀ * r ^ (d - 1)) =
      c₀ * ∫ r in (0 : ℝ)..R, (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1) := by
    simp_rw [show ∀ r, (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * (c₀ * r ^ (d - 1)) =
      c₀ * ((deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)) from fun _ ↦ by ring]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hR.le]
  let F : ℝ → ℝ := fun r ↦ r ^ (d - 1) * ψ r
  have hF_cont : ContinuousOn F (Icc 0 R) :=
    (continuous_pow (d - 1)).continuousOn.mul hψ.continuousOn
  have hF_deriv : ∀ r ∈ Ioo 0 R,
      HasDerivAt F ((deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)) r := fun r hr ↦ by
    have hψ_at : HasDerivAt ψ (deriv ψ r) r :=
      ((hψ.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).differentiableAt
        (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
    refine ((hasDerivAt_pow (d - 1) r).mul hψ_at).congr_deriv ?_
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hd.ne') with h1 | h2
    · rw [← h1]; simp
    · have hsub : (d - 1 : ℕ) - 1 + 1 = d - 1 := Nat.sub_add_cancel (by omega)
      rw [show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub hd]; simp]
      have hrpow : r ^ (d - 1) = r * r ^ ((d - 1) - 1) := by conv_lhs => rw [← hsub, pow_succ']
      field_simp [hr.1.ne']; rw [hrpow]; ring
  have hF_int : IntervalIntegrable
      (fun r ↦ (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
    let gIoo : ℝ → ℝ := fun r ↦ (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)
    have hg_meas : AEStronglyMeasurable ((Ioo 0 R).indicator gIoo) volume := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
      exact ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (ContinuousOn.add
        ((hderiv_cont.mono Ioo_subset_Icc_self).congr fun r hr ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)).symm)
        (ContinuousOn.mul (ContinuousOn.div continuousOn_const continuousOn_id fun _ hr ↦ hr.1.ne')
          (hψ.continuousOn.mono Ioo_subset_Icc_self))) (continuous_pow _).continuousOn)
        measurableSet_Ioo
    have hg_ind_int : IntegrableOn ((Ioo 0 R).indicator gIoo) (Ioo 0 R) := by
      refine Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hg_meas
        (M := (M + ((d : ℝ) - 1) * M) * R ^ (d - 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [indicator_of_mem hr, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
      exact mul_le_mul (abs_radial_div_le hd hr (hM_bound r (Ioo_subset_Icc_self hr))
          (hψ_lip r (Ioo_subset_Icc_self hr)))
        (pow_le_pow_left₀ hr.1.le hr.2.le _) (pow_nonneg hr.1.le _) (by positivity)
    exact hg_ind_int.congr_fun (fun r hr ↦ indicator_of_mem hr _) measurableSet_Ioo
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont hF_deriv hF_int
  rw [hIoo, hFTC, show F 0 = 0 by simp [F, hψ0], sub_zero, setIntegral_const, smul_eq_mul,
    measureReal_def, show d - 1 = finrank ℝ X - 1 from by simp [X],
    euclideanHausdorffMeasure_sphere (0 : X) hR, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le]
  simp only [c₀, F, measureReal_def]; ring

/-- **Exact radial divergence equality on Euclidean balls against
`TauCeti.PDE.euclideanSurfaceMeasure`.** For `0 < d`, `0 < R`, and any `ψ ∈ C¹([0, R])` with
`ψ 0 = 0`, the radial divergence integral over `ball 0 R` equals
`∫ x, ψ ‖x‖ ∂TauCeti.PDE.euclideanSurfaceMeasure (ball 0 R)`. -/
theorem setIntegral_ball_radial_divergence_eq_euclideanSurfaceMeasure
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 R)) (hψ0 : ψ 0 = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) =
      ∫ x, ψ ‖x‖
        ∂TauCeti.PDE.euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  rw [setIntegral_ball_radial_divergence_eq_sphere hd hR hψ hψ0,
    TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
    rw [show ‖x‖ = R by simpa using hx]

end BallGaussGreen

/-! ### 4. Global `C¹` Radial Vector Fields and Radial Divergence Bounds -/

section RadialVectorField

/-- The radial vector field `x ↦ (ψ ‖x‖ / ‖x‖) • x` (and `0` at `x = 0`) on
`EuclideanSpace ℝ (Fin d)` associated to a scalar profile `ψ : ℝ → ℝ`. -/
def radialVectorField {d : ℕ} (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  @ite _ (x = 0) (Classical.propDecidable (x = 0)) 0 ((ψ ‖x‖ / ‖x‖) • x)

/-- Unfolding identity for `TauCeti.radialVectorField`. -/
theorem radialVectorField_def {d : ℕ} (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialVectorField ψ x =
      @ite _ (x = 0) (Classical.propDecidable (x = 0)) 0 ((ψ ‖x‖ / ‖x‖) • x) := by rfl

/-- Evaluation of `TauCeti.radialVectorField` at the origin. -/
@[simp, grind =] theorem radialVectorField_zero {d : ℕ} (ψ : ℝ → ℝ) :
    radialVectorField (d := d) ψ 0 = 0 := by simp [radialVectorField_def]

/-- Evaluation of `TauCeti.radialVectorField` away from the origin. -/
theorem radialVectorField_of_ne_zero {d : ℕ} (ψ : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) : radialVectorField ψ x = (ψ ‖x‖ / ‖x‖) • x := by
  simp [radialVectorField_def, hx]

/-- When `ψ 0 = 0`, the Euclidean norm of `TauCeti.radialVectorField ψ x` equals `|ψ ‖x‖|`
everywhere on `ℝ^d`. -/
@[simp, grind =] theorem norm_radialVectorField {d : ℕ} {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0)
    (x : EuclideanSpace ℝ (Fin d)) : ‖radialVectorField ψ x‖ = |ψ ‖x‖| := by
  by_cases hx : x = 0
  · subst hx; simp [hψ0]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [radialVectorField_of_ne_zero ψ hx, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']

private lemma radialVectorField_eq_smul {d : ℕ} (ψ : ℝ → ℝ) :
    radialVectorField (d := d) ψ = fun x ↦ (ψ ‖x‖ / ‖x‖) • x := by
  ext x; by_cases hx : x = 0 <;> simp [radialVectorField_def, hx]

private lemma tendsto_div_nhdsWithin_Ici_zero {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0) (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    Tendsto (fun r : ℝ ↦ ψ r / r) (𝓝[Ici 0] 0) (𝓝 0) := by
  have hd0 : HasDerivWithinAt ψ 0 (Ici 0) 0 := by
    have h := (hψ.differentiableOn one_ne_zero 0 (mem_Ici.2 le_rfl)).hasDerivWithinAt
    rwa [hdψ0] at h
  have hpos : Tendsto (fun r : ℝ ↦ ψ r / r) (𝓝[Ioi 0] 0) (𝓝 0) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp
      (hd0.mono Ioi_subset_Ici_self)).congr fun r ↦ by simp [slope_def_field, hψ0, div_eq_inv_mul]
  rw [Metric.tendsto_nhdsWithin_nhds] at hpos ⊢
  intro ε hε; obtain ⟨δ, hδ, hδ_lt⟩ := hpos ε hε
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
  · simpa using hε
  · exact hδ_lt hr_pos hdist

private lemma hasFDerivAt_radialAux_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    HasFDerivAt (fun x : E ↦ (ψ ‖x‖ / ‖x‖) • x) (0 : E →L[ℝ] E) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have hnorm_lim : Tendsto (norm : E → ℝ) (𝓝 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
  refine ((continuous_abs.tendsto' 0 0 abs_zero).comp
    ((tendsto_div_nhdsWithin_Ici_zero hψ hψ0 hdψ0).comp hnorm_lim)).congr fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [Function.comp_apply, sub_zero, zero_apply, smul_zero, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_pos hnx]
    rw [div_mul_cancel₀ _ hnx.ne', div_eq_inv_mul]

private lemma hasFDerivAt_radialAux_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ (ψ ‖y‖ / ‖y‖) • y)
      ((ψ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ E +
        (deriv ψ ‖x‖ - ψ ‖x‖ / ‖x‖) • (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hψ_at : HasDerivAt ψ (deriv ψ ‖x‖) ‖x‖ :=
    ((hψ.differentiableOn one_ne_zero ‖x‖ (mem_Ici.2 hnx.le)).differentiableAt
      (Ici_mem_nhds hnx)).hasDerivAt
  have hdiv_at := hψ_at.div (hasDerivAt_id ‖x‖) hnx.ne'
  have hsmul_at : HasFDerivAt (fun y : E ↦ (ψ ‖y‖ / ‖y‖) • y) _ x :=
    (hdiv_at.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne hx)).smul (hasFDerivAt_id x)
  refine hsmul_at.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, Pi.div_apply, id_eq, innerSL_apply_apply,
    real_inner_smul_left, smul_smul]
  congr 1; congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  linear_combination (deriv ψ ‖x‖ * ⟪x, v⟫_ℝ * ‖x‖⁻¹ ^ 2) * mul_inv_cancel₀ hnx.ne'

private lemma contDiff_radialAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    ContDiff ℝ 1 (fun x : E ↦ (ψ ‖x‖ / ‖x‖) • x) := by
  let F : E → E := fun x ↦ (ψ ‖x‖ / ‖x‖) • x
  refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ ?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; exact (hasFDerivAt_radialAux_zero hψ hψ0 hdψ0).differentiableAt
    · exact (hasFDerivAt_radialAux_of_ne_zero hψ hx).differentiableAt
  · by_cases hx : x = 0
    · subst hx
      have hf0 : fderiv ℝ F 0 = 0 := (hasFDerivAt_radialAux_zero hψ hψ0 hdψ0).fderiv
      rw [ContinuousAt, hf0, tendsto_zero_iff_norm_tendsto_zero]
      let B : ℝ → ℝ := fun r ↦ |ψ r / r| + |derivWithin ψ (Ici 0) r - ψ r / r|
      have hnorm_lim : Tendsto (norm : E → ℝ) (𝓝 0) (𝓝[Ici 0] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
      have hq_lim := tendsto_div_nhdsWithin_Ici_zero hψ hψ0 hdψ0
      have hd_lim : Tendsto (derivWithin ψ (Ici 0)) (𝓝[Ici 0] 0) (𝓝 0) := by
        have h := ((hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).continuousWithinAt
          (mem_Ici.2 le_rfl)).tendsto
        rwa [hdψ0] at h
      have hB_r : Tendsto B (𝓝[Ici 0] 0) (𝓝 0) := by
        simpa using hq_lim.abs.add (hd_lim.sub hq_lim).abs
      have hbound : ∀ y : E, ‖fderiv ℝ F y‖ ≤ B ‖y‖ := fun y ↦ by
        by_cases hy : y = 0
        · subst hy; rw [hf0, norm_zero]; dsimp only [B]; positivity
        · have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
          have hu_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hny.le, inv_mul_cancel₀ hny.ne']
          rw [(hasFDerivAt_radialAux_of_ne_zero hψ hy).fderiv,
            (derivWithin_of_mem_nhds (Ici_mem_nhds hny)).symm]
          refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [B]; positivity) fun v ↦ ?_
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          have h1 : ‖(ψ ‖y‖ / ‖y‖) • v‖ = |ψ ‖y‖ / ‖y‖| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖(derivWithin ψ (Ici 0) ‖y‖ - ψ ‖y‖ / ‖y‖) •
              (⟪‖y‖⁻¹ • y, v⟫_ℝ • (‖y‖⁻¹ • y))‖ ≤
              |derivWithin ψ (Ici 0) ‖y‖ - ψ ‖y‖ / ‖y‖| * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu_norm, mul_one]
            exact mul_le_mul_of_nonneg_left
              ((abs_real_inner_le_norm _ _).trans_eq (by rw [hu_norm, one_mul])) (abs_nonneg _)
          exact (norm_add_le _ _).trans ((add_le_add h1.le h2).trans_eq (by dsimp only [B]; ring))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hB_r.comp hnorm_lim)
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hnorm_cd : ContDiffAt ℝ 1 (norm : E → ℝ) x := (contDiffAt_norm ℝ hx).of_le le_top
      have hF_cd : ContDiffAt ℝ 1 F x :=
        (((hψ.contDiffAt (Ici_mem_nhds hnx)).comp x hnorm_cd).div hnorm_cd hnx.ne').smul
          contDiffAt_id
      exact (hF_cd.fderiv_right (m := 0) le_rfl).continuousAt

private lemma trace_fderiv_radialAux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) {y : E} (hy : y ≠ 0) :
    LinearMap.trace ℝ E (fderiv ℝ (fun z : E ↦ (ψ ‖z‖ / ‖z‖) • z) y : E →ₗ[ℝ] E) =
      deriv ψ ‖y‖ + (((finrank ℝ E : ℝ) - 1) / ‖y‖) * ψ ‖y‖ := by
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  let u : E := ‖y‖⁻¹ • y
  have hu_sq : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, Real.norm_of_nonneg hny.le,
      inv_mul_cancel₀ hny.ne', one_pow]
  rw [(hasFDerivAt_radialAux_of_ne_zero hψ hy).fderiv]
  change LinearMap.trace ℝ E (((ψ ‖y‖ / ‖y‖) • ContinuousLinearMap.id ℝ E +
    (deriv ψ ‖y‖ - ψ ‖y‖ / ‖y‖) • (innerSL ℝ u).smulRight u : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
  rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, hu_sq, smul_eq_mul, smul_eq_mul]
  field_simp [hny.ne']; ring

/-- **Global `C¹` regularity of `TauCeti.radialVectorField`.** If `ψ ∈ C¹([0, ∞))` satisfies
`ψ 0 = 0` and `derivWithin ψ (Set.Ici 0) 0 = 0`, then `TauCeti.radialVectorField ψ` is globally
`C¹` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_radialVectorField {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0) (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    ContDiff ℝ 1 (radialVectorField (d := d) ψ) := by
  rw [radialVectorField_eq_smul]; exact contDiff_radialAux hψ hψ0 hdψ0

/-- **Divergence of `TauCeti.radialVectorField` away from the origin.** If `ψ ∈ C¹([0, ∞))`, then
for every nonzero `x ∈ ℝ^d`,
`tr(D(radialVectorField ψ)(x)) = deriv ψ ‖x‖ + ((d - 1) / ‖x‖) * ψ ‖x‖`. -/
theorem trace_fderiv_radialVectorField {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (radialVectorField (d := d) ψ) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖ := by
  rw [radialVectorField_eq_smul]
  simpa only [finrank_euclideanSpace_fin] using trace_fderiv_radialAux hψ hx

end RadialVectorField

end TauCeti

namespace MeasureTheory

section RadialDomainBound

/-- **Radial Gauss–Green divergence inequality on bounded Lipschitz domains.** For any bounded
Lipschitz domain `Ω ⊆ ℝ^d` and any radial profile `ψ ∈ C¹([0, ∞))` satisfying `ψ 0 = 0` and
`derivWithin ψ (Set.Ici 0) 0 = 0`,
`∫ x in Ω, (deriv ψ ‖x‖ + ((d - 1) / ‖x‖) * ψ ‖x‖) ≤ ∫ x, |ψ ‖x‖| ∂euclideanSurfaceMeasure Ω`. -/
theorem IsBoundedLipschitzDomain.integral_radial_divergence_le_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    ∫ x in Ω, (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) ≤
      ∫ x, |ψ ‖x‖| ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  have hd : 0 < d := hΩ.dim_pos
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  have hgg := hΩ.integral_trace_fderiv_le_euclideanSurfaceMeasure
    (TauCeti.contDiff_radialVectorField hψ hψ0 hdψ0)
  simp_rw [TauCeti.norm_radialVectorField hψ0] at hgg
  have hae_ne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hLHS : ∫ x in Ω,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (TauCeti.radialVectorField (d := d) ψ) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ x in Ω, (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_ne] with x hx
    exact TauCeti.trace_fderiv_radialVectorField hψ hx
  rwa [hLHS] at hgg

end RadialDomainBound

end MeasureTheory

end
