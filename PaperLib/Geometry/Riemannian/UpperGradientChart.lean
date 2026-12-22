module

public import PaperLib.Geometry.Riemannian.UpperGradientSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Euclidean Chart Coordinates and Parallel-Line Weak Upper Gradient Differentiation

This module provides Euclidean chart parametrizations, local volume-density and differential bounds,
change-of-variables estimates for the Riemannian volume measure, and the parallel-line curve-modulus
argument extracting `L^p` weak directional derivatives from a `p`-weak upper gradient on compact
boundaryless `C¹` Riemannian manifolds.

## Main declarations

* `RiemannianManifold.chartEuclidEquiv`: continuous linear equivalence identifying a
  finite-dimensional real normed model space `E` with `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`.
* `RiemannianManifold.chartEuclidParam`, `RiemannianManifold.chartEuclidCoord`,
  `RiemannianManifold.chartEuclidTarget`: Euclidean chart parametrization, coordinate map, and
  target.
* `RiemannianManifold.chartEuclidDeriv`, `RiemannianManifold.chartEuclidDerivInv`: manifold
  differential of `chartEuclidParam` and its inverse `chartEuclidCoord`.
* `RiemannianManifold.exists_chartEuclidParam_bounds`: uniform positive lower and upper bounds
  on chart volume densities and operator norms of `chartEuclidDeriv` and `chartEuclidDerivInv` on
  compact subsets of `chartEuclidTarget`.
* `RiemannianManifold.setLIntegral_chartEuclidParam_eq`,
  `RiemannianManifold.setLIntegral_chartEuclidParam_le`,
  `RiemannianManifold.ae_chartEuclidParam_of_ae`,
  `RiemannianManifold.ae_chartEuclidParam_image_of_ae`: change-of-variables and null-set transfer
  between Riemannian volume and Euclidean Lebesgue measure in chart coordinates.
* `RiemannianManifold.chartBall_weakLineDeriv_of_isWeakUpperGradient`: parallel-line
  curve-modulus and linewise absolute-continuity differentiation yielding an `L^p` weak directional
  derivative in chart coordinates bounded a.e. by the weak upper gradient times the directional
  speed.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti.Manifold
  RiemannianManifold
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Interval

namespace RiemannianManifold

/-! ### 1. Euclidean chart coordinates, volume comparisons, and velocity bounds -/

section ChartCoordinates

/-- Continuous linear equivalence identifying a finite-dimensional real normed space `E` with
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` via `Module.finBasis ℝ E`. -/
def chartEuclidEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma measurePreserving_chartEuclidEquiv_symm :
    let : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
    have : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
    MeasurePreserving (chartEuclidEquiv E).symm
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (Module.finBasis ℝ E).addHaar := by
  let : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
  have : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L := chartEuclidEquiv E
  let μ : Measure E := Measure.map L.symm (volume : Measure F)
  have hmeas : Measurable L.symm := L.symm.continuous.measurable
  have hinv : Measure.IsAddLeftInvariant μ := by
    refine ⟨fun x ↦ ?_⟩
    change Measure.map (x + ·) (Measure.map L.symm volume) = Measure.map L.symm volume
    rw [Measure.map_map (measurable_const_add x) hmeas]
    have hcomp : ((x + ·) ∘ (L.symm : F → E)) = (L.symm : F → E) ∘ (L x + ·) := by
      ext z; simp
    rw [hcomp, ← Measure.map_map hmeas (measurable_const_add (L x)),
      MeasureTheory.map_add_left_eq_self]
  have hfin : IsFiniteMeasureOnCompacts μ := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply hmeas hK.measurableSet]
    have hpre : L.symm ⁻¹' K = L '' K := by
      ext z
      refine ⟨fun hz ↦ ⟨L.symm z, hz, L.apply_symm_apply z⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hpre]
    exact (hK.image L.continuous).measure_lt_top
  have : SigmaFinite μ := inferInstance
  have hpar : μ (Module.finBasis ℝ E).parallelepiped = 1 := by
    rw [Measure.map_apply hmeas (Module.finBasis ℝ E).parallelepiped.isCompact.measurableSet]
    have hpre : L.symm ⁻¹' ((Module.finBasis ℝ E).parallelepiped : Set E) =
        _root_.parallelepiped ℝ
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis := by
      rw [Module.Basis.coe_parallelepiped,
        show L.symm ⁻¹' _root_.parallelepiped ℝ (Module.finBasis ℝ E) =
          L.toLinearMap '' _root_.parallelepiped ℝ (Module.finBasis ℝ E) by
          ext z
          refine ⟨fun hz ↦ ⟨L.symm z, hz, L.apply_symm_apply z⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩; simpa using hx,
        image_parallelepiped]
      congr 1; ext i j
      simp [L, chartEuclidEquiv, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        Finsupp.single_apply, eq_comm]
    rw [hpre, ← OrthonormalBasis.addHaar_eq_volume
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)]
    exact Module.Basis.addHaar_self _
  have heq : (Module.finBasis ℝ E).addHaar = μ :=
    ((Module.finBasis ℝ E).addHaar_eq_iff μ).2 hpar
  exact ⟨hmeas, heq.symm⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Euclidean chart parametrization around `α : M` obtained by composing `(extChartAt I α).symm`
with `(chartEuclidEquiv E).symm`. -/
def chartEuclidParam (α : M) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
  fun z ↦ (extChartAt I α).symm ((chartEuclidEquiv E).symm z)

/-- Unfolding lemma for `chartEuclidParam`. -/
theorem chartEuclidParam_def (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartEuclidParam (I := I) α z = (extChartAt I α).symm ((chartEuclidEquiv E).symm z) := by
  rfl

/-- Euclidean chart coordinate map around `α : M` obtained by composing `extChartAt I α` with
`chartEuclidEquiv E`. -/
def chartEuclidCoord (α : M) : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  fun x ↦ chartEuclidEquiv E (extChartAt I α x)

/-- Unfolding lemma for `chartEuclidCoord`. -/
theorem chartEuclidCoord_def (α : M) (x : M) :
    chartEuclidCoord (I := I) α x = chartEuclidEquiv E (extChartAt I α x) := by
  rfl

/-- Euclidean chart target set around `α : M`, i.e. the image of `(extChartAt I α).target` in
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
def chartEuclidTarget (α : M) : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  (chartEuclidEquiv E).symm ⁻¹' (extChartAt I α).target

/-- Unfolding lemma for `chartEuclidTarget`. -/
theorem chartEuclidTarget_def (α : M) :
    chartEuclidTarget (I := I) α = (chartEuclidEquiv E).symm ⁻¹' (extChartAt I α).target := by
  rfl

/-- Manifold differential of `chartEuclidParam α` at `z`. -/
def chartEuclidDeriv (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
      TangentSpace I (chartEuclidParam (I := I) α z) :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I (chartEuclidParam (I := I) α) z

/-- Unfolding lemma for `chartEuclidDeriv`. -/
theorem chartEuclidDeriv_def (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartEuclidDeriv (I := I) α z =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I
        (chartEuclidParam (I := I) α) z := by
  rfl

/-- Manifold differential of `chartEuclidCoord α` at `chartEuclidParam α z`. -/
def chartEuclidDerivInv (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    TangentSpace I (chartEuclidParam (I := I) α z) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (chartEuclidCoord (I := I) α) (chartEuclidParam (I := I) α z)

/-- Unfolding lemma for `chartEuclidDerivInv`. -/
theorem chartEuclidDerivInv_def (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartEuclidDerivInv (I := I) α z =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (chartEuclidCoord (I := I) α) (chartEuclidParam (I := I) α z) := by
  rfl

/-- On a boundaryless manifold, `chartEuclidTarget α` is open. -/
theorem isOpen_chartEuclidTarget [I.Boundaryless] (α : M) :
    IsOpen (chartEuclidTarget (I := I) α) := by
  exact (isOpen_extChartAt_target α).preimage (chartEuclidEquiv E).symm.continuous

/-- On a `C¹` manifold, `chartEuclidParam α` is `C¹` on `chartEuclidTarget α`. -/
theorem contMDiffOn_chartEuclidParam [IsManifold I 1 M] (α : M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I 1
      (chartEuclidParam (I := I) α) (chartEuclidTarget (I := I) α) := by
  exact (contMDiffOn_extChartAt_symm α).comp
    (chartEuclidEquiv E).symm.toContinuousLinearMap.contMDiff.contMDiffOn
    fun _ hz ↦ hz

/-- At every point `z ∈ chartEuclidTarget α`, `chartEuclidDeriv α z` and `chartEuclidDerivInv α z`
are mutually inverse continuous linear maps. -/
theorem chartEuclidDeriv_inv [IsManifold I 1 M] [I.Boundaryless] (α : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ chartEuclidTarget (I := I) α) :
    (∀ w : TangentSpace I (chartEuclidParam (I := I) α z),
        chartEuclidDeriv (I := I) α z (chartEuclidDerivInv (I := I) α z w) = w) ∧
      (∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        chartEuclidDerivInv (I := I) α z (chartEuclidDeriv (I := I) α z v) = v) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Φ := chartEuclidParam (I := I) α
  let ψ := chartEuclidCoord (I := I) α
  have hsrc : Φ z ∈ (extChartAt I α).source := (extChartAt I α).map_target hz
  have hΦ_diff : MDifferentiableAt 𝓘(ℝ, F) I Φ z :=
    ((contMDiffOn_chartEuclidParam (I := I) α).contMDiffAt
      ((isOpen_chartEuclidTarget (I := I) α).mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hψ_diff : MDifferentiableAt I 𝓘(ℝ, F) ψ (Φ z) := by
    have h1 : ContMDiffAt I 𝓘(ℝ, E) 1 (extChartAt I α) (Φ z) :=
      (contMDiffOn_extChartAt (I := I) (x := α)).contMDiffAt
        (extChartAt_source (I := I) (x := α) ▸ (isOpen_extChartAt_source α).mem_nhds hsrc)
    exact ((chartEuclidEquiv E).toContinuousLinearMap.contMDiff.contMDiffAt.comp (Φ z)
      h1).mdifferentiableAt one_ne_zero
  have hψΦ : ψ (Φ z) = z := by
    dsimp only [ψ, Φ, chartEuclidParam, chartEuclidCoord]
    rw [(extChartAt I α).right_inv hz, (chartEuclidEquiv E).apply_symm_apply]
  have hid₁ : Φ ∘ ψ =ᶠ[𝓝 (Φ z)] id :=
    Filter.mem_of_superset ((isOpen_extChartAt_source α).mem_nhds hsrc) fun x hx ↦ by
      change (extChartAt I α).symm
        ((chartEuclidEquiv E).symm (chartEuclidEquiv E (extChartAt I α x))) = x
      rw [(chartEuclidEquiv E).symm_apply_apply, (extChartAt I α).left_inv hx]
  have hid₂ : ψ ∘ Φ =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset ((isOpen_chartEuclidTarget (I := I) α).mem_nhds hz) fun y hy ↦ by
      change chartEuclidEquiv E
        (extChartAt I α ((extChartAt I α).symm ((chartEuclidEquiv E).symm y))) = y
      rw [(extChartAt I α).right_inv hy, (chartEuclidEquiv E).apply_symm_apply]
  refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
  · have hΦ_at : HasMFDerivAt 𝓘(ℝ, F) I Φ (ψ (Φ z)) (chartEuclidDeriv (I := I) α z) := by
      rw [hψΦ]; exact hΦ_diff.hasMFDerivAt
    have hc : HasMFDerivAt I I (Φ ∘ ψ) (Φ z)
        ((chartEuclidDeriv (I := I) α z).comp (chartEuclidDerivInv (I := I) α z)) :=
      hΦ_at.comp (Φ z) hψ_diff.hasMFDerivAt
    have hid_d : HasMFDerivAt I I id (Φ z)
        ((chartEuclidDeriv (I := I) α z).comp (chartEuclidDerivInv (I := I) α z)) :=
      hc.congr_of_eventuallyEq hid₁.symm
    have heq : (chartEuclidDeriv (I := I) α z).comp (chartEuclidDerivInv (I := I) α z) =
        ContinuousLinearMap.id ℝ (TangentSpace I (Φ z)) :=
      hid_d.mfderiv.symm.trans (mfderiv_id (I := I))
    exact DFunLike.congr_fun heq w
  · have hψ_at : HasMFDerivAt I 𝓘(ℝ, F) ψ (Φ z) (chartEuclidDerivInv (I := I) α z) :=
      hψ_diff.hasMFDerivAt
    have hc : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) (ψ ∘ Φ) z
        ((chartEuclidDerivInv (I := I) α z).comp (chartEuclidDeriv (I := I) α z)) :=
      hψ_at.comp z hΦ_diff.hasMFDerivAt
    have hid_d : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) id z
        ((chartEuclidDerivInv (I := I) α z).comp (chartEuclidDeriv (I := I) α z)) :=
      hc.congr_of_eventuallyEq hid₂.symm
    have heq : (chartEuclidDerivInv (I := I) α z).comp (chartEuclidDeriv (I := I) α z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) z) :=
      hid_d.mfderiv.symm.trans (mfderiv_id (I := 𝓘(ℝ, F)))
    exact DFunLike.congr_fun heq v

/-- Uniform positive lower and upper bounds on the chart volume density and the operator norms of
`chartEuclidDeriv` and `chartEuclidDerivInv` over any compact subset `K ⊆ chartEuclidTarget α`. -/
theorem exists_chartEuclidParam_bounds [IsManifold I 1 M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hK_sub : K ⊆ chartEuclidTarget (I := I) α) :
    ∃ m_ρ > 0, ∃ M_ρ > 0, ∃ C_v > 0, ∃ C_inv > 0,
      (∀ z ∈ K,
        m_ρ ≤ TauCeti.chartVolumeDensity (I := I) α (chartEuclidParam (I := I) α z) ∧
        TauCeti.chartVolumeDensity (I := I) α (chartEuclidParam (I := I) α z) ≤ M_ρ) ∧
      (∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        ‖chartEuclidDeriv (I := I) α z v‖ ≤ C_v * ‖v‖) ∧
      (∀ z ∈ K, ∀ w : TangentSpace I (chartEuclidParam (I := I) α z),
        ‖chartEuclidDerivInv (I := I) α z w‖ ≤ C_inv * ‖w‖) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Φ := chartEuclidParam (I := I) α
  let U := chartEuclidTarget (I := I) α
  have hU_open : IsOpen U := isOpen_chartEuclidTarget (I := I) α
  have hΦ_c1 : ContMDiffOn 𝓘(ℝ, F) I 1 Φ U := contMDiffOn_chartEuclidParam (I := I) α
  have hρ_cont : ContinuousOn (fun z ↦ TauCeti.chartVolumeDensity (I := I) α (Φ z)) K := by
    have : IsManifold I ((0 : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    refine (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.comp
      (hΦ_c1.continuousOn.mono hK_sub) fun z hz ↦ ?_
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
      show Φ z ∈ (extChartAt I α).source from (extChartAt I α).map_target (hK_sub hz)
  obtain ⟨m_ρ, hm_ρ, M_ρ, hM_ρ, hρ_bd⟩ : ∃ m_ρ > 0, ∃ M_ρ > 0,
      ∀ z ∈ K, m_ρ ≤ TauCeti.chartVolumeDensity (I := I) α (Φ z) ∧
        TauCeti.chartVolumeDensity (I := I) α (Φ z) ≤ M_ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, one_pos, 1, one_pos, fun _ h ↦ h.elim⟩
    · obtain ⟨z₀, hz₀K, hz₀⟩ := hK.exists_isMinOn hKne hρ_cont
      obtain ⟨z₁, _, hz₁⟩ := hK.exists_isMaxOn hKne hρ_cont
      have hpos₀ : 0 < TauCeti.chartVolumeDensity (I := I) α (Φ z₀) :=
        TauCeti.chartVolumeDensity_pos α <| by
          simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
            show Φ z₀ ∈ (extChartAt I α).source from (extChartAt I α).map_target (hK_sub hz₀K)
      exact ⟨_, hpos₀, _, hpos₀.trans_le (hz₁ hz₀K), fun z hz ↦ ⟨hz₀ hz, hz₁ hz⟩⟩
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have hfwd_i (i : Fin (Module.finrank ℝ E)) : ∃ C ≥ 0,
      ∀ z ∈ K, ‖chartEuclidDeriv (I := I) α z (b i)‖ ≤ C := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    · obtain ⟨_, _, hmax⟩ := hK.exists_isMaxOn hKne
        ((hΦ_c1.continuousOn_norm_mfderiv le_rfl hU_open (b i)).mono hK_sub)
      exact ⟨_, norm_nonneg _, fun _ hz ↦ hmax hz⟩
  choose Cf hCf0 hCf using hfwd_i
  let C_v : ℝ := (∑ i, Cf i) + 1
  have hCv_pos : 0 < C_v := by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hCf0 i]
  have hfwd_bd : ∀ z ∈ K, ∀ v : F, ‖chartEuclidDeriv (I := I) α z v‖ ≤ C_v * ‖v‖ := fun z hz v ↦ by
    have hTv : chartEuclidDeriv (I := I) α z v =
        ∑ i, inner ℝ (b i) v • chartEuclidDeriv (I := I) α z (b i) := by
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]; simp_rw [map_smul]
    calc ‖chartEuclidDeriv (I := I) α z v‖
        ≤ ∑ i, ‖inner ℝ (b i) v • chartEuclidDeriv (I := I) α z (b i)‖ := hTv ▸ norm_sum_le _ _
      _ ≤ ∑ i, ‖v‖ * Cf i := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (by simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) v)
            (hCf i z hz) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ i, Cf i) * ‖v‖ := by rw [← Finset.mul_sum]; ring
      _ ≤ C_v * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [C_v]; linarith) (norm_nonneg _)
  obtain ⟨C_inv, hCinv_pos, hinv⟩ : ∃ C_inv > 0, ∀ z ∈ K, ∀ w : TangentSpace I (Φ z),
      ‖chartEuclidDerivInv (I := I) α z w‖ ≤ C_inv * ‖w‖ := by
    have hpair_cont : ContinuousOn (fun p : F × F ↦ ‖chartEuclidDeriv (I := I) α p.1 p.2‖ ^ 2)
        (K ×ˢ Metric.sphere (0 : F) 1) := by
      have hsq_eq : ∀ p : F × F,
          ‖chartEuclidDeriv (I := I) α p.1 p.2‖ ^ 2 =
            ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              inner ℝ (b i) p.2 * inner ℝ (b j) p.2 *
                ((‖chartEuclidDeriv (I := I) α p.1 (b i + b j)‖ ^ 2 -
                  ‖chartEuclidDeriv (I := I) α p.1 (b i - b j)‖ ^ 2) / 4) := fun p ↦ by
        have hTp : chartEuclidDeriv (I := I) α p.1 p.2 =
            ∑ i, inner ℝ (b i) p.2 • chartEuclidDeriv (I := I) α p.1 (b i) := by
          conv_lhs => rw [← b.sum_repr' p.2]
          rw [map_sum]; simp_rw [map_smul]
        rw [← real_inner_self_eq_norm_sq, hTp, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
        have hpol : inner ℝ (chartEuclidDeriv (I := I) α p.1 (b i))
              (chartEuclidDeriv (I := I) α p.1 (b j)) =
            (‖chartEuclidDeriv (I := I) α p.1 (b i + b j)‖ ^ 2 -
              ‖chartEuclidDeriv (I := I) α p.1 (b i - b j)‖ ^ 2) / 4 := by
          rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring
        rw [hpol]; ring
      have hcont_ij (i j : Fin (Module.finrank ℝ E)) :
          ContinuousOn (fun p : F × F ↦
            inner ℝ (b i) p.2 * inner ℝ (b j) p.2 *
              ((‖chartEuclidDeriv (I := I) α p.1 (b i + b j)‖ ^ 2 -
                ‖chartEuclidDeriv (I := I) α p.1 (b i - b j)‖ ^ 2) / 4))
            (K ×ˢ Metric.sphere (0 : F) 1) :=
        (((continuous_const.inner continuous_snd).mul
          (continuous_const.inner continuous_snd)).continuousOn).mul
          (((((hΦ_c1.continuousOn_norm_mfderiv le_rfl hU_open (b i + b j)).mono hK_sub).comp
              (continuous_fst.continuousOn (s := K ×ˢ Metric.sphere (0 : F) 1))
              fun _ hp ↦ hp.1).pow 2 |>.sub
            ((((hΦ_c1.continuousOn_norm_mfderiv le_rfl hU_open (b i - b j)).mono hK_sub).comp
              (continuous_fst.continuousOn (s := K ×ˢ Metric.sphere (0 : F) 1))
              fun _ hp ↦ hp.1).pow 2)).div_const 4)
      exact ContinuousOn.congr (by fun_prop (disch := assumption)) fun p _ ↦ hsq_eq p
    rcases (K ×ˢ Metric.sphere (0 : F) 1).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun z hz w ↦ ?_⟩
      let v : F := chartEuclidDerivInv (I := I) α z w
      rcases eq_or_ne v 0 with hv0 | hvne
      · change ‖v‖ ≤ 1 * ‖w‖; rw [hv0, norm_zero]; positivity
      · exfalso
        have hmem : (z, ‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : F) 1 :=
          ⟨hz, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hvne)]⟩
        rw [hemp] at hmem; exact hmem
    · obtain ⟨⟨z₀, v₀⟩, hz₀v₀, hmin⟩ :=
        (hK.prod (isCompact_sphere (0 : F) 1)).exists_isMinOn hne hpair_cont
      have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hz₀v₀.2
      have hc_pos : 0 < ‖chartEuclidDeriv (I := I) α z₀ v₀‖ := norm_pos_iff.2 fun h0 ↦ by
        have h1 := (chartEuclidDeriv_inv (I := I) α (hK_sub hz₀v₀.1)).2 v₀
        rw [h0, map_zero] at h1; rw [← h1, norm_zero] at hv₀_norm; norm_num at hv₀_norm
      refine ⟨‖chartEuclidDeriv (I := I) α z₀ v₀‖⁻¹, inv_pos.2 hc_pos, fun z hz w ↦ ?_⟩
      let v : F := chartEuclidDerivInv (I := I) α z w
      change ‖v‖ ≤ ‖chartEuclidDeriv (I := I) α z₀ v₀‖⁻¹ * ‖w‖
      rcases eq_or_ne v 0 with hv0 | hvne
      · rw [hv0, norm_zero]; positivity
      · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hvne
        let u : F := ‖v‖⁻¹ • v
        have hmem_zu : (z, u) ∈ K ×ˢ Metric.sphere (0 : F) 1 :=
          ⟨hz, by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']⟩
        have hmin_le := hmin hmem_zu
        simp only [mem_ofPred_eq] at hmin_le
        have hnorm_u : ‖chartEuclidDeriv (I := I) α z u‖ = ‖v‖⁻¹ * ‖w‖ := by
          simp only [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnv.le)]
          rw [show chartEuclidDeriv (I := I) α z v = w from
            (chartEuclidDeriv_inv (I := I) α (hK_sub hz)).1 w]
        have hle_c : ‖chartEuclidDeriv (I := I) α z₀ v₀‖ ≤ ‖v‖⁻¹ * ‖w‖ := by
          rw [← hnorm_u]; nlinarith [norm_nonneg (chartEuclidDeriv (I := I) α z u), hc_pos]
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos]
        have hmul := mul_le_mul_of_nonneg_left hle_c hnv.le
        rw [← mul_assoc, mul_inv_cancel₀ hnv.ne', one_mul] at hmul; linarith
  exact ⟨m_ρ, hm_ρ, M_ρ, hM_ρ, C_v, hCv_pos, C_inv, hCinv_pos, hρ_bd, hfwd_bd, hinv⟩

/-- Change-of-variables identity for Lebesgue integrals over `chartEuclidParam α '' Ω` for any
measurable set `Ω ⊆ chartEuclidTarget α`. -/
theorem setLIntegral_chartEuclidParam_eq [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MeasurableSet Ω) (hΩ_sub : Ω ⊆ chartEuclidTarget (I := I) α) (φ : M → ℝ≥0∞) :
    ∫⁻ x in chartEuclidParam (I := I) α '' Ω, φ x ∂TauCeti.riemannianVolume I M =
      ∫⁻ z in Ω, ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α
          (chartEuclidParam (I := I) α z)) *
        φ (chartEuclidParam (I := I) α z) ∂volume := by
  classical
  let : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
  have : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
  let L := chartEuclidEquiv E
  let s : Set M := chartEuclidParam (I := I) α '' Ω
  have hs_eq : s = (extChartAt I α).source ∩ chartEuclidCoord (I := I) α ⁻¹' Ω := by
    ext x
    refine ⟨?_, fun ⟨hx_src, hx_Ω⟩ ↦ ⟨chartEuclidCoord (I := I) α x, hx_Ω, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      have hzt : (L.symm z) ∈ (extChartAt I α).target := hΩ_sub hz
      refine ⟨(extChartAt I α).map_target hzt, ?_⟩
      change L (extChartAt I α ((extChartAt I α).symm (L.symm z))) ∈ Ω
      rw [(extChartAt I α).right_inv hzt, L.apply_symm_apply]
      exact hz
    · change (extChartAt I α).symm (L.symm (L (extChartAt I α x))) = x
      rw [L.symm_apply_apply, (extChartAt I α).left_inv hx_src]
  have hs_sub : s ⊆ (chartAt H α).source := by
    rw [hs_eq, ← extChartAt_source (I := I)]
    exact inter_subset_left
  have hs_meas : MeasurableSet s := by
    let U : Set M := (extChartAt I α).source
    let g : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      U.piecewise (chartEuclidCoord (I := I) α) (fun _ ↦ 0)
    have hg_meas : Measurable g :=
      ContinuousOn.measurable_piecewise
        (L.continuous.comp_continuousOn (continuousOn_extChartAt α))
        continuousOn_const (isOpen_extChartAt_source α).measurableSet
    have hseq : s = U ∩ g ⁻¹' Ω := by
      rw [hs_eq]; ext x
      simp only [mem_inter_iff, mem_preimage, U]
      exact and_congr_right fun hx ↦ by
        change chartEuclidCoord (I := I) α x ∈ Ω ↔
          U.piecewise (chartEuclidCoord (I := I) α) (fun _ ↦ 0) x ∈ Ω
        rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact hseq ▸ (isOpen_extChartAt_source α).measurableSet.inter (hg_meas hΩ)
  let ΩE : Set E := L.symm '' Ω
  have hΩE_eq : ΩE = L ⁻¹' Ω := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨L y, hy, L.symm_apply_apply y⟩⟩
    rintro ⟨z, hz, rfl⟩; simpa using hz
  have hΩE_meas : MeasurableSet ΩE := hΩE_eq ▸ hΩ.preimage L.continuous.measurable
  have himg : (extChartAt I α) '' s = ΩE := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, ((extChartAt I α).right_inv (hΩ_sub hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨chartEuclidParam (I := I) α z, ⟨z, hz, rfl⟩,
        (extChartAt I α).right_inv (hΩ_sub hz)⟩
  rw [TauCeti.setLIntegral_riemannianVolume_of_subset hs_sub hs_meas φ, himg]
  have hmp := measurePreserving_chartEuclidEquiv_symm (E := E)
  have hpre_Ω : L.symm ⁻¹' ΩE = Ω := by
    ext z; simp [hΩE_eq]
  rw [← hmp.map_eq, Measure.restrict_map L.symm.continuous.measurable hΩE_meas, hpre_Ω]
  exact lintegral_map_equiv _ L.symm.toHomeomorph.toMeasurableEquiv

/-- Upper bound comparing a Euclidean chart Lebesgue integral to the global Riemannian volume
integral whenever the chart volume density is bounded below by `m_ρ > 0` on `Ω`. -/
theorem setLIntegral_chartEuclidParam_le [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MeasurableSet Ω) (hΩ_sub : Ω ⊆ chartEuclidTarget (I := I) α)
    {m_ρ : ℝ} (hm_ρ : 0 < m_ρ)
    (hρ : ∀ z ∈ Ω,
      m_ρ ≤ TauCeti.chartVolumeDensity (I := I) α (chartEuclidParam (I := I) α z))
    (φ : M → ℝ≥0∞) :
    ∫⁻ z in Ω, φ (chartEuclidParam (I := I) α z) ∂volume ≤
      ENNReal.ofReal m_ρ⁻¹ * ∫⁻ x, φ x ∂TauCeti.riemannianVolume I M := by
  calc ∫⁻ z in Ω, φ (chartEuclidParam (I := I) α z) ∂volume
      ≤ ∫⁻ z in Ω, ENNReal.ofReal m_ρ⁻¹ *
          (ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α
            (chartEuclidParam (I := I) α z)) *
            φ (chartEuclidParam (I := I) α z)) ∂volume := by
        refine setLIntegral_mono' hΩ fun z hz ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 ?_)
        rw [inv_mul_eq_div, one_le_div hm_ρ]
        exact hρ z hz
    _ = ENNReal.ofReal m_ρ⁻¹ *
          ∫⁻ x in chartEuclidParam (I := I) α '' Ω, φ x ∂TauCeti.riemannianVolume I M := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_chartEuclidParam_eq α hΩ hΩ_sub]
    _ ≤ ENNReal.ofReal m_ρ⁻¹ * ∫⁻ x, φ x ∂TauCeti.riemannianVolume I M :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le

/-- A `dV`-almost-everywhere property on `M` pulls back to a Lebesgue-almost-everywhere property on
any open relatively compact subset `Ω` with `closure Ω ⊆ chartEuclidTarget α`. -/
theorem ae_chartEuclidParam_of_ae [IsManifold I 1 M] [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : IsOpen Ω) (hΩ_cpt : IsCompact (closure Ω))
    (hΩ_sub : closure Ω ⊆ chartEuclidTarget (I := I) α)
    {P : M → Prop} (hP : ∀ᵐ x ∂TauCeti.riemannianVolume I M, P x) :
    ∀ᵐ z ∂(volume.restrict Ω), P (chartEuclidParam (I := I) α z) := by
  obtain ⟨m_ρ, hm_ρ, _, _, _, _, _, _, hρ_bd, _, _⟩ :=
    exists_chartEuclidParam_bounds (I := I) α hΩ_cpt hΩ_sub
  let E_null : Set M := toMeasurable (TauCeti.riemannianVolume I M) {x | ¬ P x}
  have hE0 : TauCeti.riemannianVolume I M E_null = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hP
  have h0 : ∫⁻ z in Ω, E_null.indicator 1 (chartEuclidParam (I := I) α z) ∂volume = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (setLIntegral_chartEuclidParam_le α hΩ.measurableSet (subset_closure.trans hΩ_sub) hm_ρ
      (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (E_null.indicator 1)).trans ?_
    rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), hE0, mul_zero]
  have hmeas_ind : AEMeasurable
      (fun z ↦ E_null.indicator (1 : M → ℝ≥0∞) (chartEuclidParam (I := I) α z))
      (volume.restrict Ω) :=
    (measurable_one.indicator (measurableSet_toMeasurable _ _)).comp_aemeasurable
      (((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono
        (subset_closure.trans hΩ_sub)).aemeasurable hΩ.measurableSet)
  filter_upwards [(lintegral_eq_zero_iff' hmeas_ind).1 h0] with z hz
  by_contra hnot
  have hmem : chartEuclidParam (I := I) α z ∈ E_null := subset_toMeasurable _ _ hnot
  simp [Set.indicator_of_mem hmem] at hz

/-- A Lebesgue-almost-everywhere property on a measurable subset `Ω ⊆ chartEuclidTarget α` pushes
forward to a `dV`-almost-everywhere property on `chartEuclidParam α '' Ω`. -/
theorem ae_chartEuclidParam_image_of_ae [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MeasurableSet Ω) (hΩ_sub : Ω ⊆ chartEuclidTarget (I := I) α)
    {P : M → Prop} (hP : ∀ᵐ z ∂(volume.restrict Ω), P (chartEuclidParam (I := I) α z)) :
    ∀ᵐ x ∂TauCeti.riemannianVolume I M,
      x ∈ chartEuclidParam (I := I) α '' Ω → P x := by
  classical
  let N : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    toMeasurable (volume.restrict Ω) {z | ¬ P (chartEuclidParam (I := I) α z)}
  have hN0 : volume.restrict Ω N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hP
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  let S : Set M := chartEuclidParam (I := I) α '' (Ω ∩ N)
  have hS_meas : MeasurableSet S := by
    let U : Set M := (extChartAt I α).source
    let g : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      U.piecewise (chartEuclidCoord (I := I) α) (fun _ ↦ 0)
    have hg_meas : Measurable g :=
      ContinuousOn.measurable_piecewise
        ((chartEuclidEquiv E).continuous.comp_continuousOn (continuousOn_extChartAt α))
        continuousOn_const (isOpen_extChartAt_source α).measurableSet
    have hSeq : S = U ∩ g ⁻¹' (Ω ∩ N) := by
      ext x
      refine ⟨?_, fun ⟨hxU, hxg⟩ ↦ ⟨chartEuclidCoord (I := I) α x, ?_, ?_⟩⟩
      · rintro ⟨z, ⟨hzΩ, hzN⟩, rfl⟩
        have hzt : (chartEuclidEquiv E).symm z ∈ (extChartAt I α).target := hΩ_sub hzΩ
        have hxU : chartEuclidParam (I := I) α z ∈ U := (extChartAt I α).map_target hzt
        refine ⟨hxU, ?_⟩
        dsimp only [g]
        rw [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hxU]
        have hcc : chartEuclidCoord (I := I) α (chartEuclidParam (I := I) α z) = z := by
          dsimp only [chartEuclidCoord, chartEuclidParam]
          rw [(extChartAt I α).right_inv hzt, (chartEuclidEquiv E).apply_symm_apply]
        exact hcc.symm ▸ ⟨hzΩ, hzN⟩
      · dsimp only [g] at hxg
        rwa [mem_preimage, Set.piecewise_eq_of_mem _ _ _ hxU] at hxg
      · dsimp only [chartEuclidParam, chartEuclidCoord]
        rw [(chartEuclidEquiv E).symm_apply_apply, (extChartAt I α).left_inv hxU]
    exact hSeq ▸ (isOpen_extChartAt_source α).measurableSet.inter (hg_meas (hΩ.inter hN_meas))
  have hS0 : TauCeti.riemannianVolume I M S = 0 := by
    rw [← lintegral_indicator_one hS_meas, ← setLIntegral_eq_of_support_subset
      (s := chartEuclidParam (I := I) α '' Ω) (fun x hx ↦ by
        simp only [Function.mem_support, Set.indicator_apply_ne_zero] at hx
        obtain ⟨z, hz, rfl⟩ := hx.1
        exact ⟨z, hz.1, rfl⟩),
      setLIntegral_chartEuclidParam_eq α hΩ hΩ_sub]
    have hae : (fun z ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α
          (chartEuclidParam (I := I) α z)) * S.indicator 1 (chartEuclidParam (I := I) α z))
        =ᵐ[volume.restrict Ω] fun _ ↦ 0 := by
      filter_upwards [compl_mem_ae_iff.2 hN0, ae_restrict_mem hΩ] with z hz hzΩ
      have hnotS : chartEuclidParam (I := I) α z ∉ S := fun ⟨z', hz', heq⟩ ↦ by
        have hcz : chartEuclidCoord (I := I) α (chartEuclidParam (I := I) α z) = z := by
          dsimp only [chartEuclidCoord, chartEuclidParam]
          rw [(extChartAt I α).right_inv (hΩ_sub hzΩ), (chartEuclidEquiv E).apply_symm_apply]
        have hcz' : chartEuclidCoord (I := I) α (chartEuclidParam (I := I) α z') = z' := by
          dsimp only [chartEuclidCoord, chartEuclidParam]
          rw [(extChartAt I α).right_inv (hΩ_sub hz'.1), (chartEuclidEquiv E).apply_symm_apply]
        have hzz' : z = z' := by rw [← hcz, ← heq, hcz']
        exact hz (hzz' ▸ hz'.2)
      simp [Set.indicator_of_notMem hnotS]
    rw [lintegral_congr_ae hae, lintegral_zero]
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hS0
  simp only [mem_ofPred_eq, not_imp] at hx
  obtain ⟨z, hzΩ, rfl⟩ := hx.1
  exact ⟨z, ⟨hzΩ, subset_toMeasurable _ _ hx.2⟩, rfl⟩

end ChartCoordinates

/-! ### 2. Parallel-line curve-modulus lemma and linewise AC differentiation -/

section ParallelLines

private lemma le_one_add_rpow {p : ℝ} (hp : 1 ≤ p) (x : ℝ≥0∞) : x ≤ 1 + x ^ p := by
  rcases le_total x 1 with hx | hx
  · exact hx.trans le_self_add
  · calc x = x ^ (1 : ℝ) := (ENNReal.rpow_one x).symm
      _ ≤ x ^ p := ENNReal.rpow_le_rpow_of_exponent_le hx hp
      _ ≤ 1 + x ^ p := le_add_self

private lemma ae_abs_deriv_le_of_edist_le_lintegral {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    {m : ℝ → ℝ≥0∞} (hm_meas : AEMeasurable m (volume.restrict (Ioc a b)))
    (hm_fin : ∫⁻ t in Ioc a b, m t < ⊤)
    (hle : ∀ t₁ t₂ : ℝ, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
      edist (f t₁) (f t₂) ≤ ∫⁻ t in Ioc t₁ t₂, m t) :
    AbsolutelyContinuousOnInterval f a b ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), ‖deriv f t‖ₑ ≤ m t := by
  have hac : AbsolutelyContinuousOnInterval f a b := by
    refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral (m := m) ?_
      fun s hs u hu ↦ ?_
    · rw [uIoc_of_le hab.le]; exact hm_fin.ne
    · rw [uIcc_of_le hab.le] at hs hu
      rcases le_total s u with hsu | hus
      · rw [uIoc_of_le hsu]; exact hle s u hs.1 hsu hu.2
      · rw [edist_comm, uIoc_comm, uIoc_of_le hus]; exact hle u s hu.1 hus hs.2
  refine ⟨hac, ?_⟩
  let mR : ℝ → ℝ := fun t ↦ (m t).toReal
  have hm_lt : ∀ᵐ t ∂volume.restrict (Ioc a b), m t < ⊤ := ae_lt_top' hm_meas hm_fin.ne
  have hmR_int : IntegrableOn mR (Ioc a b) volume :=
    integrable_toReal_of_lintegral_ne_top hm_meas hm_fin.ne
  have hmR_ii : IntervalIntegrable mR volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hmR_int
  have hsub_le : ∀ t₁ t₂ : ℝ, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
      |f t₂ - f t₁| ≤ ∫ t in t₁..t₂, mR t := fun t₁ t₂ h1 h12 h2 ↦ by
    have hfin12 : ∫⁻ t in Ioc t₁ t₂, m t ≠ ⊤ :=
      ((lintegral_mono_set (Ioc_subset_Ioc h1 h2)).trans_lt hm_fin).ne
    have h1' : |f t₂ - f t₁| = (edist (f t₁) (f t₂)).toReal := by
      rw [edist_dist, Real.dist_eq, abs_sub_comm, ENNReal.toReal_ofReal (abs_nonneg _)]
    have h2' : ∫ t in t₁..t₂, mR t = (∫⁻ t in Ioc t₁ t₂, m t).toReal := by
      rw [intervalIntegral.integral_of_le h12]
      exact integral_toReal (hm_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc h1 h2)
        le_rfl)) (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h1 h2) hm_lt)
    rw [h1', h2']
    exact ENNReal.toReal_mono hfin12 (hle t₁ t₂ h1 h12 h2)
  have hmono_pos : MonotoneOn (fun x ↦ (∫ s in a..x, mR s) - f x) (Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hmR_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht₁)))
      (hmR_ii.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht₁) (Icc_subset_uIcc ht₂)))
    have hbd := (le_abs_self (f t₂ - f t₁)).trans (hsub_le t₁ t₂ ht₁.1 h12 ht₂.2)
    linarith
  have hmono_neg : MonotoneOn (fun x ↦ (∫ s in a..x, mR s) + f x) (Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hmR_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht₁)))
      (hmR_ii.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht₁) (Icc_subset_uIcc ht₂)))
    have hbd := (neg_le_abs (f t₂ - f t₁)).trans (hsub_le t₁ t₂ ht₁.1 h12 ht₂.2)
    linarith
  have hderiv_nonneg : ∀ {G : ℝ → ℝ} {d t : ℝ}, MonotoneOn G (Icc a b) →
      HasDerivAt G d t → t ∈ Ioo a b → 0 ≤ d := fun {G d t} hG hGd ht ↦ by
    have htend : Tendsto (slope G t) (𝓝[>] t) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope_left_right.1 hGd).2
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hG (Ioo_subset_Icc_self ht)
      ⟨ht.1.le.trans hs.1.le, hs.2.le⟩ hs.1.le)) (sub_nonneg.2 hs.1.le)
  have hIoo_ae : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hdiff_f : ∀ᵐ t ∂volume.restrict (Ioc a b), DifferentiableAt ℝ f t := by
    filter_upwards [ae_restrict_of_ae hac.ae_differentiableAt, ae_restrict_mem measurableSet_Ioc]
      with t ht hmem
    exact ht (Icc_subset_uIcc (Ioc_subset_Icc_self hmem))
  have hdiff_int : ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt (fun x ↦ ∫ s in a..x, mR s) (mR t) t := by
    filter_upwards [ae_restrict_of_ae hmR_ii.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    exact ht (Icc_subset_uIcc (Ioc_subset_Icc_self hmem)) a left_mem_uIcc
  filter_upwards [hm_lt, hIoo_ae, hdiff_f, hdiff_int] with t hmt htIoo hft hint_t
  have h1 : 0 ≤ mR t - deriv f t := hderiv_nonneg hmono_pos (hint_t.sub hft.hasDerivAt) htIoo
  have h2 : 0 ≤ mR t + deriv f t := hderiv_nonneg hmono_neg (hint_t.add hft.hasDerivAt) htIoo
  have habs : |deriv f t| ≤ mR t := abs_le.2 ⟨by linarith, by linarith⟩
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal habs).trans_eq (ENNReal.ofReal_toReal hmt.ne)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma metricDerivative_chartLine (α : M)
    {e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    {y : (ℝ ∙ e)ᗮ} {a b s : ℝ}
    (hz : (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) + ((1 - s) * a + s * b) • e ∈
      chartEuclidTarget (I := I) α) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let line : ℝ → F := fun r ↦ (y : F) + ((1 - r) * a + r * b) • e
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 (fun r ↦ chartEuclidParam (I := I) α (line r)) s ∧
      TauCeti.metricDerivative (fun r ↦ chartEuclidParam (I := I) α (line r)) s =
        ENNReal.ofReal |b - a| * ‖chartEuclidDeriv (I := I) α (line s) e‖ₑ := by
  intro F line
  let Φ := chartEuclidParam (I := I) α
  have hline_deriv : HasDerivAt line ((b - a) • e) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * a + r * b) (b - a) s := by
      have haff : HasDerivAt (fun r : ℝ ↦ (b - a) * r + a) (b - a) s := by
        simpa using ((hasDerivAt_id s).const_mul (b - a)).add_const a
      exact haff.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)
    exact (h1.smul_const e).const_add (y : F)
  have hline_c1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 line s :=
    ((contDiff_const.add (((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const) |>.smul contDiff_const)).contMDiff).contMDiffAt
  have hΦ_at : ContMDiffAt 𝓘(ℝ, F) I 1 Φ (line s) :=
    (contMDiffOn_chartEuclidParam (I := I) α).contMDiffAt
      ((isOpen_chartEuclidTarget (I := I) α).mem_nhds hz)
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 (Φ ∘ line) s := hΦ_at.comp s hline_c1
  refine ⟨hγ_at, ?_⟩
  rw [show (fun r ↦ chartEuclidParam (I := I) α (line r)) = Φ ∘ line from rfl,
    metricDerivative_eq_enorm_curveVelocity hγ_at, curveVelocity_apply]
  have hcomp := (hΦ_at.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp s
    (hline_c1.mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [hcomp.mfderiv]
  have hld : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) line s (1 : TangentSpace 𝓘(ℝ, ℝ) s) : F) = (b - a) • e := by
    rw [mfderiv_eq_fderiv, hline_deriv.hasFDerivAt.fderiv]
    change (1 : ℝ) • ((b - a) • e) = (b - a) • e
    exact one_smul ℝ _
  change ‖chartEuclidDeriv (I := I) α (line s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) line s (1 : TangentSpace 𝓘(ℝ, ℝ) s))‖ₑ = _
  rw [hld, map_smul, eNorm_smul, ← ofReal_norm, Real.norm_eq_abs]

private lemma ae_notMem_of_curveModulus_eq_zero {p : ℝ} (hp : 1 ≤ p) (α : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ_open : IsOpen Ω) (hΩ_cpt : IsCompact (closure Ω))
    (hΩ_sub : closure Ω ⊆ chartEuclidTarget (I := I) α)
    {e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (he : ‖e‖ = 1)
    {a b : ℝ} (hab : a < b) {Q : Set (ℝ ∙ e)ᗮ}
    (hQ : ∀ y ∈ Q, ∀ t ∈ Icc a b,
      (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) + t • e ∈ Ω)
    {Γ : Set (ℝ → M)} (hΓ : curveModulus p (TauCeti.riemannianVolume I M) Γ = 0) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ Q →
      (fun s : ℝ ↦ chartEuclidParam (I := I) α
        ((y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) + ((1 - s) * a + s * b) • e)) ∉ Γ := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Φ := chartEuclidParam (I := I) α
  obtain ⟨ρ, hρ_meas, hρ_lp, hρ_top⟩ := (curveModulus_eq_zero_iff hp).1 hΓ
  obtain ⟨m_ρ, hm_ρ, _, _, C_v, hCv_pos, _, _, hρ_bd, hfwd_bd, _⟩ :=
    exists_chartEuclidParam_bounds (I := I) α hΩ_cpt hΩ_sub
  have hΩ_t : Ω ⊆ chartEuclidTarget (I := I) α := subset_closure.trans hΩ_sub
  have hρ_Ω : ∫⁻ z in Ω, ρ (Φ z) ^ p ∂volume < ⊤ := by
    refine (setLIntegral_chartEuclidParam_le (I := I) α hΩ_open.measurableSet hΩ_t hm_ρ
      (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (fun x ↦ ρ x ^ p)).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hρ_lp
  let g : F → ℝ≥0∞ := Ω.indicator (fun z ↦ ρ (Φ z) ^ p)
  have hg_meas : AEMeasurable g volume := by
    have hΦ_meas : AEMeasurable Φ (volume.restrict Ω) :=
      ((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono hΩ_t).aemeasurable
        hΩ_open.measurableSet
    exact (aemeasurable_indicator_iff hΩ_open.measurableSet).2
      ((hρ_meas.pow_const p).comp_aemeasurable hΦ_meas)
  have htonelli : ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ, g ((y : F) + t • e) ∂volume < ⊤ := by
    rw [← TauCeti.lintegral_eq_lintegral_lintegral_line e he hg_meas,
      lintegral_indicator hΩ_open.measurableSet]
    exact hρ_Ω
  have hae_fin : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∫⁻ t : ℝ, g ((y : F) + t • e) ∂volume < ⊤ :=
    ae_lt_top' (TauCeti.aemeasurable_lintegral_line e he hg_meas) htonelli.ne
  filter_upwards [hae_fin] with y hy_fin hyQ hmem
  have hIoc_p : ∫⁻ t in Ioc a b, ρ (Φ ((y : F) + t • e)) ^ p ∂volume < ⊤ := by
    refine lt_of_le_of_lt ?_ hy_fin
    calc ∫⁻ t in Ioc a b, ρ (Φ ((y : F) + t • e)) ^ p ∂volume
        = ∫⁻ t in Ioc a b, g ((y : F) + t • e) ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
            (Set.indicator_of_mem (hQ y hyQ t (Ioc_subset_Icc_self ht))
              (fun z ↦ ρ (Φ z) ^ p)).symm
      _ ≤ ∫⁻ t : ℝ, g ((y : F) + t • e) ∂volume := setLIntegral_le_lintegral _ _
  have hIoc_1 : ∫⁻ t in Ioc a b, ρ (Φ ((y : F) + t • e)) ∂volume < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ le_one_add_rpow hp _) ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hIoc_p⟩
  let γ : ℝ → M := fun s ↦ Φ ((y : F) + ((1 - s) * a + s * b) • e)
  have hmd_le : ∀ s ∈ Ioc (0 : ℝ) 1,
      TauCeti.metricDerivative γ s ≤ ENNReal.ofReal (C_v * (b - a)) := fun s hs ↦ by
    set t := (1 - s) * a + s * b
    have ht_mem : t ∈ Icc a b := ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hz_mem : (y : F) + t • e ∈ Ω := hQ y hyQ t ht_mem
    have hmd := (metricDerivative_chartLine (I := I) α (y := y) (a := a) (b := b) (s := s)
      (hΩ_t hz_mem)).2
    rw [hmd, abs_of_pos (sub_pos.2 hab), ← ofReal_norm,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hab.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := hfwd_bd _ (subset_closure hz_mem) e
    rw [he, mul_one] at hbd
    nlinarith [sub_nonneg.2 hab.le]
  have htop_γ := hρ_top γ hmem
  have hfin_γ : ∫⁻ s in Ioc (0 : ℝ) 1, ρ (γ s) * TauCeti.metricDerivative γ s < ⊤ := by
    have hc : 0 < b - a := sub_pos.2 hab
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ρ (γ s) * TauCeti.metricDerivative γ s
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ρ (γ s) * ENNReal.ofReal (C_v * (b - a)) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc fun s hs ↦ mul_le_mul_right (hmd_le s hs) _
      _ = ENNReal.ofReal (C_v * (b - a)) * ∫⁻ s in Ioc (0 : ℝ) 1,
            ρ (Φ ((y : F) + ((b - a) * s + a) • e)) ∂volume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [mul_comm]
          have hlin : (1 - s) * a + s * b = (b - a) * s + a := by ring
          simp only [γ, hlin]
      _ = ENNReal.ofReal C_v * ∫⁻ t in Ioc a b, ρ (Φ ((y : F) + t • e)) ∂volume := by
          rw [← uIoc_of_le (zero_le_one' ℝ),
            TauCeti.setLIntegral_comp_mul_add_uIoc
              (fun t ↦ ρ (Φ ((y : F) + t • e))) hc.ne' a 0 1]
          have h0 : (b - a) * 0 + a = a := by ring
          have h1 : (b - a) * 1 + a = b := by ring
          have hcancel : ENNReal.ofReal (C_v * (b - a)) * ENNReal.ofReal |(b - a)⁻¹| =
              ENNReal.ofReal C_v := by
            rw [abs_of_pos (inv_pos.2 hc),
              ← ENNReal.ofReal_mul (mul_nonneg hCv_pos.le hc.le),
              mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
          rw [h0, h1, uIoc_of_le hab.le, ← mul_assoc, hcancel]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hIoc_1
  exact hfin_γ.ne htop_γ

/-- On any chart ball `B(z₀, r)` with `closure (B(z₀, 2r)) ⊆ chartEuclidTarget α`, a function
`u ∈ L^p(M)` with a measurable `L^p` `p`-weak upper gradient `h_m` (`1 ≤ p`) admits along any unit
direction `e` an `L^p` weak directional derivative `w_e` on `B(z₀, r)` satisfying
`‖w_e z‖ₑ ≤ h_m (chartEuclidParam α z) * ‖chartEuclidDeriv α z e‖ₑ` almost everywhere. -/
theorem chartBall_weakLineDeriv_of_isWeakUpperGradient {p : ℝ} (hp : 1 ≤ p) {u : M → ℝ}
    (hu_lp : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume I M))
    {h_m : M → ℝ≥0∞} (hhm_meas : Measurable h_m)
    (hhm_lp : ∫⁻ x, h_m x ^ p ∂(TauCeti.riemannianVolume I M) < ⊤)
    (hhm_wug : IsWeakUpperGradient p (TauCeti.riemannianVolume I M) u h_m)
    (α : M) {z₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hball : closure (Metric.ball z₀ (2 * r)) ⊆ chartEuclidTarget (I := I) α)
    {e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (he : ‖e‖ = 1) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let Ω : Opens F := ⟨Metric.ball z₀ r, isOpen_ball⟩
    let u_loc : F → ℝ := fun z ↦ u (chartEuclidParam (I := I) α z)
    ∃ w_e : F → ℝ,
      MemLp w_e (ENNReal.ofReal p) (volume.restrict (Ω : Set F)) ∧
      TauCeti.HasWeakLineDerivOn volume Ω u_loc w_e e ∧
      ∀ᵐ z ∂(volume.restrict (Ω : Set F)),
        ‖w_e z‖ₑ ≤ h_m (chartEuclidParam (I := I) α z) *
          ‖chartEuclidDeriv (I := I) α z e‖ₑ := by
  intro F Ω u_loc
  let dV := TauCeti.riemannianVolume I M
  let Φ := chartEuclidParam (I := I) α
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have h2r_cpt : IsCompact (closure (Metric.ball z₀ (2 * r))) :=
    (isCompact_closedBall z₀ (2 * r)).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have h2r_t : Metric.ball z₀ (2 * r) ⊆ chartEuclidTarget (I := I) α :=
    subset_closure.trans hball
  have hr_sub : Metric.ball z₀ r ⊆ Metric.ball z₀ (2 * r) := Metric.ball_subset_ball (by linarith)
  obtain ⟨m_ρ, hm_ρ, _, _, C_v, hCv_pos, _, _, hρ_bd, hfwd_bd, _⟩ :=
    exists_chartEuclidParam_bounds (I := I) α h2r_cpt hball
  let y₀ : (ℝ ∙ e)ᗮ := ((TauCeti.orthogonalLineEquiv e he).symm z₀).1
  let t₀ : ℝ := ((TauCeti.orthogonalLineEquiv e he).symm z₀).2
  have hz₀_eq : (y₀ : F) + t₀ • e = z₀ := by
    rw [← TauCeti.orthogonalLineEquiv_apply e he y₀ t₀]
    exact (TauCeti.orthogonalLineEquiv e he).apply_symm_apply z₀
  have hpyth (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
      ‖((y : F) + t • e) - z₀‖ ^ 2 = ‖y - y₀‖ ^ 2 + (t - t₀) ^ 2 := by
    have hsplit : ((y : F) + t • e) - z₀ = (((y - y₀ : (ℝ ∙ e)ᗮ) : F)) + (t - t₀) • e := by
      rw [← hz₀_eq]; simp [sub_smul]; abel
    have horth : inner ℝ (((y - y₀ : (ℝ ∙ e)ᗮ) : F)) ((t - t₀) • e) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 (y - y₀).property _
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, he,
      mul_one, sq_abs]
    rfl
  let Q : Set (ℝ ∙ e)ᗮ := {y | ‖y - y₀‖ < r}
  set a : ℝ := t₀ - r
  set b : ℝ := t₀ + r
  have hab : a < b := by dsimp [a, b]; linarith
  have hQ_sub : ∀ y ∈ Q, ∀ t ∈ Icc a b,
      (y : F) + t • e ∈ Metric.ball z₀ (2 * r) := fun y hy t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hy' : ‖y - y₀‖ < r := hy
    have ht' : |t - t₀| ≤ r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsq : ‖((y : F) + t • e) - z₀‖ ^ 2 < (2 * r) ^ 2 := by
      rw [hpyth]
      have h1 : ‖y - y₀‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (y - y₀)]) hy'
      have h2 : (t - t₀) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (t - t₀)]) ht'
      nlinarith
    nlinarith [norm_nonneg (((y : F) + t • e) - z₀)]
  have hball_sub : ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ),
      (y : F) + t • e ∈ Metric.ball z₀ r → y ∈ Q ∧ t ∈ Ioo a b := fun y t hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hsq : ‖y - y₀‖ ^ 2 + (t - t₀) ^ 2 < r ^ 2 := by
      rw [← hpyth]; exact sq_lt_sq' (by linarith [norm_nonneg (((y : F) + t • e) - z₀)]) hz
    have hy' : ‖y - y₀‖ < r := by nlinarith [norm_nonneg (y - y₀), sq_nonneg (t - t₀)]
    have ht1 : a < t := by dsimp [a]; nlinarith [sq_nonneg ‖y - y₀‖]
    have ht2 : t < b := by dsimp [b]; nlinarith [sq_nonneg ‖y - y₀‖]
    exact ⟨hy', ht1, ht2⟩
  let Γ_top : Set (ℝ → M) :=
    {γ | ∫⁻ s in Ioc (0 : ℝ) 1, h_m (γ s) * TauCeti.metricDerivative γ s = ⊤}
  let Γ_sub : Set (ℝ → M) :=
    {γ | ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 1 ∧
      let σ := fun r ↦ γ ((1 - r) * s₁ + r * s₂);
      AbsolutelyContinuousOnInterval σ 0 1 ∧
        ∫⁻ r in Ioc (0 : ℝ) 1, h_m (σ r) * TauCeti.metricDerivative σ r <
          edist (u (σ 0)) (u (σ 1))}
  have hmod_top : curveModulus p dV Γ_top = 0 :=
    curveModulus_eq_zero_of_exists_lintegral_eq_top hp0 hhm_meas hhm_lp fun _ h ↦ h
  have hmod_sub : curveModulus p dV Γ_sub = 0 :=
    nonpos_iff_eq_zero.1 ((curveModulus_le_of_affineSubcurve fun _ h ↦ h).trans
      (isWeakUpperGradient_iff.1 hhm_wug).le)
  have hae_y : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ Q →
      AbsolutelyContinuousOnInterval (fun t ↦ u_loc ((y : F) + t • e)) a b ∧
        ∀ᵐ t ∂volume.restrict (Ioc a b),
          ‖deriv (fun s ↦ u_loc ((y : F) + s • e)) t‖ₑ ≤
            h_m (Φ ((y : F) + t • e)) * ‖chartEuclidDeriv (I := I) α ((y : F) + t • e) e‖ₑ := by
    have hgood := ae_notMem_of_curveModulus_eq_zero (I := I) hp α isOpen_ball h2r_cpt hball
      he hab hQ_sub (curveModulus_eq_zero_union hp0 hmod_top hmod_sub)
    filter_upwards [hgood] with y hy hyQ
    simp only [mem_union, not_or] at hy
    obtain ⟨hnot_top, hnot_sub⟩ := hy hyQ
    let γ : ℝ → M := fun s ↦ Φ ((y : F) + ((1 - s) * a + s * b) • e)
    let m : ℝ → ℝ≥0∞ := fun t ↦
      h_m (Φ ((y : F) + t • e)) * ‖chartEuclidDeriv (I := I) α ((y : F) + t • e) e‖ₑ
    have hc : 0 < b - a := sub_pos.2 hab
    have hmd_eq : ∀ s ∈ Ioc (0 : ℝ) 1,
        h_m (γ s) * TauCeti.metricDerivative γ s =
          ENNReal.ofReal (b - a) * m ((b - a) * s + a) := fun s hs ↦ by
      have ht_mem : (1 - s) * a + s * b ∈ Icc a b :=
        ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
      have hmd := (metricDerivative_chartLine (I := I) α (y := y) (a := a) (b := b) (s := s)
        (h2r_t (hQ_sub y hyQ _ ht_mem))).2
      have hlin : (1 - s) * a + s * b = (b - a) * s + a := by ring
      dsimp only [γ, m] at hmd ⊢
      rw [hmd, abs_of_pos hc, mul_left_comm]
      exact congrArg (fun t ↦ ENNReal.ofReal (b - a) *
        (h_m (Φ ((y : F) + t • e)) * ‖chartEuclidDeriv (I := I) α ((y : F) + t • e) e‖ₑ)) hlin
    have hint_eq : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
        ∫⁻ s in Ioc s₁ s₂, h_m (γ s) * TauCeti.metricDerivative γ s =
          ∫⁻ t in Ioc ((b - a) * s₁ + a) ((b - a) * s₂ + a), m t := fun s₁ s₂ h1 h12 h2 ↦ by
      rw [setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hmd_eq s (Ioc_subset_Ioc h1 h2 hs),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← uIoc_of_le h12,
        TauCeti.setLIntegral_comp_mul_add_uIoc m hc.ne' a s₁ s₂,
        uIoc_of_le (by nlinarith : (b - a) * s₁ + a ≤ (b - a) * s₂ + a), ← mul_assoc,
        abs_of_pos (inv_pos.2 hc), ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
        ENNReal.ofReal_one, one_mul]
    have hm_fin : ∫⁻ t in Ioc a b, m t < ⊤ := by
      have h01 := hint_eq 0 1 le_rfl zero_le_one le_rfl
      rw [show (b - a) * 0 + a = a by ring, show (b - a) * 1 + a = b by ring] at h01
      exact h01 ▸ lt_top_iff_ne_top.2 hnot_top
    have hm_meas : AEMeasurable m (volume.restrict (Ioc a b)) := by
      have hline_c : ContinuousOn (fun t : ℝ ↦ (y : F) + t • e) (Ioc a b) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hΦ_m : AEMeasurable (fun t : ℝ ↦ Φ ((y : F) + t • e)) (volume.restrict (Ioc a b)) :=
        (((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono h2r_t).comp hline_c
          fun t ht ↦ hQ_sub y hyQ t (Ioc_subset_Icc_self ht)).aemeasurable measurableSet_Ioc
      have hv_m : AEMeasurable (fun t : ℝ ↦ ‖chartEuclidDeriv (I := I) α ((y : F) + t • e) e‖ₑ)
          (volume.restrict (Ioc a b)) := by
        simp_rw [← ofReal_norm]
        exact (ENNReal.continuous_ofReal.comp_continuousOn
          ((((contMDiffOn_chartEuclidParam (I := I) α).continuousOn_norm_mfderiv le_rfl
            (isOpen_chartEuclidTarget (I := I) α) e).mono h2r_t).comp hline_c
            fun t ht ↦ hQ_sub y hyQ t (Ioc_subset_Icc_self ht))).aemeasurable measurableSet_Ioc
      exact (hhm_meas.comp_aemeasurable hΦ_m).mul hv_m
    refine ae_abs_deriv_le_of_edist_le_lintegral hab hm_meas hm_fin fun t₁ t₂ h1 h12 h2 ↦ ?_
    set s₁ := (t₁ - a) / (b - a)
    set s₂ := (t₂ - a) / (b - a)
    have hs₁ : 0 ≤ s₁ := div_nonneg (sub_nonneg.2 h1) hc.le
    have hs₁₂ : s₁ ≤ s₂ := div_le_div_of_nonneg_right (sub_le_sub_right h12 a) hc.le
    have hs₂ : s₂ ≤ 1 := (div_le_one hc).2 (sub_le_sub_right h2 a)
    have ht₁_eq : (b - a) * s₁ + a = t₁ := by dsimp [s₁]; rw [mul_div_cancel₀ _ hc.ne']; ring
    have ht₂_eq : (b - a) * s₂ + a = t₂ := by dsimp [s₂]; rw [mul_div_cancel₀ _ hc.ne']; ring
    let σ : ℝ → M := fun r ↦ γ ((1 - r) * s₁ + r * s₂)
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 := by
      refine (TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (I := I)
        (K := ⟨C_v * (b - a), by positivity⟩) ordConnected_uIcc (fun s hs ↦ ?_) (fun s hs ↦ ?_))
        |>.absolutelyContinuousOnInterval
      · rw [uIcc_of_le (zero_le_one' ℝ)] at hs
        exact (metricDerivative_chartLine (I := I) α (y := y) (a := a) (b := b) (s := s)
          (h2r_t (hQ_sub y hyQ _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩))).1
      · rw [uIcc_of_le (zero_le_one' ℝ)] at hs
        have ht_mem : (1 - s) * a + s * b ∈ Icc a b :=
          ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
        have hml := metricDerivative_chartLine (I := I) α (y := y) (a := a) (b := b) (s := s)
          (h2r_t (hQ_sub y hyQ _ ht_mem))
        have hvel : ‖curveVelocity I γ s‖ₑ =
            ENNReal.ofReal (b - a) *
              ‖chartEuclidDeriv (I := I) α ((y : F) + ((1 - s) * a + s * b) • e) e‖ₑ := by
          rw [← metricDerivative_eq_enorm_curveVelocity hml.1, hml.2, abs_of_pos hc]
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc.le] at hvel
        rw [(ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
          (mul_nonneg hc.le (norm_nonneg _))).1 hvel]
        have hbd := hfwd_bd _ (subset_closure (hQ_sub y hyQ _ ht_mem)) e
        rw [he, mul_one] at hbd
        change (b - a) * ‖chartEuclidDeriv (I := I) α _ e‖ ≤ C_v * (b - a); nlinarith [hc.le]
    have hσ_ac : AbsolutelyContinuousOnInterval σ 0 1 := by
      rw [show σ = fun r ↦ γ ((s₂ - s₁) * r + s₁) from
        funext fun r ↦ by dsimp [σ]; congr 1; ring]
      refine AbsolutelyContinuousOnInterval.comp_mul_add (hγ_ac.mono ?_)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel]
      exact uIcc_subset_uIcc (Icc_subset_uIcc ⟨hs₁, hs₁₂.trans hs₂⟩)
        (Icc_subset_uIcc ⟨hs₁.trans hs₁₂, hs₂⟩)
    have hle_σ : edist (u (σ 0)) (u (σ 1)) ≤
        ∫⁻ r in Ioc (0 : ℝ) 1, h_m (σ r) * TauCeti.metricDerivative σ r :=
      not_lt.1 fun hlt ↦ hnot_sub ⟨s₁, s₂, hs₁, hs₁₂, hs₂, hσ_ac, hlt⟩
    have hσ0 : σ 0 = Φ ((y : F) + t₁ • e) := by
      simp only [σ, γ]; congr 2
      rw [show (1 - ((1 - (0 : ℝ)) * s₁ + 0 * s₂)) * a + ((1 - (0 : ℝ)) * s₁ + 0 * s₂) * b =
        (b - a) * s₁ + a by ring, ht₁_eq]
    have hσ1 : σ 1 = Φ ((y : F) + t₂ • e) := by
      simp only [σ, γ]; congr 2
      rw [show (1 - ((1 - (1 : ℝ)) * s₁ + 1 * s₂)) * a + ((1 - (1 : ℝ)) * s₁ + 1 * s₂) * b =
        (b - a) * s₂ + a by ring, ht₂_eq]
    rw [hσ0, hσ1] at hle_σ
    refine hle_σ.trans ?_
    rcases hs₁₂.eq_or_lt with heq | hlt
    · rw [show σ = fun _ ↦ γ s₁ from funext fun r ↦ by simp [σ, heq]; ring_nf]
      simp [TauCeti.metricDerivative_const]
    · set d := s₂ - s₁
      have hd : 0 < d := sub_pos.2 hlt
      have hσ_eq : σ = fun r ↦ γ (d * r + s₁) :=
        funext fun r ↦ by simp only [σ, d]; congr 1; ring
      have hint : (fun r ↦ h_m (σ r) * TauCeti.metricDerivative σ r) = fun r ↦
          ENNReal.ofReal |d| *
            (h_m (γ (d * r + s₁)) * TauCeti.metricDerivative γ (d * r + s₁)) := by
        ext r; rw [hσ_eq, TauCeti.metricDerivative_comp_mul_add]; ac_rfl
      rw [hint, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← uIoc_of_le (zero_le_one' ℝ),
        TauCeti.setLIntegral_comp_mul_add_uIoc
          (fun s ↦ h_m (γ s) * TauCeti.metricDerivative γ s) hd.ne' s₁ 0 1,
        show d * 0 + s₁ = s₁ by ring, show d * 1 + s₁ = s₂ by dsimp [d]; ring, uIoc_of_le hs₁₂,
        ← mul_assoc, abs_of_pos hd, abs_of_pos (inv_pos.2 hd), ← ENNReal.ofReal_mul hd.le,
        mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul,
        hint_eq s₁ s₂ hs₁ hs₁₂ hs₂, ht₁_eq, ht₂_eq]
  have hu_loc_aesm : AEStronglyMeasurable u_loc (volume.restrict (Metric.ball z₀ (2 * r))) := by
    have hΦ_m : AEMeasurable Φ (volume.restrict (Metric.ball z₀ (2 * r))) :=
      ((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono h2r_t).aemeasurable
        isOpen_ball.measurableSet
    exact (hu_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp_aemeasurable
      hΦ_m).aestronglyMeasurable.congr (ae_eq_symm (ae_chartEuclidParam_of_ae (I := I) α
        isOpen_ball h2r_cpt hball hu_lp.aestronglyMeasurable.ae_eq_mk))
  have hu_loc_lp : MemLp u_loc (ENNReal.ofReal p) (volume.restrict (Ω : Set F)) := by
    change MemLp u_loc (ENNReal.ofReal p) (volume.restrict (Metric.ball z₀ r))
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (hu_loc_aesm.mono_measure (Measure.restrict_mono hr_sub le_rfl)),
      ENNReal.toReal_ofReal hp0.le]
    have hfin_u : ∫⁻ x, ‖u x‖ₑ ^ p ∂dV < ⊤ := by
      have h2 := hu_lp.eLpNorm_lt_top
      rwa [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hu_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h2
    exact (lintegral_mono_set hr_sub).trans_lt
      ((setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
        (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (fun x ↦ ‖u x‖ₑ ^ p)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_u))
  let u_loc_m : F → ℝ := hu_loc_aesm.mk u_loc
  have hu_loc_m_meas : Measurable u_loc_m := hu_loc_aesm.stronglyMeasurable_mk.measurable
  let D : ℕ → F → ℝ :=
    fun k z ↦ ((k : ℝ) + 1) * (u_loc_m (z + ((k : ℝ) + 1)⁻¹ • e) - u_loc_m z)
  have hD_meas : ∀ k, Measurable (D k) := fun k ↦
    measurable_const.mul ((hu_loc_m_meas.comp (measurable_id.add measurable_const)).sub
      hu_loc_m_meas)
  let w_e : F → ℝ := fun z ↦ (Filter.limsup (fun k ↦ (D k z : EReal)) atTop).toReal
  have hw_meas : Measurable w_e :=
    (Measurable.limsup fun k ↦ measurable_coe_real_ereal.comp (hD_meas k)).ereal_toReal
  let N : Set F := toMeasurable volume {z ∈ Metric.ball z₀ (2 * r) | u_loc z ≠ u_loc_m z}
  have hN_zero : volume N = 0 := by
    rw [measure_toMeasurable]
    have hEq : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ (2 * r))), u_loc z = u_loc_m z :=
      hu_loc_aesm.ae_eq_mk
    rw [MeasureTheory.ae_iff, Measure.restrict_apply' isOpen_ball.measurableSet] at hEq
    convert hEq using 2; ext z; simp [and_comm]
  have hae_N_y : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∀ᵐ t : ℝ ∂volume, (y : F) + t • e ∉ N := by
    filter_upwards [(TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero e he
      (measurableSet_toMeasurable _ _).nullMeasurableSet).1 hN_zero] with y hy
    rw [MeasureTheory.ae_iff]; simpa only [not_not] using hy
  have hae_y_full : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ Q →
      AbsolutelyContinuousOnInterval (fun t ↦ u_loc ((y : F) + t • e)) a b ∧
        ∀ᵐ t ∂volume.restrict (Ioc a b),
          w_e ((y : F) + t • e) = deriv (fun s ↦ u_loc ((y : F) + s • e)) t ∧
          ‖w_e ((y : F) + t • e)‖ₑ ≤
            h_m (Φ ((y : F) + t • e)) * ‖chartEuclidDeriv (I := I) α ((y : F) + t • e) e‖ₑ := by
    filter_upwards [hae_y, hae_N_y] with y hy hyN hyQ
    obtain ⟨hac, hbd⟩ := hy hyQ
    refine ⟨hac, ?_⟩
    have hall : ∀ᵐ t : ℝ ∂volume, ∀ k : ℕ, (y : F) + (t + ((k : ℝ) + 1)⁻¹) • e ∉ N :=
      ae_all_iff.2 fun k ↦ (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
        (((k : ℝ) + 1)⁻¹)).quasiMeasurePreserving.ae hyN
    have hIoo_ae : ∀ᵐ t ∂volume.restrict (Ioc a b), t ∈ Ioo a b := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem isOpen_Ioo.measurableSet
    filter_upwards [hbd, hIoo_ae, ae_restrict_of_ae hyN, ae_restrict_of_ae hall,
      ae_restrict_of_ae hac.ae_differentiableAt] with t hbt htIoo htN htk hdt
    have hdt' : DifferentiableAt ℝ (fun s ↦ u_loc ((y : F) + s • e)) t :=
      hdt (Icc_subset_uIcc (Ioo_subset_Icc_self htIoo))
    have hlim : Tendsto (fun k : ℕ ↦ D k ((y : F) + t • e)) atTop
        (𝓝 (deriv (fun s ↦ u_loc ((y : F) + s • e)) t)) := by
      have hslope : Tendsto
          (fun s : ℝ ↦ s⁻¹ * (u_loc ((y : F) + (t + s) • e) - u_loc ((y : F) + t • e)))
          (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun s ↦ u_loc ((y : F) + s • e)) t)) := by
        simpa only [slope_def_field, div_eq_inv_mul, smul_eq_mul] using
          hdt'.hasDerivAt.tendsto_slope_zero_right
      have hseq' : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq'
          (Eventually.of_forall fun k ↦ Set.mem_Ioi.2 (by positivity))
      refine (hslope.comp hseq).congr' ?_
      filter_upwards [hseq'.eventually (gt_mem_nhds (sub_pos.2 htIoo.2))] with k hk
      have hu1 : u_loc ((y : F) + t • e) = u_loc_m ((y : F) + t • e) := by_contra fun hne ↦
        htN (subset_toMeasurable _ _ ⟨hQ_sub y hyQ t (Ioo_subset_Icc_self htIoo), hne⟩)
      have hu2 : u_loc ((y : F) + (t + ((k : ℝ) + 1)⁻¹) • e) =
          u_loc_m ((y : F) + (t + ((k : ℝ) + 1)⁻¹) • e) := by_contra fun hne ↦
        htk k (subset_toMeasurable _ _ ⟨hQ_sub y hyQ (t + ((k : ℝ) + 1)⁻¹)
          ⟨by linarith [htIoo.1, inv_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)], by linarith⟩,
          hne⟩)
      simp only [Function.comp_apply, D, inv_inv, add_smul, add_assoc] at hu2 ⊢
      rw [hu1, hu2]
    have hwe : w_e ((y : F) + t • e) = deriv (fun s ↦ u_loc ((y : F) + s • e)) t := by
      have hE : Tendsto (fun k : ℕ ↦ (D k ((y : F) + t • e) : EReal)) atTop
          (𝓝 ((deriv (fun s ↦ u_loc ((y : F) + s • e)) t : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp hlim
      simp only [w_e, hE.limsup_eq, EReal.toReal_coe]
    exact ⟨hwe, hwe ▸ hbt⟩
  let g_rhs : F → ℝ≥0∞ := (Metric.ball z₀ r).indicator
    (fun z ↦ h_m (Φ z) * ‖chartEuclidDeriv (I := I) α z e‖ₑ)
  have hg_rhs_meas : Measurable g_rhs := by
    refine measurable_of_restrict_of_restrict_compl (s := Metric.ball z₀ r)
      isOpen_ball.measurableSet ?_ ?_
    · rw [show (Metric.ball z₀ r).domRestrict g_rhs =
          fun z : Metric.ball z₀ r ↦ h_m (Φ z) * ‖chartEuclidDeriv (I := I) α z e‖ₑ by
          ext z; simp [g_rhs, Set.domRestrict_apply] ]
      refine (hhm_meas.comp (((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono
        (hr_sub.trans h2r_t)).domRestrict.measurable)).mul ?_
      rw [show (fun z : Metric.ball z₀ r ↦ ‖chartEuclidDeriv (I := I) α z e‖ₑ) =
          fun z : Metric.ball z₀ r ↦ ENNReal.ofReal ‖chartEuclidDeriv (I := I) α z e‖ from
          funext fun z ↦ (ofReal_norm _).symm]
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        (((contMDiffOn_chartEuclidParam (I := I) α).continuousOn_norm_mfderiv le_rfl
          (isOpen_chartEuclidTarget (I := I) α) e).mono
          (hr_sub.trans h2r_t))).domRestrict.measurable
    · rw [show (Metric.ball z₀ r)ᶜ.domRestrict g_rhs = 0 by
        ext z; simp [g_rhs, Set.domRestrict_apply, indicator_of_notMem z.property] ]
      exact measurable_const
  have hmp_orth := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hbound_ae : ∀ᵐ z ∂(volume.restrict (Ω : Set F)),
      ‖w_e z‖ₑ ≤ h_m (Φ z) * ‖chartEuclidDeriv (I := I) α z e‖ₑ := by
    change ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r)), _
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    have horth_m : Measurable (TauCeti.orthogonalLineEquiv e he) :=
      (TauCeti.orthogonalLineEquiv e he).continuous.measurable
    have hsetF : MeasurableSet {z : F | z ∈ Metric.ball z₀ r → ‖w_e z‖ₑ ≤ g_rhs z} := by
      rw [show {z : F | z ∈ Metric.ball z₀ r → ‖w_e z‖ₑ ≤ g_rhs z} =
          (Metric.ball z₀ r)ᶜ ∪ {z : F | ‖w_e z‖ₑ ≤ g_rhs z} by ext z; simp [imp_iff_not_or] ]
      exact isOpen_ball.measurableSet.compl.union (measurableSet_le hw_meas.eNorm hg_rhs_meas)
    have hprod : ∀ᵐ p : (ℝ ∙ e)ᗮ × ℝ ∂(volume.prod volume),
        TauCeti.orthogonalLineEquiv e he p ∈ Metric.ball z₀ r →
          ‖w_e (TauCeti.orthogonalLineEquiv e he p)‖ₑ ≤
            g_rhs (TauCeti.orthogonalLineEquiv e he p) := by
      change ∀ᵐ p : (ℝ ∙ e)ᗮ × ℝ ∂(volume.prod volume),
        TauCeti.orthogonalLineEquiv e he p ∈
          {z : F | z ∈ Metric.ball z₀ r → ‖w_e z‖ₑ ≤ g_rhs z}
      rw [Measure.ae_prod_iff_ae_ae (horth_m hsetF)]
      filter_upwards [hae_y_full] with y hy
      by_cases hyQ : y ∈ Q
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 (hy hyQ).2] with t ht hmem
        simp only [TauCeti.orthogonalLineEquiv_apply] at hmem ⊢
        dsimp only [g_rhs]; rw [indicator_of_mem hmem]
        exact (ht (Ioo_subset_Ioc_self (hball_sub y t hmem).2)).2
      · exact Eventually.of_forall fun t hmem ↦ by
          simp only [TauCeti.orthogonalLineEquiv_apply] at hmem
          exact (hyQ (hball_sub y t hmem).1).elim
    have hvol : ∀ᵐ z ∂(volume : Measure F), z ∈ Metric.ball z₀ r → ‖w_e z‖ₑ ≤ g_rhs z := by
      rwa [← hmp_orth.map_eq, ae_map_iff horth_m.aemeasurable hsetF]
    filter_upwards [hvol] with z hz hmem
    simpa only [g_rhs, indicator_of_mem hmem] using hz hmem
  have hw_lp : MemLp w_e (ENNReal.ofReal p) (volume.restrict (Ω : Set F)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hw_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hle1 : ∫⁻ z in (Ω : Set F), ‖w_e z‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal C_v ^ p * ∫⁻ z in Metric.ball z₀ (2 * r), h_m (Φ z) ^ p ∂volume := by
      calc ∫⁻ z in (Ω : Set F), ‖w_e z‖ₑ ^ p ∂volume
          ≤ ∫⁻ z in (Ω : Set F), (ENNReal.ofReal C_v * h_m (Φ z)) ^ p ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [hbound_ae, ae_restrict_mem isOpen_ball.measurableSet] with z hz hmem
            refine ENNReal.rpow_le_rpow (hz.trans ?_) hp0.le
            rw [mul_comm, ← ofReal_norm]
            have hbd := hfwd_bd z (subset_closure (hr_sub hmem)) e
            rw [he, mul_one] at hbd
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbd) _
        _ = ENNReal.ofReal C_v ^ p * ∫⁻ z in (Ω : Set F), h_m (Φ z) ^ p ∂volume := by
            rw [← lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
            exact lintegral_congr fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ ≤ ENNReal.ofReal C_v ^ p * ∫⁻ z in Metric.ball z₀ (2 * r), h_m (Φ z) ^ p ∂volume :=
            mul_le_mul_right (lintegral_mono_set hr_sub) _
    exact hle1.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      ((setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
        (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (fun x ↦ h_m x ^ p)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhm_lp)))
  have hw_weak : TauCeti.HasWeakLineDerivOn volume Ω u_loc w_e e := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have : IsFiniteMeasure (volume.restrict (Ω : Set F)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hu_int : IntegrableOn u_loc (Ω : Set F) volume := hu_loc_lp.integrable hp1
    have hw_int : IntegrableOn w_e (Ω : Set F) volume := hw_lp.integrable hp1
    refine ⟨inferInstance, hu_int.locallyIntegrableOn, hw_int.locallyIntegrableOn, fun φ ↦ ?_⟩
    have hL_int : Integrable (fun z ↦ lineDeriv ℝ (φ : F → ℝ) z e * u_loc z) volume :=
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_int.locallyIntegrableOn φ e
    have hR_int : Integrable (fun z ↦ (φ : F → ℝ) z * w_e z) volume := by
      rw [← integrableOn_iff_integrable_of_support_subset (s := (Ω : Set F)) fun z hz ↦
        φ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul hz))]
      obtain ⟨C, hC⟩ :=
        (φ.hasCompactSupport.isCompact.image φ.contDiff.continuous.norm).isBounded.subset_closedBall
          (0 : ℝ)
      refine hw_int.bdd_mul (c := max C 0) φ.contDiff.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ tsupport (φ : F → ℝ)
      · have hm : ‖(φ : F → ℝ) z‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨z, hz, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)] at hm
        exact hm.trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
    have hemb := (TauCeti.orthogonalLineEquiv e he).toHomeomorph.isOpenEmbedding.measurableEmbedding
    have hL_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
        lineDeriv ℝ (φ : F → ℝ) (TauCeti.orthogonalLineEquiv e he p) e *
          u_loc (TauCeti.orthogonalLineEquiv e he p)) (volume.prod volume) :=
      (hmp_orth.integrable_comp_emb hemb).2 hL_int
    have hR_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
        (φ : F → ℝ) (TauCeti.orthogonalLineEquiv e he p) *
          w_e (TauCeti.orthogonalLineEquiv e he p)) (volume.prod volume) :=
      (hmp_orth.integrable_comp_emb hemb).2 hR_int
    simp only [smul_eq_mul]
    rw [← hmp_orth.integral_comp hemb (fun z ↦ lineDeriv ℝ (φ : F → ℝ) z e * u_loc z),
      ← hmp_orth.integral_comp hemb (fun z ↦ (φ : F → ℝ) z * w_e z),
      MeasureTheory.integral_prod _ hL_prod, MeasureTheory.integral_prod _ hR_prod, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hae_y_full] with y hy
    simp only [TauCeti.orthogonalLineEquiv_apply]
    have hld_zero : ∀ z, z ∉ tsupport (φ : F → ℝ) → lineDeriv ℝ (φ : F → ℝ) z e = 0 :=
      fun z hnt ↦ (((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 hnt)).hasLineDerivAt e).lineDeriv
    by_cases hyQ : y ∈ Q
    · obtain ⟨hac, hwe_ae⟩ := hy hyQ
      let φ_y : ℝ → ℝ := fun t ↦ (φ : F → ℝ) ((y : F) + t • e)
      let u_y : ℝ → ℝ := fun t ↦ u_loc ((y : F) + t • e)
      have hφ_c1 : ContDiff ℝ 1 φ_y :=
        (φ.contDiff.of_le (by simp)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hφ_deriv : ∀ t : ℝ,
          HasDerivAt φ_y (lineDeriv ℝ (φ : F → ℝ) ((y : F) + t • e) e) t := fun t ↦ by
        have hd := ((hasDerivAt_id' t).smul_const e).const_add (y : F)
        rw [one_smul] at hd
        have hf := (φ.contDiff.differentiable (by simp) ((y : F) + t • e)).hasFDerivAt
        have hc := hf.comp_hasDerivAt t hd
        rw [← (hf.hasLineDerivAt e).lineDeriv] at hc
        exact hc
      have hφ_ac : AbsolutelyContinuousOnInterval φ_y a b := by
        obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn
          (hφ_c1.continuous_deriv le_rfl).continuousOn
        refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
          (m := fun _ ↦ ENNReal.ofReal (max K 0)) ?_ fun s hs u hu ↦ ?_
        · rw [uIoc_of_le hab.le, setLIntegral_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioc_lt_top.ne
        · rw [setLIntegral_const, Real.volume_uIoc, ← ENNReal.ofReal_mul (le_max_right _ _),
            edist_dist, Real.dist_eq, abs_sub_comm]
          refine ENNReal.ofReal_le_ofReal ?_
          have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hφ_deriv x)
            (((hφ_c1.continuous_deriv le_rfl).congr fun x ↦
              (hφ_deriv x).deriv).intervalIntegrable s u)
          rw [← hint, ← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const (C := max K 0) fun x hx ↦ by
            rw [← (hφ_deriv x).deriv]
            exact (hK x (uIcc_subset_uIcc hs hu (Ioc_subset_Icc_self hx))).trans
              (le_max_left _ _)
      have hφ_out : ∀ t, t ∉ Ioo a b →
          φ_y t = 0 ∧ lineDeriv ℝ (φ : F → ℝ) ((y : F) + t • e) e = 0 := fun t ht ↦ by
        have hnt : (y : F) + t • e ∉ tsupport (φ : F → ℝ) :=
          fun hmem ↦ ht (hball_sub y t (φ.tsupport_subset hmem)).2
        exact ⟨image_eq_zero_of_notMem_tsupport (f := (φ : F → ℝ)) hnt, hld_zero _ hnt⟩
      have hibp := hφ_ac.integral_mul_deriv_eq_deriv_mul hac
      rw [(hφ_out a (by simp)).1, (hφ_out b (by simp)).1, zero_mul, zero_mul, sub_self,
        zero_sub] at hibp
      have hLHS : ∫ t : ℝ, lineDeriv ℝ (φ : F → ℝ) ((y : F) + t • e) e * u_y t =
          ∫ t in a..b, deriv φ_y t * u_y t := by
        rw [intervalIntegral.integral_of_le hab.le,
          ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)
            fun t ht ↦ by
              rw [(hφ_out t fun h ↦ ht (Ioo_subset_Ioc_self h)).2, zero_mul] ]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [(hφ_deriv t).deriv]
      have hRHS : ∫ t : ℝ, φ_y t * w_e ((y : F) + t • e) =
          ∫ t in a..b, φ_y t * deriv u_y t := by
        rw [intervalIntegral.integral_of_le hab.le,
          ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)
            fun t ht ↦ by
              rw [(hφ_out t fun h ↦ ht (Ioo_subset_Ioc_self h)).1, zero_mul] ]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hwe_ae] with t ht hm
        rw [(ht hm).1]
      change ∫ t : ℝ, lineDeriv ℝ (φ : F → ℝ) ((y : F) + t • e) e * u_y t =
        -(∫ t : ℝ, φ_y t * w_e ((y : F) + t • e))
      rw [hLHS, hRHS, ← neg_eq_iff_eq_neg]; exact hibp.symm
    · have h0L : ∀ t : ℝ,
          lineDeriv ℝ (φ : F → ℝ) ((y : F) + t • e) e * u_loc ((y : F) + t • e) = 0 := fun t ↦ by
        rw [hld_zero _ fun hmem ↦ hyQ (hball_sub y t (φ.tsupport_subset hmem)).1, zero_mul]
      have h0R : ∀ t : ℝ, (φ : F → ℝ) ((y : F) + t • e) * w_e ((y : F) + t • e) = 0 := fun t ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := (φ : F → ℝ))
          fun hmem ↦ hyQ (hball_sub y t (φ.tsupport_subset hmem)).1, zero_mul]
      simp [h0L, h0R]
  exact ⟨w_e, hw_lp, hw_weak, hbound_ae⟩

end ParallelLines

section ChartCoordSimp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Left inverse cancellation between `chartEuclidCoord` and `chartEuclidParam` on
`chartEuclidTarget α`. -/
@[simp]
theorem chartEuclidCoord_chartEuclidParam (α : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ chartEuclidTarget (I := I) α) :
    chartEuclidCoord (I := I) α (chartEuclidParam (I := I) α z) = z := by
  rw [chartEuclidCoord, chartEuclidParam, (extChartAt I α).right_inv hz,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Right inverse cancellation `chartEuclidDeriv ∘ chartEuclidDerivInv = id` on
`chartEuclidTarget α`. -/
@[simp]
theorem chartEuclidDeriv_chartEuclidDerivInv [IsManifold I 1 M] [I.Boundaryless] (α : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ chartEuclidTarget (I := I) α)
    (w : TangentSpace I (chartEuclidParam (I := I) α z)) :
    chartEuclidDeriv (I := I) α z (chartEuclidDerivInv (I := I) α z w) = w :=
  (chartEuclidDeriv_inv (I := I) α hz).1 w

/-- Left inverse cancellation `chartEuclidDerivInv ∘ chartEuclidDeriv = id` on
`chartEuclidTarget α`. -/
@[simp]
theorem chartEuclidDerivInv_chartEuclidDeriv [IsManifold I 1 M] [I.Boundaryless] (α : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ chartEuclidTarget (I := I) α)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartEuclidDerivInv (I := I) α z (chartEuclidDeriv (I := I) α z v) = v :=
  (chartEuclidDeriv_inv (I := I) α hz).2 v

end ChartCoordSimp

end RiemannianManifold

end
