module

public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal

import PaperLib.Geometry.Riemannian.EikonalDescent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Conformal Evolution and Scalar Curvature Bounds for Surface Normalized Ricci Flow

Building on `PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows`,
`PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum`, and `TauCeti`'s conformal
Riemannian geometry API, this module develops closed-interval regularity, unoriented conservation
laws, conformal parametrization, conformal operator identities, and parabolic scalar-curvature
lower bounds for smooth normalized Ricci flow on closed smooth `2`-manifolds, proved entirely
under standard Lean axioms.

## Main results

1. **Closed-interval continuity bridge**:
   * `PaperLib.Manifold.continuousOn_Icc_of_continuousOn_open_family`: extends open-family
     continuity of any metric-determined observable to closed intervals `Icc a b ×ˢ univ` (`a < b`).
   * `PaperLib.Manifold.continuousOn_metricScalarCurvature_Icc_of_Icc`,
     `PaperLib.Manifold.continuousOn_metricTotalVolume_Icc_of_Icc`, and
     `PaperLib.Manifold.continuousOn_metricAverageScalarCurvature_Icc_of_Icc`.
2. **Unoriented surface conservation laws**:
   * `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.hasDerivAt_integral_scalarCurvature_surface`:
     `d/dt ∫_M R_{g(t)} dV_{g(t)} = 0` on any closed `2`-manifold (without orientation).
   * `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq_const_on_Icc` and
     `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Icc`.
3. **Global conformal parametrization along 2D normalized Ricci flow**:
   * `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_conformal_rescale_surface`: on
     `[0, b]`, there is a jointly `C^∞` positive conformal factor `φ(t, x)` with `φ(0, x) = 1`,
     `g(t) = φ(t, ·) g(0)`, and `∂_t φ = (r - R_{g(t)}) φ`.
4. **Conformal identities for `g₁ = φ g₀`**:
   * `PaperLib.Manifold.laplaceBeltrami_eq_inv_mul_of_conformal_finrank_two`,
     `PaperLib.Manifold.mgradient_eq_inv_smul_of_conformal`,
     `PaperLib.Manifold.inner_mgradient_eq_inv_mul_of_conformal`,
     `PaperLib.Manifold.norm_sq_mgradient_eq_inv_mul_of_conformal`,
     `PaperLib.Manifold.metricGradNormSq_eq_inv_mul_of_conformal`, and
     `PaperLib.Manifold.integral_metricRiemannianVolume_eq_of_conformal_finrank_two`.
5. **Parabolic scalar-curvature lower bounds on closed intervals**:
   * `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.surface_scalarCurvature_lower_bounds_on_Icc`:
     proves the three sign-dependent lower bounds (`r < 0`, `r = 0`, `r > 0`) on `[0, b] × M`
     directly via the weak parabolic minimum principle.

## References

* R. S. Hamilton, *The Ricci flow on surfaces*, Contemp. Math. **71** (1988), 237–262.
* B. Chow, *The Ricci flow on the 2-sphere*, J. Differential Geom. **33** (1991), 325–334.
* B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, Mathematical Surveys and Monographs
  **110**, AMS (2004), Chapter 5.
* Jia-Yong Wu, Er-Min Wang, Yu Zheng, *First eigenvalue of the $p$-Laplace operator along the
  Ricci flow*, arXiv:0912.4775 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold
  MeasureTheory Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Interval Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Manifold

/-! ### 1. Closed-Interval Continuity Bridge -/

section ClosedIntervalContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **Closed-interval continuity bridge**: given a smooth metric family `g` on `Icc a b ×ˢ univ`
(`a < b`), any metric-determined observable continuous on open families is automatically
`ContinuousOn` `Icc a b ×ˢ univ`. -/
theorem continuousOn_Icc_of_continuousOn_open_family {α : Type*} [TopologicalSpace α]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    (Φ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → M → α)
    (hΦ : ∀ (g' : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      {U : Set ℝ} (_ : IsOpen U),
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          q.2 ((g' q.1).inner q.2)) (U ×ˢ Set.univ) →
      ContinuousOn (fun q : ℝ × M ↦ Φ (g' q.1) q.2) (U ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ Φ (g q.1) q.2) (Icc a b ×ˢ Set.univ) := by
  have hIco : ContinuousOn (fun q : ℝ × M ↦ Φ (g q.1) q.2) (Ico a b ×ˢ Set.univ) :=
    continuousOn_Ico_of_continuousOn_open_family hab
      (hg.mono (prod_mono Ico_subset_Icc_self Subset.rfl)) Φ hΦ
  let rev : ℝ × M → ℝ × M := fun q ↦ (a + b - q.1, q.2)
  have hrev_sm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ rev :=
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hrev_maps_Ico : MapsTo rev (Ico a b ×ˢ Set.univ) (Icc a b ×ˢ Set.univ) := by
    rintro ⟨t, x⟩ ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, mem_univ x⟩
  have hg_rev : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g (a + b - q.1)).inner q.2)) (Ico a b ×ˢ Set.univ) :=
    hg.comp hrev_sm.contMDiffOn hrev_maps_Ico
  have hIco_rev :
      ContinuousOn (fun q : ℝ × M ↦ Φ (g (a + b - q.1)) q.2) (Ico a b ×ˢ Set.univ) :=
    continuousOn_Ico_of_continuousOn_open_family (g := fun τ ↦ g (a + b - τ)) hab hg_rev Φ hΦ
  have hrev_maps_Ioc : MapsTo rev (Ioc a b ×ˢ Set.univ) (Ico a b ×ˢ Set.univ) := by
    rintro ⟨t, x⟩ ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨by linarith, by linarith⟩, mem_univ x⟩
  have hIoc : ContinuousOn (fun q : ℝ × M ↦ Φ (g q.1) q.2) (Ioc a b ×ˢ Set.univ) := by
    refine (hIco_rev.comp hrev_sm.continuous.continuousOn hrev_maps_Ioc).congr fun q _ ↦ ?_
    simp only [Function.comp_apply, rev, sub_sub_cancel]
  rintro ⟨t, x⟩ ⟨⟨ht_lo, ht_hi⟩, _⟩
  rcases lt_or_ge t b with htb | hbt
  · have hmem : Ico a b ×ˢ (Set.univ : Set M) ∈ 𝓝[Icc a b ×ˢ Set.univ] (t, x) := by
      refine mem_nhdsWithin.mpr ⟨Iio b ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ, ⟨htb, mem_univ x⟩,
        ?_⟩
      rintro ⟨s, y⟩ ⟨⟨hsb, _⟩, ⟨⟨has, _⟩, _⟩⟩
      exact ⟨⟨has, hsb⟩, mem_univ y⟩
    exact (hIco (t, x) ⟨⟨ht_lo, htb⟩, mem_univ x⟩).mono_of_mem_nhdsWithin hmem
  · have hat : a < t := lt_of_lt_of_le hab hbt
    have hmem : Ioc a b ×ˢ (Set.univ : Set M) ∈ 𝓝[Icc a b ×ˢ Set.univ] (t, x) := by
      refine mem_nhdsWithin.mpr ⟨Ioi a ×ˢ Set.univ, isOpen_Ioi.prod isOpen_univ, ⟨hat, mem_univ x⟩,
        ?_⟩
      rintro ⟨s, y⟩ ⟨⟨has, _⟩, ⟨⟨_, hsb⟩, _⟩⟩
      exact ⟨⟨has, hsb⟩, mem_univ y⟩
    exact (hIoc (t, x) ⟨⟨hat, ht_hi⟩, mem_univ x⟩).mono_of_mem_nhdsWithin hmem

/-- Joint continuity of `metricScalarCurvature` on `Icc a b ×ˢ univ` for a smooth family on
`Icc a b` (`a < b`). -/
theorem continuousOn_metricScalarCurvature_Icc_of_Icc [T2Space M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2) (Icc a b ×ˢ Set.univ) :=
  continuousOn_Icc_of_continuousOn_open_family hab hg metricScalarCurvature fun _ {_} hU hg' ↦
    (contMDiffOn_metricScalarCurvature_family hU hg').continuousOn

/-- Continuity of `τ ↦ metricTotalVolume I M (g τ)` on `Icc a b` (`a < b`). -/
theorem continuousOn_metricTotalVolume_Icc_of_Icc [I.Boundaryless] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ)) :
    ContinuousOn (fun τ ↦ metricTotalVolume I M (g τ)) (Icc a b) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    exact (continuousOn_Icc_of_continuousOn_open_family hab hg (fun g₀ _ ↦ metricTotalVolume I M g₀)
      fun _ {_} hU hg' ↦ (contDiffOn_metricTotalVolume_family hU hg').continuousOn.comp
        continuousOn_fst fun _ hq ↦ hq.1).comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, mem_univ x₀⟩
  · rw [not_nonempty_iff] at hM
    exact (continuousOn_const (c := (0 : ℝ))).congr fun τ _ ↦ by
      simp [metricTotalVolume_def, Measure.real, Set.univ_eq_empty_iff.mpr hM]

/-- Continuity of `τ ↦ metricAverageScalarCurvature I M (g τ)` on `Icc a b` (`a < b`). -/
theorem continuousOn_metricAverageScalarCurvature_Icc_of_Icc [I.Boundaryless] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ)) :
    ContinuousOn (fun τ ↦ metricAverageScalarCurvature I M (g τ)) (Icc a b) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    exact (continuousOn_Icc_of_continuousOn_open_family hab hg
      (fun g₀ _ ↦ metricAverageScalarCurvature I M g₀) fun _ {_} hU hg' ↦
        (contDiffOn_metricAverageScalarCurvature_family hU hg').continuousOn.comp
          continuousOn_fst fun _ hq ↦ hq.1).comp
            (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, mem_univ x₀⟩
  · rw [not_nonempty_iff] at hM
    exact (continuousOn_const (c := (0 : ℝ))).congr fun τ _ ↦ by
      simp [metricAverageScalarCurvature_def, metricTotalVolume_def, Measure.real,
        Set.univ_eq_empty_iff.mpr hM]

end ClosedIntervalContinuity

/-! ### 2. Unoriented Surface Conservation Laws and Global Conformal Parametrization -/

section SurfaceConservationAndConformalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem metricRicciCLM_eq_half_scalarCurvature_mul_inner_surface
    (hdim : finrank ℝ E = 2)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    metricRicciCLM g x v w = (metricScalarCurvature g x / 2) * g.inner x v w := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl), ricciTensorCLM_apply,
    metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x]
  exact CovariantDerivative.ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_two hdim x v w

/-- **Unoriented conservation of total scalar curvature in dimension `2`**: along any smooth
normalized Ricci flow on a compact boundaryless `2`-manifold (without requiring orientability),
`d/dt ∫_M R_{g(t)} dV_{g(t)} = 0`. -/
theorem IsSmoothNormalizedRicciFlowOn.hasDerivAt_integral_scalarCurvature_surface
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (hdim : finrank ℝ E = 2)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ ∫ x,
      metricScalarCurvature (g τ) x ∂metricRiemannianVolume I M (g τ)) 0 t := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle (g t)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle (g t).toContinuousRiemannianMetric
  let r : ℝ := metricAverageScalarCurvature I M (g t)
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (r - metricScalarCurvature (g t) y) • (g t).inner y
  have hderiv_g : ∀ y (v w : TangentSpace I y),
      HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t := fun y v w ↦ by
    refine (hg.flow t ht y v w).congr_deriv ?_
    rw [metricRicciCLM_eq_half_scalarCurvature_mul_inner_surface hdim (g t) y v w, hdim]
    simp only [h, r, smul_apply, smul_eq_mul]
    push_cast
    ring
  have hI := hasDerivAt_integral_metricFamily hU hg.smooth ht (h := h) hderiv_g
    (F := fun τ x ↦ metricScalarCurvature (g τ) x)
    (contMDiffOn_metricScalarCurvature_family hU hg.smooth)
    (fun y ↦ hg.hasDerivAt_scalarCurvature_surface hdim hU ht (fun _ _ _ ↦ rfl) y)
  have htr (y : M) :
      LinearMap.trace ℝ (TangentSpace I y)
        (((g t).toNondegenerateMetric y).inverse.comp (h y)).toLinearMap =
        2 * (r - metricScalarCurvature (g t) y) := by
    rw [← metricBilinTrace_def,
      show h = fun z ↦ (r - metricScalarCurvature (g t) z) • (g t).inner z from rfl,
      metricBilinTrace_smul_inner, hdim]
    norm_num
  have hval :
      ∫ x, ((laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
          (leviCivitaConnection I M).scalarCurvature x *
            ((leviCivitaConnection I M).scalarCurvature x - r)) +
          (1 / 2 : ℝ) * metricScalarCurvature (g t) x *
            LinearMap.trace ℝ (TangentSpace I x)
              (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap)
        ∂metricRiemannianVolume I M (g t) = 0 := by
    have hfun :
        (fun x ↦ (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
            (leviCivitaConnection I M).scalarCurvature x *
              ((leviCivitaConnection I M).scalarCurvature x - r)) +
            (1 / 2 : ℝ) * metricScalarCurvature (g t) x *
              LinearMap.trace ℝ (TangentSpace I x)
                (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap) =
        fun x ↦ laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
      funext x
      rw [htr x, metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x]
      ring
    rw [hfun, metricRiemannianVolume_eq_riemannianVolume (g t) (fun _ _ _ ↦ rfl)]
    exact integral_laplaceBeltrami_eq_zero
      (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
  exact hI.congr_deriv hval

/-- **Volume preservation along normalized Ricci flow on a closed interval `Icc a b`**:
`Vol(M, g(t)) = Vol(M, g(a))` for all `t ∈ Icc a b` (`1 ≤ finrank ℝ E`). -/
theorem IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq_const_on_Icc [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hg : IsSmoothNormalizedRicciFlowOn g (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    metricTotalVolume I M (g t) = metricTotalVolume I M (g a) := by
  rcases eq_or_lt_of_le (le_trans ht.1 ht.2) with rfl | hab
  · have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta]
  · have hcont : ContinuousOn (fun τ ↦ metricTotalVolume I M (g τ)) (Icc a b) :=
      continuousOn_metricTotalVolume_Icc_of_Icc hab hg.smooth
    have hderiv : ∀ τ ∈ interior (Icc a b),
        HasDerivWithinAt (fun s ↦ metricTotalVolume I M (g s)) 0 (interior (Icc a b)) τ :=
      fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        exact ((hg.mono Ioo_subset_Icc_self).hasDerivAt_metricTotalVolume hn isOpen_Ioo
          hτ).hasDerivWithinAt
    exact le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hderiv (fun _ _ ↦ le_rfl)
        (left_mem_Icc.mpr hab.le) ht ht.1)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont hderiv (fun _ _ ↦ le_rfl)
        (left_mem_Icc.mpr hab.le) ht ht.1)

/-- **Unoriented constancy of average scalar curvature on `Icc a b` in dimension `2`**:
along any smooth normalized Ricci flow on a compact boundaryless `2`-manifold,
`r_{g(t)} = r_{g(a)}` for all `t ∈ Icc a b` (without requiring orientability). -/
theorem IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Icc
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (hdim : finrank ℝ E = 2)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hg : IsSmoothNormalizedRicciFlowOn g (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    metricAverageScalarCurvature I M (g t) = metricAverageScalarCurvature I M (g a) := by
  rcases eq_or_lt_of_le (le_trans ht.1 ht.2) with rfl | hab
  · have hta : t = a := le_antisymm ht.2 ht.1
    rw [hta]
  · by_cases hM : Nonempty M
    · have hcont : ContinuousOn (fun τ ↦ metricAverageScalarCurvature I M (g τ)) (Icc a b) :=
        continuousOn_metricAverageScalarCurvature_Icc_of_Icc hab hg.smooth
      have hderiv : ∀ τ ∈ interior (Icc a b),
          HasDerivWithinAt (fun s ↦ metricAverageScalarCurvature I M (g s)) 0
            (interior (Icc a b)) τ := fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        have hg_open : IsSmoothNormalizedRicciFlowOn g (Ioo a b) := hg.mono Ioo_subset_Icc_self
        have hnum :=
          IsSmoothNormalizedRicciFlowOn.hasDerivAt_integral_scalarCurvature_surface
            hdim isOpen_Ioo hg_open hτ
        have hden := hg_open.hasDerivAt_metricTotalVolume (by omega) isOpen_Ioo hτ
        have hdiv := hnum.div hden (metricTotalVolume_pos (g τ)).ne'
        refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
          metricAverageScalarCurvature_def (g s))).congr_deriv ?_ |>.hasDerivWithinAt
        ring
      exact le_antisymm
        (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hderiv (fun _ _ ↦ le_rfl)
          (left_mem_Icc.mpr hab.le) ht ht.1)
        (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont hderiv (fun _ _ ↦ le_rfl)
          (left_mem_Icc.mpr hab.le) ht ht.1)
    · rw [not_nonempty_iff] at hM
      simp [metricAverageScalarCurvature_def, metricTotalVolume_def, Measure.real,
        Set.univ_eq_empty_iff.mpr hM]

/-- **Global conformal parametrization of 2D normalized Ricci flow**: along any smooth normalized
Ricci flow `g` on `[0, b]` (`b > 0`) on a closed `2`-manifold with `g(0) = g0`, there exists a
jointly `C^∞` positive conformal factor `φ : ℝ → M → ℝ` on `[0, b] × M` with `φ(0, x) = 1`,
`g(t) = φ(t, ·) g0`, and `∂_t φ(t, x) = (r_{g0} - R_{g(t)}(x)) φ(t, x)` on `(0, b)`. -/
theorem IsSmoothNormalizedRicciFlowOn.exists_conformal_rescale_surface
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (hdim : finrank ℝ E = 2) {b : ℝ} (hb : 0 < b)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g0 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg0 : g 0 = g0) (hg : IsSmoothNormalizedRicciFlowOn g (Icc 0 b)) :
    ∃ φ : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry φ) (Icc 0 b ×ˢ Set.univ) ∧
      (∀ t ∈ Icc 0 b, ∀ x : M, 0 < φ t x) ∧
      (∀ x : M, φ 0 x = 1) ∧
      (∀ t ∈ Icc 0 b, ∀ (x : M) (v w : TangentSpace I x),
        (g t).inner x v w = φ t x * g0.inner x v w) ∧
      (∀ t ∈ Ioo 0 b, ∀ x : M,
        HasDerivAt (fun τ ↦ φ τ x)
          ((metricAverageScalarCurvature I M g0 - metricScalarCurvature (g t) x) * φ t x) t) := by
  let r : ℝ := metricAverageScalarCurvature I M g0
  let φ : ℝ → M → ℝ := fun t x ↦ Real.exp (∫ s in (0 : ℝ)..t, (r - metricScalarCurvature (g s) x))
  have hR_cont : ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2)
      (Icc 0 b ×ˢ Set.univ) :=
    continuousOn_metricScalarCurvature_Icc_of_Icc hb hg.smooth
  have hφ_pos : ∀ t ∈ Icc 0 b, ∀ x : M, 0 < φ t x := fun _ _ _ ↦ Real.exp_pos _
  have hφ_zero : ∀ x : M, φ 0 x = 1 := fun x ↦ by simp [φ]
  have hφ_deriv : ∀ t ∈ Ioo 0 b, ∀ x : M,
      HasDerivAt (fun τ ↦ φ τ x) ((r - metricScalarCurvature (g t) x) * φ t x) t := by
    intro t ht x
    have hcont_x : ContinuousOn (fun s ↦ r - metricScalarCurvature (g s) x) (Icc 0 b) :=
      continuousOn_const.sub (hR_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩)
    have hint : ∀ᶠ τ in 𝓝 t,
        IntervalIntegrable (fun s ↦ r - metricScalarCurvature (g s) x) volume 0 τ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      exact (hcont_x.mono (uIcc_subset_Icc (left_mem_Icc.mpr hb.le) ⟨hτ.1.le,
        hτ.2.le⟩)).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter (fun s ↦ r - metricScalarCurvature (g s) x) (𝓝 t)
        volume :=
      (hcont_x.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hcont_at : ContinuousAt (fun s ↦ r - metricScalarCurvature (g s) x) t :=
      hcont_x.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hFTC := intervalIntegral.integral_hasDerivAt_right (hint.self_of_nhds) hsm hcont_at
    exact hFTC.exp.congr_deriv (mul_comm _ _)
  have hφ_cont_x (x : M) : ContinuousOn (fun τ ↦ φ τ x) (Icc 0 b) := by
    have hcont_x : ContinuousOn (fun s ↦ r - metricScalarCurvature (g s) x) (Icc 0 b) :=
      continuousOn_const.sub (hR_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩)
    have hint_b : IntervalIntegrable (fun s ↦ r - metricScalarCurvature (g s) x) volume 0 b :=
      (hcont_x.mono (by rw [uIcc_of_le hb.le])).intervalIntegrable
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint_b
      (by rw [uIcc_of_le hb.le]; exact left_mem_Icc.mpr hb.le)
    rw [uIcc_of_le hb.le] at hprim
    exact Real.continuous_exp.comp_continuousOn hprim
  have hconf : ∀ t ∈ Icc 0 b, ∀ (x : M) (v w : TangentSpace I x),
      (g t).inner x v w = φ t x * g0.inner x v w := by
    intro t ht x v w
    let F : ℝ → ℝ := fun τ ↦ (φ τ x)⁻¹ * (g τ).inner x v w
    have hg_cont : ContinuousOn (fun τ ↦ (g τ).inner x v w) (Icc 0 b) :=
      fun τ hτ ↦ (hg.flow τ hτ x v w).continuousAt.continuousWithinAt
    have hF_cont : ContinuousOn F (Icc 0 b) :=
      ((hφ_cont_x x).inv₀ fun τ hτ ↦ (hφ_pos τ hτ x).ne').mul hg_cont
    have hF_deriv : ∀ τ ∈ interior (Icc 0 b), HasDerivWithinAt F 0 (interior (Icc 0 b)) τ := by
      intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_Icc : τ ∈ Icc 0 b := ⟨hτ.1.le, hτ.2.le⟩
      have hφ_ne : φ τ x ≠ 0 := (hφ_pos τ hτ_Icc x).ne'
      have hinv_d : HasDerivAt (fun s ↦ (φ s x)⁻¹)
          (-((r - metricScalarCurvature (g τ) x) * φ τ x) / (φ τ x) ^ 2) τ :=
        (hφ_deriv τ hτ x).inv hφ_ne
      have hg_d : HasDerivAt (fun s ↦ (g s).inner x v w)
          ((r - metricScalarCurvature (g τ) x) * (g τ).inner x v w) τ := by
        refine (hg.flow τ hτ_Icc x v w).congr_deriv ?_
        have hr_eq : metricAverageScalarCurvature I M (g τ) = r := by
          rw [IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Icc
            hdim hg hτ_Icc, hg0]
        rw [metricRicciCLM_eq_half_scalarCurvature_mul_inner_surface hdim (g τ) x v w, hr_eq, hdim]
        push_cast
        ring
      refine (hinv_d.mul hg_d).congr_deriv ?_ |>.hasDerivWithinAt
      field_simp [hφ_ne]
      ring
    have hF_eq : F t = F 0 := le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b) hF_cont hF_deriv (fun _ _ ↦ le_rfl)
        (left_mem_Icc.mpr hb.le) ht ht.1)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hF_cont hF_deriv (fun _ _ ↦ le_rfl)
        (left_mem_Icc.mpr hb.le) ht ht.1)
    have hF0 : F 0 = g0.inner x v w := by
      simp only [F, hφ_zero, inv_one, one_mul, hg0]
    rw [hF0] at hF_eq
    dsimp only [F] at hF_eq
    have hφ_ne : φ t x ≠ 0 := (hφ_pos t ht x).ne'
    calc (g t).inner x v w = φ t x * ((φ t x)⁻¹ * (g t).inner x v w) := by
          rw [← mul_assoc, mul_inv_cancel₀ hφ_ne, one_mul]
      _ = φ t x * g0.inner x v w := by rw [hF_eq]
  have hφ_smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry φ) (Icc 0 b ×ˢ Set.univ) := by
    have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    rintro ⟨t, x₀⟩ ⟨ht, _⟩
    let e := trivializationAt E (TangentSpace I) x₀
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
    have hV_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (e.symm q.2 v₀)) (Icc 0 b ×ˢ e.baseSet) :=
      (contMDiffOn_symm_baseSet (I := I) (e := e) (n := ∞) v₀).comp contMDiffOn_snd
        fun _ hq ↦ hq.2
    have hnum_tot := (hg.smooth.mono (prod_mono Subset.rfl (subset_univ _))).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hV_sm hV_sm
    have hnum_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ (g q.1).inner q.2 (e.symm q.2 v₀) (e.symm q.2 v₀))
        (Icc 0 b ×ˢ e.baseSet) :=
      fun q hq ↦ (contMDiffWithinAt_totalSpace_iff.mp (hnum_tot q hq)).2
    have hg0_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (g0.inner q.2))
        (Icc 0 b ×ˢ e.baseSet) :=
      (g0.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ)) (J := I))).contMDiffOn
    have hden_tot := hg0_sm.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hV_sm hV_sm
    have hden_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ g0.inner q.2 (e.symm q.2 v₀) (e.symm q.2 v₀))
        (Icc 0 b ×ˢ e.baseSet) :=
      fun q hq ↦ (contMDiffWithinAt_totalSpace_iff.mp (hden_tot q hq)).2
    have hV_ne : ∀ y ∈ e.baseSet, e.symm y v₀ ≠ 0 := fun y hy hzero ↦ by
      have h1 : (e ⟨y, e.symm y v₀⟩).2 = v₀ := congrArg Prod.snd (e.apply_mk_symm hy v₀)
      rw [hzero] at h1
      have h2 : (e ⟨y, (0 : TangentSpace I y)⟩).2 = 0 := by
        change e.linearEquivAt ℝ y hy 0 = 0
        exact map_zero _
      exact hv₀ (h1.symm.trans h2)
    have hden_pos : ∀ q ∈ Icc 0 b ×ˢ e.baseSet,
        0 < g0.inner q.2 (e.symm q.2 v₀) (e.symm q.2 v₀) :=
      fun q hq ↦ g0.pos q.2 _ (hV_ne q.2 hq.2)
    have hquot_sm := (hnum_sm (t, x₀) ⟨ht, hx₀⟩).div₀ (hden_sm (t, x₀) ⟨ht, hx₀⟩)
      (hden_pos (t, x₀) ⟨ht, hx₀⟩).ne'
    have hmem : Icc 0 b ×ˢ e.baseSet ∈ 𝓝[Icc 0 b ×ˢ Set.univ] (t, x₀) := by
      refine mem_nhdsWithin.mpr ⟨Set.univ ×ˢ e.baseSet, isOpen_univ.prod e.open_baseSet,
        ⟨mem_univ t, hx₀⟩, ?_⟩
      rintro ⟨s, y⟩ ⟨⟨_, hy⟩, ⟨hs, _⟩⟩
      exact ⟨hs, hy⟩
    refine (hquot_sm.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hmem] with q hq
      have hpos := hden_pos q hq
      simp only [Pi.div_apply, hconf q.1 hq.1 q.2 (e.symm q.2 v₀) (e.symm q.2 v₀)]
      exact (mul_div_cancel_right₀ (φ q.1 q.2) hpos.ne').symm
    · have hpos := hden_pos (t, x₀) ⟨ht, hx₀⟩
      simp only [uncurry_apply_pair, Pi.div_apply,
        hconf t ht x₀ (e.symm x₀ v₀) (e.symm x₀ v₀)]
      exact (mul_div_cancel_right₀ (φ t x₀) hpos.ne').symm
  exact ⟨φ, hφ_smooth, hφ_pos, hφ_zero, hconf, hφ_deriv⟩

end SurfaceConservationAndConformalFlow

/-! ### 3. Conformal Identities for Laplacian, Gradient, and Volume Integrals -/

section ConformalIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Conformal covariance of the 2D Laplace–Beltrami operator**: in dimension `2`, if
`g₁ = φ g₀` with smooth positive `φ`, then `Δ_{g₁} u = φ⁻¹ Δ_{g₀} u` at any point where `u` is
`C²`. -/
theorem laplaceBeltrami_eq_inv_mul_of_conformal_finrank_two
    (hdim : finrank ℝ E = 2)
    {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x : M, 0 < φ x)
    (hg₁ : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = φ x * g₀.inner x v w)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩;
      laplaceBeltrami I u x) =
      (φ x)⁻¹ *
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
          laplaceBeltrami I u x) := by
  have heq : g₁ = g₀.rescale φ hφ hφ_pos :=
    ContMDiffRiemannianMetric.ext fun y v w ↦ by
      rw [ContMDiffRiemannianMetric.rescale_inner]; exact hg₁ y v w
  subst heq
  have h := g₀.laplaceBeltrami_rescale (hn := by simp) hφ hφ_pos hu
  simp only [hdim, Nat.cast_ofNat, sub_self, zero_div, zero_mul, add_zero] at h
  exact h

/-- **Conformal scaling of the Riemannian gradient**: if `g₁ = φ g₀` with positive `φ`, then
`∇_{g₁} u = φ⁻¹ • ∇_{g₀} u` pointwise. -/
theorem mgradient_eq_inv_smul_of_conformal
    {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : M → ℝ} (hφ_pos : ∀ x : M, 0 < φ x)
    (hg₁ : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = φ x * g₀.inner x v w)
    (u : M → ℝ) (x : M) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩;
      mgradient I u x) =
      (φ x)⁻¹ •
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
          mgradient I u x) := by
  have hg₀ (v : TangentSpace I x) :
      g₀.inner x (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g₀.toRiemannianMetric⟩; mgradient I u x) v = mvfderiv I u x v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    exact TauCeti.Manifold.inner_mgradient v
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
  refine (TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
  change g₁.inner x ((φ x)⁻¹ • _) v = _
  rw [hg₁, map_smul, smul_apply, hg₀, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (hφ_pos x).ne', one_mul]

/-- **Conformal scaling of the gradient inner product**: if `g₁ = φ g₀` with positive `φ`, then
`⟪∇_{g₁} u, ∇_{g₁} w⟫_{g₁} = φ⁻¹ ⟪∇_{g₀} u, ∇_{g₀} w⟫_{g₀}`. -/
theorem inner_mgradient_eq_inv_mul_of_conformal
    {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : M → ℝ} (hφ_pos : ∀ x : M, 0 < φ x)
    (hg₁ : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = φ x * g₀.inner x v w)
    (u w : M → ℝ) (x : M) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩;
      inner ℝ (mgradient I u x) (mgradient I w x)) =
      (φ x)⁻¹ *
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
          inner ℝ (mgradient I u x) (mgradient I w x)) := by
  have hu := mgradient_eq_inv_smul_of_conformal hφ_pos hg₁ u x
  have hw := mgradient_eq_inv_smul_of_conformal hφ_pos hg₁ w x
  change g₁.inner x _ _ = (φ x)⁻¹ * g₀.inner x _ _
  rw [hu, hw, hg₁]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (hφ_pos x).ne', one_mul]

/-- **Conformal scaling of the squared gradient norm**: if `g₁ = φ g₀` with positive `φ`, then
`‖∇_{g₁} u‖_{g₁}² = φ⁻¹ ‖∇_{g₀} u‖_{g₀}²`. -/
theorem norm_sq_mgradient_eq_inv_mul_of_conformal
    {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : M → ℝ} (hφ_pos : ∀ x : M, 0 < φ x)
    (hg₁ : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = φ x * g₀.inner x v w)
    (u : M → ℝ) (x : M) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩;
      ‖mgradient I u x‖ ^ 2) =
      (φ x)⁻¹ *
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩;
          ‖mgradient I u x‖ ^ 2) := by
  have h := inner_mgradient_eq_inv_mul_of_conformal hφ_pos hg₁ u u x
  simpa only [real_inner_self_eq_norm_sq] using h

/-- Metric-bundled form of `norm_sq_mgradient_eq_inv_mul_of_conformal`:
`metricGradNormSq g₁ u x = (φ x)⁻¹ * metricGradNormSq g₀ u x`. -/
theorem metricGradNormSq_eq_inv_mul_of_conformal
    {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : M → ℝ} (hφ_pos : ∀ x : M, 0 < φ x)
    (hg₁ : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = φ x * g₀.inner x v w)
    (u : M → ℝ) (x : M) :
    metricGradNormSq g₁ u x = (φ x)⁻¹ * metricGradNormSq g₀ u x := by
  rw [metricGradNormSq_def, metricGradNormSq_def]
  exact norm_sq_mgradient_eq_inv_mul_of_conformal hφ_pos hg₁ u x

/-- **Conformal change-of-variables for 2D Riemannian volume integrals**: in dimension `2`, if
`g₁ = φ g₀` with smooth positive `φ`, then `∫ ψ dV_{g₁} = ∫ φ ψ dV_{g₀}`. -/
theorem integral_metricRiemannianVolume_eq_of_conformal_finrank_two
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : finrank ℝ E = 2)
    {g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x : M, 0 < φ x)
    (hg₁ : ∀ (x : M) (v w : TangentSpace I x), g₁.inner x v w = φ x * g₀.inner x v w)
    (ψ : M → ℝ) :
    ∫ x, ψ x ∂metricRiemannianVolume I M g₁ =
      ∫ x, φ x * ψ x ∂metricRiemannianVolume I M g₀ := by
  have heq : g₁ = g₀.rescale φ hφ hφ_pos :=
    ContMDiffRiemannianMetric.ext fun y v w ↦ by
      rw [ContMDiffRiemannianMetric.rescale_inner]; exact hg₁ y v w
  subst heq
  have hmap (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (f : M → ℝ) :
      ∫ x, f x ∂metricRiemannianVolume I M g' =
        ∫ x, f x.ofWithMetric ∂riemannianVolume I (WithMetric g') := by
    let e : WithMetric g' ≃ᵐ M :=
      { toFun := WithMetric.ofWithMetric
        invFun := WithMetric.toWithMetric g'
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := WithMetric.continuous_ofWithMetric.measurable
        measurable_invFun := WithMetric.continuous_toWithMetric.measurable }
    have hvol : metricRiemannianVolume I M g' =
        Measure.map e (riemannianVolume I (WithMetric g')) :=
      (metricRiemannianVolume_def I M g').trans
        (WithMetric.measurePreserving_ofWithMetric (g := g')).map_eq.symm
    rw [hvol]
    exact MeasureTheory.integral_map_equiv e f
  rw [hmap (g₀.rescale φ hφ hφ_pos) ψ,
    WithMetric.integral_riemannianVolume_rescale (g := g₀) (hf := hφ) (hf_pos := hφ_pos) ψ,
    hmap g₀ (fun x ↦ φ x * ψ x)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rw [hdim]
  norm_num

end ConformalIdentities

/-! ### 4. Parabolic Scalar Curvature Lower Bounds on Closed Intervals -/

section SurfaceScalarLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem surface_scalar_ge_subsolution_on_Icc
    (hdim : finrank ℝ E = 2) {b : ℝ} (hb : 0 < b)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g0 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg0 : g 0 = g0) (hg : IsSmoothNormalizedRicciFlowOn g (Icc 0 b))
    {φ φ' : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc 0 b))
    (hφ_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt φ (φ' t) t)
    (hinit : ∀ x : M, φ 0 ≤ metricScalarCurvature g0 x)
    (hode : ∀ t ∈ Ioo 0 b, φ' t ≤ φ t * (φ t - metricAverageScalarCurvature I M g0)) :
    ∀ t ∈ Icc 0 b, ∀ x : M, φ t ≤ metricScalarCurvature (g t) x := by
  let r : ℝ := metricAverageScalarCurvature I M g0
  have hR_cont : ContinuousOn (fun p : ℝ × M ↦ metricScalarCurvature (g p.1) p.2)
      (Icc 0 b ×ˢ Set.univ) :=
    continuousOn_metricScalarCurvature_Icc_of_Icc hb hg.smooth
  have hIco : ∀ t ∈ Ico 0 b, ∀ x : M, φ t ≤ metricScalarCurvature (g t) x := by
    intro t ht x
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · simpa only [hg0] using hinit x
    · obtain ⟨tM, _, htM⟩ :=
        isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1)
          ((continuousOn_const.mul (hφ_cont.mono (Icc_subset_Icc_right ht.2.le))).sub
            continuousOn_const)
      have hbound : ∀ s ∈ Icc 0 t, 2 * φ s - r ≤ 2 * φ tM - r := fun s hs ↦ htM hs
      have hsub := parabolic_lower_bound_of_ge_laplaceBeltrami (g := g) ht.1
        (u := fun s y ↦ metricScalarCurvature (g s) y)
        (u_t := fun s y ↦
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
          laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature y +
            (leviCivitaConnection I M).scalarCurvature y *
              ((leviCivitaConnection I M).scalarCurvature y -
                metricAverageScalarCurvature I M (g s)))
        (X := fun _ _ ↦ 0) (φ := φ) (φ' := φ') (F := fun _ s ↦ s * (s - r))
        (hR_cont.mono (prod_mono (Icc_subset_Icc_right ht.2.le) Subset.rfl))
        (fun s _ ↦ contMDiff_metricScalarCurvature_slice (g s))
        (fun s hs y ↦ by
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
          exact ((hg.mono Ioo_subset_Icc_self).hasDerivAt_scalarCurvature_surface hdim isOpen_Ioo
            ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ (fun _ _ _ ↦ rfl) y).hasDerivWithinAt)
        (hφ_cont.mono (Icc_subset_Icc_right ht.2.le))
        (fun s hs ↦ (hφ_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).hasDerivWithinAt)
        (fun y ↦ by simpa only [hg0] using hinit y)
        (fun s hs ↦ hode s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
        (fun s hs y ↦ by
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
          have hr_eq : metricAverageScalarCurvature I M (g s) = r := by
            rw [IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Icc hdim hg
              ⟨hs.1.le, le_trans hs.2 ht.2.le⟩, hg0]
          dsimp only
          rw [show (fun z ↦ metricScalarCurvature (g s) z) =
                (leviCivitaConnection I M).scalarCurvature from
              funext fun z ↦ metricScalarCurvature_eq_scalarCurvature (g s) (fun _ _ _ ↦ rfl) z,
            metricScalarCurvature_eq_scalarCurvature (g s) (fun _ _ _ ↦ rfl) y,
            hr_eq, inner_zero_left, add_zero])
        ⟨2 * φ tM - r, fun s hs y hlt ↦ by
          have h1 : φ s + metricScalarCurvature (g s) y - r ≤ 2 * φ tM - r := by
            linarith [hbound s ⟨hs.1.le, hs.2⟩]
          have h2 : φ s * (φ s - r) - metricScalarCurvature (g s) y *
              (metricScalarCurvature (g s) y - r) =
              (φ s + metricScalarCurvature (g s) y - r) *
                (φ s - metricScalarCurvature (g s) y) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hlt).le⟩
      exact hsub t (right_mem_Icc.mpr ht.1) x
  intro t ht x
  rcases lt_or_eq_of_le ht.2 with htb | htb_eq
  · exact hIco t ⟨ht.1, htb⟩ x
  · rw [htb_eq]
    have hcont_R_x : ContinuousWithinAt (fun s ↦ metricScalarCurvature (g s) x) (Ico 0 b) b :=
      (hR_cont (b, x) ⟨right_mem_Icc.mpr hb.le, mem_univ x⟩).comp (f := fun s : ℝ ↦ (s, x))
        (continuous_id.prodMk continuous_const).continuousWithinAt
        fun s hs ↦ ⟨Ico_subset_Icc_self hs, mem_univ x⟩
    have hcont_φ : ContinuousWithinAt φ (Ico 0 b) b :=
      (hφ_cont b (right_mem_Icc.mpr hb.le)).mono Ico_subset_Icc_self
    have _ : (𝓝[Ico 0 b] b).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hb]; infer_instance
    exact le_of_tendsto_of_tendsto hcont_φ hcont_R_x
      (eventually_nhdsWithin_of_forall fun s hs ↦ hIco s hs x)

/-- **Parabolic scalar curvature lower bounds along 2D normalized Ricci flow on `Icc 0 b`**:
for `r = metricAverageScalarCurvature I M g0` and `C > 0` with `r - C ≤ R_{g0}` and `-C ≤ R_{g0}`,
the three sign-dependent lower bounds hold for all `t ∈ Icc 0 b` and `x : M`:
* if `r < 0`, `r - C exp(r t) ≤ R_{g(t)}(x)`;
* if `r = 0`, `-C / (1 + C t) ≤ R_{g(t)}(x)`;
* if `0 < r`, `-C exp(r t) ≤ R_{g(t)}(x)`. -/
theorem IsSmoothNormalizedRicciFlowOn.surface_scalarCurvature_lower_bounds_on_Icc
    (hdim : finrank ℝ E = 2) {b : ℝ} (hb : 0 ≤ b)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g0 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg0 : g 0 = g0) (hg : IsSmoothNormalizedRicciFlowOn g (Icc 0 b))
    {C : ℝ} (hC : 0 < C)
    (hinit_r : ∀ x : M, metricAverageScalarCurvature I M g0 - C ≤ metricScalarCurvature g0 x)
    (hinit_0 : ∀ x : M, -C ≤ metricScalarCurvature g0 x) :
    let r := metricAverageScalarCurvature I M g0
    ∀ t ∈ Icc 0 b, ∀ x : M,
      (r < 0 → r - C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x) ∧
      (r = 0 → -C / (1 + C * t) ≤ metricScalarCurvature (g t) x) ∧
      (0 < r → -C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x) := by
  intro r t ht x
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hg0]
    refine ⟨fun _ ↦ by simpa using hinit_r x, fun _ ↦ by simpa using hinit_0 x,
      fun _ ↦ by simpa using hinit_0 x⟩
  · have hexp_cont : ContinuousOn (fun τ ↦ Real.exp (r * τ)) (Icc 0 b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hexp_deriv (τ : ℝ) : HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * τ) * r) τ :=
      ((hasDerivAt_id' τ).const_mul r).exp.congr_deriv (by ring)
    refine ⟨fun _ ↦ ?_, fun hr0 ↦ ?_, fun hr_pos ↦ ?_⟩
    · refine surface_scalar_ge_subsolution_on_Icc hdim hb_pos hg0 hg
        (φ := fun τ ↦ r - C * Real.exp (r * τ)) (φ' := fun τ ↦ -(C * r * Real.exp (r * τ)))
        (continuousOn_const.sub (continuousOn_const.mul hexp_cont))
        (fun τ _ ↦ ((hasDerivAt_const τ r).sub ((hexp_deriv τ).const_mul C)).congr_deriv (by ring))
        (fun y ↦ by simpa only [mul_zero, Real.exp_zero, mul_one] using hinit_r y)
        (fun τ _ ↦ by
          change -(C * r * Real.exp (r * τ)) ≤
            (r - C * Real.exp (r * τ)) * (r - C * Real.exp (r * τ) - r)
          nlinarith [sq_nonneg (C * Real.exp (r * τ))]) t ht x
    · have hden_pos (τ : ℝ) (hτ : τ ∈ Icc 0 b) : 0 < 1 + C * τ := by
        linarith [mul_nonneg hC.le hτ.1]
      refine surface_scalar_ge_subsolution_on_Icc hdim hb_pos hg0 hg
        (φ := fun τ ↦ -C / (1 + C * τ)) (φ' := fun τ ↦ (-C / (1 + C * τ)) ^ 2)
        (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun τ hτ ↦ (hden_pos τ hτ).ne')
        (fun τ hτ ↦ by
          have hpos := hden_pos τ ⟨hτ.1.le, hτ.2.le⟩
          have hd : HasDerivAt (fun s ↦ 1 + C * s) C τ :=
            ((hasDerivAt_const τ (1 : ℝ)).add ((hasDerivAt_id' τ).const_mul C)).congr_deriv
              (by ring)
          refine ((hasDerivAt_const τ (-C)).div hd hpos.ne').congr_deriv ?_
          field_simp [hpos.ne']; ring)
        (fun y ↦ by simpa only [mul_zero, add_zero, div_one] using hinit_0 y)
        (fun τ _ ↦ by
          change (-C / (1 + C * τ)) ^ 2 ≤ (-C / (1 + C * τ)) * (-C / (1 + C * τ) - r)
          rw [hr0, sub_zero, sq]) t ht x
    · refine surface_scalar_ge_subsolution_on_Icc hdim hb_pos hg0 hg
        (φ := fun τ ↦ -C * Real.exp (r * τ)) (φ' := fun τ ↦ -(C * r * Real.exp (r * τ)))
        (continuousOn_const.mul hexp_cont)
        (fun τ _ ↦ ((hexp_deriv τ).const_mul (-C)).congr_deriv (by ring))
        (fun y ↦ by simpa only [mul_zero, Real.exp_zero, mul_one] using hinit_0 y)
        (fun τ _ ↦ by
          change -(C * r * Real.exp (r * τ)) ≤
            (-C * Real.exp (r * τ)) * (-C * Real.exp (r * τ) - r)
          have h1 : 0 < C * r * Real.exp (r * τ) := mul_pos (mul_pos hC hr_pos) (Real.exp_pos _)
          nlinarith [sq_nonneg (C * Real.exp (r * τ))]) t ht x

end SurfaceScalarLowerBounds

end PaperLib.Manifold
