module

public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
public import PaperLib.Geometry.GeometricFlowsMinMax.TensorMaximum
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
import PaperLib.Geometry.IndexTheory.HodgeRegularity
import PaperLib.Geometry.IndexTheory.ModelReduction
import PaperLib.Geometry.Riemannian.EikonalDescent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# General Smooth Metric Flows, Normalized Flows, Yamabe Flow, and Time Reparametrization

Reusable geometric-flow infrastructure on compact boundaryless smooth Riemannian manifolds
`(M, g(t))`, proved under standard Lean axioms and extending `CurvatureEvolution`,
`CurvatureObservables`, `RicciFlowVolume`, and `TensorMaximum`:

1. **Bilinear trace, average scalar curvature, and general smooth metric flow predicates**:
   `metricBilinTrace`, `metricAverageScalarCurvature`, `IsSmoothMetricFlowOn`,
   `IsSmoothNormalizedRicciFlowOn`, `IsSmoothYamabeFlowOn`, `IsSmoothNormalizedYamabeFlowOn`,
   their `.mono` and smooth-metric-flow reductions, and `ContDiffOn ℝ ∞` / `ContinuousOn`
   regularity of integrals, total volume, and average scalar curvature along smooth metric
   families.
2. **Volume preservation, Gauss–Bonnet on surfaces, rescaling, and time reparametrization**:
   volume conservation under normalized Ricci flow, Gauss–Bonnet evaluation and time-constancy of
   average scalar curvature on closed oriented surfaces, constant-rescaling laws for Ricci/scalar
   curvature, Riemannian volume, total volume, and average scalar curvature, and the bidirectional
   time-reparametrization equivalence between unnormalized and normalized Ricci flows.

For the scalar curvature evolution PDEs, scaled parabolic maximum principle, Riccati/3D pinching
bounds, and the strong parabolic minimum principle, see
`PaperLib.Geometry.GeometricFlowsMinMax.ParabolicMinimum` and
`PaperLib.Geometry.GeometricFlowsMinMax.StrongParabolicMinimum`.

## Main declarations

* `Manifold.metricBilinTrace`, `Manifold.metricAverageScalarCurvature`
* `Manifold.contDiffOn_integral_metricFamily`,
  `Manifold.contDiffOn_metricTotalVolume_family`,
  `Manifold.contDiffOn_metricAverageScalarCurvature_family`
* `Manifold.IsSmoothMetricFlowOn`, `Manifold.IsSmoothNormalizedRicciFlowOn`,
  `Manifold.IsSmoothYamabeFlowOn`, `Manifold.IsSmoothNormalizedYamabeFlowOn`
* `Manifold.ricciFlow_isSmoothMetricFlowOn`,
  `Manifold.IsSmoothNormalizedRicciFlowOn.hasDerivAt_metricTotalVolume`,
  `Manifold.IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq_const_on_Ico`,
  `Manifold.metricAverageScalarCurvature_surface_eq`
* `Manifold.IsSmoothNormalizedRicciFlowOn.exists_ricciFlow_reparam_on_Ico`,
  `Manifold.ricciFlow_exists_normalizedRicciFlow_reparam_on_Ico`

## References

* Jia-Yong Wu, Er-Min Wang, Yu Zheng, *First eigenvalue of the $p$-Laplace operator along the
  Ricci flow*, arXiv:0912.4775 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

namespace Manifold

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function
  MeasureTheory Module Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Interval Manifold RealInnerProductSpace TauCeti Topology

/-! ### 1. Bilinear Trace, Average Scalar Curvature, and Smooth Metric Flow Predicates -/

section BilinTraceAndAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Metric trace `tr_g(h)(x) = tr(g_x⁻¹ ∘ h_x)` of a `(0, 2)`-tensor `h` with respect to `g`. -/
def metricBilinTrace
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    (((g.toNondegenerateMetric x).inverse).comp (h x)).toLinearMap

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unfolding lemma for `metricBilinTrace`. -/
theorem metricBilinTrace_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    metricBilinTrace g h x =
      LinearMap.trace ℝ (TangentSpace I x)
        (((g.toNondegenerateMetric x).inverse).comp (h x)).toLinearMap := by
  rw [metricBilinTrace]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Additivity of `metricBilinTrace` in `h`. -/
theorem metricBilinTrace_add
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h₁ h₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    metricBilinTrace g (h₁ + h₂) x = metricBilinTrace g h₁ x + metricBilinTrace g h₂ x := by
  simp only [metricBilinTrace_def, Pi.add_apply]
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Subtractivity of `metricBilinTrace` in `h`. -/
theorem metricBilinTrace_sub
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h₁ h₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    metricBilinTrace g (h₁ - h₂) x = metricBilinTrace g h₁ x - metricBilinTrace g h₂ x := by
  simp only [metricBilinTrace_def, Pi.sub_apply]
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_sub, map_sub]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Scalar-function homogeneity of `metricBilinTrace`. -/
theorem metricBilinTrace_smul
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    metricBilinTrace g (fun y ↦ f y • h y) x = f x * metricBilinTrace g h x := by
  simp only [metricBilinTrace_def]
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- The `g`-trace of `metricRicciCLM g` is `metricScalarCurvature g`. -/
@[simp]
theorem metricBilinTrace_ricciCLM
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricBilinTrace g (metricRicciCLM g) x = metricScalarCurvature g x := by
  let _ := contMDiffCovariantDerivative_toNondegenerateMetric g
  have hric : metricRicciCLM g x =
      ((g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap) := by
    ext v w; exact metricRicciCLM_eq_toNondegenerateMetric g x v w
  rw [metricBilinTrace_def, metricScalarCurvature_eq_trace, hric]

omit [T2Space M] in
/-- The `g`-trace of `f • g` is `finrank ℝ E * f`. -/
@[simp]
theorem metricBilinTrace_smul_inner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) :
    metricBilinTrace g (fun y ↦ f y • g.inner y) x = (finrank ℝ E : ℝ) * f x := by
  rw [metricBilinTrace_smul, metricBilinTrace_def]
  have hgx : g.inner x = g.toNondegenerateMetric x := by
    ext a b; exact (g.toNondegenerateMetric_apply x a b).symm
  have hid : ((g.toNondegenerateMetric x).inverse).comp (g.inner x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hgx]
    exact (g.toNondegenerateMetric.isStrong.isInvertible x).inverse_apply_self v
  rw [hid]
  change f x * LinearMap.trace ℝ (TangentSpace I x) LinearMap.id = _
  rw [LinearMap.trace_id, finrank_tangentSpace, mul_comm]

omit [T2Space M] in
/-- The `g`-trace of `g` is `finrank ℝ E`. -/
@[simp]
theorem metricBilinTrace_inner
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricBilinTrace g g.inner x = (finrank ℝ E : ℝ) := by
  simpa only [one_smul, mul_one] using metricBilinTrace_smul_inner g (fun _ ↦ 1) x

omit [T2Space M] in
/-- When `g` matches an installed `RiemannianBundle`, `metricBilinTrace g h x` agrees with
`LinearMap.BilinMap.metricTrace (h x).toLinearMap₁₂`. -/
theorem metricBilinTrace_eq_bilinFormTrace [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w)
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    metricBilinTrace g h x =
      LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h x)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [metricBilinTrace_def, LinearMap.trace_eq_sum_inner _ b,
    LinearMap.BilinMap.metricTrace_eq_sum _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i))
    ((g.toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse (h x (b i)))
  change (g.toNondegenerateMetric x) ((g.toNondegenerateMetric x).inverse (h x (b i))) (b i) =
    h x (b i) (b i) at happ
  rw [g.toNondegenerateMetric_apply, hg, real_inner_comm] at happ; exact happ

variable (I M) in
/-- Average scalar curvature `r_g = (∫ R_g dV_g) / Vol(M, g)` on a compact manifold `M`. -/
def metricAverageScalarCurvature [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  (∫ x, metricScalarCurvature g x ∂metricRiemannianVolume I M g) / metricTotalVolume I M g

/-- Unfolding lemma for `metricAverageScalarCurvature`. -/
theorem metricAverageScalarCurvature_def [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    metricAverageScalarCurvature I M g =
      (∫ x, metricScalarCurvature g x ∂metricRiemannianVolume I M g) /
        metricTotalVolume I M g := by
  rw [metricAverageScalarCurvature]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Smoothness (`ContDiffOn ℝ ∞`) of `τ ↦ ∫ x, F τ x ∂metricRiemannianVolume I M (g τ)` on any
open time interval `U` for jointly `C^∞` metric families `g` and integrands `F`. -/
theorem contDiffOn_integral_metricFamily [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun τ ↦ ∫ x, F τ x ∂metricRiemannianVolume I M (g τ)) U := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact
    isCompact_univ
  set s : Finset M := hfin.toFinset
  have hsum_ρ (x : M) : ∑ α ∈ s, ρ α x = 1 := ρ.sum_finsupport' x (mem_univ x) fun α hα ↦
    hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ α)
      (by simpa [SmoothPartitionOfUnity.mem_finsupport] using hα), mem_univ x⟩
  have hF_cont (τ : ℝ) (hτ : τ ∈ U) : Continuous (F τ) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hτ, mem_univ x⟩
  have hpiece (α : M) :
      ContDiffOn ℝ ∞ (fun τ ↦ ∫ x, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ)) U := by
    let K : Set M := tsupport (ρ α)
    have hK_comp : IsCompact K := (isClosed_tsupport _).isCompact
    have hK_sub : K ⊆ (extChartAt I α).source := by simpa only [extChartAt_source] using hρ α
    let k : Set E := (extChartAt I α) '' K
    have hk_comp : IsCompact k :=
      hK_comp.image_of_continuousOn ((continuousOn_extChartAt α).mono hK_sub)
    have hk_target : k ⊆ (extChartAt I α).target :=
      ((extChartAt I α).mapsTo.mono_left hK_sub).image_subset
    let x_of : E → M := (extChartAt I α).symm
    let G_c : ℝ → E → Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := fun τ z ↦
      Matrix.of fun i j ↦ (g τ).inner (x_of z)
        (chartLocalFrame (I := I) α i (x_of z)) (chartLocalFrame (I := I) α j (x_of z))
    let Φ : ℝ × E → ℝ := fun p ↦
      ρ α (x_of p.2) * (Real.sqrt (G_c p.1 p.2).det * F p.1 (x_of p.2))
    have hW_open : IsOpen (U ×ˢ (extChartAt I α).target) :=
      hU.prod (isOpen_extChartAt_target α)
    have hx_of_sm : ContMDiffOn 𝓘(ℝ, E) I ∞ x_of (extChartAt I α).target :=
      contMDiffOn_extChartAt_symm α
    have hsnd_sm : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd : ℝ × E → E)
        (U ×ˢ (extChartAt I α).target) :=
      contDiff_snd.contMDiff.contMDiffOn
    have hpair_sm : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × E ↦ (p.1, x_of p.2)) (U ×ˢ (extChartAt I α).target) := by
      have hfst : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E → ℝ)
          (U ×ˢ (extChartAt I α).target) := contDiff_fst.contMDiff.contMDiffOn
      exact hfst.prodMk (hx_of_sm.comp hsnd_sm
        fun (p : ℝ × E) (hp : p ∈ U ×ˢ (extChartAt I α).target) ↦ hp.2)
    have hG_sm (i j : Fin (finrank ℝ E)) :
        ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G_c p.1 p.2 i j) (U ×ˢ (extChartAt I α).target) := by
      let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
      have hfr (m : Fin (finrank ℝ E)) :
          ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
            (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (chartLocalFrame (I := I) α m q.2))
            (U ×ˢ (chartAt H α).source) :=
        (contMDiffOn_chartLocalFrame (I := I) (n := ∞) α m).comp contMDiffOn_snd
          fun q hq ↦ by simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet] using hq.2
      have hg' := (hg.mono (prod_mono Subset.rfl (subset_univ _))).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hfr i) (hfr j)
      have hmn : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
          (fun q : ℝ × M ↦ (g q.1).inner q.2
            (chartLocalFrame (I := I) α i q.2) (chartLocalFrame (I := I) α j q.2))
          (U ×ˢ (chartAt H α).source) :=
            fun q hq ↦ (contMDiffWithinAt_totalSpace_iff.mp (hg' q hq)).2
      rw [← contMDiffOn_iff_contDiffOn]
      exact hmn.comp hpair_sm fun p hp ↦
        ⟨hp.1, by rw [← extChartAt_source (I := I)]; exact (extChartAt I α).map_target hp.2⟩
    have hdet_pos : ∀ p ∈ U ×ˢ (extChartAt I α).target, 0 < (G_c p.1 p.2).det := fun p hp ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g p.1).toContinuousRiemannianMetric.toRiemannianMetric⟩
      have hbase : x_of p.2 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
          (extChartAt I α).map_target hp.2
      have hdet := chartGramMatrix_det_pos (I := I) α hbase
      convert hdet using 2; ext i j; simp [G_c, chartGramMatrix_apply]; rfl
    have hdet_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (G_c p.1 p.2).det)
        (U ×ˢ (extChartAt I α).target) := by
      simp_rw [Matrix.det_apply]
      refine ContDiffOn.sum fun σ _ ↦ ContDiffOn.const_smul _ ?_
      have hprod : ∀ s' : Finset (Fin (finrank ℝ E)),
          ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ ∏ i ∈ s', G_c p.1 p.2 (σ i) i)
            (U ×ˢ (extChartAt I α).target) := fun s' ↦ by
        induction s' using Finset.induction_on with
        | empty => simpa using contDiffOn_const
        | insert a s' ha ih =>
          simpa only [Finset.prod_insert ha] using (hG_sm (σ a) a).mul ih
      exact hprod Finset.univ
    have hdens_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Real.sqrt (G_c p.1 p.2).det)
        (U ×ˢ (extChartAt I α).target) :=
      hdet_sm.sqrt fun p hp ↦ (hdet_pos p hp).ne'
    have hρ_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ ρ α (x_of p.2))
        (U ×ˢ (extChartAt I α).target) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact ((ρ α).contMDiff.comp_contMDiffOn hx_of_sm).comp hsnd_sm
        fun (p : ℝ × E) (hp : p ∈ U ×ˢ (extChartAt I α).target) ↦ hp.2
    have hF_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ F p.1 (x_of p.2))
        (U ×ˢ (extChartAt I α).target) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact hF.comp hpair_sm fun p hp ↦ ⟨hp.1, mem_univ _⟩
    let _ : CompactSpace k := isCompact_iff_compactSpace.mp hk_comp
    let μk : Measure k := ((Module.finBasis ℝ E).addHaar.restrict k).comap Subtype.val
    have hμk_fin : IsFiniteMeasure μk := ⟨by
      rw [(MeasurableEmbedding.subtypeVal hk_comp.measurableSet).comap_apply,
        Set.image_univ, Subtype.range_coe_subtype]
      change ((Module.finBasis ℝ E).addHaar.restrict k) k < ⊤
      rw [Measure.restrict_apply hk_comp.measurableSet, Set.inter_self]
      exact hk_comp.measure_lt_top⟩
    refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μk)
      (g := fun _ : k ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) continuous_subtypeVal hW_open
      (hρ_sm.mul (hdens_sm.mul hF_sm)) (fun τ hτ y ↦ ⟨hτ, hk_target y.property⟩)).congr fun τ _ ↦ ?_
    have hcoord : ∫ x, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ) =
        ∫ z in k, Φ (τ, z) ∂(Module.finBasis ℝ E).addHaar := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul], metricRiemannianVolume_def]
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g τ).toContinuousRiemannianMetric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContinuousRiemannianBundle (g τ).toContinuousRiemannianMetric
      rw [TauCeti.setIntegral_riemannianVolume_of_subset (hρ α) hK_comp.measurableSet]
      refine setIntegral_congr_fun hk_comp.measurableSet fun z _ ↦ ?_
      dsimp only [Φ, x_of, G_c]; rw [chartVolumeDensity_def, smul_eq_mul]
      have hgram : chartGramMatrix (I := I) α ((extChartAt I α).symm z) =
          Matrix.of fun i j ↦ (g τ).inner ((extChartAt I α).symm z)
            (chartLocalFrame (I := I) α i ((extChartAt I α).symm z))
            (chartLocalFrame (I := I) α j ((extChartAt I α).symm z)) := by
        ext i j; rw [Riemannian.Tensor.chartGramMatrix_apply]; rfl
      rw [hgram]; ring
    have himg := MeasureTheory.integral_subtype_comap
      (μ := (Module.finBasis ℝ E).addHaar.restrict k) hk_comp.measurableSet fun z ↦ Φ (τ, z)
    rw [Measure.restrict_restrict hk_comp.measurableSet, Set.inter_self] at himg
    exact hcoord.trans (himg.symm.trans (by simp [Φ, μk]))
  refine (ContDiffOn.sum (s := s) fun α _ ↦ hpiece α).congr fun τ hτ ↦ ?_
  let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) (g τ)
  have hsum : ∑ α ∈ s, ∫ x, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ) =
      ∫ x, ∑ α ∈ s, ρ α x * F τ x ∂metricRiemannianVolume I M (g τ) := by
    simp_rw [← Pi.mul_apply (f := ⇑(ρ _)) (g := F τ)]
    rw [← integral_finsetSum s fun α _ ↦ ((ρ α).contMDiff.continuous.mul
      (hF_cont τ hτ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  rw [hsum]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp; rw [← Finset.sum_mul, hsum_ρ, one_mul])

/-- Smoothness (`ContDiffOn ℝ ∞`) of `τ ↦ metricTotalVolume I M (g τ)` on an open interval `U`. -/
theorem contDiffOn_metricTotalVolume_family [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun τ ↦ metricTotalVolume I M (g τ)) U :=
  (contDiffOn_integral_metricFamily hU hg (F := fun _ _ ↦ (1 : ℝ))
    (contMDiffOn_const (c := (1 : ℝ)))).congr fun τ _ ↦
    (integral_one_metricRiemannianVolume (g τ)).symm

/-- Continuity of `τ ↦ metricTotalVolume I M (g τ)` on `Ico a c` (`a < c`). -/
theorem continuousOn_metricTotalVolume_Ico [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun τ ↦ metricTotalVolume I M (g τ)) (Ico a c) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    exact (continuousOn_Ico_of_continuousOn_open_family hac hg (fun g₀ _ ↦ metricTotalVolume I M g₀)
      fun _ {_} hU hg' ↦ (contDiffOn_metricTotalVolume_family hU hg').continuousOn.comp
        continuousOn_fst fun _ hq ↦ hq.1).comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, mem_univ x₀⟩
  · rw [not_nonempty_iff] at hM
    exact (continuousOn_const (c := (0 : ℝ))).congr fun τ _ ↦ by
      simp [metricTotalVolume_def, Measure.real, Set.univ_eq_empty_iff.mpr hM]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `τ ↦ metricAverageScalarCurvature I M (g τ)` on `U`. -/
theorem contDiffOn_metricAverageScalarCurvature_family [I.Boundaryless] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun τ ↦ metricAverageScalarCurvature I M (g τ)) U := by
  by_cases hM : Nonempty M
  · have hnum := contDiffOn_integral_metricFamily hU hg
      (F := fun t x ↦ metricScalarCurvature (g t) x)
      (contMDiffOn_metricScalarCurvature_family hU hg)
    exact (hnum.div (contDiffOn_metricTotalVolume_family hU hg) fun τ _ ↦
      (metricTotalVolume_pos (g τ)).ne').congr fun τ _ ↦
        (metricAverageScalarCurvature_def (g τ)).symm
  · rw [not_nonempty_iff] at hM
    exact (contDiffOn_const (c := (0 : ℝ))).congr fun τ _ ↦ by
      simp [metricAverageScalarCurvature_def, metricTotalVolume_def, Measure.real,
        Set.univ_eq_empty_iff.mpr hM]

/-- Continuity of `τ ↦ metricAverageScalarCurvature I M (g τ)` on `Ico a c` (`a < c`). -/
theorem continuousOn_metricAverageScalarCurvature_Ico [I.Boundaryless] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun τ ↦ metricAverageScalarCurvature I M (g τ)) (Ico a c) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    exact (continuousOn_Ico_of_continuousOn_open_family hac hg
      (fun g₀ _ ↦ metricAverageScalarCurvature I M g₀) fun _ {_} hU hg' ↦
        (contDiffOn_metricAverageScalarCurvature_family hU hg').continuousOn.comp
          continuousOn_fst fun _ hq ↦ hq.1).comp
            (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, mem_univ x₀⟩
  · rw [not_nonempty_iff] at hM
    exact (continuousOn_const (c := (0 : ℝ))).congr fun τ _ ↦ by
      simp [metricAverageScalarCurvature_def, metricTotalVolume_def, Measure.real,
        Set.univ_eq_empty_iff.mpr hM]

end BilinTraceAndAverage

section FlowPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Smooth 1-parameter metric family solving a general smooth metric flow `∂_t g = -2 h` on `s`. -/
structure IsSmoothMetricFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (s : Set ℝ) : Prop where
  /-- Joint smoothness of `(t, x) ↦ g(t)_x`. -/
  smooth_g : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2))
    (s ×ˢ Set.univ)
  /-- Joint smoothness of `(t, x) ↦ h(t)_x`. -/
  smooth_h : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2 (h q.1 q.2))
    (s ×ˢ Set.univ)
  /-- Symmetry of `h t x` on `s`. -/
  symm_h : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x), h t x v w = h t x w v
  /-- Pointwise metric flow PDE `∂_t g(t) = -2 h(t)` on `s`. -/
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x v w) (-2 * h t x v w) t

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Restricting a smooth metric flow to a smaller time subset preserves `IsSmoothMetricFlowOn`. -/
theorem IsSmoothMetricFlowOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {s s' : Set ℝ} (hg : IsSmoothMetricFlowOn g h s) (hss' : s' ⊆ s) :
    IsSmoothMetricFlowOn g h s' where
  smooth_g := hg.smooth_g.mono (Set.prod_mono hss' Subset.rfl)
  smooth_h := hg.smooth_h.mono (Set.prod_mono hss' Subset.rfl)
  symm_h t ht := hg.symm_h t (hss' ht)
  flow t ht := hg.flow t (hss' ht)

/-- Smooth 1-parameter metric family solving normalized Ricci flow `∂_t g = -2 Ric + (2/n) r g`. -/
structure IsSmoothNormalizedRicciFlowOn [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop where
  /-- Joint smoothness of `(t, x) ↦ g(t)_x`. -/
  smooth : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2))
    (s ×ˢ Set.univ)
  /-- Pointwise normalized Ricci flow PDE on `s`. -/
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * metricRicciCLM (g t) x v w +
        (2 / (finrank ℝ E : ℝ)) * metricAverageScalarCurvature I M (g t) * (g t).inner x v w) t

/-- Restricting a smooth normalized Ricci flow to a smaller time subset preserves it. -/
theorem IsSmoothNormalizedRicciFlowOn.mono [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (hg : IsSmoothNormalizedRicciFlowOn g s) (hss' : s' ⊆ s) :
    IsSmoothNormalizedRicciFlowOn g s' where
  smooth := hg.smooth.mono (Set.prod_mono hss' Subset.rfl)
  flow t ht := hg.flow t (hss' ht)

/-- Smooth 1-parameter metric family solving Yamabe flow `∂_t g = -R g`. -/
structure IsSmoothYamabeFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop where
  /-- Joint smoothness of `(t, x) ↦ g(t)_x`. -/
  smooth : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2))
    (s ×ˢ Set.univ)
  /-- Pointwise Yamabe flow PDE `∂_t g = -R_g g` on `s`. -/
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x v w) (-metricScalarCurvature (g t) x * (g t).inner x v w) t

/-- Restricting a smooth Yamabe flow to a smaller time subset preserves `IsSmoothYamabeFlowOn`. -/
theorem IsSmoothYamabeFlowOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (hg : IsSmoothYamabeFlowOn g s) (hss' : s' ⊆ s) :
    IsSmoothYamabeFlowOn g s' where
  smooth := hg.smooth.mono (Set.prod_mono hss' Subset.rfl)
  flow t ht := hg.flow t (hss' ht)

/-- Smooth 1-parameter metric family solving normalized Yamabe flow `∂_t g = (r - R) g`. -/
structure IsSmoothNormalizedYamabeFlowOn [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop where
  /-- Joint smoothness of `(t, x) ↦ g(t)_x`. -/
  smooth : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2))
    (s ×ˢ Set.univ)
  /-- Pointwise normalized Yamabe flow PDE `∂_t g = (r_g - R_g) g` on `s`. -/
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      ((metricAverageScalarCurvature I M (g t) - metricScalarCurvature (g t) x) *
        (g t).inner x v w) t

/-- Restricting a smooth normalized Yamabe flow to a smaller time subset preserves it. -/
theorem IsSmoothNormalizedYamabeFlowOn.mono [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (hg : IsSmoothNormalizedYamabeFlowOn g s) (hss' : s' ⊆ s) :
    IsSmoothNormalizedYamabeFlowOn g s' where
  smooth := hg.smooth.mono (Set.prod_mono hss' Subset.rfl)
  flow t ht := hg.flow t (hss' ht)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffOn_bilin_add_smul {s : Set ℝ} {f : ℝ × M → ℝ}
    (S₁ S₂ : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hS₁ : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (S₁ q.1 q.2)) (s ×ˢ Set.univ))
    (hS₂ : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (S₂ q.1 q.2)) (s ×ˢ Set.univ))
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (s ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (S₁ q.1 q.2 + f q • S₂ q.1 q.2)) (s ×ˢ Set.univ) := by
  rintro ⟨t₁, x₁⟩ hq₁
  let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₁
  have hx₁ : x₁ ∈ eB.baseSet := mem_baseSet_trivializationAt _ _ x₁
  rw [contMDiffWithinAt_totalSpace_iff]
  have h1 := (contMDiffWithinAt_totalSpace_iff.mp (hS₁ (t₁, x₁) hq₁)).2
  have h2 := (contMDiffWithinAt_totalSpace_iff.mp (hS₂ (t₁, x₁) hq₁)).2
  refine ⟨contMDiffWithinAt_snd, (h1.add ((hf (t₁, x₁) hq₁).smul h2)).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod eB.open_baseSet).mem_nhds
      ⟨mem_univ t₁, hx₁⟩)] with q hq
    change (eB.linearEquivAt ℝ q.2 hq.2) (S₁ q.1 q.2 + f q • S₂ q.1 q.2) = _
    rw [map_add, map_smul]; rfl
  · change (eB.linearEquivAt ℝ x₁ hx₁) (S₁ t₁ x₁ + f (t₁, x₁) • S₂ t₁ x₁) = _
    rw [map_add, map_smul]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffOn_bilin_smul {s : Set ℝ} {f : ℝ × M → ℝ}
    (S : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hS : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (S q.1 q.2)) (s ×ˢ Set.univ))
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (s ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (f q • S q.1 q.2)) (s ×ˢ Set.univ) := by
  have h0 : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (0 : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 →L[ℝ] ℝ)) (s ×ˢ Set.univ) := fun q _ ↦
    ((contMDiff_zeroSection (IB := I) (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      (n := ∞) q.2).comp q (contMDiffAt_snd (I := 𝓘(ℝ)) (J := I))).contMDiffWithinAt
  exact (contMDiffOn_bilin_add_smul (fun _ _ ↦ 0) S h0 hS hf).congr fun q _ ↦ by simp

/-- Every smooth Ricci flow on an open interval `U` is a smooth metric flow with
`h(t) = metricRicciCLM (g t)`. -/
theorem ricciFlow_isSmoothMetricFlowOn
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U) :
    IsSmoothMetricFlowOn g (fun t ↦ metricRicciCLM (g t)) U where
  smooth_g := hg.smooth
  smooth_h := contMDiffOn_metricRicciCLM_family hU hg.smooth
  symm_h t _ x v w := metricRicciCLM_symm (g t) x v w
  flow t ht x v w := by
    have hfl := hg.flow t ht x v w; dsimp only at hfl
    rwa [← ricciTensor_toNondegenerateMetric_eq_withMetric,
      ← metricRicciCLM_eq_toNondegenerateMetric] at hfl

/-- Every smooth normalized Ricci flow on an open interval `U` is a smooth metric flow with
`h(t) = Ric_{g(t)} - (r_{g(t)} / n) g(t)`. -/
theorem IsSmoothNormalizedRicciFlowOn.isSmoothMetricFlowOn [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedRicciFlowOn g U) :
    IsSmoothMetricFlowOn g
      (fun t x ↦ metricRicciCLM (g t) x -
        (metricAverageScalarCurvature I M (g t) / (finrank ℝ E : ℝ)) • (g t).inner x) U where
  smooth_g := hg.smooth
  smooth_h := by
    have hr : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ -(metricAverageScalarCurvature I M (g q.1) / (finrank ℝ E : ℝ)))
        (U ×ˢ Set.univ) :=
      (((contDiffOn_metricAverageScalarCurvature_family hU hg.smooth).div_const
        (finrank ℝ E : ℝ)).neg.contMDiffOn).comp contMDiffOn_fst fun q hq ↦ hq.1
    refine (contMDiffOn_bilin_add_smul (fun t ↦ metricRicciCLM (g t)) (fun t ↦ (g t).inner)
      (contMDiffOn_metricRicciCLM_family hU hg.smooth) hg.smooth hr).congr fun q _ ↦ ?_
    congr 1; ext v w; simp [sub_eq_add_neg]
  symm_h t _ x v w := by
    simp only [sub_apply, smul_apply, smul_eq_mul, metricRicciCLM_symm, (g t).symm]
  flow t ht x v w := by
    refine (hg.flow t ht x v w).congr_deriv ?_; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

/-- Every smooth Yamabe flow on an open interval `U` is a smooth metric flow with
`h(t) = (R_{g(t)} / 2) g(t)`. -/
theorem IsSmoothYamabeFlowOn.isSmoothMetricFlowOn
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothYamabeFlowOn g U) :
    IsSmoothMetricFlowOn g
      (fun t x ↦ (metricScalarCurvature (g t) x / 2) • (g t).inner x) U where
  smooth_g := hg.smooth
  smooth_h := contMDiffOn_bilin_smul (fun t ↦ (g t).inner) hg.smooth
    ((contMDiffOn_metricScalarCurvature_family hU hg.smooth).div_const 2)
  symm_h t _ x v w := by simp only [smul_apply, smul_eq_mul, (g t).symm]
  flow t ht x v w := by
    refine (hg.flow t ht x v w).congr_deriv ?_; simp only [smul_apply, smul_eq_mul]; ring

/-- Every smooth normalized Yamabe flow on an open interval `U` is a smooth metric flow with
`h(t) = ((R_{g(t)} - r_{g(t)}) / 2) g(t)`. -/
theorem IsSmoothNormalizedYamabeFlowOn.isSmoothMetricFlowOn [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedYamabeFlowOn g U) :
    IsSmoothMetricFlowOn g
      (fun t x ↦ ((metricScalarCurvature (g t) x - metricAverageScalarCurvature I M (g t)) / 2) •
        (g t).inner x) U where
  smooth_g := hg.smooth
  smooth_h := by
    have hr : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ metricAverageScalarCurvature I M (g q.1)) (U ×ˢ Set.univ) :=
      (contDiffOn_metricAverageScalarCurvature_family hU hg.smooth).contMDiffOn.comp
        contMDiffOn_fst fun q hq ↦ hq.1
    exact contMDiffOn_bilin_smul (fun t ↦ (g t).inner) hg.smooth
      (((contMDiffOn_metricScalarCurvature_family hU hg.smooth).sub hr).div_const 2)
  symm_h t _ x v w := by simp only [smul_apply, smul_eq_mul, (g t).symm]
  flow t ht x v w := by
    refine (hg.flow t ht x v w).congr_deriv ?_; simp only [smul_apply, smul_eq_mul]; ring

end FlowPredicates

/-! ### 2. Volume Preservation, Surface Gauss–Bonnet, Scaling, and Time Reparametrization -/

section VolumeAndReparam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Volume preservation along normalized Ricci flow (derivative form)**:
`d/dt Vol(M, g(t)) = 0` at every `t ∈ U` (`IsOpen U`, `1 ≤ finrank ℝ E`). -/
theorem IsSmoothNormalizedRicciFlowOn.hasDerivAt_metricTotalVolume
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ metricTotalVolume I M (g τ)) 0 t := by
  by_cases hM : Nonempty M
  · let n : ℝ := (finrank ℝ E : ℝ)
    have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let r : ℝ := metricAverageScalarCurvature I M (g t)
    let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
      (-2 : ℝ) • metricRicciCLM (g t) y + ((2 / n) * r) • (g t).inner y
    have hI := hasDerivAt_integral_metricFamily hU hg.smooth ht (h := h) (fun y v w ↦
      (hg.flow t ht y v w).congr_deriv (by
        simp only [h, add_apply, smul_apply, smul_eq_mul]; ring))
      (F := fun _ _ ↦ (1 : ℝ)) (contMDiffOn_const (c := (1 : ℝ)))
      (fun _ ↦ hasDerivAt_const t (1 : ℝ))
    have htr (y : M) :
        LinearMap.trace ℝ (TangentSpace I y)
          (((g t).toNondegenerateMetric y).inverse.comp (h y)).toLinearMap =
          -2 * metricScalarCurvature (g t) y + 2 * r := by
      change metricBilinTrace (g t) h y = _
      rw [show h = (-2 : ℝ) • metricRicciCLM (g t) + fun y ↦ ((2 / n) * r) • (g t).inner y from rfl,
        metricBilinTrace_add, show (-2 : ℝ) • metricRicciCLM (g t) =
          fun y ↦ (-2 : ℝ) • metricRicciCLM (g t) y from rfl,
        metricBilinTrace_smul, metricBilinTrace_ricciCLM, metricBilinTrace_smul_inner]
      change -2 * metricScalarCurvature (g t) y + n * ((2 / n) * r) = _
      field_simp [hn_ne]
    let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) (g t)
    have hR_int : Integrable (fun x : M ↦ metricScalarCurvature (g t) x)
        (metricRiemannianVolume I M (g t)) :=
      ((contMDiffOn_metricScalarCurvature_family hU hg.smooth).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hval : ∫ x, (0 + (1 / 2 : ℝ) * 1 * LinearMap.trace ℝ (TangentSpace I x)
        (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap)
        ∂metricRiemannianVolume I M (g t) = 0 := by
      simp_rw [htr]
      rw [show (fun x : M ↦ 0 + (1 / 2 : ℝ) * 1 * (-2 * metricScalarCurvature (g t) x + 2 * r)) =
          fun x ↦ r - metricScalarCurvature (g t) x from funext fun _ ↦ by ring,
        integral_sub (integrable_const r) hR_int, integral_const, smul_eq_mul,
        ← metricTotalVolume_def]
      dsimp only [r]
      rw [metricAverageScalarCurvature_def, mul_div_cancel₀ _ (metricTotalVolume_pos (g t)).ne',
        sub_self]
    rw [hval] at hI
    exact hI.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
      (integral_one_metricRiemannianVolume (g τ)).symm)
  · rw [not_nonempty_iff] at hM
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp [metricTotalVolume_def, Measure.real, Set.univ_eq_empty_iff.mpr hM])

/-- **Volume preservation along normalized Ricci flow on `Ico a b`**:
`Vol(M, g(t)) = Vol(M, g(a))` for all `t ∈ Ico a b` (`1 ≤ finrank ℝ E`). -/
theorem IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq_const_on_Ico [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hg : IsSmoothNormalizedRicciFlowOn g (Ico a b))
    {t : ℝ} (ht : t ∈ Ico a b) :
    metricTotalVolume I M (g t) = metricTotalVolume I M (g a) := by
  have hcont : ContinuousOn (fun τ ↦ metricTotalVolume I M (g τ)) (Icc a t) :=
    (continuousOn_metricTotalVolume_Ico (lt_of_le_of_lt ht.1 ht.2) hg.smooth).mono
      (Icc_subset_Ico_right ht.2)
  have hderiv : ∀ τ ∈ interior (Icc a t),
      HasDerivWithinAt (fun s ↦ metricTotalVolume I M (g s)) 0 (interior (Icc a t)) τ :=
    fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_metricTotalVolume hn isOpen_Ioo
        ⟨hτ.1, lt_trans hτ.2 ht.2⟩).hasDerivWithinAt
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t) hcont hderiv (fun _ _ ↦ le_rfl)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hcont hderiv (fun _ _ ↦ le_rfl)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)

/-- **Volume preservation along normalized Ricci flow on `Ici a`**:
`Vol(M, g(t)) = Vol(M, g(a))` for all `t ≥ a` (`1 ≤ finrank ℝ E`). -/
theorem IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq_const_on_Ici [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a : ℝ} (hg : IsSmoothNormalizedRicciFlowOn g (Ici a)) {t : ℝ} (ht : a ≤ t) :
    metricTotalVolume I M (g t) = metricTotalVolume I M (g a) :=
  (hg.mono Ico_subset_Ici_self).metricTotalVolume_eq_const_on_Ico hn ⟨ht, lt_add_one t⟩

private theorem hodge_theorem_model_local {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (HodgeLocal.Euc m) N] [IsManifold (𝓡 m) ∞ N] [CompactSpace N]
    [BoundarylessManifold (𝓡 m) N] [T2Space N]
    [RiemannianBundle (TangentSpace (M := N) (𝓡 m))]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (HodgeLocal.Euc m) (TangentSpace (M := N) (𝓡 m))]
    [NeZero m] (o : Manifold.Orientation (𝓡 m) N (Fin m)) {k l : ℕ} (hkl : k + l = m) :
    FiniteDimensional ℝ (harmonicForms o hkl) ∧
      Function.Bijective (harmonicForms.toDeRhamCohomology o hkl) := by
  have hG : ∀ w : HodgeSobolev.FormH1 o hkl,
      (1 : ℝ) * ‖w‖ ^ 2 ≤ HodgeSobolev.dirichletForm o hkl w w +
        (1 : ℝ) * ‖HodgeSobolev.toL2 o hkl w‖ ^ 2 := fun w ↦ by
    rw [one_mul, one_mul, HodgeSobolev.norm_sq_eq_dirichletForm_add]
  let ι : harmonicForms o hkl →ₗ[ℝ] (HodgeSobolev.dirichletForm o hkl).ker :=
    { toFun := fun α ↦ ⟨HodgeSobolev.ofSmoothH1 o hkl α.val, by
        rw [LinearMap.mem_ker]; ext v; rw [zero_apply]
        change HodgeSobolev.dirichletForm o hkl (HodgeSobolev.ofSmoothH1 o hkl α.val) v = 0
        rw [HodgeSobolev.dirichletForm_comm, HodgeSobolev.dirichletForm_ofSmoothH1_right,
          (mem_harmonicForms o hkl α.val).mp α.property, map_zero, inner_zero_right]⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.val b.val)
      map_smul' := fun r a ↦ Subtype.ext (map_smul _ r a.val) }
  have hι_inj : Function.Injective ι := fun α β h ↦ Subtype.ext <|
    HodgeSobolev.ofSmoothL2_injective o hkl <| by
      rw [← HodgeSobolev.toL2_ofSmoothH1 o hkl α.val, ← HodgeSobolev.toL2_ofSmoothH1 o hkl β.val]
      exact congrArg (HodgeSobolev.toL2 o hkl ∘ Subtype.val) h
  let _ := (HodgeSobolev.isCompactOperator_toL2 o hkl).finiteDimensional_ker_of_garding
    zero_lt_one hG
  let _ : FiniteDimensional ℝ (harmonicForms o hkl) := FiniteDimensional.of_injective ι hι_inj
  refine ⟨inferInstance, harmonicForms.toDeRhamCohomology_injective o hkl, fun c ↦ ?_⟩
  obtain ⟨⟨α, hα_closed⟩, rfl⟩ := deRhamCohomology.mk_surjective (I := 𝓡 m) k c
  let H_L2 : Submodule ℝ (HodgeSobolev.FormL2 o hkl) :=
    (harmonicForms o hkl).map (HodgeSobolev.ofSmoothL2 o hkl)
  let ιH : harmonicForms o hkl →ₗ[ℝ] H_L2 :=
    { toFun := fun γ ↦ ⟨HodgeSobolev.ofSmoothL2 o hkl γ.val, Submodule.mem_map_of_mem γ.property⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.val b.val)
      map_smul' := fun r a ↦ Subtype.ext (map_smul _ r a.val) }
  let _ : FiniteDimensional ℝ H_L2 := Module.Finite.of_surjective ιH fun ⟨y, hy⟩ ↦ by
    obtain ⟨γ, hγ, rfl⟩ := Submodule.mem_map.mp hy; exact ⟨⟨γ, hγ⟩, rfl⟩
  let _ : CompleteSpace H_L2 := FiniteDimensional.completeSpace ℝ H_L2
  obtain ⟨αH, hαH_mem, hαH_eq⟩ :=
    Submodule.mem_map.mp (H_L2.starProjection_apply_mem (HodgeSobolev.ofSmoothL2 o hkl α))
  let η : SmoothForm (𝓡 m) N ℝ k := α - αH
  let ℓ : StrongDual ℝ (HodgeSobolev.FormH1 o hkl) :=
    (innerSL ℝ (HodgeSobolev.ofSmoothL2 o hkl η)).comp (HodgeSobolev.toL2 o hkl)
  have hcompat : ∀ u : HodgeSobolev.FormH1 o hkl,
      (∀ v : HodgeSobolev.FormH1 o hkl, HodgeSobolev.dirichletForm o hkl v u = 0) → ℓ u = 0 := by
    intro u hu
    obtain ⟨γ, rfl, hΔγ⟩ := HodgeSobolev.exists_smooth_of_weak_laplacian o hkl u 0 fun v ↦ by
      rw [HodgeSobolev.dirichletForm_comm, hu v, map_zero, inner_zero_left]
    change ⟪HodgeSobolev.ofSmoothL2 o hkl η,
      HodgeSobolev.toL2 o hkl (HodgeSobolev.ofSmoothH1 o hkl γ)⟫_ℝ = 0
    have hη_eq : HodgeSobolev.ofSmoothL2 o hkl η = HodgeSobolev.ofSmoothL2 o hkl α -
        H_L2.starProjection (HodgeSobolev.ofSmoothL2 o hkl α) := by
      rw [map_sub, hαH_eq]
    rw [HodgeSobolev.toL2_ofSmoothH1, hη_eq]
    exact H_L2.starProjection_inner_eq_zero (HodgeSobolev.ofSmoothL2 o hkl α)
      (HodgeSobolev.ofSmoothL2 o hkl γ)
      (Submodule.mem_map_of_mem ((mem_harmonicForms o hkl γ).mpr hΔγ))
  obtain ⟨w, hw⟩ :=
    ((HodgeSobolev.isCompactOperator_toL2 o hkl).exists_forall_apply_eq_iff_of_garding
      zero_lt_one hG ℓ).mpr hcompat
  obtain ⟨β, _, hΔβ⟩ := HodgeSobolev.exists_smooth_of_weak_laplacian o hkl w η hw
  have hdecomp : α ∈ harmonicForms o hkl ⊔ exactForms (𝓡 m) N k ⊔ coexactForms o hkl := by
    rw [show α = αH + SmoothForm.hodgeLaplacian o hkl β from by rw [hΔβ]; simp [η], sup_assoc]
    refine Submodule.add_mem_sup hαH_mem ?_
    rcases k with _ | k <;> rcases l with _ | l
    · rw [SmoothForm.hodgeLaplacian_zero_zero]; exact zero_mem _
    · rw [SmoothForm.hodgeLaplacian_zero_add_one o hkl (by omega)]
      exact Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).mpr ⟨_, rfl⟩)
    · rw [SmoothForm.hodgeLaplacian_add_one_zero]
      exact Submodule.mem_sup_left
        (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ _)
    · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl (by omega)]
      exact add_mem
        (Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).mpr ⟨_, rfl⟩))
        (Submodule.mem_sup_left
          (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ _))
  have hmem : α ∈ closedForms (𝓡 m) N k ⊓
      (harmonicForms o hkl ⊔ exactForms (𝓡 m) N k ⊔ coexactForms o hkl) := ⟨hα_closed, hdecomp⟩
  rw [closedForms_inf_sup_coexactForms o hkl] at hmem
  obtain ⟨αH', hαH', αE, hαE, hsum⟩ := Submodule.mem_sup.mp hmem
  refine ⟨⟨αH', hαH'⟩, ?_⟩
  rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  change αH' - α ∈ exactForms (𝓡 m) N k
  rw [show αH' - α = -αE from by rw [← hsum]; abel]
  exact neg_mem hαE

/-- **Gauss–Bonnet average scalar curvature on a closed oriented 2-surface**:
`r_g = 4 π χ_dR(M) / Vol(M, g)`. -/
theorem metricAverageScalarCurvature_surface_eq [I.Boundaryless] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] (hdim : finrank ℝ E = 2)
    (o : Manifold.Orientation I M (Fin 2))
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    metricAverageScalarCurvature I M g =
      4 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g := by
  rw [metricAverageScalarCurvature_def]
  congr 1
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  rw [metricRiemannianVolume_eq_riemannianVolume g (fun _ _ _ ↦ rfl),
    show (fun x ↦ metricScalarCurvature g x) = (leviCivitaConnection I M).scalarCurvature from
      funext fun x ↦ metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x]
  have hred := TauCeti.atiyahSinger_hodge_gaussBonnet_chern_reduce
    (fun m₀ hm _ _ _ _ _ _ _ _ _ _ _ o₀ _ _ hkl ↦ by
      let _ : NeZero m₀ := ⟨by omega⟩; exact hodge_theorem_model_local o₀ hkl)
    (fun _ hr _ _ _ _ _ _ _ _ _ _ _ o₀ hdim' ↦ TauCeti.chernGaussBonnet_euclidean hr o₀ hdim')
    o
  have hcgb := hred.2 1 (by simpa using hdim)
  simp_rw [TauCeti.chernGaussBonnetDensity_one I M (by simpa using hdim)] at hcgb
  rw [integral_div] at hcgb
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  exact (div_eq_iff h4pi).1 hcgb |>.trans (mul_comm _ _)

/-- Along a normalized Ricci flow on a closed oriented 2-surface, average scalar curvature is
constant in time on `Ico a b`. -/
theorem IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Ico
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2))
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b : ℝ} (hg : IsSmoothNormalizedRicciFlowOn g (Ico a b))
    {t : ℝ} (ht : t ∈ Ico a b) :
    metricAverageScalarCurvature I M (g t) = metricAverageScalarCurvature I M (g a) := by
  rw [metricAverageScalarCurvature_surface_eq hdim o (g t),
    metricAverageScalarCurvature_surface_eq hdim o (g a),
    hg.metricTotalVolume_eq_const_on_Ico (by omega) ht]

/-- Along a normalized Ricci flow on a closed oriented 2-surface, average scalar curvature is
constant in time on `Ici a`. -/
theorem IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Ici
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (hdim : finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2))
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a : ℝ} (hg : IsSmoothNormalizedRicciFlowOn g (Ici a)) {t : ℝ} (ht : a ≤ t) :
    metricAverageScalarCurvature I M (g t) = metricAverageScalarCurvature I M (g a) :=
  (hg.mono Ico_subset_Ici_self).metricAverageScalarCurvature_eq_const_on_Ico hdim o
    ⟨ht, lt_add_one t⟩

/-- Constant rescaling leaves `metricRicciCLM` invariant: `Ric_{c g} = Ric_g`. -/
@[simp]
theorem metricRicciCLM_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricRicciCLM (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x = metricRicciCLM g x := by
  ext v w
  have h1 : metricRicciCLM g x v w = (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; (leviCivitaConnection I M).ricciTensor x v w) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
  have h2 : metricRicciCLM (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x v w =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩
      (leviCivitaConnection I M).ricciTensor x v w) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩
    rw [metricRicciCLM_eq_ricciTensorCLM _ (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
  rw [h1, h2]
  exact congrArg (fun T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ ↦ T v w)
    (g.ricciTensor_leviCivitaConnection_rescale_const hc x)

/-- Constant rescaling scales `metricScalarCurvature`: `Scal(c g) = c⁻¹ * Scal(g)`. -/
@[simp]
theorem metricScalarCurvature_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricScalarCurvature (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x =
      c⁻¹ * metricScalarCurvature g x := by
  have heq (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
      metricScalarCurvature g₀ x = g₀.scalarCurvature x := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g₀
    exact (metricScalarCurvature_eq_scalarCurvature g₀ (fun _ _ _ ↦ rfl) x).trans
      (g₀.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x).symm
  rw [heq, heq]; exact g.scalarCurvature_rescale_const hc x

omit [T2Space M] in
/-- Constant rescaling scales `metricRiemannianVolume`: `dV_{c g} = c^{n/2} dV_g`. -/
theorem metricRiemannianVolume_rescale_const [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    metricRiemannianVolume I M (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) =
      ENNReal.ofReal (c ^ ((finrank ℝ E : ℝ) / 2)) • metricRiemannianVolume I M g := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hm₁ := (WithMetric.measurePreserving_ofWithMetric (g := g')).map_eq
  have hm₂ := (WithMetric.measurePreserving_ofWithMetric (g := g)).map_eq
  have hι : Measurable (fun x : WithMetric g ↦ WithMetric.toWithMetric g' x.ofWithMetric) :=
    (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
  have hmap : Measure.map (WithMetric.ofWithMetric : WithMetric g' → M)
      (riemannianVolume I (WithMetric g')) =
      ENNReal.ofReal (c ^ ((finrank ℝ E : ℝ) / 2)) •
        Measure.map (WithMetric.ofWithMetric : WithMetric g → M)
          (riemannianVolume I (WithMetric g)) := by
    rw [WithMetric.riemannianVolume_rescale, withDensity_const, Measure.map_smul,
      Measure.map_smul, Measure.map_map WithMetric.continuous_ofWithMetric.measurable hι]
    · rfl
    · exact WithMetric.continuous_ofWithMetric.measurable.aemeasurable
    · exact (WithMetric.continuous_toWithMetric.comp
        WithMetric.continuous_ofWithMetric).measurable.aemeasurable
  rw [metricRiemannianVolume_def, metricRiemannianVolume_def]
  exact hm₁.symm.trans (hmap.trans (congrArg _ hm₂))

omit [T2Space M] in
/-- Constant rescaling scales `metricTotalVolume`: `Vol(c g) = c^{n/2} Vol(g)`. -/
@[simp]
theorem metricTotalVolume_rescale_const [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    metricTotalVolume I M (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) =
      c ^ ((finrank ℝ E : ℝ) / 2) * metricTotalVolume I M g := by
  rw [metricTotalVolume_def, metricTotalVolume_def, metricRiemannianVolume_rescale_const g hc]
  simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)]

/-- Constant rescaling scales `metricAverageScalarCurvature`: `r_{c g} = c⁻¹ * r_g`. -/
@[simp]
theorem metricAverageScalarCurvature_rescale_const
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    metricAverageScalarCurvature I M (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) =
      c⁻¹ * metricAverageScalarCurvature I M g := by
  by_cases hM : Nonempty M
  · rw [metricAverageScalarCurvature_def, metricAverageScalarCurvature_def,
      metricRiemannianVolume_rescale_const g hc, metricTotalVolume_rescale_const g hc,
      integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)]
    simp_rw [metricScalarCurvature_rescale_const g hc, integral_const_mul, smul_eq_mul]
    have hpow : c ^ ((finrank ℝ E : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hvol : metricTotalVolume I M g ≠ 0 := (metricTotalVolume_pos g).ne'
    field_simp [hpow, hvol, hc.ne']
  · rw [not_nonempty_iff] at hM
    simp [metricAverageScalarCurvature_def, metricTotalVolume_def, Measure.real,
      Set.univ_eq_empty_iff.mpr hM]

section TimeReparametrization

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

private theorem primitive_props_on_Ico {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn f (Ico 0 T)) (hf_sm : ContDiffOn ℝ ∞ f (Ioo 0 T)) :
    let F : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, f s
    F 0 = 0 ∧ ContinuousOn F (Ico 0 T) ∧ ContDiffOn ℝ ∞ F (Ioo 0 T) ∧
      ∀ τ ∈ Ioo 0 T, HasDerivAt F (f τ) τ := by
  intro F
  have hint : ∀ a ∈ Ico 0 T, IntervalIntegrable f volume 0 a := fun a ha ↦
    (hf_cont.mono (by rw [Set.uIcc_of_le ha.1]; exact Set.Icc_subset_Ico_right ha.2)
      ).intervalIntegrable
  have hderiv : ∀ τ ∈ Ioo 0 T, HasDerivAt F (f τ) τ := fun τ hτ ↦
    intervalIntegral.integral_hasDerivAt_right (hint τ (Ioo_subset_Ico_self hτ))
      ⟨Ioo 0 T, isOpen_Ioo.mem_nhds hτ,
        (hf_cont.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hf_cont.continuousWithinAt (Ioo_subset_Ico_self hτ)).continuousAt
        (Ico_mem_nhds hτ.1 hτ.2))
  have hcont : ContinuousOn F (Ico 0 T) := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · have hsub : Set.Icc (0 : ℝ) (T / 2) ⊆ Ico 0 T := Icc_subset_Ico_right (half_lt_self hT)
      have hci := intervalIntegral.continuousOn_primitive_interval
        (μ := volume) (a := (0 : ℝ)) (b := T / 2) (by
          rw [Set.uIcc_of_le (half_pos hT).le]
          exact (hf_cont.mono hsub).integrableOn_Icc)
      have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) (T / 2) := by
        rw [Set.uIcc_of_le (half_pos hT).le]; exact left_mem_Icc.mpr (half_pos hT).le
      have hnh : Set.uIcc (0 : ℝ) (T / 2) ∈ 𝓝[Ico 0 T] 0 :=
        mem_nhdsWithin.mpr ⟨Iio (T / 2), isOpen_Iio, half_pos hT, fun x hx ↦ by
          rw [Set.uIcc_of_le (half_pos hT).le]; exact ⟨hx.2.1, hx.1.le⟩⟩
      exact (hci 0 h0).mono_of_mem_nhdsWithin hnh
    · exact (hderiv τ ⟨hpos, hτ.2⟩).continuousAt.continuousWithinAt
  have hsm : ContDiffOn ℝ ∞ F (Ioo 0 T) := by
    rw [contDiffOn_iff_forall_nat_le]; intro m _
    induction m with
    | zero => exact contDiffOn_zero.mpr (hcont.mono Ioo_subset_Ico_self)
    | succ m _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ioo]
      refine ⟨fun τ hτ ↦ (hderiv τ hτ).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by simp), ?_⟩
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).contDiff
        |>.comp_contDiffOn (hf_sm.of_le (by simp))).congr fun τ hτ ↦ by
        rw [(hderiv τ hτ).hasFDerivAt.fderiv]; ext; simp
  exact ⟨by simp [F], hcont, hsm, hderiv⟩

/-- Helper packaging the shared 1D smooth ODE time-reparametrization
`c(τ) = exp(κ ∫_0^τ r(s) ds)`, `t(τ) = ∫_0^τ c(s) ds`, and its inverse `τ_inv` on `t '' Ioo 0 T`. -/
private theorem reparam_ode_properties {r : ℝ → ℝ} {T κ : ℝ} (hT : 0 < T)
    (hr_cont : ContinuousOn r (Ico 0 T)) (hr_sm : ContDiffOn ℝ ∞ r (Ioo 0 T)) :
    let c : ℝ → ℝ := fun τ ↦ Real.exp (κ * ∫ s in (0 : ℝ)..τ, r s)
    let t : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, c s
    let J : Set ℝ := t '' Ioo 0 T
    let τ_inv : ℝ → ℝ := Function.invFunOn t (Ico 0 T)
    c 0 = 1 ∧ (∀ τ, 0 < c τ) ∧ ContinuousOn c (Ico 0 T) ∧ ContDiffOn ℝ ∞ c (Ioo 0 T) ∧
      (∀ τ ∈ Ioo 0 T, HasDerivAt c (κ * r τ * c τ) τ) ∧
      t 0 = 0 ∧ StrictMonoOn t (Ico 0 T) ∧ ContinuousOn t (Ico 0 T) ∧
      ContDiffOn ℝ ∞ t (Ioo 0 T) ∧ (∀ τ ∈ Ioo 0 T, HasDerivAt t (c τ) τ) ∧
      IsOpen J ∧ (BddAbove (t '' Ico 0 T) → J = Ioo 0 (sSup (t '' Ico 0 T))) ∧
      (¬ BddAbove (t '' Ico 0 T) → J = Ioi 0) ∧
      τ_inv 0 = 0 ∧ ContinuousOn τ_inv (t '' Ico 0 T) ∧ ContDiffOn ℝ ∞ τ_inv J ∧
      (∀ τ ∈ Ico 0 T, τ_inv (t τ) = τ) ∧
      (∀ s ∈ J, t (τ_inv s) = s ∧ τ_inv s ∈ Ioo 0 T ∧ HasDerivAt τ_inv (c (τ_inv s))⁻¹ s) := by
  intro c t J τ_inv
  obtain ⟨_, hI_cont, hI_sm, hI_deriv⟩ := primitive_props_on_Ico hT hr_cont hr_sm
  have hc0 : c 0 = 1 := by simp [c]
  have hc_pos : ∀ τ, 0 < c τ := fun τ ↦ Real.exp_pos _
  have hc_cont : ContinuousOn c (Ico 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont)
  have hc_sm : ContDiffOn ℝ ∞ c (Ioo 0 T) :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hI_sm)
  have hc_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt c (κ * r τ * c τ) τ := fun τ hτ ↦
    (((hI_deriv τ hτ).const_mul κ).exp).congr_deriv (by dsimp only [c]; ring)
  obtain ⟨ht0, ht_cont, ht_sm, ht_deriv⟩ := primitive_props_on_Ico hT hc_cont hc_sm
  have ht_mono : StrictMonoOn t (Ico 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 T) ht_cont fun τ hτ ↦ by
      rw [interior_Ico] at hτ; rw [(ht_deriv τ hτ).deriv]; exact hc_pos τ
  have hJ_iff : ∀ s, s ∈ J ↔ 0 < s ∧ ∃ τ ∈ Ioo 0 T, s < t τ := fun s ↦ by
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨τ', hττ', hτ'⟩ := exists_between hτ.2
      exact ⟨ht0 ▸ ht_mono (left_mem_Ico.mpr hT) (Ioo_subset_Ico_self hτ) hτ.1,
        τ', ⟨lt_trans hτ.1 hττ', hτ'⟩,
        ht_mono (Ioo_subset_Ico_self hτ) (Ioo_subset_Ico_self ⟨lt_trans hτ.1 hττ', hτ'⟩) hττ'⟩
    · rintro ⟨hs0, τ, hτ, hsτ⟩
      obtain ⟨u, hu_cc, rfl⟩ := intermediate_value_Icc hτ.1.le
        (ht_cont.mono (Icc_subset_Ico_right hτ.2)) ⟨by change t 0 ≤ s; linarith [ht0], hsτ.le⟩
      have hu_lt : t 0 < t u := by linarith [ht0]
      have hu0 : 0 < u := lt_of_not_ge fun hle' ↦
        lt_irrefl _ ((show u = 0 from le_antisymm hle' hu_cc.1) ▸ hu_lt)
      exact ⟨u, ⟨hu0, lt_of_le_of_lt hu_cc.2 hτ.2⟩, rfl⟩
  have hJ_open : IsOpen J := isOpen_iff_forall_mem_open.mpr fun s hs ↦ by
    obtain ⟨hs0, τ, hτ, hsτ⟩ := (hJ_iff s).1 hs
    exact ⟨Ioo 0 (t τ), fun y hy ↦ (hJ_iff y).2 ⟨hy.1, τ, hτ, hy.2⟩, isOpen_Ioo, ⟨hs0, hsτ⟩⟩
  have hJ_bdd : BddAbove (t '' Ico 0 T) → J = Ioo 0 (sSup (t '' Ico 0 T)) := fun hbdd ↦ by
    ext s; rw [hJ_iff]; constructor
    · rintro ⟨hs0, τ, hτ, hsτ⟩
      exact ⟨hs0, lt_of_lt_of_le hsτ (le_csSup hbdd ⟨τ, Ioo_subset_Ico_self hτ, rfl⟩)⟩
    · rintro ⟨hs0, hsS⟩
      obtain ⟨_, ⟨τ, hτ, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd ⟨t 0, 0, left_mem_Ico.mpr hT, rfl⟩).mp hsS
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
      · linarith
      · exact ⟨hs0, τ, ⟨hτ0, hτ.2⟩, hlt⟩
  have hJ_unbdd : ¬ BddAbove (t '' Ico 0 T) → J = Ioi 0 := fun hunbdd ↦ by
    ext s; rw [hJ_iff, mem_Ioi]; refine ⟨fun h ↦ h.1, fun hs0 ↦ ⟨hs0, ?_⟩⟩
    rw [not_bddAbove_iff] at hunbdd
    obtain ⟨_, ⟨τ, hτ, rfl⟩, hlt⟩ := hunbdd s
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · linarith
    · exact ⟨τ, ⟨hτ0, hτ.2⟩, hlt⟩
  have hleft : ∀ τ ∈ Ico 0 T, τ_inv (t τ) = τ := ht_mono.injOn.leftInvOn_invFunOn
  have hτ0 : τ_inv 0 = 0 := by conv_lhs => rw [← ht0]; exact hleft 0 (left_mem_Ico.mpr hT)
  have hright_Ico : ∀ s ∈ t '' Ico 0 T, t (τ_inv s) = s ∧ τ_inv s ∈ Ico 0 T := by
    rintro s ⟨τ, hτ, rfl⟩; rw [hleft τ hτ]; exact ⟨rfl, hτ⟩
  have hright_J : ∀ s ∈ J, t (τ_inv s) = s ∧ τ_inv s ∈ Ioo 0 T := by
    rintro s ⟨τ, hτ, rfl⟩; rw [hleft τ (Ioo_subset_Ico_self hτ)]; exact ⟨rfl, hτ⟩
  have hτ_cont : ContinuousOn τ_inv (t '' Ico 0 T) := fun s₀ hs₀ ↦ by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let u₀ : ℝ := τ_inv s₀
    obtain ⟨hu₀_eq, hu₀_mem⟩ := hright_Ico s₀ hs₀
    let u_hi : ℝ := min (u₀ + ε / 2) ((u₀ + T) / 2)
    have hu_hi_mem : u_hi ∈ Ico 0 T :=
      ⟨le_min (by linarith [hu₀_mem.1]) (by linarith [hu₀_mem.1, hu₀_mem.2]),
        lt_of_le_of_lt (min_le_right _ _) (by linarith [hu₀_mem.2])⟩
    have hs_lt_hi : s₀ < t u_hi := by
      rw [← hu₀_eq]
      exact ht_mono hu₀_mem hu_hi_mem (lt_min (by linarith) (by linarith [hu₀_mem.2]))
    rcases eq_or_lt_of_le hu₀_mem.1 with hu0 | hu_pos
    · refine ⟨t u_hi - s₀, sub_pos.mpr hs_lt_hi, fun s hs hdist ↦ ?_⟩
      obtain ⟨hu_eq, hu_mem⟩ := hright_Ico s hs
      have hts : t (τ_inv s) < t u_hi := by
        rw [hu_eq]; linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hdist)).2]
      have hu_lt : τ_inv s < u_hi := (ht_mono.lt_iff_lt hu_mem hu_hi_mem).mp hts
      rw [Real.dist_eq, show τ_inv s₀ = 0 from hu0.symm, sub_zero, abs_lt]
      exact ⟨by linarith [hu_mem.1],
        lt_of_lt_of_le hu_lt ((min_le_left _ _).trans (by dsimp [u₀]; linarith [hu0]))⟩
    · let u_lo : ℝ := max (u₀ - ε / 2) 0
      have hu_lo_mem : u_lo ∈ Ico 0 T :=
        ⟨le_max_right _ _, lt_trans (max_lt (by linarith) hu_pos) hu₀_mem.2⟩
      have hlo_lt_s : t u_lo < s₀ := by
        rw [← hu₀_eq]; exact ht_mono hu_lo_mem hu₀_mem (max_lt (by linarith) hu_pos)
      refine ⟨min (s₀ - t u_lo) (t u_hi - s₀), lt_min (sub_pos.mpr hlo_lt_s)
        (sub_pos.mpr hs_lt_hi), fun s hs hdist ↦ ?_⟩
      obtain ⟨hu_eq, hu_mem⟩ := hright_Ico s hs
      have h1 := abs_lt.mp (lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _))
      have h2 := abs_lt.mp (lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _))
      have hu_gt : u_lo < τ_inv s :=
        (ht_mono.lt_iff_lt hu_lo_mem hu_mem).mp (by rw [hu_eq]; linarith)
      have hu_lt : τ_inv s < u_hi :=
        (ht_mono.lt_iff_lt hu_mem hu_hi_mem).mp (by rw [hu_eq]; linarith)
      rw [Real.dist_eq, abs_lt]
      exact ⟨lt_of_le_of_lt (by linarith [le_max_left (u₀ - ε / 2) 0]) (sub_lt_sub_right hu_gt u₀),
        lt_of_lt_of_le (sub_lt_sub_right hu_lt u₀)
          (by linarith [min_le_left (u₀ + ε / 2) ((u₀ + T) / 2)])⟩
  have hτ_J_at : ∀ s ∈ J, ContinuousAt τ_inv s := fun s hs ↦
    ((hτ_cont.mono (image_mono Ioo_subset_Ico_self)) s hs).continuousAt (hJ_open.mem_nhds hs)
  have hτ_deriv : ∀ s ∈ J, HasDerivAt τ_inv (c (τ_inv s))⁻¹ s := fun s hs ↦
    HasDerivAt.of_local_left_inverse (hτ_J_at s hs) (ht_deriv (τ_inv s) (hright_J s hs).2)
      (hc_pos _).ne' (by filter_upwards [hJ_open.mem_nhds hs] with x hx; exact (hright_J x hx).1)
  have hτ_sm : ContDiffOn ℝ ∞ τ_inv J := fun s₀ hs₀ ↦ by
    obtain ⟨hts, hu_mem⟩ := hright_J s₀ hs₀
    have ht_at : ContDiffAt ℝ ∞ t (τ_inv s₀) := ht_sm.contDiffAt (isOpen_Ioo.mem_nhds hu_mem)
    have hc_ne : c (τ_inv s₀) ≠ 0 := (hc_pos _).ne'
    let L : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ c (τ_inv s₀) * x, invFun := fun x ↦ (c (τ_inv s₀))⁻¹ * x,
        left_inv := fun x ↦ by field_simp [hc_ne], right_inv := fun x ↦ by field_simp [hc_ne],
        map_add' := fun _ _ ↦ by ring, map_smul' := fun _ _ ↦ by simp; ring,
        continuous_toFun := continuous_const.mul continuous_id,
        continuous_invFun := continuous_const.mul continuous_id }
    have hfd : HasFDerivAt t (L : ℝ →L[ℝ] ℝ) (τ_inv s₀) := by
      refine (ht_deriv (τ_inv s₀) hu_mem).hasFDerivAt.congr_fderiv ?_; ext; simp [L]
    have hstrict : HasStrictFDerivAt t (L : ℝ →L[ℝ] ℝ) (τ_inv s₀) :=
      ht_at.hasStrictFDerivAt hfd (by simp)
    let e := hstrict.toOpenPartialHomeomorph t
    have he_symm_sm : ContDiffAt ℝ ∞ e.symm s₀ := by
      rw [← hts]
      exact ht_at.to_localInverse hfd (by simp)
    have hloc_ev : τ_inv =ᶠ[𝓝 s₀] e.symm := by
      filter_upwards [Filter.eventually_and.mpr ⟨hJ_open.mem_nhds hs₀, (hτ_J_at s₀ hs₀).eventually
        (e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)⟩] with s hs_mem
      have h1 := e.left_inv hs_mem.2
      change e.symm (t (τ_inv s)) = τ_inv s at h1
      rw [(hright_J s hs_mem.1).1] at h1; exact h1.symm
    exact (he_symm_sm.congr_of_eventuallyEq hloc_ev).contDiffWithinAt
  exact ⟨hc0, hc_pos, hc_cont, hc_sm, hc_deriv, ht0, ht_mono, ht_cont, ht_sm, ht_deriv,
    hJ_open, hJ_bdd, hJ_unbdd, hτ0, hτ_cont, hτ_sm, hleft, fun s hs ↦
    ⟨(hright_J s hs).1, (hright_J s hs).2, hτ_deriv s hs⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem contMDiffOn_reparam_rescale
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T : ℝ} (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico 0 T ×ˢ Set.univ))
    {c τ_inv : ℝ → ℝ} {J : Set ℝ} (hc_pos : ∀ τ, 0 < c τ)
    (hc_sm : ContDiffOn ℝ ∞ c (Ioo 0 T)) (hτ_sm : ContDiffOn ℝ ∞ τ_inv J)
    (hmap_mem : ∀ s ∈ J, τ_inv s ∈ Ioo 0 T) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (((g (τ_inv q.1)).rescale (fun _ ↦ c (τ_inv q.1)) contMDiff_const
          (fun _ ↦ hc_pos _)).inner q.2)) (J ×ˢ Set.univ) := by
  have hmap : ContMDiffOn (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      (fun q : ℝ × M ↦ (τ_inv q.1, q.2)) (J ×ˢ Set.univ) :=
    (hτ_sm.contMDiffOn.comp contMDiff_fst.contMDiffOn fun (q : ℝ × M) (hq : q ∈ J ×ˢ Set.univ) ↦
      hq.1).prodMk (contMDiff_snd (I := 𝓘(ℝ)) (J := I)).contMDiffOn
  have hg_comp := hg.comp hmap fun q hq ↦ ⟨Ioo_subset_Ico_self (hmap_mem q.1 hq.1), mem_univ _⟩
  have hc_comp : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ c (τ_inv q.1)) (J ×ˢ Set.univ) :=
    ((hc_sm.comp hτ_sm hmap_mem).contMDiffOn).comp contMDiff_fst.contMDiffOn
      fun (q : ℝ × M) (hq : q ∈ J ×ˢ Set.univ) ↦ hq.1
  exact (contMDiffOn_bilin_smul (fun s ↦ (g (τ_inv s)).inner) hg_comp hc_comp).congr
    fun q _ ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2) (by
      ext v w
      exact ContMDiffRiemannianMetric.rescale_inner (g (τ_inv q.1))
        (fun _ ↦ c (τ_inv q.1)) contMDiff_const (fun _ ↦ hc_pos _) q.2 v w)

variable (I M) in
/-- Time-reparametrization scaling factor `c₀(τ) = exp(-(2 / n) ∫_0^τ r(g₀ s) ds)`. -/
def reparamNormalizedScale
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) : ℝ :=
  Real.exp (-(2 / (finrank ℝ E : ℝ)) * ∫ s in (0 : ℝ)..τ, metricAverageScalarCurvature I M (g s))

/-- Unfolding lemma for `reparamNormalizedScale`. -/
theorem reparamNormalizedScale_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) :
    reparamNormalizedScale I M g τ =
      Real.exp (-(2 / (finrank ℝ E : ℝ)) *
        ∫ s in (0 : ℝ)..τ, metricAverageScalarCurvature I M (g s)) := by
  rw [reparamNormalizedScale]

variable (I M) in
/-- Reparametrized time `t(τ) = ∫_0^τ c₀(s) ds` from normalized to unnormalized Ricci flow. -/
def reparamNormalizedTime
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, reparamNormalizedScale I M g s

/-- Unfolding lemma for `reparamNormalizedTime`. -/
theorem reparamNormalizedTime_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) :
    reparamNormalizedTime I M g τ = ∫ s in (0 : ℝ)..τ, reparamNormalizedScale I M g s := by
  rw [reparamNormalizedTime]

/-- At `τ = 0`, `reparamNormalizedScale` equals `1`. -/
@[simp]
theorem reparamNormalizedScale_zero
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    reparamNormalizedScale I M g 0 = 1 := by simp [reparamNormalizedScale]

/-- Positivity of `reparamNormalizedScale`. -/
theorem reparamNormalizedScale_pos
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (τ : ℝ) :
    0 < reparamNormalizedScale I M g τ := Real.exp_pos _

/-- At `τ = 0`, `reparamNormalizedTime` equals `0`. -/
@[simp]
theorem reparamNormalizedTime_zero
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    reparamNormalizedTime I M g 0 = 0 := by simp [reparamNormalizedTime]

/-- **Normalized Ricci flow to unnormalized Ricci flow correspondence**:
given a smooth normalized Ricci flow `g₀` on `Ico 0 T₀` (`0 < T₀`, `1 ≤ finrank ℝ E`),
`g(s) := c₀(τ_inv s) • g₀(τ_inv s)` solves `IsSmoothRicciFlowOn g J` on `J = t '' Ioo 0 T₀`,
with `g 0 = g₀ 0` and `g₀ τ = (c₀ τ)⁻¹ • g (t τ)` on `Ico 0 T₀`. -/
theorem IsSmoothNormalizedRicciFlowOn.exists_ricciFlow_reparam_on_Ico [I.Boundaryless]
    (hn : 1 ≤ finrank ℝ E)
    {g₀ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T₀ : ℝ} (hT : 0 < T₀) (hg : IsSmoothNormalizedRicciFlowOn g₀ (Ico 0 T₀)) :
    let c₀ := reparamNormalizedScale I M g₀
    let t := reparamNormalizedTime I M g₀
    let J := t '' Ioo 0 T₀
    let τ_inv := Function.invFunOn t (Ico 0 T₀)
    let g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := fun s ↦
      (g₀ (τ_inv s)).rescale (fun _ ↦ c₀ (τ_inv s)) contMDiff_const
        (fun _ ↦ reparamNormalizedScale_pos g₀ _)
    IsOpen J ∧
      (BddAbove (t '' Ico 0 T₀) → J = Ioo 0 (sSup (t '' Ico 0 T₀))) ∧
      (¬ BddAbove (t '' Ico 0 T₀) → J = Ioi 0) ∧
      StrictMonoOn t (Ico 0 T₀) ∧ ContinuousOn t (Ico 0 T₀) ∧ ContDiffOn ℝ ∞ t (Ioo 0 T₀) ∧
      ContinuousOn τ_inv (t '' Ico 0 T₀) ∧ ContDiffOn ℝ ∞ τ_inv J ∧
      τ_inv 0 = 0 ∧ (∀ τ ∈ Ico 0 T₀, τ_inv (t τ) = τ) ∧
      (∀ s ∈ J, t (τ_inv s) = s ∧ HasDerivAt τ_inv (c₀ (τ_inv s))⁻¹ s) ∧
      g 0 = g₀ 0 ∧
      (∀ τ ∈ Ico 0 T₀, g₀ τ = (g (t τ)).rescale (fun _ ↦ (c₀ τ)⁻¹) contMDiff_const
        (fun _ ↦ inv_pos.mpr (reparamNormalizedScale_pos g₀ τ))) ∧
      IsSmoothRicciFlowOn g J := by
  intro c₀ t J τ_inv g
  have hn_ne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hc0, hc_pos, _, hc_sm, hc_deriv, _, ht_mono, ht_cont, ht_sm, _,
      hJ_open, hJ_bdd, hJ_unbdd, hτ0, hτ_cont, hτ_sm, hleft, hright⟩ :=
    reparam_ode_properties hT (continuousOn_metricAverageScalarCurvature_Ico hT hg.smooth)
      (contDiffOn_metricAverageScalarCurvature_family isOpen_Ioo
        (hg.smooth.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)))
  refine ⟨hJ_open, hJ_bdd, hJ_unbdd, ht_mono, ht_cont, ht_sm, hτ_cont, hτ_sm, hτ0, hleft,
    fun s hs ↦ ⟨(hright s hs).1, (hright s hs).2.2⟩, ?_, ?_,
    ⟨contMDiffOn_reparam_rescale hg.smooth hc_pos hc_sm hτ_sm fun s hs ↦ (hright s hs).2.1,
      fun s hs x v w ↦ ?_⟩⟩
  · ext x v w; dsimp only [g]; rw [ContMDiffRiemannianMetric.rescale_inner]
    have hτ0' : τ_inv 0 = 0 := hτ0
    have hc0' : c₀ 0 = 1 := hc0
    rw [hτ0', hc0', one_mul]
  · intro τ hτ; ext x v w; dsimp only [g]; rw [ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.rescale_inner]
    have hl : τ_inv (t τ) = τ := hleft τ hτ
    have hcne : c₀ τ ≠ 0 := (hc_pos τ).ne'
    rw [hl, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
  · obtain ⟨_, hτ_mem, hτ_d⟩ := hright s hs
    have hτ_d' : HasDerivAt τ_inv (c₀ (τ_inv s))⁻¹ s := hτ_d
    have hc_d' : HasDerivAt c₀ (-(2 / (finrank ℝ E : ℝ)) *
        metricAverageScalarCurvature I M (g₀ (τ_inv s)) * c₀ (τ_inv s)) (τ_inv s) :=
      hc_deriv (τ_inv s) hτ_mem
    have hprod := ((hc_d'.comp s hτ_d').mul
      ((hg.flow (τ_inv s) (Ioo_subset_Ico_self hτ_mem) x v w).comp s hτ_d')).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦
        ContMDiffRiemannianMetric.rescale_inner (g₀ (τ_inv r))
          (fun _ ↦ c₀ (τ_inv r)) contMDiff_const (fun _ ↦ reparamNormalizedScale_pos g₀ _) x v w)
    dsimp only
    rw [← ricciTensor_toNondegenerateMetric_eq_withMetric,
      ← metricRicciCLM_eq_toNondegenerateMetric]
    dsimp only [g]; rw [metricRicciCLM_rescale_const]
    refine hprod.congr_deriv ?_
    have hcne : c₀ (τ_inv s) ≠ 0 := (hc_pos _).ne'
    simp only [Function.comp_apply]; field_simp [hcne, hn_ne]; ring

variable (I M) in
/-- Time-reparametrization scaling factor `c(t) = exp((2 / n) ∫_0^t r(g s) ds)`. -/
def reparamRicciScale
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (t : ℝ) : ℝ :=
  Real.exp ((2 / (finrank ℝ E : ℝ)) * ∫ s in (0 : ℝ)..t, metricAverageScalarCurvature I M (g s))

/-- Unfolding lemma for `reparamRicciScale`. -/
theorem reparamRicciScale_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (t : ℝ) :
    reparamRicciScale I M g t =
      Real.exp ((2 / (finrank ℝ E : ℝ)) *
        ∫ s in (0 : ℝ)..t, metricAverageScalarCurvature I M (g s)) := by
  rw [reparamRicciScale]

variable (I M) in
/-- Reparametrized time `t₀(t) = ∫_0^t c(s) ds` from unnormalized to normalized Ricci flow. -/
def reparamRicciTime
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, reparamRicciScale I M g s

/-- Unfolding lemma for `reparamRicciTime`. -/
theorem reparamRicciTime_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (t : ℝ) :
    reparamRicciTime I M g t = ∫ s in (0 : ℝ)..t, reparamRicciScale I M g s := by
  rw [reparamRicciTime]

/-- At `t = 0`, `reparamRicciScale` equals `1`. -/
@[simp]
theorem reparamRicciScale_zero
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    reparamRicciScale I M g 0 = 1 := by simp [reparamRicciScale]

/-- Positivity of `reparamRicciScale`. -/
theorem reparamRicciScale_pos
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (t : ℝ) :
    0 < reparamRicciScale I M g t := Real.exp_pos _

/-- At `t = 0`, `reparamRicciTime` equals `0`. -/
@[simp]
theorem reparamRicciTime_zero
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    reparamRicciTime I M g 0 = 0 := by simp [reparamRicciTime]

/-- **Unnormalized Ricci flow to normalized Ricci flow correspondence**:
given a smooth Ricci flow `g` on `Ico 0 T` (`0 < T`, `1 ≤ finrank ℝ E`),
`g₀(τ) := c(t_inv τ) • g(t_inv τ)` solves `IsSmoothNormalizedRicciFlowOn g₀ J₀` on
`J₀ = t₀ '' Ioo 0 T`, with `g₀ 0 = g 0` and `g t = (c t)⁻¹ • g₀ (t₀ t)` on `Ico 0 T`. -/
theorem ricciFlow_exists_normalizedRicciFlow_reparam_on_Ico [I.Boundaryless]
    (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T : ℝ} (hT : 0 < T) (hg : IsSmoothRicciFlowOn g (Ico 0 T)) :
    let c := reparamRicciScale I M g
    let t₀ := reparamRicciTime I M g
    let J₀ := t₀ '' Ioo 0 T
    let t_inv := Function.invFunOn t₀ (Ico 0 T)
    let g₀ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := fun τ ↦
      (g (t_inv τ)).rescale (fun _ ↦ c (t_inv τ)) contMDiff_const
        (fun _ ↦ reparamRicciScale_pos g _)
    IsOpen J₀ ∧
      (BddAbove (t₀ '' Ico 0 T) → J₀ = Ioo 0 (sSup (t₀ '' Ico 0 T))) ∧
      (¬ BddAbove (t₀ '' Ico 0 T) → J₀ = Ioi 0) ∧
      StrictMonoOn t₀ (Ico 0 T) ∧ ContinuousOn t₀ (Ico 0 T) ∧ ContDiffOn ℝ ∞ t₀ (Ioo 0 T) ∧
      ContinuousOn t_inv (t₀ '' Ico 0 T) ∧ ContDiffOn ℝ ∞ t_inv J₀ ∧
      t_inv 0 = 0 ∧ (∀ t ∈ Ico 0 T, t_inv (t₀ t) = t) ∧
      (∀ τ ∈ J₀, t₀ (t_inv τ) = τ ∧ HasDerivAt t_inv (c (t_inv τ))⁻¹ τ) ∧
      g₀ 0 = g 0 ∧
      (∀ t ∈ Ico 0 T, g t = (g₀ (t₀ t)).rescale (fun _ ↦ (c t)⁻¹) contMDiff_const
        (fun _ ↦ inv_pos.mpr (reparamRicciScale_pos g t))) ∧
      IsSmoothNormalizedRicciFlowOn g₀ J₀ := by
  intro c t₀ J₀ t_inv g₀
  have hn_ne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hc0, hc_pos, _, hc_sm, hc_deriv, _, ht_mono, ht_cont, ht_sm, _,
      hJ_open, hJ_bdd, hJ_unbdd, hτ0, hτ_cont, hτ_sm, hleft, hright⟩ :=
    reparam_ode_properties hT (continuousOn_metricAverageScalarCurvature_Ico hT hg.smooth)
      (contDiffOn_metricAverageScalarCurvature_family isOpen_Ioo
        (hg.smooth.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)))
  refine ⟨hJ_open, hJ_bdd, hJ_unbdd, ht_mono, ht_cont, ht_sm, hτ_cont, hτ_sm, hτ0, hleft,
    fun τ hτ ↦ ⟨(hright τ hτ).1, (hright τ hτ).2.2⟩, ?_, ?_,
    ⟨contMDiffOn_reparam_rescale hg.smooth hc_pos hc_sm hτ_sm fun τ hτ ↦ (hright τ hτ).2.1,
      fun τ hτ x v w ↦ ?_⟩⟩
  · ext x v w; dsimp only [g₀]; rw [ContMDiffRiemannianMetric.rescale_inner]
    have hτ0' : t_inv 0 = 0 := hτ0
    have hc0' : c 0 = 1 := hc0
    rw [hτ0', hc0', one_mul]
  · intro t ht; ext x v w; dsimp only [g₀]; rw [ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.rescale_inner]
    have hl : t_inv (t₀ t) = t := hleft t ht
    have hcne : c t ≠ 0 := (hc_pos t).ne'
    rw [hl, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
  · obtain ⟨_, ht_mem, ht_d⟩ := hright τ hτ
    have ht_d' : HasDerivAt t_inv (c (t_inv τ))⁻¹ τ := ht_d
    have hc_d' : HasDerivAt c ((2 / (finrank ℝ E : ℝ)) *
        metricAverageScalarCurvature I M (g (t_inv τ)) * c (t_inv τ)) (t_inv τ) :=
      hc_deriv (t_inv τ) ht_mem
    have hg_raw := hg.flow (t_inv τ) (Ioo_subset_Ico_self ht_mem) x v w
    dsimp only at hg_raw
    rw [← ricciTensor_toNondegenerateMetric_eq_withMetric,
      ← metricRicciCLM_eq_toNondegenerateMetric] at hg_raw
    have hprod := ((hc_d'.comp τ ht_d').mul
      (hg_raw.comp τ ht_d')).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
        ContMDiffRiemannianMetric.rescale_inner (g (t_inv r))
          (fun _ ↦ c (t_inv r)) contMDiff_const (fun _ ↦ reparamRicciScale_pos g _) x v w)
    refine hprod.congr_deriv ?_
    dsimp only [g₀]; rw [metricRicciCLM_rescale_const, metricAverageScalarCurvature_rescale_const]
    simp only [ContMDiffRiemannianMetric.rescale_inner, Function.comp_apply]
    have hcne : c (t_inv τ) ≠ 0 := (hc_pos _).ne'
    field_simp [hcne, hn_ne]; ring

end TimeReparametrization

end VolumeAndReparam

end Manifold
