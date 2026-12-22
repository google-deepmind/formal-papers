/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BusemannFunction
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Ball.Touching
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.EuclideanCoordinates
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame.EuclideanGradient
import TauCeti.Topology.Connected.Basic

/-!
# Chart Laplacian Formulas, Barrier-Superharmonic Functions, and Strong Minimum Principle

This module bridges the intrinsic Riemannian Laplace–Beltrami operator `laplaceBeltrami I` on a
boundaryless `C^∞` Riemannian manifold with TauCeti's Euclidean PDE operators in both divergence
form (`divMatrixGradient` over `SobolevH1.chartMatrix`) and non-divergence form
(`∑ᵢⱼ gⁱʲ ∂ᵢ∂ⱼu + ∂_b u`) using TauCeti's Euclidean chart coordinates
`(Module.finBasis ℝ E).euclideanEquivL` and `chartInvMap`.

Using these coordinate formulas, we define barrier-superharmonic functions
(`IsBarrierSuperharmonic`, Calabi's upper support-function notion), prove the weak minimum
principle on coordinate balls and Calabi's strong minimum principle on connected manifolds, and
deduce the fundamental Cheeger–Gromoll identity `b₊ + b₋ = 0` for the opposite Busemann functions
of a geodesic line under `Ric ≥ 0`.
-/

noncomputable section
public section

open Bundle FiberBundle Filter Matrix Metric Riemannian.Tensor Set Topology
open TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Gradient Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Coordinate formulas for `laplaceBeltrami` in Euclidean chart coordinates -/

section ChartCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem matrixBilinearForm_basisFun_apply {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (i : ι) (v : EuclideanSpace ℝ ι) :
    matrixBilinearForm A (EuclideanSpace.basisFun ι ℝ i) v = ∑ j, A i j * v.ofLp j := by
  classical
  rw [matrixBilinearForm_basisFun_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul]
  simp

private theorem matrixBilinearForm_basisFun_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι → ℝ) (i : ι) (w : EuclideanSpace ℝ ι) :
    matrixBilinearForm A (EuclideanSpace.basisFun ι ℝ i) (∇ u w) =
      ∑ j, A i j * fderiv ℝ u w (EuclideanSpace.single j 1) := by
  rw [matrixBilinearForm_basisFun_left]
  simp only [inner_gradient_left, EuclideanSpace.basisFun_apply]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The local-frame coefficients of the Riemannian gradient are given by contracting the inverse
Gram matrix against the frame derivatives of `f`. -/
theorem localFrameCoeff_mgradient (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (k : Fin (Module.finrank ℝ E)) :
    (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (mgradient I f y) =
      ∑ j, chartInvGramMatrix (I := I) α y k j *
        mvfderiv I f y (chartLocalFrame (I := I) α j y) := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hexp := (sum_inner_chartDualFrame_smul (I := I) α hy (mgradient I f y)).1
  conv_lhs => rw [← hexp]
  rw [map_sum]
  have hcoeff : ∀ j,
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
        (inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) •
          chartLocalFrame (I := I) α j y) =
      if k = j then inner ℝ (chartDualFrame (I := I) α j y) (mgradient I f y) else 0 :=
    fun j ↦ by
      rw [map_smul, chartLocalFrame_def, localFrameCoeff_localFrame (Module.finBasis ℝ E) hy_base]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte]
        exact mul_one _
      · simp only [hkj, ↓reduceIte]
        exact mul_zero _
  simp_rw [hcoeff]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, chartDualFrame_apply,
    sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, inner_mgradient]

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem isOpen_chartDomain (α : M) :
    IsOpen ((Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I α).target) :=
  (isOpen_extChartAt_target (I := I) α).preimage
    (Module.finBasis ℝ E).euclideanEquivL.symm.continuous

omit [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem chartInvMap_mem_chart_source {α : M}
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (Module.finBasis ℝ E).euclideanEquivL.symm z ∈ (extChartAt I α).target) :
    chartInvMap (I := I) α z ∈ (chartAt H α).source := by
  rw [chartInvMap_apply]
  have hmem := (extChartAt I α).map_target hz
  rwa [extChartAt_source] at hmem

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffOn_euclideanEquivL_extChartAt (α : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      ((Module.finBasis ℝ E).euclideanEquivL ∘ extChartAt I α) (chartAt H α).source :=
  (Module.finBasis ℝ E).euclideanEquivL.contDiff.contMDiff.comp_contMDiffOn
    (by simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := α))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contDiffAt_comp_chartInvMap {α : M}
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (Module.finBasis ℝ E).euclideanEquivL.symm z ∈ (extChartAt I α).target)
    {k : ℕ∞} {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) k f (chartInvMap (I := I) α z)) :
    ContDiffAt ℝ k (f ∘ chartInvMap (I := I) α) z :=
  contMDiffAt_iff_contDiffAt.mp <| hf.comp z
    (((contMDiffOn_chartInvMap (I := I) α (s :=
        (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I α).target)
      fun _ h ↦ h).of_le (by simp)).contMDiffAt
      ((isOpen_chartDomain (I := I) α).mem_nhds hz))

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffAt_comp_euclideanEquivL_extChartAt {α y : M}
    (hy : y ∈ (chartAt H α).source) {k : ℕ∞}
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hu : ContDiffAt ℝ k u ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y))) :
    ContMDiffAt I 𝓘(ℝ) k (u ∘ (Module.finBasis ℝ E).euclideanEquivL ∘ extChartAt I α) y :=
  (contMDiffAt_iff_contDiffAt.mpr hu).comp y
    (((contMDiffOn_euclideanEquivL_extChartAt (I := I) α).of_le (by simp)).contMDiffAt
      ((chartAt H α).open_source.mem_nhds hy))

variable (I) in
/-- The non-divergence drift vector field `bʲ(z) = ρ(chartInvMap α z)⁻¹ ∑ᵢ ∂ᵢ(aⁱʲ)(z)` in
Euclidean chart coordinates at `α`, where `a = SobolevH1.chartMatrix α`. -/
def chartDrift (α : M) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ∑ j, ((chartVolumeDensity (I := I) α (chartInvMap (I := I) α z))⁻¹ *
    ∑ i, fderiv ℝ (fun w ↦ SobolevH1.chartMatrix (I := I) α w i j) z
      (EuclideanSpace.single i 1)) •
      EuclideanSpace.single j 1

theorem continuousOn_chartDrift (α : M) :
    ContinuousOn (chartDrift I α)
      ((Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I α).target) := by
  let s := (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I α).target
  have hs_maps : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm s (extChartAt I α).target :=
    fun _ h ↦ h
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hinv : ContinuousOn
      (fun z ↦ (chartVolumeDensity (I := I) α (chartInvMap (I := I) α z))⁻¹) s :=
    (contDiffOn_chartVolumeDensity_chartInvMap (I := I) α hs_maps).continuousOn.inv₀ fun z hz ↦
      (chartVolumeDensity_pos (I := I) α (mapsTo_chartInvMap_baseSet (I := I) α hs_maps hz)).ne'
  have hsum : ContinuousOn (fun z ↦ ∑ i, fderiv ℝ
      (fun w ↦ SobolevH1.chartMatrix (I := I) α w i j) z (EuclideanSpace.single i 1)) s := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hd : ContDiffOn ℝ 1 (fun z ↦ SobolevH1.chartMatrix (I := I) α z i j) s :=
      (SobolevH1.contDiffOn_chartMatrix (I := I) α hs_maps i j).of_le (by simp)
    have hfd : ContinuousOn (fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) α z i j)) s :=
      hd.continuousOn_fderiv_of_isOpen (isOpen_chartDomain (I := I) α) le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).continuous.comp_continuousOn hfd
  exact (hinv.mul hsum).smul continuousOn_const

omit [I.Boundaryless] in
/-- Uniform ellipticity of `SobolevH1.chartMatrix` on any compact subset of the Euclidean chart
domain. -/
theorem exists_uniformlyEllipticOn_chartMatrix (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKsub : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm K (extChartAt I α).target) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn K (SobolevH1.chartMatrix (I := I) α) lam Lam := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  exact exists_uniformlyEllipticOn_of_isCompact_of_posDef hK
    (SobolevH1.continuousOn_chartMatrix (I := I) α hKsub)
    fun _ hz ↦ SobolevH1.posDef_chartMatrix (I := I) α (hKsub hz)

/-- Uniform ellipticity, trace bound, and drift bound for the non-divergence form of
`laplaceBeltrami` on any compact subset of the Euclidean chart domain. -/
theorem exists_nondivergence_bounds_on_compact (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKsub : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm K (extChartAt I α).target) :
    ∃ (lam Λ β : ℝ), 0 < lam ∧
      (∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        lam * ‖ξ‖ ^ 2 ≤
          (chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z)).toQuadraticForm' ξ) ∧
      (∀ z ∈ K, (chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z)).trace ≤ Λ) ∧
      (∀ z ∈ K, ‖chartDrift I α z‖ ≤ β) := by
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hcont_entry : ∀ i j, ContinuousOn
      (fun z ↦ chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z) i j) K := fun i j ↦ by
    have hinv := contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) α i j
    exact (contMDiffOn_iff_contDiffOn.mp <|
      hinv.comp (contMDiffOn_chartInvMap (I := I) α hKsub)
        (mapsTo_chartInvMap_baseSet (I := I) α hKsub)).continuousOn
  have hcont : ContinuousOn (fun z ↦ chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z)) K :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hcont_entry i j
  have hpos : ∀ z ∈ K, (chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z)).PosDef :=
    fun z hz ↦ by
      rw [chartInvGramMatrix_def]
      exact (posDef_chartGramMatrix (I := I) α (mapsTo_chartInvMap_baseSet (I := I) α hKsub hz)).inv
  obtain ⟨lam, _, hUE⟩ := exists_uniformlyEllipticOn_of_isCompact_of_posDef hK hcont hpos
  have htr_cont : ContinuousOn
      (fun z ↦ (chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z)).trace) K := by
    have hfun : (fun z ↦ (chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z)).trace) =
        fun z ↦ ∑ i, chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z) i i := by
      funext z; rfl
    rw [hfun]
    exact continuousOn_finsetSum _ fun i _ ↦ hcont_entry i i
  have hb_cont : ContinuousOn (fun z ↦ ‖chartDrift I α z‖) K :=
    ((continuousOn_chartDrift (I := I) α).mono hKsub).norm
  by_cases hKne : K.Nonempty
  · obtain ⟨z₁, -, hz₁⟩ := hK.exists_isMaxOn hKne htr_cont
    obtain ⟨z₂, -, hz₂⟩ := hK.exists_isMaxOn hKne hb_cont
    exact ⟨lam, (chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z₁)).trace,
      ‖chartDrift I α z₂‖, hUE.pos, fun _ hz ξ ↦ hUE.lower_bound hz ξ,
      fun _ hz ↦ hz₁ hz, fun _ hz ↦ hz₂ hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨lam, 0, 0, hUE.pos, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- **Divergence-form coordinate formula for `laplaceBeltrami`.**
At any point `y` of the chart at `α` where `f` is `C²`, `ρ(y) * Δ f(y)` equals
`divMatrixGradient (SobolevH1.chartMatrix α) (f ∘ chartInvMap α)` evaluated at
`(Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y)`. -/
theorem chartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient
    (α : M) {y : M} (hy : y ∈ (chartAt H α).source)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f y) :
    chartVolumeDensity (I := I) α y * laplaceBeltrami I f y =
      divMatrixGradient (SobolevH1.chartMatrix (I := I) α) (f ∘ chartInvMap (I := I) α)
        ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y)) := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hy_ext : y ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hgrad_c1 : ContMDiffAt I I.tangent 1
      (fun x ↦ TotalSpace.mk' E x (mgradient I f x)) y :=
    contMDiffAt_mgradient (I := I) (f := f) (x := y) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)
  have hgrad_mdiff : MDiffAt (T% (mgradient I f)) y := hgrad_c1.mdifferentiableAt one_ne_zero
  rw [laplaceBeltrami_def, chartVolumeDensity_mul_divergence α hy_base hgrad_mdiff,
    divMatrixGradient_def]
  set z := (Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y)
  have hz_tgt : (Module.finBasis ℝ E).euclideanEquivL.symm z ∈ (extChartAt I α).target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I α).map_source hy_ext
  have hinv_z : chartInvMap (I := I) α z = y := chartInvMap_euclideanEquivL_extChartAt hy_ext
  have hu_c2 : ContDiffAt ℝ 2 (f ∘ chartInvMap (I := I) α) z :=
    contDiffAt_comp_chartInvMap hz_tgt (by rwa [hinv_z])
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set φ_i : M → ℝ := fun x ↦
    chartVolumeDensity (I := I) α x *
      (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) i x
        (mgradient I f x)
  set ψ_i : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun w ↦
    matrixBilinearForm (SobolevH1.chartMatrix (I := I) α w)
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (∇ (f ∘ chartInvMap (I := I) α) w)
  have hψ_eq_ev : (fun w ↦ φ_i (chartInvMap (I := I) α w)) =ᶠ[𝓝 z] ψ_i := by
    filter_upwards [(isOpen_chartDomain (I := I) α).mem_nhds hz_tgt] with w hw
    have hw_src : chartInvMap (I := I) α w ∈ (chartAt H α).source :=
      chartInvMap_mem_chart_source hw
    dsimp only [φ_i, ψ_i]
    rw [localFrameCoeff_mgradient α hw_src, Finset.mul_sum, matrixBilinearForm_basisFun_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : (∇ (f ∘ chartInvMap (I := I) α) w).ofLp j =
        mvfderiv I f (chartInvMap (I := I) α w)
          (chartLocalFrame (I := I) α j (chartInvMap (I := I) α w)) :=
      gradient_comp_chartInvMap_apply (I := I) α hw j
    rw [SobolevH1.chartMatrix_apply, Matrix.smul_apply, smul_eq_mul, hgj]
    ring
  have hψ_diff : DifferentiableAt ℝ ψ_i z := by
    have hψ_exp : ψ_i = fun w ↦ ∑ j, SobolevH1.chartMatrix (I := I) α w i j *
        fderiv ℝ (f ∘ chartInvMap (I := I) α) w (EuclideanSpace.single j 1) :=
      funext fun w ↦ matrixBilinearForm_basisFun_gradient _ _ i w
    rw [hψ_exp]
    have hdu : DifferentiableAt ℝ (fderiv ℝ (f ∘ chartInvMap (I := I) α)) z :=
      (hu_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have ha_diff : DifferentiableAt ℝ (fun w ↦ SobolevH1.chartMatrix (I := I) α w i j) z :=
      ((SobolevH1.contDiffOn_chartMatrix (I := I) α (s :=
          (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I α).target)
        (fun _ h ↦ h) i j).contDiffAt
        ((isOpen_chartDomain (I := I) α).mem_nhds hz_tgt)).differentiableAt (by simp)
    exact ha_diff.mul (hdu.clm_apply (differentiableAt_const _))
  have hgrad_i : mvfderiv I φ_i y (chartLocalFrame (I := I) α i y) = (∇ ψ_i z).ofLp i := by
    have hg := gradient_comp_chartInvMap_apply (I := I) α hz_tgt (u := φ_i) i
    rw [hinv_z] at hg
    have hge : ∇ (fun w ↦ φ_i (chartInvMap (I := I) α w)) z = ∇ ψ_i z := by
      simp only [gradient, hψ_eq_ev.fderiv_eq]
    rw [← hg, hge]
  rw [hgrad_i, hψ_diff.lineDeriv_eq_fderiv, ← inner_gradient_left, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, one_mul]
  simp

/-- Relation between `divMatrixGradient (SobolevH1.chartMatrix α)` and the non-divergence elliptic
operator of `chartInvGramMatrix α ∘ chartInvMap α` and `chartDrift I α`. -/
theorem divMatrixGradient_chartMatrix_eq_mul_nondivergence
    (α : M) {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : (Module.finBasis ℝ E).euclideanEquivL.symm z ∈ (extChartAt I α).target)
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hu : ContDiffAt ℝ 2 u z) :
    divMatrixGradient (SobolevH1.chartMatrix (I := I) α) u z =
      chartVolumeDensity (I := I) α (chartInvMap (I := I) α z) *
        (∑ i, ∑ j, chartInvGramMatrix (I := I) α (chartInvMap (I := I) α z) i j *
            fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ u z (chartDrift I α z)) := by
  have ha_diff : ∀ i j, DifferentiableAt ℝ (fun w ↦ SobolevH1.chartMatrix (I := I) α w i j) z :=
    fun i j ↦ ((SobolevH1.contDiffOn_chartMatrix (I := I) α (s :=
        (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I α).target)
      (fun _ h ↦ h) i j).contDiffAt
      ((isOpen_chartDomain (I := I) α).mem_nhds hz)).differentiableAt (by simp)
  have hdu_diff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply_add_sum_fderiv_mul ha_diff hdu_diff]
  simp only [EuclideanSpace.basisFun_apply]
  have hz_base : chartInvMap (I := I) α z ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    mapsTo_chartInvMap_baseSet (I := I) α (s := {z}) (fun _ h ↦ h ▸ hz) rfl
  have hρ_ne : chartVolumeDensity (I := I) α (chartInvMap (I := I) α z) ≠ 0 :=
    (chartVolumeDensity_pos (I := I) α hz_base).ne'
  have hdrift : fderiv ℝ u z (chartDrift I α z) =
      (chartVolumeDensity (I := I) α (chartInvMap (I := I) α z))⁻¹ *
        ∑ i, ∑ j, fderiv ℝ (fun w ↦ SobolevH1.chartMatrix (I := I) α w i j) z
          (EuclideanSpace.single i 1) * fderiv ℝ u z (EuclideanSpace.single j 1) := by
    dsimp only [chartDrift]
    rw [map_sum, Finset.mul_sum]
    simp_rw [map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdrift, mul_add, ← mul_assoc, mul_inv_cancel₀ hρ_ne, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SobolevH1.chartMatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- **Non-divergence coordinate formula for `laplaceBeltrami`.** -/
theorem laplaceBeltrami_eq_nondivergence (α : M)
    {y : M} (hy : y ∈ (chartAt H α).source) {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f y) :
    laplaceBeltrami I f y =
      ∑ i, ∑ j, chartInvGramMatrix (I := I) α y i j *
          fderiv ℝ (fderiv ℝ (f ∘ chartInvMap (I := I) α))
            ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (f ∘ chartInvMap (I := I) α)
          ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y))
          (chartDrift I α ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y))) := by
  have hy_ext : y ∈ (extChartAt I α).source := by rwa [extChartAt_source]
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  set z := (Module.finBasis ℝ E).euclideanEquivL (extChartAt I α y)
  have hz_tgt : (Module.finBasis ℝ E).euclideanEquivL.symm z ∈ (extChartAt I α).target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I α).map_source hy_ext
  have hinv_z : chartInvMap (I := I) α z = y := chartInvMap_euclideanEquivL_extChartAt hy_ext
  have hu : ContDiffAt ℝ 2 (f ∘ chartInvMap (I := I) α) z :=
    contDiffAt_comp_chartInvMap hz_tgt (by rwa [hinv_z])
  have h1 := chartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient α hy hf
  rw [divMatrixGradient_chartMatrix_eq_mul_nondivergence α hz_tgt hu, hinv_z] at h1
  exact mul_left_cancel₀ (chartVolumeDensity_pos (I := I) α hy_base).ne' h1

end ChartCoordinates

/-! ### 2. Barrier-superharmonic functions and weak/strong minimum principles -/

section BarrierSuperharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Calabi barrier-superharmonicity.** A continuous function `u : M → ℝ` is
barrier-superharmonic (`Δ u ≤ 0` in the barrier sense) if at every point `p` and for every
`ε > 0`, there is a `C²` upper support function `g` touching `u` from above at `p` with
`laplaceBeltrami I g p ≤ ε`. -/
@[expose] def IsBarrierSuperharmonic (u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ (p : M) (ε : ℝ), 0 < ε →
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g p ∧ g p = u p ∧
      (∀ᶠ x in 𝓝 p, u x ≤ g x) ∧ laplaceBeltrami I g p ≤ ε

omit [I.Boundaryless] in
/-- The sum of two barrier-superharmonic functions is barrier-superharmonic. -/
theorem IsBarrierSuperharmonic.add
    {u v : M → ℝ} (hu : IsBarrierSuperharmonic I u) (hv : IsBarrierSuperharmonic I v) :
    IsBarrierSuperharmonic I (u + v) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨hu.1.add hv.1, fun p ε hε ↦ ?_⟩
  obtain ⟨g₁, hg₁_sm, hg₁_p, hg₁_ge, hg₁_lap⟩ := hu.2 p (ε / 2) (half_pos hε)
  obtain ⟨g₂, hg₂_sm, hg₂_p, hg₂_ge, hg₂_lap⟩ := hv.2 p (ε / 2) (half_pos hε)
  refine ⟨g₁ + g₂, hg₁_sm.add hg₂_sm, by simp [hg₁_p, hg₂_p], ?_, ?_⟩
  · filter_upwards [hg₁_ge, hg₂_ge] with x hx₁ hx₂
    exact add_le_add hx₁ hx₂
  · rw [laplaceBeltrami_add_of_contMDiffAt I hg₁_sm hg₂_sm]
    linarith

/-- Every Busemann function of a ray on a complete `C^∞` Riemannian manifold with `Ric ≥ 0` is
barrier-superharmonic. -/
theorem isBarrierSuperharmonic_busemannFun {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M' ↦ TangentSpace I x)]
    [IsRiemannianManifold I M'] [CompleteSpace M']
    (hRic : ∀ (x : M') (v : TangentSpace I x),
      0 ≤ (CovariantDerivative.leviCivitaConnection I M').ricciTensor x v v)
    {γ : ℝ → M'} (hγ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t|) :
    IsBarrierSuperharmonic I (busemannFun γ) := by
  refine ⟨continuous_busemannFun hγ, fun p ε hε ↦ ?_⟩
  set r : ℝ := ((Module.finrank ℝ E : ℝ) + 1) / ε
  have hr : 0 < r := by positivity
  obtain ⟨g, hg_sm, hg_p, hg_ge, hg_lap⟩ :=
    exists_smooth_upperBarrier_busemannFun (I := I) hRic hγ p hr
  refine ⟨g, hg_sm.of_le (by simp), hg_p, hg_ge, hg_lap.trans ?_⟩
  rw [div_le_iff₀ hr]
  dsimp only [r]
  rw [mul_div_cancel₀ _ hε.ne']
  linarith

/-- **Weak minimum principle on a Euclidean coordinate ball.**
If `v` is continuous on `closedBall z₀ R` mapped into `(extChartAt I α).target`, nonnegative on
`sphere z₀ R`, and admits `C²` upper barriers with arbitrarily small Laplacian at every interior
point of `ball z₀ R`, then `0 ≤ v` on all of `closedBall z₀ R`. -/
theorem nonneg_of_barrierSuperharmonic_on_ball [Nontrivial E]
    {α : M} {z₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R : ℝ} (hR : 0 < R)
    (hsub : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (closedBall z₀ R) (extChartAt I α).target)
    {v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hcont : ContinuousOn v (closedBall z₀ R))
    (hbar : ∀ z ∈ ball z₀ R, ∀ ε : ℝ, 0 < ε →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g (chartInvMap (I := I) α z) ∧
        g (chartInvMap (I := I) α z) = v z ∧
        (∀ᶠ w in 𝓝 z, v w ≤ g (chartInvMap (I := I) α w)) ∧
        laplaceBeltrami I g (chartInvMap (I := I) α z) ≤ ε)
    (hbdy : ∀ z ∈ sphere z₀ R, 0 ≤ v z) :
    ∀ z ∈ closedBall z₀ R, 0 ≤ v z := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  by_contra hnot
  push Not at hnot
  obtain ⟨z_neg, hz_neg_mem, hv_neg⟩ := hnot
  obtain ⟨lam, -, β, hlam, hA, -, hb⟩ :=
    exists_nondivergence_bounds_on_compact (I := I) α (isCompact_closedBall z₀ R) hsub
  have hdim_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  set e₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    EuclideanSpace.single ⟨0, hdim_pos⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  set α_exp : ℝ := β / lam + 1
  set ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ Real.exp (α_exp * ⟪e₀, z⟫)
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).exp
  have hKne : (closedBall z₀ R).Nonempty := ⟨z₀, mem_closedBall_self hR.le⟩
  obtain ⟨z_min_ψ, -, hψ_min⟩ :=
    (isCompact_closedBall z₀ R).exists_isMinOn hKne hψ_sm.continuous.continuousOn
  obtain ⟨z_max_ψ, -, hψ_max⟩ :=
    (isCompact_closedBall z₀ R).exists_isMaxOn hKne hψ_sm.continuous.continuousOn
  set M_ψ : ℝ := ψ z_max_ψ + 1
  have hψ_lt_M : ∀ z ∈ closedBall z₀ R, ψ z - M_ψ ≤ -1 := fun z hz ↦ by
    have hle : ψ z ≤ ψ z_max_ψ := hψ_max hz
    dsimp only [M_ψ]
    linarith
  have hβ_nn : 0 ≤ β := (norm_nonneg _).trans (hb z₀ (mem_closedBall_self hR.le))
  have hα_pos : 0 < α_exp := by positivity
  set c₀ : ℝ := α_exp * lam * ψ z_min_ψ
  have hc₀_pos : 0 < c₀ := by
    have hψp : 0 < ψ z_min_ψ := Real.exp_pos _
    positivity
  -- Perturb `v` upward by `-η * (ψ - M_ψ) > 0` so it stays negative at `z_neg`.
  set η : ℝ := (-v z_neg) / (2 * (M_ψ - ψ z_neg))
  have hdenom_pos : 0 < M_ψ - ψ z_neg := by
    have := hψ_lt_M z_neg hz_neg_mem
    linarith
  have hη_pos : 0 < η := by
    have hneg : 0 < -v z_neg := neg_pos.mpr hv_neg
    positivity
  set w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ v z - η * (ψ z - M_ψ)
  have hw_cont : ContinuousOn w (closedBall z₀ R) :=
    hcont.sub (continuousOn_const.mul (hψ_sm.continuous.continuousOn.sub continuousOn_const))
  have hw_neg : w z_neg < 0 := by
    dsimp only [w, η]
    have hne : M_ψ - ψ z_neg ≠ 0 := hdenom_pos.ne'
    have hcalc : (-v z_neg) / (2 * (M_ψ - ψ z_neg)) * (ψ z_neg - M_ψ) = v z_neg / 2 := by
      field_simp [hne]
      ring
    rw [hcalc]
    linarith
  obtain ⟨z_star, hz_star_mem, hz_star_min⟩ :=
    (isCompact_closedBall z₀ R).exists_isMinOn hKne hw_cont
  have hw_star_lt : w z_star < 0 := (hz_star_min hz_neg_mem).trans_lt hw_neg
  have hz_star_ball : z_star ∈ ball z₀ R := by
    by_contra hnot_ball
    have hsph : z_star ∈ sphere z₀ R := by
      rw [mem_sphere]
      rw [mem_closedBall] at hz_star_mem
      rw [mem_ball] at hnot_ball
      linarith
    have hv_nn : 0 ≤ v z_star := hbdy z_star hsph
    have hsub_le : ψ z_star - M_ψ ≤ -1 := hψ_lt_M z_star hz_star_mem
    have hw_nn : 0 ≤ w z_star := by
      dsimp only [w]
      nlinarith
    linarith
  -- Construct a `C²` upper barrier for `v` at `y_star = chartInvMap α z_star` with tiny Laplacian.
  obtain ⟨g, hg_sm, hg_val, hg_ge, hg_lap⟩ :=
    hbar z_star hz_star_ball (η * c₀ / 2) (by positivity)
  set φ := (Module.finBasis ℝ E).euclideanEquivL ∘ extChartAt I α
  set y_star := chartInvMap (I := I) α z_star
  have hy_star_src : y_star ∈ (chartAt H α).source :=
    chartInvMap_mem_chart_source (hsub hz_star_mem)
  have hto_star : φ y_star = z_star := euclideanEquivL_extChartAt_chartInvMap (hsub hz_star_mem)
  set ψM : M → ℝ := fun y ↦ ψ (φ y) - M_ψ
  have hψM_sm : ContMDiffAt I 𝓘(ℝ) 2 ψM y_star :=
    contMDiffAt_comp_euclideanEquivL_extChartAt hy_star_src
      ((hψ_sm.sub contDiff_const).contDiffAt.of_le (by simp))
  have hψM_lap : c₀ ≤ laplaceBeltrami I ψM y_star := by
    rw [laplaceBeltrami_eq_nondivergence α hy_star_src hψM_sm]
    change c₀ ≤ ∑ i, ∑ j, chartInvGramMatrix (I := I) α y_star i j *
        fderiv ℝ (fderiv ℝ (ψM ∘ chartInvMap (I := I) α)) (φ y_star)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (ψM ∘ chartInvMap (I := I) α) (φ y_star) (chartDrift I α (φ y_star))
    rw [hto_star]
    have hcomp_ev : ψM ∘ chartInvMap (I := I) α =ᶠ[𝓝 z_star] fun z ↦ ψ z - M_ψ := by
      filter_upwards [(isOpen_chartDomain (I := I) α).mem_nhds (hsub hz_star_mem)] with z hz
      simp only [ψM, φ, Function.comp_apply, euclideanEquivL_extChartAt_chartInvMap hz]
    have hfd_eq : fderiv ℝ (ψM ∘ chartInvMap (I := I) α) z_star = fderiv ℝ ψ z_star := by
      rw [hcomp_ev.fderiv_eq, fderiv_sub_const]
    have hfd2_eq : fderiv ℝ (fderiv ℝ (ψM ∘ chartInvMap (I := I) α)) z_star =
        fderiv ℝ (fderiv ℝ ψ) z_star := by
      have hfd_ev : fderiv ℝ (ψM ∘ chartInvMap (I := I) α) =ᶠ[𝓝 z_star] fderiv ℝ ψ := by
        filter_upwards [hcomp_ev.eventuallyEq_nhds] with z hz
        rw [hz.fderiv_eq, fderiv_sub_const]
      exact hfd_ev.fderiv_eq
    rw [hfd_eq, hfd2_eq]
    have hexp_lb := mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hlam
      (hA z_star hz_star_mem) he₀ (hb z_star hz_star_mem) z_star
    have hmin_le : ψ z_min_ψ ≤ ψ z_star := hψ_min hz_star_mem
    have hc₀_le : c₀ ≤ α_exp * lam * ψ z_star := by
      dsimp only [c₀]
      gcongr
    exact hc₀_le.trans hexp_lb
  set h_tot : M → ℝ := g + (-η) • ψM
  have hh_sm : ContMDiffAt I 𝓘(ℝ) 2 h_tot y_star :=
    hg_sm.add (show ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (-η) * ψM y) y_star from
      contMDiffAt_const.mul hψM_sm)
  have hh_min : IsLocalMin h_tot y_star := by
    have hto_cont : ContinuousAt φ y_star :=
      (contMDiffOn_euclideanEquivL_extChartAt (I := I) α).continuousOn.continuousAt
        ((chartAt H α).open_source.mem_nhds hy_star_src)
    have hball_nhds : ∀ᶠ y in 𝓝 y_star, φ y ∈ ball z₀ R :=
      hto_cont.preimage_mem_nhds (by rw [hto_star]; exact isOpen_ball.mem_nhds hz_star_ball)
    have hge_nhds : ∀ᶠ y in 𝓝 y_star, v (φ y) ≤ g (chartInvMap (I := I) α (φ y)) :=
      hto_cont.eventually (by rwa [hto_star])
    filter_upwards [(chartAt H α).open_source.mem_nhds hy_star_src, hball_nhds, hge_nhds] with
      y hy_src hy_ball hy_ge
    have hy_ext : y ∈ (extChartAt I α).source := by rwa [extChartAt_source]
    rw [show chartInvMap (I := I) α (φ y) = y from
      chartInvMap_euclideanEquivL_extChartAt hy_ext] at hy_ge
    have hw_le : w z_star ≤ w (φ y) := hz_star_min (ball_subset_closedBall hy_ball)
    dsimp only [h_tot, ψM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hg_val, hto_star]
    dsimp only [w] at hw_le
    linarith
  have hlap_nn : 0 ≤ laplaceBeltrami I h_tot y_star :=
    laplaceBeltrami_nonneg_of_isLocalMin hh_sm BoundarylessManifold.isInteriorPoint hh_min
  have hlap_lin : laplaceBeltrami I h_tot y_star =
      laplaceBeltrami I g y_star + (-η) * laplaceBeltrami I ψM y_star := by
    have hsm : ContMDiffAt I 𝓘(ℝ) 2 ((-η) • ψM) y_star :=
      show ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (-η) * ψM y) y_star from contMDiffAt_const.mul hψM_sm
    rw [laplaceBeltrami_add_of_contMDiffAt I hg_sm hsm,
      laplaceBeltrami_smul_of_contMDiffAt I (-η) hψM_sm]
  rw [hlap_lin] at hlap_nn
  nlinarith

/-- Hopf-type touching-ball contradiction for a nonnegative barrier-superharmonic function in a
chart: there is no interior ball on which `u ∘ chartInvMap > 0` while `u ∘ chartInvMap` vanishes
at a boundary point `y + R • e`. -/
private theorem not_touchingBall_of_isBarrierSuperharmonic
    {u : M → ℝ} (hu : IsBarrierSuperharmonic I u) (hnn : ∀ x : M, 0 ≤ u x) (x : M)
    {y e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hsub : closedBall y R ⊆
      (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I x).target)
    (hval : u (chartInvMap (I := I) x (y + R • e)) = 0)
    (hpos : ∀ z ∈ ball y R, 0 < u (chartInvMap (I := I) x z)) : False := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set φ := (Module.finBasis ℝ E).euclideanEquivL ∘ extChartAt I x
  set φ_inv := chartInvMap (I := I) x
  set s := (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I x).target
  set z₂ := y + R • e
  have hz₂_s : z₂ ∈ s := hsub (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      he, mul_one])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_chartDomain (I := I) x) z₂ hz₂_s
  set r : ℝ := min (R / 2) (δ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_R : r ≤ R / 2 := min_le_left _ _
  have hr_δ : r ≤ δ / 3 := min_le_right _ _
  set y' := z₂ - r • e
  have hball_in : ∀ z ∈ closedBall y' r, z ≠ z₂ → z ∈ ball y R := fun z hz hne ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsq_le : ‖z - y'‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - y')]
    have hdiff_ne : z - z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsq_pos : 0 < ‖z - z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
    have hz_sub : z - z₂ = (z - y') - r • e := by dsimp only [y']; abel
    have hzy : z - y = (z - y') + (R - r) • e := by
      dsimp only [y', z₂]
      rw [sub_smul]; abel
    have hexp1 : ‖z - z₂‖ ^ 2 = ‖z - y'‖ ^ 2 - 2 * r * ⟪z - y', e⟫ + r ^ 2 := by
      rw [hz_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one,
        real_inner_smul_right]
      ring
    have hexp2 : ‖z - y‖ ^ 2 =
        ‖z - y'‖ ^ 2 + 2 * (R - r) * ⟪z - y', e⟫ + (R - r) ^ 2 := by
      rw [hzy, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R - r), he,
        mul_one, real_inner_smul_right]
      ring
    have hinner_lt : ⟪z - y', e⟫ < r := by nlinarith
    have hnorm_sq_lt : ‖z - y‖ ^ 2 < R ^ 2 := by nlinarith
    rw [mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (z - y)]
  set K := closedBall z₂ (r / 2)
  have hKsub : K ⊆ s := fun z hz ↦ hδ_sub (by
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith)
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨lam, Λ, β, hlam, hA, htr, hb⟩ :=
    exists_nondivergence_bounds_on_compact (I := I) x hKc hKsub
  have hdist_y'_z₂ : dist z₂ y' = r := by
    rw [dist_eq_norm]
    have : z₂ - y' = r • e := by dsimp only [y']; abel
    rw [this, norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one]
  have hK_ann : ∀ z ∈ K, r / 2 ≤ ‖z - y'‖ ∧ ‖z - y'‖ ≤ 3 * r / 2 := fun z hz ↦ by
    rw [mem_closedBall] at hz
    constructor
    · have htri := dist_triangle z₂ z y'
      rw [dist_comm z₂ z, dist_eq_norm z y'] at htri
      linarith
    · have htri := dist_triangle z z₂ y'
      rw [dist_eq_norm z y'] at htri
      linarith
  set α_g : ℝ := max 1 ((1 + 2 * |Λ| + 3 * r * |β|) / (4 * lam * (r / 2) ^ 2))
  have hα_ge1 : 1 ≤ α_g := le_max_left _ _
  have hα_pos : 0 < α_g := zero_lt_one.trans_le hα_ge1
  have hα_big : 1 + 2 * |Λ| + 3 * r * |β| ≤ 4 * lam * (r / 2) ^ 2 * α_g := by
    have hd_pos : 0 < 4 * lam * (r / 2) ^ 2 := by positivity
    have hle : (1 + 2 * |Λ| + 3 * r * |β|) / (4 * lam * (r / 2) ^ 2) ≤ α_g := le_max_right _ _
    rwa [div_le_iff₀' hd_pos] at hle
  set wg : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦
    Real.exp (-α_g * ‖z - y'‖ ^ 2) - Real.exp (-α_g * r ^ 2)
  have hwg_sm : ContDiff ℝ ∞ wg :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  set c₀ : ℝ := Real.exp (-α_g * (3 * r / 2) ^ 2)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hwg_lap : ∀ z ∈ K, c₀ ≤ laplaceBeltrami I (wg ∘ φ) (φ_inv z) := fun z hz ↦ by
    have hz_s : z ∈ s := hKsub hz
    have hy_src : φ_inv z ∈ (chartAt H x).source := chartInvMap_mem_chart_source hz_s
    have hwgM_sm : ContMDiffAt I 𝓘(ℝ) 2 (wg ∘ φ) (φ_inv z) :=
      contMDiffAt_comp_euclideanEquivL_extChartAt hy_src (hwg_sm.contDiffAt.of_le (by simp))
    rw [laplaceBeltrami_eq_nondivergence x hy_src hwgM_sm]
    change c₀ ≤ ∑ i, ∑ j, chartInvGramMatrix (I := I) x (φ_inv z) i j *
        fderiv ℝ (fderiv ℝ ((wg ∘ φ) ∘ φ_inv)) (φ (φ_inv z))
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ ((wg ∘ φ) ∘ φ_inv) (φ (φ_inv z)) (chartDrift I x (φ (φ_inv z)))
    rw [show φ (φ_inv z) = z from euclideanEquivL_extChartAt_chartInvMap hz_s]
    have hcomp_ev : (wg ∘ φ) ∘ φ_inv =ᶠ[𝓝 z] wg := by
      filter_upwards [(isOpen_chartDomain (I := I) x).mem_nhds hz_s] with w hw
      simp only [Function.comp_apply, φ, φ_inv, euclideanEquivL_extChartAt_chartInvMap hw]
    have hfd_eq : fderiv ℝ ((wg ∘ φ) ∘ φ_inv) z =
        fderiv ℝ (fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z := by
      rw [hcomp_ev.fderiv_eq]
      exact fderiv_sub_const _
    have hfd2_eq : fderiv ℝ (fderiv ℝ ((wg ∘ φ) ∘ φ_inv)) z =
        fderiv ℝ (fderiv ℝ fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z := by
      have hfd_ev : fderiv ℝ ((wg ∘ φ) ∘ φ_inv) =ᶠ[𝓝 z]
          fderiv ℝ (fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) := by
        filter_upwards [hcomp_ev.eventuallyEq_nhds] with w hw
        rw [hw.fderiv_eq]
        exact fderiv_sub_const _
      exact hfd_ev.fderiv_eq
    rw [hfd_eq, hfd2_eq, sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]
    obtain ⟨hlo, hhi⟩ := hK_ann z hz
    have hQ : lam * (r / 2) ^ 2 ≤
        (chartInvGramMatrix (I := I) x (φ_inv z)).toQuadraticForm' (z - y') :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hlam.le).trans
        (hA z hz (z - y'))
    have hinner : ⟪z - y', chartDrift I x z⟫ ≤ (3 * r / 2) * |β| :=
      (real_inner_le_norm _ _).trans (mul_le_mul hhi ((hb z hz).trans (le_abs_self β))
        (norm_nonneg _) (by positivity))
    have hexp_ge : c₀ ≤ Real.exp (-α_g * ‖z - y'‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ‖z - y'‖ ^ 2 ≤ (3 * r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
      nlinarith
    have hcoef_ge : 1 ≤
        4 * α_g ^ 2 * (chartInvGramMatrix (I := I) x (φ_inv z)).toQuadraticForm' (z - y') -
        2 * α_g * (chartInvGramMatrix (I := I) x (φ_inv z)).trace -
        2 * α_g * ⟪z - y', chartDrift I x z⟫ := by
      have htr_le : (chartInvGramMatrix (I := I) x (φ_inv z)).trace ≤ |Λ| :=
        (htr z hz).trans (le_abs_self Λ)
      nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α_g ^ 2),
        mul_le_mul_of_nonneg_left hα_big hα_pos.le,
        mul_le_mul_of_nonneg_left htr_le (by positivity : (0 : ℝ) ≤ 2 * α_g),
        mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * α_g)]
    calc c₀ = 1 * c₀ := (one_mul c₀).symm
      _ ≤ _ := mul_le_mul hcoef_ge hexp_ge hc₀_pos.le (by linarith)
  set F₁ := sphere z₂ (r / 2) ∩ closedBall y' r
  have hF₁_comp : IsCompact F₁ := (isCompact_sphere z₂ (r / 2)).inter_right isClosed_closedBall
  have hF₁_sub : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm F₁ (extChartAt I x).target :=
    fun _ hz ↦ hKsub (sphere_subset_closedBall hz.1)
  have hF₁_cont : ContinuousOn (fun z ↦ u (φ_inv z)) F₁ :=
    hu.1.comp_continuousOn (contMDiffOn_chartInvMap (I := I) x hF₁_sub).continuousOn
  have hF₁_pos : ∀ z ∈ F₁, 0 < u (φ_inv z) := fun z hz ↦ by
    have hne : z ≠ z₂ := by
      intro h0
      have h1 := hz.1
      rw [h0, mem_sphere, dist_self] at h1
      linarith
    exact hpos z (hball_in z hz.2 hne)
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ z ∈ F₁, m ≤ u (φ_inv z) := by
    by_cases hF₁_ne : F₁.Nonempty
    · obtain ⟨z_m, hz_m, hmin_m⟩ := hF₁_comp.exists_isMinOn hF₁_ne hF₁_cont
      exact ⟨u (φ_inv z_m), hF₁_pos z_m hz_m, fun _ hz ↦ hmin_m hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hF₁_ne
      exact ⟨1, zero_lt_one, fun _ hz ↦ by simp [hF₁_ne] at hz⟩
  set η : ℝ := m / 2
  have hη_pos : 0 < η := half_pos hm_pos
  have hwg_le1 : ∀ z, wg z ≤ 1 := fun z ↦ by
    have h1 : Real.exp (-α_g * ‖z - y'‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - y'‖])
    linarith [Real.exp_pos (-α_g * r ^ 2)]
  set f_test : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ u (φ_inv z) - η * wg z
  have hf_cont : ContinuousOn f_test K :=
    (hu.1.comp_continuousOn (contMDiffOn_chartInvMap (I := I) x hKsub).continuousOn).sub
      (continuousOn_const.mul hwg_sm.continuous.continuousOn)
  have hf_z₂ : f_test z₂ = 0 := by
    have hwg_z₂ : wg z₂ = 0 := by
      dsimp only [wg]
      rw [← dist_eq_norm, hdist_y'_z₂, sub_self]
    simp [f_test, hval, hwg_z₂]
  obtain ⟨z_star, hz_star_K, hz_star_min⟩ :=
    hKc.exists_isMinOn ⟨z₂, mem_closedBall_self (by positivity)⟩ hf_cont
  have hf_star_le : f_test z_star ≤ 0 := by
    rw [← hf_z₂]
    exact hz_star_min (mem_closedBall_self (by positivity))
  have hz_star_ball : z_star ∈ ball z₂ (r / 2) := by
    by_contra hnot_ball
    have hsph : z_star ∈ sphere z₂ (r / 2) := by
      rw [mem_sphere]
      rw [mem_closedBall] at hz_star_K
      rw [mem_ball] at hnot_ball
      linarith
    by_cases hcb : z_star ∈ closedBall y' r
    · have h1 := hm_le z_star ⟨hsph, hcb⟩
      have h2 := hwg_le1 z_star
      dsimp only [f_test, η] at hf_star_le
      nlinarith
    · rw [mem_closedBall, dist_eq_norm, not_le] at hcb
      have hsq : r ^ 2 < ‖z_star - y'‖ ^ 2 := by nlinarith [norm_nonneg (z_star - y')]
      have hwg_neg : wg z_star < 0 := by
        dsimp only [wg]
        have : Real.exp (-α_g * ‖z_star - y'‖ ^ 2) < Real.exp (-α_g * r ^ 2) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        linarith
      have hnn_star := hnn (φ_inv z_star)
      dsimp only [f_test] at hf_star_le
      nlinarith
  set y_star := φ_inv z_star
  have hy_star_src : y_star ∈ (chartAt H x).source :=
    chartInvMap_mem_chart_source (hKsub hz_star_K)
  obtain ⟨g, hg_sm, hg_val, hg_ge, hg_lap⟩ := hu.2 y_star (η * c₀ / 2) (by positivity)
  set h_tot : M → ℝ := g + (-η) • (wg ∘ φ)
  have hwgM_sm : ContMDiffAt I 𝓘(ℝ) 2 (wg ∘ φ) y_star :=
    contMDiffAt_comp_euclideanEquivL_extChartAt hy_star_src (hwg_sm.contDiffAt.of_le (by simp))
  have hh_sm : ContMDiffAt I 𝓘(ℝ) 2 h_tot y_star :=
    hg_sm.add (show ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (-η) * (wg ∘ φ) y) y_star from
      contMDiffAt_const.mul hwgM_sm)
  have hh_min : IsLocalMin h_tot y_star := by
    have hφ_cont : ContinuousAt φ y_star :=
      (contMDiffOn_euclideanEquivL_extChartAt (I := I) x).continuousOn.continuousAt
        ((chartAt H x).open_source.mem_nhds hy_star_src)
    have hφ_star : φ y_star = z_star := euclideanEquivL_extChartAt_chartInvMap (hKsub hz_star_K)
    have hball_nhds : ∀ᶠ y in 𝓝 y_star, φ y ∈ ball z₂ (r / 2) :=
      hφ_cont.preimage_mem_nhds (by rw [hφ_star]; exact isOpen_ball.mem_nhds hz_star_ball)
    filter_upwards [(chartAt H x).open_source.mem_nhds hy_star_src, hball_nhds, hg_ge] with
      y hy_src hy_ball hy_ge
    have hy_ext : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
    have hmin_y := hz_star_min (ball_subset_closedBall hy_ball)
    change u (φ_inv z_star) - η * wg z_star ≤ u (φ_inv (φ y)) - η * wg (φ y) at hmin_y
    rw [show φ_inv (φ y) = y from chartInvMap_euclideanEquivL_extChartAt hy_ext] at hmin_y
    dsimp only [h_tot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [hg_val, hφ_star]
    linarith
  have hlap_nn : 0 ≤ laplaceBeltrami I h_tot y_star :=
    laplaceBeltrami_nonneg_of_isLocalMin hh_sm BoundarylessManifold.isInteriorPoint hh_min
  have hlap_lin : laplaceBeltrami I h_tot y_star =
      laplaceBeltrami I g y_star + (-η) * laplaceBeltrami I (wg ∘ φ) y_star := by
    have hsm : ContMDiffAt I 𝓘(ℝ) 2 ((-η) • (wg ∘ φ)) y_star :=
      show ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ (-η) * (wg ∘ φ) y) y_star from
        contMDiffAt_const.mul hwgM_sm
    rw [laplaceBeltrami_add_of_contMDiffAt I hg_sm hsm,
      laplaceBeltrami_smul_of_contMDiffAt I (-η) hwgM_sm]
  have hlap_wg := hwg_lap z_star hz_star_K
  rw [hlap_lin] at hlap_nn
  nlinarith

/-- **Calabi's strong minimum principle for barrier-superharmonic functions.**
On a connected boundaryless `C^∞` Riemannian manifold, a nonnegative barrier-superharmonic
function that vanishes at one point vanishes identically. -/
theorem eq_zero_of_isBarrierSuperharmonic_of_nonneg [ConnectedSpace M]
    {u : M → ℝ} (hu : IsBarrierSuperharmonic I u)
    (hnn : ∀ x : M, 0 ≤ u x) {x₀ : M} (hx₀ : u x₀ = 0) :
    ∀ x : M, u x = 0 := by
  have heqOn := isPreconnected_univ.eqOn_const_of_eventually_eq (mem_univ x₀)
    (fun _ _ ↦ hu.1.continuousAt) fun x _ hx ↦ ?_
  · intro x
    have := heqOn (mem_univ x)
    simpa only [Function.const_apply, hx₀] using this
  rw [hx₀] at hx
  set φ := (Module.finBasis ℝ E).euclideanEquivL ∘ extChartAt I x
  set φ_inv := chartInvMap (I := I) x
  set s := (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I x).target
  set z_x := φ x
  have hx_src : x ∈ (chartAt H x).source := mem_chart_source H x
  have hx_ext : x ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hzx_mem : z_x ∈ s := by
    change (Module.finBasis ℝ E).euclideanEquivL.symm
      ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I x x)) ∈ (extChartAt I x).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I x).map_source hx_ext
  set u_neg : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ -(u (φ_inv z))
  have hu_x : u (φ_inv z_x) = 0 := by
    rw [show φ_inv z_x = x from chartInvMap_euclideanEquivL_extChartAt hx_ext, hx]
  have hu_neg_zx : u_neg z_x = 0 := by simp [u_neg, hu_x]
  have hcont_near : ∀ᶠ z in 𝓝 z_x, ContinuousAt u_neg z := by
    filter_upwards [(isOpen_chartDomain (I := I) x).mem_nhds hzx_mem] with z hz
    have hinv_cont : ContinuousAt φ_inv z :=
      (contMDiffOn_chartInvMap (I := I) x (s := s) fun _ h ↦ h).continuousOn.continuousAt
        ((isOpen_chartDomain (I := I) x).mem_nhds hz)
    exact (hu.1.continuousAt.comp hinv_cont).neg
  have hmax_zx : IsLocalMax u_neg z_x := Filter.Eventually.of_forall fun z ↦ by
    change -(u (φ_inv z)) ≤ u_neg z_x
    rw [hu_neg_zx]
    linarith [hnn (φ_inv z)]
  have hzero_coord : ∀ᶠ z in 𝓝 z_x, u_neg z = u_neg z_x := by
    refine eventually_eq_of_isLocalMax_of_forall_not_lt_ball
      ((isOpen_chartDomain (I := I) x).mem_nhds hzx_mem) hcont_near hmax_zx
      fun y e R hR he hsub _ hval hlt ↦ ?_
    have hval0 : u (φ_inv (y + R • e)) = 0 := by
      rw [hu_neg_zx] at hval
      change -(u (φ_inv (y + R • e))) = 0 at hval
      linarith
    have hpos : ∀ z ∈ ball y R, 0 < u (φ_inv z) := fun z hz ↦ by
      have hz' := hlt z hz
      rw [hval, hu_neg_zx] at hz'
      change -(u (φ_inv z)) < 0 at hz'
      linarith
    exact not_touchingBall_of_isBarrierSuperharmonic hu hnn x hR he hsub hval0 hpos
  have hφ_cont : ContinuousAt φ x :=
    (contMDiffOn_euclideanEquivL_extChartAt (I := I) x).continuousOn.continuousAt
      ((chartAt H x).open_source.mem_nhds hx_src)
  filter_upwards [(chartAt H x).open_source.mem_nhds hx_src, hφ_cont.preimage_mem_nhds hzero_coord]
    with y hy_src hy_eq
  have hy_ext : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  rw [hu_neg_zx] at hy_eq
  change -(u (φ_inv (φ y))) = 0 at hy_eq
  rw [show φ_inv (φ y) = y from chartInvMap_euclideanEquivL_extChartAt hy_ext] at hy_eq
  linarith

/-- **Opposite Busemann functions sum to zero.**
On a complete connected boundaryless `C^∞` Riemannian manifold with `Ric ≥ 0`, the Busemann
functions `b₊` and `b₋` of a geodesic line `γ` and its reversal satisfy `b₊(x) + b₋(x) = 0`
everywhere. -/
theorem busemannFun_add_reverse_eq_zero {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [ConnectedSpace M'] [IsManifold I ∞ M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M' ↦ TangentSpace I x)]
    [IsRiemannianManifold I M'] [CompleteSpace M']
    (hRic : ∀ (x : M') (v : TangentSpace I x),
      0 ≤ (CovariantDerivative.leviCivitaConnection I M').ricciTensor x v v)
    {γ : ℝ → M'} (hγ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) :
    ∀ x : M', busemannFun γ x + busemannFun (fun t ↦ γ (-t)) x = 0 := by
  have hγ_pos : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t| :=
    fun s t _ _ ↦ hγ s t
  have hγ_neg : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ (-s)) (γ (-t)) = |s - t| :=
    fun s t _ _ ↦ by
      rw [hγ (-s) (-t), show -s - -t = -(s - t) by ring, abs_neg]
  have hsup_pos : IsBarrierSuperharmonic I (busemannFun γ) :=
    isBarrierSuperharmonic_busemannFun hRic hγ_pos
  have hsup_neg : IsBarrierSuperharmonic I (busemannFun (fun t ↦ γ (-t))) :=
    isBarrierSuperharmonic_busemannFun hRic hγ_neg
  exact eq_zero_of_isBarrierSuperharmonic_of_nonneg (I := I) (hsup_pos.add hsup_neg)
    (busemannFun_add_reverse_nonneg hγ) (busemannFun_add_reverse_apply hγ 0)

end BarrierSuperharmonic

end TauCeti

end
