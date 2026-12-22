/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SaloffCoste.DistanceCutoff
public import PaperLib.Probability.Diffusion.DomainSobolevSpace

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Coordinate Elliptic Regularity and Local Subharmonic Estimates on Riemannian Domains

Establishes interior `C^∞` smoothness and the pointwise elliptic PDE `w - (h / 2) Δ_M w = f` for
weak resolvent solutions in `DomainH10 I Ω` via coordinate Sobolev chart pullbacks, and proves the
local De Giorgi pointwise-to-`L²` estimate `u(y)² ≤ C ∫_{B(y, a)} u² dV` for nonnegative smooth
subharmonic functions on geodesic balls.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_smooth_resolvent_step`: interior smoothness and pointwise PDE
  for weak resolvent solutions on `Ω`.
* `PaperLib.ProbabilityTheory.exists_subharmonic_sq_le_mul_integral_ball`: local De Giorgi estimate
  `u(y)² ≤ C ∫_{B(y, a)} u² dV` for nonnegative smooth subharmonic functions on `B(y, a)`.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  RealInnerProductSpace Topology
namespace PaperLib.ProbabilityTheory
@[instance_reducible] private def instNormedAddCommGroupW1p {ι : Type*} [Fintype ι]
    {B : Opens (EuclideanSpace ℝ ι)} : NormedAddCommGroup (W1p volume B 2) := inferInstance
@[instance_reducible] private def instSeminormedAddCommGroupW1p {ι : Type*} [Fintype ι]
    {B : Opens (EuclideanSpace ℝ ι)} : SeminormedAddCommGroup (W1p volume B 2) := inferInstance
@[instance_reducible] private def instNormedSpaceW1p {ι : Type*} [Fintype ι]
    {B : Opens (EuclideanSpace ℝ ι)} : NormedSpace ℝ (W1p volume B 2) := inferInstance
@[instance_reducible] private def instNormedAddCommGroupJetBilin {ι : Type*} [Fintype ι] :
    NormedAddCommGroup
      (Sobolev1Jet (EuclideanSpace ℝ ι) →L[ℝ] Sobolev1Jet (EuclideanSpace ℝ ι) →L[ℝ] ℝ) :=
  inferInstance
attribute [local instance] instNormedAddCommGroupW1p instSeminormedAddCommGroupW1p
  instNormedSpaceW1p instNormedAddCommGroupJetBilin
/-! ### 1. Coordinate Chart Reduction and Sobolev Pullback Operators -/
section ChartReduction
private def modelToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv
private lemma modelToEuclidean_symm_basisFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (i : Fin (Module.finrank ℝ E)) :
    (modelToEuclidean E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i) =
      Module.finBasis ℝ E i := by
  simpa using (congrArg (modelToEuclidean E).symm
    (show modelToEuclidean E (Module.finBasis ℝ E i) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i by simp [modelToEuclidean])).symm
private lemma map_addHaar_modelToEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
    (Module.finBasis ℝ E).addHaar.map (modelToEuclidean E) = volume := by
  dsimp only; let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).addHaar_eq_volume,
    (Module.finBasis ℝ E).map_addHaar (modelToEuclidean E)]
  congr 1; ext i; simp [modelToEuclidean]

section ChartBasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
private def chartOpen (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) : Set M :=
  (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' ((modelToEuclidean E).symm '' (B : Set _))
private lemma chartOpen_props (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target) :
    IsOpen (chartOpen (I := I) p B) ∧ chartOpen (I := I) p B ⊆ (chartAt H p).source ∧
      extChartAt I p '' chartOpen (I := I) p B = (modelToEuclidean E).symm '' (B : Set _) ∧
      modelToEuclidean E ⁻¹' (B : Set _) = (modelToEuclidean E).symm '' (B : Set _) := by
  have hLB : IsOpen ((modelToEuclidean E).symm '' (B : Set _)) :=
    (modelToEuclidean E).symm.toHomeomorph.isOpenMap _ B.isOpen
  have hU_sub : chartOpen (I := I) p B ⊆ (chartAt H p).source := by
    rw [chartOpen, ← extChartAt_source (I := I)]; exact inter_subset_left
  refine ⟨isOpen_extChartAt_preimage' p hLB, hU_sub, ?_, ?_⟩
  · rw [chartOpen, PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage, inter_eq_right.2]
    rintro _ ⟨ξ, hξ, rfl⟩; exact hB_target ξ hξ
  · ext y; exact ⟨fun hy ↦ ⟨modelToEuclidean E y, hy, (modelToEuclidean E).symm_apply_apply y⟩,
      fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simpa using hξ⟩
private lemma chartOpen_mem_self (p : M) {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hξ₀ : ξ₀ = modelToEuclidean E (extChartAt I p p))
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hmem : ξ₀ ∈ (B : Set _)) :
    p ∈ chartOpen (I := I) p B :=
  ⟨mem_extChartAt_source p, ⟨ξ₀, hmem, by rw [hξ₀, (modelToEuclidean E).symm_apply_apply]⟩⟩
private def chartPullbackFn (p : M) (f : M → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  f ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))
omit [FiniteDimensional ℝ E] in
private def ballChartInv (p : M) (r : ℝ) : E → M := by
  classical exact (ball (extChartAt I p p) r).piecewise (extChartAt I p).symm fun _ ↦ p
omit [FiniteDimensional ℝ E] in
private lemma ballChartInv_of_mem {p : M} {r : ℝ} {z : E} (hz : z ∈ ball (extChartAt I p p) r) :
    ballChartInv (I := I) p r z = (extChartAt I p).symm z := by
  classical exact piecewise_eq_of_mem _ _ _ hz
private lemma chartSymm_contMDiffOn [IsManifold I ∞ M] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun ξ ↦ (extChartAt I p).symm ((modelToEuclidean E).symm ξ)) s :=
  (contMDiffOn_extChartAt_symm p).comp (modelToEuclidean E).symm.contDiff.contMDiff.contMDiffOn hs
private lemma exists_chart_lifted_testFunction [IsManifold I ∞ M] [T2Space M] (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (φ : 𝓓(B, ℝ)) :
    ∃ Φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (Φ : M → ℝ) ∧
      tsupport (Φ : M → ℝ) ⊆ chartOpen (I := I) p B ∧
      ∀ ξ ∈ (B : Set _), Φ ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) = φ ξ := by
  let L := modelToEuclidean E; let φE : E → ℝ := fun y ↦ φ (L y)
  have hφE_cd : ContDiff ℝ ∞ φE := φ.contDiff.comp L.contDiff
  have hφE_supp_eq : tsupport φE = L.symm '' tsupport (φ : EuclideanSpace ℝ _ → ℝ) := by
    rw [tsupport, show Function.support φE =
        L.toHomeomorph ⁻¹' Function.support (φ : EuclideanSpace ℝ _ → ℝ) from rfl,
      ← L.toHomeomorph.preimage_closure]
    exact Set.ext fun y ↦ ⟨fun hy ↦ ⟨L y, hy, L.symm_apply_apply y⟩,
      fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simpa [tsupport] using hξ⟩
  have hφE_comp : HasCompactSupport φE := by
    rw [HasCompactSupport, hφE_supp_eq]; exact φ.hasCompactSupport.isCompact.image L.symm.continuous
  have hφE_sub : tsupport φE ⊆ (extChartAt I p).target := by
    rw [hφE_supp_eq]; rintro _ ⟨ξ, hξ, rfl⟩; exact hB_target ξ (φ.tsupport_subset hξ)
  obtain ⟨Φfun, hΦ_cd, hΦ_comp, hΦ_supp, hΦ_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq hφE_cd hφE_comp hφE_sub
  refine ⟨⟨Φfun, hΦ_cd⟩, hΦ_comp, hΦ_supp.trans ?_,
    fun ξ hξ ↦ by simpa [φE] using hΦ_eq (L.symm ξ) (hB_target ξ hξ)⟩
  rw [hφE_supp_eq]; rintro _ ⟨y, ⟨ξ, hξ, rfl⟩, rfl⟩
  have ht : L.symm ξ ∈ (extChartAt I p).target := hB_target ξ (φ.tsupport_subset hξ)
  refine ⟨(extChartAt I p).map_target ht, ?_⟩
  rw [mem_preimage, (extChartAt I p).right_inv ht]; exact ⟨ξ, φ.tsupport_subset hξ, rfl⟩

end ChartBasic
section ChartMetricCoeff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
private def chartDensity (p : M) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))
private def chartDivCoeff (p : M) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  chartDensity (I := I) p ξ •
    chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))
private lemma chartDensity_contDiffOn
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartDensity (I := I) p) s := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  refine contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chartVolumeDensity (I := I) p).comp (chartSymm_contMDiffOn (I := I) p hs)
      fun ξ hξ ↦ ?_)
  simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
    (extChartAt I p).map_target (hs hξ)

private lemma chartCoeff_smooth_and_elliptic
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hcl : closedBall ξ₀ r ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ chartDivCoeff (I := I) p ξ i j) (closedBall ξ₀ r)) ∧
      ∃ lam Lam : ℝ, UniformlyEllipticOn (ball ξ₀ r) (chartDivCoeff (I := I) p) lam Lam := by
  let L := modelToEuclidean E
  let a := chartDivCoeff (I := I) p
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hmem_base : ∀ ξ ∈ closedBall ξ₀ r,
      (extChartAt I p).symm (L.symm ξ) ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    fun ξ hξ ↦ by simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I p).map_target (hcl hξ)
  have ha_cd (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (closedBall ξ₀ r) :=
    (chartDensity_contDiffOn (I := I) p hcl).mul (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) p i j).comp
        (chartSymm_contMDiffOn (I := I) p hcl) hmem_base))
  refine ⟨ha_cd, ?_⟩
  have ha_cont : ContinuousOn a (closedBall ξ₀ r) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn
  obtain ⟨M_up, hM_up⟩ := ((isCompact_closedBall ξ₀ r).image_of_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuous_abs.comp_continuousOn (ha_cd i j).continuousOn)).bddAbove
  have hM_bound (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hξ : ξ ∈ closedBall ξ₀ r)
      (η ζ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      |η.ofLp ⬝ᵥ (a ξ *ᵥ ζ.ofLp)| ≤ max M_up 1 * ‖η‖ * ‖ζ‖ := by
    have h2 := (matrixBilinearForm (a ξ)).le_opNorm₂ η ζ
    rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((norm_matrixBilinearForm_le_sum_abs (a ξ)).trans ((hM_up ⟨ξ, hξ, rfl⟩).trans
        (le_max_left _ _))) (norm_nonneg η)) (norm_nonneg ζ))
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨1, max M_up 1, uniformlyEllipticOn_iff.mpr ⟨one_pos, le_max_right _ _,
      fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 (hd ▸ i)
    simp [hv0]
  · have hpos_d : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let e0 := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ ⟨0, hpos_d⟩
    let K := closedBall ξ₀ r ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
    let Q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
          fun p' ↦ (a p'.1).toQuadraticForm' p'.2.ofLp
    have hQ_cont : ContinuousOn Q K := by
      have hmat : ContinuousOn (fun p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ matrixBilinearForm (a p'.1)) K :=
        continuous_matrixBilinearForm.comp_continuousOn
          (ha_cont.comp continuousOn_fst fun _ h ↦ h.1)
      exact ((hmat.clm_apply continuousOn_snd).clm_apply continuousOn_snd).congr fun p' _ ↦ by
        simp [Q, matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]
    obtain ⟨⟨ξ_min, v_min⟩, hmin_mem, hmin⟩ := ((isCompact_closedBall ξ₀ r).prod
      (isCompact_sphere 0 1)).exists_isMinOn ⟨(ξ₀, e0), mem_closedBall_self hr.le, by simp [e0]⟩
      hQ_cont
    have hlam_pos : 0 < Q (ξ_min, v_min) := by
      let y_min := (extChartAt I p).symm (L.symm ξ_min)
      have hGinv_pd : (chartInvGramMatrix (I := I) p y_min).PosDef := by
        rw [chartInvGramMatrix_def]
        exact (posDef_chartGramMatrix p (hmem_base ξ_min hmin_mem.1)).inv
      have hv_ne' : v_min.ofLp ≠ 0 := fun h0 ↦ by
        have := hmin_mem.2; simp [WithLp.ofLp_injective 2 h0] at this
      have hquad : 0 < v_min.ofLp ⬝ᵥ (chartInvGramMatrix (I := I) p y_min *ᵥ v_min.ofLp) := by
        simpa [star_trivial] using hGinv_pd.dotProduct_mulVec_pos hv_ne'
      have hQeq : Q (ξ_min, v_min) = chartDensity (I := I) p ξ_min *
          (v_min.ofLp ⬝ᵥ (chartInvGramMatrix (I := I) p y_min *ᵥ v_min.ofLp)) := by
        simp only [Q, a, chartDivCoeff, chartDensity, Matrix.toQuadraticForm'_apply,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl
      exact hQeq ▸ mul_pos (chartVolumeDensity_pos p (hmem_base ξ_min hmin_mem.1)) hquad
    refine ⟨min (Q (ξ_min, v_min)) 1, max M_up 1, uniformlyEllipticOn_iff.mpr
      ⟨lt_min hlam_pos one_pos, (min_le_right _ _).trans (le_max_right _ _),
        fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle_min : min (Q (ξ_min, v_min)) 1 ≤ Q (ξ, ‖v‖⁻¹ • v) :=
        (min_le_left _ _).trans (hmin ⟨ball_subset_closedBall hξ, by simp [norm_smul, hvn.ne']⟩)
      have hscale : Q (ξ, ‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v.ofLp := by
        simp only [Q, Matrix.toQuadraticForm'_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp [hvn.ne']
      rw [hscale] at hle_min
      have hmul := mul_le_mul_of_nonneg_right hle_min (sq_nonneg ‖v‖)
      have hcancel : (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v.ofLp * ‖v‖ ^ 2 =
          (a ξ).toQuadraticForm' v.ofLp := by field_simp [hvn.ne']
      linarith
private lemma inner_mgradient_inChart [I.Boundaryless] (p : M) {y : M}
    (hy : y ∈ (extChartAt I p).source) (u v : C^∞⟮I, M; ℝ⟯) :
    let ξ := modelToEuclidean E (extChartAt I p y)
    inner ℝ (mgradient I u y) (mgradient I v y) =
      (∇ (chartPullbackFn (I := I) p v) ξ).ofLp ⬝ᵥ
        ((chartInvGramMatrix (I := I) p y) *ᵥ (∇ (chartPullbackFn (I := I) p u) ξ).ofLp) := by
  intro ξ
  let L := modelToEuclidean E
  have hy_src : y ∈ (chartAt H p).source := by rwa [← extChartAt_source (I := I)]
  have hsymm_G : (chartInvGramMatrix (I := I) p y)ᵀ = chartInvGramMatrix (I := I) p y := by
    have hG : (chartGramMatrix (I := I) p y)ᵀ = chartGramMatrix (I := I) p y := by
      ext i j; simp only [Matrix.transpose_apply, chartGramMatrix_apply]; exact real_inner_comm _ _
    rw [chartInvGramMatrix_def, Matrix.transpose_nonsing_inv, hG]
  have hcoord (w : C^∞⟮I, M; ℝ⟯) (j : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartLocalFrame (I := I) p j y) (mgradient I w y) =
        ∇ (chartPullbackFn (I := I) p w) ξ j := by
    rw [inner_mgradient_right, Riemannian.Tensor.chartLocalFrame_def,
      Module.Basis.mvfderiv_localFrame_trivializationAt_eq_fderivWithin (Module.finBasis ℝ E)
        p hy_src (w : M → ℝ) j,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    have hwc : DifferentiableAt ℝ (w ∘ (extChartAt I p).symm) (extChartAt I p y) :=
      ((contMDiffOn_iff_contDiffOn.1 ((w.contMDiff.of_le (by simp)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm p))).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hy))).differentiableAt
        one_ne_zero
    have hξeq : L.symm ξ = extChartAt I p y := L.symm_apply_apply _
    have hcomp := ((hξeq ▸ hwc.hasFDerivAt).comp ξ L.symm.hasFDerivAt).fderiv
    have hgrad : ∇ (chartPullbackFn (I := I) p w) ξ j = fderiv ℝ (chartPullbackFn (I := I) p w) ξ
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j) := by
      have h1 : ⟪∇ (chartPullbackFn (I := I) p w) ξ,
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j⟫_ℝ =
          ∇ (chartPullbackFn (I := I) p w) ξ j := by
        rw [real_inner_comm, EuclideanSpace.basisFun_inner]
      rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad, show chartPullbackFn (I := I) p w = (w ∘ (extChartAt I p).symm) ∘ L.symm from rfl,
      hcomp, ContinuousLinearMap.comp_apply, hξeq]
    exact congrArg _ (modelToEuclidean_symm_basisFun (E := E) j).symm
  conv_lhs => rw [← (sum_inner_chartDualFrame_smul (I := I) p hy_src (mgradient I u y)).2]
  rw [sum_inner]
  simp only [real_inner_smul_left, hcoord u, chartDualFrame_apply, sum_inner,
    real_inner_smul_left, hcoord v, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show chartInvGramMatrix (I := I) p y j k = chartInvGramMatrix (I := I) p y k j from by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm_G k) j]; ring
end ChartMetricCoeff
section ChartMeasureAndOperator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
private lemma setIntegral_chartOpen_eq (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (g : M → ℝ) :
    ∫ x in chartOpen (I := I) p B, g x ∂riemannianVolume I M =
      ∫ ξ in B, chartDensity (I := I) p ξ * chartPullbackFn (I := I) p g ξ := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ := chartOpen_props (I := I) p B hB_target
  rw [setIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet g, hU_img, ← hL_preimg]
  have hmeasL : MeasurableEmbedding (modelToEuclidean E) :=
    (modelToEuclidean E).toHomeomorph.measurableEmbedding
  have hchg := hmeasL.setIntegral_map (μ := (Module.finBasis ℝ E).addHaar)
    (fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p g ξ) (B : Set _)
  rw [map_addHaar_modelToEuclidean (E := E)] at hchg; rw [hchg]
  exact setIntegral_congr_fun (B.isOpen.measurableSet.preimage hmeasL.measurable)
    fun y _ ↦ by simp [chartDensity, chartPullbackFn, smul_eq_mul]
private lemma transport_local_ae_eq {Ω : Opens M} (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : DomainH10 I Ω →L[ℝ] W1p volume B 2) (w : DomainH10 I Ω)
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (DomainH10.toLp w))
    (gp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (hgp_cd : ContDiffOn ℝ ∞ gp B)
    (hgp_ae : (W1p.value (TB w) : _ → ℝ) =ᵐ[volume.restrict (B : Set _)] gp) :
    ∃ up : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ up (chartOpen (I := I) p B) ∧
      DomainH10.toLp w =ᵐ[(riemannianVolume I M).restrict (chartOpen (I := I) p B)] up := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  let L := modelToEuclidean E; let U : Set M := chartOpen (I := I) p B
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ := chartOpen_props (I := I) p B hB_target
  let up : M → ℝ := fun x ↦ gp (L (extChartAt I p x))
  have hup_cd : ContMDiffOn I 𝓘(ℝ) ∞ up U :=
    hgp_cd.contMDiffOn.comp
      (L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (I := I) (x := p)).mono
        hU_src))
      fun x hx ↦ by
        obtain ⟨ξ, hξ, hEq⟩ := hx.2
        change L (extChartAt I p x) ∈ (B : Set _); rw [← hEq, L.apply_symm_apply]; exact hξ
  refine ⟨up, hup_cd, ?_⟩
  have hae_B : ∀ᵐ ξ ∂volume.restrict (B : Set _),
      |DomainH10.toLp w ((extChartAt I p).symm (L.symm ξ)) - gp ξ| = 0 := by
    filter_upwards [hTB_val, hgp_ae] with ξ h1 h2
    change |chartPullbackFn (I := I) p (DomainH10.toLp w) ξ - gp ξ| = 0
    rw [← h1, h2, sub_self, abs_zero]
  let err : M → ℝ := fun x ↦ |DomainH10.toLp w x - up x|
  have hlint_zero : ∫⁻ x in U, ENNReal.ofReal (err x) ∂riemannianVolume I M = 0 := by
    rw [setLIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet, hU_img, ← hL_preimg]
    have hmeasL : MeasurableEmbedding (L : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      L.toHomeomorph.measurableEmbedding
    have hchg : ∫⁻ ξ in (B : Set _), ENNReal.ofReal (chartDensity (I := I) p ξ) *
          ENNReal.ofReal (err ((extChartAt I p).symm (L.symm ξ))) ∂volume =
        ∫⁻ y in L ⁻¹' (B : Set _), ENNReal.ofReal (chartDensity (I := I) p (L y)) *
          ENNReal.ofReal (err ((extChartAt I p).symm (L.symm (L y))))
          ∂(Module.finBasis ℝ E).addHaar := by
      rw [← map_addHaar_modelToEuclidean (E := E),
        Measure.restrict_map hmeasL.measurable B.isOpen.measurableSet, hmeasL.lintegral_map]
    rw [setLIntegral_congr_fun (B.isOpen.measurableSet.preimage hmeasL.measurable)
        (f := fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) *
          ENNReal.ofReal (err ((extChartAt I p).symm y)))
        (g := fun y ↦ ENNReal.ofReal (chartDensity (I := I) p (L y)) *
          ENNReal.ofReal (err ((extChartAt I p).symm (L.symm (L y)))))
        fun y _ ↦ by simp [chartDensity, L], ← hchg,
      lintegral_congr_ae (f := fun ξ ↦ ENNReal.ofReal (chartDensity (I := I) p ξ) *
        ENNReal.ofReal (err ((extChartAt I p).symm (L.symm ξ)))) (g := fun _ ↦ 0) (by
        filter_upwards [hae_B, ae_restrict_mem B.isOpen.measurableSet] with ξ hξ hξB
        have hup_eq : up ((extChartAt I p).symm (L.symm ξ)) = gp ξ := by
          dsimp only [up]; rw [(extChartAt I p).right_inv (hB_target ξ hξB), L.apply_symm_apply]
        change ENNReal.ofReal (chartDensity (I := I) p ξ) *
          ENNReal.ofReal |DomainH10.toLp w ((extChartAt I p).symm (L.symm ξ)) -
            up ((extChartAt I p).symm (L.symm ξ))| = 0
        rw [hup_eq, hξ, ENNReal.ofReal_zero, mul_zero]), lintegral_zero]
  have haemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (err x))
      ((riemannianVolume I M).restrict U) :=
    (((Lp.aestronglyMeasurable (DomainH10.toLp w)).aemeasurable.restrict.sub
      (hup_cd.continuousOn.aemeasurable hU_open.measurableSet)).norm).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' haemeas).mp hlint_zero] with x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hx))

private lemma exists_compL_on_chart {p : M} {r m : ℝ}
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ ball (extChartAt I p p) r)
    (hr : ball (extChartAt I p p) r ⊆ (extChartAt I p).target) (hm : 0 < m)
    (hρ : ∀ y ∈ ball (extChartAt I p p) r,
      m ≤ chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) :
    ∃ P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set _)),
      ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ}, g =ᵐ[riemannianVolume I M] G →
        P g =ᵐ[volume.restrict (B : Set _)] chartPullbackFn (I := I) p G := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  let L := modelToEuclidean E
  have hmeas_inv : Measurable (ballChartInv (I := I) p r) := by
    classical
    exact ContinuousOn.measurable_piecewise ((continuousOn_extChartAt_symm p).mono hr)
      continuousOn_const measurableSet_ball
  have hmap_E : ((Module.finBasis ℝ E).addHaar.restrict (ball (extChartAt I p p) r)).map
      (ballChartInv (I := I) p r) ≤ ENNReal.ofReal m⁻¹ • riemannianVolume I M := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply hmeas_inv hs, smul_apply, smul_eq_mul,
      ← lintegral_indicator_one hs, ← lintegral_indicator_one (hmeas_inv hs)]
    calc ∫⁻ z, (ballChartInv (I := I) p r ⁻¹' s).indicator 1 z
          ∂(Module.finBasis ℝ E).addHaar.restrict (ball (extChartAt I p p) r)
        = ∫⁻ z in ball (extChartAt I p p) r, s.indicator 1 ((extChartAt I p).symm z)
            ∂(Module.finBasis ℝ E).addHaar :=
          setLIntegral_congr_fun measurableSet_ball fun z hz ↦ by
            rw [← ballChartInv_of_mem hz, ← indicator_comp_right, Pi.one_comp]
      _ ≤ ENNReal.ofReal m⁻¹ * ∫⁻ x, s.indicator 1 x ∂riemannianVolume I M :=
          setLIntegral_comp_extChartAt_symm_le_mul_lintegral p isOpen_ball hr hm hρ _
  have _ : ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).map
      L.symm).IsAddHaarMeasure := L.symm.isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (volume : Measure _).map L.symm =
      c • (Module.finBasis ℝ E).addHaar := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hres : ((volume : Measure _).restrict (B : Set _)).map L.symm ≤
      ((volume : Measure _).map L.symm).restrict (ball (extChartAt I p p) r) :=
    (Measure.map_mono (Measure.restrict_mono
      (show (B : Set _) ⊆ L.symm ⁻¹' ball (extChartAt I p p) r from hB) le_rfl)
      L.symm.continuous.measurable).trans_eq
      (L.symm.toHomeomorph.toMeasurableEquiv.restrict_map volume _).symm
  have hf : Measurable (ballChartInv (I := I) p r ∘ L.symm) :=
    hmeas_inv.comp L.symm.continuous.measurable
  have hmap : ((volume : Measure _).restrict (B : Set _)).map
      (ballChartInv (I := I) p r ∘ L.symm) ≤
      ((c : ℝ≥0∞) * ENNReal.ofReal m⁻¹) • riemannianVolume I M := by
    rw [← Measure.map_map hmeas_inv L.symm.continuous.measurable]
    refine (Measure.map_mono hres hmeas_inv).trans ?_
    rw [hc, Measure.restrict_smul, Measure.map_smul, ENNReal.smul_def, mul_smul]
    exacts [smul_le_smul_left _ hmap_E, hmeas_inv.aemeasurable]
  have hK : (c : ℝ≥0∞) * ENNReal.ofReal m⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine ⟨Lp.compOfMapLeSmul ℝ hf.aemeasurable hK hmap, fun {g G} hg ↦ ?_⟩
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hf.aemeasurable hK hmap g,
    (QuasiMeasurePreserving.of_map_le_smul hf.aemeasurable hmap).ae_eq_comp hg,
    ae_restrict_mem B.isOpen.measurableSet] with y h1 h2 hy
  simp only [Function.comp_apply] at h1 h2; rw [h1, h2, ballChartInv_of_mem (hB y hy)]; rfl
omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma norm_gradient_pullback_le {p : M} {r C₁ : ℝ}
    (hcmp : ∀ y ∈ ball (extChartAt I p p) r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) y‖ ≤ C₁ * ‖mgradient I f ((extChartAt I p).symm y)‖)
    (u : M → ℝ) {ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hξ : (modelToEuclidean E).symm ξ ∈ ball (extChartAt I p p) r) :
    ‖∇ (chartPullbackFn (I := I) p u) ξ‖ ≤
      ‖((modelToEuclidean E).symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ * C₁ *
        ‖mgradient I u ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))‖ := by
  let L := modelToEuclidean E
  let Lsymm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E := L.symm.toContinuousLinearMap
  have h : chartPullbackFn (I := I) p u = (u ∘ (extChartAt I p).symm) ∘ L.symm := rfl
  rw [gradient, LinearIsometryEquiv.norm_map, h, L.symm.comp_right_fderiv]
  calc ‖(fderiv ℝ (u ∘ (extChartAt I p).symm) (L.symm ξ)).comp Lsymm‖
      ≤ ‖fderiv ℝ (u ∘ (extChartAt I p).symm) (L.symm ξ)‖ * ‖Lsymm‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C₁ * ‖mgradient I u ((extChartAt I p).symm (L.symm ξ))‖ * ‖Lsymm‖ := by
        gcongr; exact hcmp _ hξ u
    _ = _ := by ring
private lemma norm_mgradient_test_le_ofTest {Ω : Opens M}
    (u : DomainTestFn I Ω) :
    ∃ N : Lp ℝ 2 (riemannianVolume I M),
      (N : M → ℝ) =ᵐ[riemannianVolume I M] (fun x ↦ ‖mgradient I (u : M → ℝ) x‖) ∧
      ‖N‖ ≤ ‖DomainH10.ofTest u‖ := by
  have hgrad_mem : MemLp (fun x ↦ ‖mgradient I (u : M → ℝ) x‖) 2 (riemannianVolume I M) := by
    refine (continuous_norm_mgradient (u.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
      (u.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)))
    by_contra hnot; exact hx (by simp [mgradient_eq_zero_of_notMem_tsupport_domain hnot])
  let N := hgrad_mem.toLp (fun x ↦ ‖mgradient I (u : M → ℝ) x‖)
  have hN_sq : ‖N‖ ^ 2 =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (u : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_toLp]; refine integral_congr_ae ?_
    filter_upwards [hgrad_mem.coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, real_inner_self_eq_norm_mul_norm]
  refine ⟨N, hgrad_mem.coeFn_toLp, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hN_sq, DomainH10.norm_ofTest_sq]
  exact le_add_of_nonneg_left (integral_nonneg fun x ↦ mul_self_nonneg (u x))
private lemma exists_test_chart_linearMap [I.Boundaryless] (Ω : Opens M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK_cpt : IsCompact K)
    (hBK : (B : Set _) ⊆ K) {r₀ C₁ : ℝ} (hC₁ : 0 < C₁)
    (hrt₀ : ball (extChartAt I p p) r₀ ⊆ (extChartAt I p).target)
    (hK_ball : ∀ ξ ∈ K, (modelToEuclidean E).symm ξ ∈ ball (extChartAt I p p) r₀)
    (hcmp : ∀ y ∈ ball (extChartAt I p p) r₀, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) y‖ ≤ C₁ * ‖mgradient I f ((extChartAt I p).symm y)‖)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ ball (extChartAt I p p) r₀,
      m ≤ chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) :
    ∃ (P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set _)))
      (T₀ : DomainTestFn I Ω → W1p volume B 2) (A : ℝ),
      (∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ}, g =ᵐ[riemannianVolume I M] G →
        P g =ᵐ[volume.restrict (B : Set _)] chartPullbackFn (I := I) p G) ∧
      (∀ u : DomainTestFn I Ω, ‖T₀ u‖ ≤ A * ‖DomainH10.ofTest u‖) ∧
      (∀ u : DomainTestFn I Ω, W1p.value (T₀ u) = P (DomainH10.toLp (DomainH10.ofTest u))) ∧
      ∀ u : DomainTestFn I Ω,
        W1p.value (T₀ u) =ᵐ[volume.restrict (B : Set _)] chartPullbackFn (I := I) p u ∧
        W1p.gradient (T₀ u) =ᵐ[volume.restrict (B : Set _)] ∇ (chartPullbackFn (I := I) p u) := by
  let L := modelToEuclidean E
  let Lsymm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E := L.symm.toContinuousLinearMap
  obtain ⟨P, hP⟩ := exists_compL_on_chart B (fun ξ hξ ↦ hK_ball ξ (hBK hξ)) hrt₀ hm hρ
  have hT₀_ex (u : DomainTestFn I Ω) : ∃ U : W1p volume B 2,
      W1p.value U =ᵐ[volume.restrict (B : Set _)] chartPullbackFn (I := I) p u ∧
      W1p.gradient U =ᵐ[volume.restrict (B : Set _)] ∇ (chartPullbackFn (I := I) p u) := by
    have hu : ContDiffOn ℝ 1 (chartPullbackFn (I := I) p u)
        (L.symm ⁻¹' (extChartAt I p).target) :=
      (((u.contMDiff.of_le (by simp)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm p)).contDiffOn).comp L.symm.contDiff.contDiffOn
        (mapsTo_preimage _ _)
    exact W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      ((isOpen_extChartAt_target p).preimage L.symm.continuous) hu hK_cpt hBK
      fun ξ hξ ↦ hrt₀ (hK_ball ξ hξ)
  choose T₀ hT₀v hT₀g using hT₀_ex
  have hval (u : DomainTestFn I Ω) : W1p.value (T₀ u) = P (DomainH10.toLp (DomainH10.ofTest u)) :=
    Lp.ext ((hT₀v u).trans (hP (DomainH10.toLp_ofTest_ae_eq u)).symm)
  let c := ‖Lsymm‖ * C₁; let A := ‖P‖ * (1 + c)
  have hbound (u : DomainTestFn I Ω) : ‖T₀ u‖ ≤ A * ‖DomainH10.ofTest u‖ := by
    have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) hC₁.le
    obtain ⟨N, hN_coe, hN_le⟩ := norm_mgradient_test_le_ofTest (I := I) u
    have hN_ae : ⇑(c • N) =ᵐ[riemannianVolume I M] fun x ↦ c * ‖mgradient I (u : M → ℝ) x‖ := by
      filter_upwards [Lp.coeFn_smul c N, hN_coe] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    have hgrad_le : ‖W1p.gradient (T₀ u)‖ ≤ ‖P (c • N)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hT₀g u, hP hN_ae, ae_restrict_mem B.isOpen.measurableSet] with ξ h1 h2 hξ
      rw [h1, h2]; dsimp only [chartPullbackFn]
      rw [Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))]
      exact norm_gradient_pullback_le hcmp u (hK_ball ξ (hBK hξ))
    have hv_le : ‖W1p.value (T₀ u)‖ ≤ ‖P‖ * ‖DomainH10.ofTest u‖ := by
      rw [hval u]; exact (P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (DomainH10.norm_toLp_le _) (norm_nonneg P))
    have hg_le : ‖W1p.gradient (T₀ u)‖ ≤ ‖P‖ * (c * ‖DomainH10.ofTest u‖) := by
      refine hgrad_le.trans ((P.le_opNorm _).trans ?_)
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_le hc) (norm_nonneg P)
    linarith [W1p.norm_le_norm_value_add_norm_gradient (T₀ u),
      show ‖P‖ * ‖DomainH10.ofTest u‖ + ‖P‖ * (c * ‖DomainH10.ofTest u‖) =
        A * ‖DomainH10.ofTest u‖ by ring]
  exact ⟨P, T₀, A, fun hg ↦ hP hg, hbound, hval, fun u ↦ ⟨hT₀v u, hT₀g u⟩⟩
private lemma exists_domainH10_on_chart (Ω : Opens M) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set _)))
    (T₀ : DomainTestFn I Ω → W1p volume B 2) (A : ℝ)
    (hP : ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ}, g =ᵐ[riemannianVolume I M] G →
      P g =ᵐ[volume.restrict (B : Set _)] chartPullbackFn (I := I) p G)
    (hbound : ∀ u : DomainTestFn I Ω, ‖T₀ u‖ ≤ A * ‖DomainH10.ofTest u‖)
    (hval : ∀ u : DomainTestFn I Ω, W1p.value (T₀ u) = P (DomainH10.toLp (DomainH10.ofTest u)))
    (hT₀_ae : ∀ u : DomainTestFn I Ω,
      W1p.value (T₀ u) =ᵐ[volume.restrict (B : Set _)] chartPullbackFn (I := I) p u ∧
      W1p.gradient (T₀ u) =ᵐ[volume.restrict (B : Set _)] ∇ (chartPullbackFn (I := I) p u)) :
    ∃ TB : DomainH10 I Ω →L[ℝ] W1p volume B 2,
      (∀ u : DomainTestFn I Ω,
        W1p.value (TB (DomainH10.ofTest u)) =ᵐ[volume.restrict (B : Set _)]
          chartPullbackFn (I := I) p u ∧
        W1p.gradient (TB (DomainH10.ofTest u)) =ᵐ[volume.restrict (B : Set _)]
          ∇ (chartPullbackFn (I := I) p u)) ∧
      ∀ w : DomainH10 I Ω, W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
        chartPullbackFn (I := I) p (DomainH10.toLp w) := by
  let T₀ₗ : DomainTestFn I Ω →ₗ[ℝ] W1p volume B 2 :=
    { toFun := T₀
      map_add' v w := W1p.ext_value <|
        (hval (v + w)).trans <|
          ((congrArg P (congrArg DomainH10.toLp (map_add DomainH10.ofTest v w))).trans
            ((congrArg P (map_add DomainH10.toLp _ _)).trans (map_add P _ _))).trans <|
          (congrArg₂ (· + ·) (hval v).symm (hval w).symm).trans
            (map_add W1p.value (T₀ v) (T₀ w)).symm
      map_smul' a v := W1p.ext_value <|
        (hval (a • v)).trans <|
          ((congrArg P (congrArg DomainH10.toLp (map_smul DomainH10.ofTest a v))).trans
            ((congrArg P (map_smul DomainH10.toLp a _)).trans (map_smul P a _))).trans <|
          (congrArg (a • ·) (hval v).symm).trans
            (map_smul W1p.value a (T₀ v)).symm }
  let T := DomainH10.liftOfTestCLM T₀ₗ A hbound
  have hTu (u : DomainTestFn I Ω) : T (DomainH10.ofTest u) = T₀ u :=
    DomainH10.liftOfTestCLM_ofTest T₀ₗ A hbound u
  have hTP : W1p.value.comp T = P.comp DomainH10.toLp := by
    ext1 w; refine DomainH10.induction_on w
      (isClosed_eq (W1p.value.comp T).continuous (P.comp DomainH10.toLp).continuous) fun u ↦ ?_
    exact (congrArg W1p.value (hTu u)).trans (hval u)
  refine ⟨T, fun u ↦ ⟨hTu u ▸ (hT₀_ae u).1, hTu u ▸ (hT₀_ae u).2⟩, fun w ↦ ?_⟩
  have h : W1p.value (T w) = P (DomainH10.toLp w) := congr($hTP w)
  exact (Filter.EventuallyEq.of_eq (congrArg (⇑) h)).trans (hP (EventuallyEq.refl _ _))
omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_chart_ball_in_domain {Ω : Opens M} {p : M}
    (hp : p ∈ (Ω : Set M)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hrt₀ : ball (extChartAt I p p) r₀ ⊆ (extChartAt I p).target) :
    ∃ (r : ℝ) (_ : 0 < r),
      closedBall (modelToEuclidean E (extChartAt I p p)) r ⊆
        (modelToEuclidean E).symm ⁻¹' ball (extChartAt I p p) r₀ ∧
      closedBall (modelToEuclidean E (extChartAt I p p)) r ⊆
        (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target ∧
      (∀ ξ ∈ closedBall (modelToEuclidean E (extChartAt I p p)) r,
        (extChartAt I p).symm ((modelToEuclidean E).symm ξ) ∈ (Ω : Set M)) := by
  let L := modelToEuclidean E; let ξ₀ := L (extChartAt I p p)
  have hpre_r₀ : L.symm ⁻¹' ball (extChartAt I p p) r₀ ∈ 𝓝 ξ₀ :=
    (isOpen_ball.preimage L.symm.continuous).mem_nhds
      (by dsimp only [ξ₀]; rw [mem_preimage, L.symm_apply_apply]; exact mem_ball_self hr₀)
  have hcont_at : ContinuousAt (fun ξ ↦ (extChartAt I p).symm (L.symm ξ)) ξ₀ := by
    have hsymm : ContinuousAt (extChartAt I p).symm (L.symm ξ₀) := by
      rw [L.symm_apply_apply]; exact continuousAt_extChartAt_symm p
    exact hsymm.comp L.symm.continuous.continuousAt
  have hpre_Ω : (fun ξ ↦ (extChartAt I p).symm (L.symm ξ)) ⁻¹' (Ω : Set M) ∈ 𝓝 ξ₀ := by
    refine hcont_at.preimage_mem_nhds (Ω.isOpen.mem_nhds ?_)
    dsimp only [ξ₀]; rw [L.symm_apply_apply, extChartAt_to_inv]; exact hp
  obtain ⟨r, hr, hcl_sub⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hpre_r₀ hpre_Ω)
  exact ⟨r, hr, fun ξ hξ ↦ (hcl_sub hξ).1, fun ξ hξ ↦ hrt₀ (hcl_sub hξ).1,
    fun ξ hξ ↦ (hcl_sub hξ).2⟩
private lemma chart_dirichletForm_eq [I.Boundaryless] {Ω : Opens M} (w : DomainH10 I Ω) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : DomainH10 I Ω →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u0 : DomainTestFn I Ω,
      W1p.gradient (TB (DomainH10.ofTest u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (chartPullbackFn (I := I) p u0))
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (Φ : DomainTestFn I Ω)
    (hΦ_supp_U : tsupport (Φ : M → ℝ) ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    DomainH10.dirichletForm w (DomainH10.ofTest Φ) =
      energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  have hclosed : IsClosed {w' : DomainH10 I Ω |
      DomainH10.dirichletForm w' (DomainH10.ofTest Φ) =
        energyFormH1L ha_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)} :=
    isClosed_eq ((DomainH10.dirichletForm.flip (DomainH10.ofTest Φ)).continuous)
      (((energyFormH1L ha_memLp).flip (W1p.ofTestFunctionₗ volume B 2 φ)).comp TB).continuous
  have hmain : DomainH10.dirichletForm w (DomainH10.ofTest Φ) =
      energyFormH1L ha_memLp (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
    refine DomainH10.induction_on w hclosed fun u0 ↦ ?_
    have hset : ∫ x in chartOpen (I := I) p B,
          ⟪mgradient I (u0 : M → ℝ) x, mgradient I (Φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M =
        ∫ x, ⟪mgradient I (u0 : M → ℝ) x, mgradient I (Φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [mgradient_eq_zero_of_notMem_tsupport_domain fun h ↦ hx (hΦ_supp_U h), inner_zero_right]
    rw [energyFormH1L_apply, DomainH10.dirichletForm_ofTest, ← hset,
      setIntegral_chartOpen_eq (I := I) p B hB_target, energyFormH1_def]
    have hφ_grad : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict (B : Set _)]
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :=
      W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := B) (p := 2) φ ▸
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ
    have hgrad_Φ : ∀ ξ ∈ (B : Set _), ∇ (chartPullbackFn (I := I) p Φ) ξ =
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ := fun ξ hξ ↦ by
      have hev : chartPullbackFn (I := I) p Φ =ᶠ[𝓝 ξ] (φ : EuclideanSpace ℝ _ → ℝ) :=
        Filter.eventually_of_mem (B.isOpen.mem_nhds hξ) fun ξ' hξ' ↦ hΦ_on_B ξ' hξ'
      rw [gradient, gradient, hev.fderiv_eq]
    refine integral_congr_ae ?_
    filter_upwards [hTB_grad u0, hφ_grad, ae_restrict_mem B.isOpen.measurableSet] with ξ hgu hgφ hξB
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply,
      massForm_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply, hgu, hgφ]
    have ht : (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target := hB_target ξ hξB
    have hinner := inner_mgradient_inChart (I := I) p ((extChartAt I p).map_target ht)
      u0.toSmoothMap Φ.toSmoothMap
    dsimp only at hinner
    rw [DomainTestFn.coe_toSmoothMap u0, DomainTestFn.coe_toSmoothMap Φ,
      (extChartAt I p).right_inv ht, (modelToEuclidean E).apply_symm_apply] at hinner
    have hlhs : chartDensity (I := I) p ξ *
          chartPullbackFn (I := I) p (fun x ↦ ⟪mgradient I (u0 : M → ℝ) x,
            mgradient I (Φ : M → ℝ) x⟫_ℝ) ξ =
        chartDensity (I := I) p ξ * ((∇ (φ : EuclideanSpace ℝ _ → ℝ) ξ).ofLp ⬝ᵥ
          (chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) *ᵥ
            (∇ (chartPullbackFn (I := I) p u0) ξ).ofLp)) := by
      change chartDensity (I := I) p ξ *
        ⟪mgradient I (u0 : M → ℝ) _, mgradient I (Φ : M → ℝ) _⟫_ℝ = _
      rw [hinner, hgrad_Φ ξ hξB]
    rw [hlhs]; dsimp only [chartDivCoeff]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rwa [energyFormH1L_apply] at hmain
private lemma chart_massForm_eq {Ω : Opens M} (w : DomainH10 I Ω) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : DomainH10 I Ω →L[ℝ] W1p volume B 2)
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (DomainH10.toLp w))
    (κ : ℝ) (φ : 𝓓(B, ℝ)) (Φ : DomainTestFn I Ω)
    (hΦ_supp_U : tsupport (Φ : M → ℝ) ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ) :
    κ * DomainH10.massForm w (DomainH10.ofTest Φ) =
      energyFormH1 0 0 (fun ξ ↦ κ * chartDensity (I := I) p ξ) (TB w)
        (W1p.ofTestFunctionₗ volume B 2 φ) := by
  have hm : DomainH10.massForm w (DomainH10.ofTest Φ) =
      ∫ x, DomainH10.toLp w x * Φ x ∂riemannianVolume I M := by
    rw [DomainH10.massForm_apply, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [DomainH10.toLp_ofTest_ae_eq Φ] with x hΦx
    rw [RCLike.inner_apply, conj_trivial, hΦx, mul_comm]
  have hset : ∫ x in chartOpen (I := I) p B, κ * (DomainH10.toLp w x * Φ x) ∂riemannianVolume I M =
      ∫ x, κ * (DomainH10.toLp w x * Φ x) ∂riemannianVolume I M :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦ_supp_U h), mul_zero, mul_zero]
  rw [hm, ← integral_const_mul, ← hset,
    setIntegral_chartOpen_eq (I := I) p B hB_target, energyFormH1_def]
  refine integral_congr_ae ?_
  filter_upwards [hTB_val, W1p.value_ofTestFunctionₗ_ae (p := 2) φ,
    ae_restrict_mem B.isOpen.measurableSet] with ξ hval hφv hξB
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply, Pi.zero_apply,
    Matrix.zero_mulVec, dotProduct_zero, driftForm_apply, inner_zero_left, zero_mul, massForm_apply,
    zero_add, hφv]
  change chartDensity (I := I) p ξ * (κ *
    (chartPullbackFn (I := I) p (DomainH10.toLp w) ξ * chartPullbackFn (I := I) p Φ ξ)) =
      κ * chartDensity (I := I) p ξ * W1p.value (TB w) ξ * φ ξ
  rw [hΦ_on_B ξ hξB, hval]; ring
end ChartMeasureAndOperator
private lemma energyFormH1_add_mass {d : ℕ} {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)))
    (hc : MemLp (fun ξ ↦ energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) 0 (c ξ)) ⊤
      (volume.restrict (B : Set _)))
    (u v : W1p volume B 2) :
    energyFormH1 a 0 c u v = energyFormH1 a 0 0 u v + energyFormH1 0 0 c u v := by
  have h1 := integrable_energyIntegrand_jetField ha u v
  have h2 := integrable_energyIntegrand_jetField hc u v
  rw [energyFormH1_def, energyFormH1_def, energyFormH1_def]
  simp_rw [Pi.zero_apply]; rw [← integral_add h1 h2]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply,
    Matrix.zero_mulVec, dotProduct_zero, driftForm_apply, inner_zero_left, zero_mul, massForm_apply]
  ring
private lemma energyFormH1_eq_integral_w1p0_of_testFunction {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c f : EuclideanSpace ℝ (Fin d) → ℝ} (u : W1p volume B 2)
    (habc : MemLp (fun ξ ↦ energyIntegrand (a ξ) (b ξ) (c ξ)) ⊤ (volume.restrict (B : Set _)))
    (hf : MemLp f 2 (volume.restrict (B : Set _)))
    (hφ : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a b c u (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ ξ in B, f ξ * φ ξ)
    (v : W1p0 volume B 2) :
    energyFormH1 a b c u (v : W1p volume B 2) =
      ∫ ξ in B, f ξ * W1p.value (v : W1p volume B 2) ξ := by
  let f_lp := hf.toLp f
  have hclosed : IsClosed {v : W1p volume B 2 | energyFormH1L habc u v = ⟪f_lp, W1p.value v⟫_ℝ} :=
    isClosed_eq (energyFormH1L habc u).continuous ((innerSL ℝ f_lp).comp W1p.value).continuous
  have hmem := w1p0Submodule_subset_of_isClosed hclosed fun φ ↦ by
    rw [Set.mem_ofPred_eq, energyFormH1L_apply, hφ φ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with ξ h1 h2
    have h1' : f_lp ξ = f ξ := h1; rw [RCLike.inner_apply, conj_trivial, h1', h2, mul_comm]
  have hv : energyFormH1L habc u (v : W1p volume B 2) =
      ⟪f_lp, W1p.value (v : W1p volume B 2)⟫_ℝ := @hmem (v : W1p volume B 2) v.property
  rw [← energyFormH1L_apply habc, hv, L2.inner_def]
  refine integral_congr_ae <| Filter.Eventually.mono hf.coeFn_toLp fun ξ (h1 : f_lp ξ = f ξ) ↦
    by dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, mul_comm]
end ChartReduction
/-! ### 2. Interior Resolvent Smoothness and Local Subharmonic Estimates -/
section InteriorSmoothnessAndSubharmonic
private lemma exists_local_smooth_resolvent_rep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} {h : ℝ} (hh : 0 < h) {f : M → ℝ} (hf_cd : ContMDiffOn I 𝓘(ℝ) ∞ f Ω)
    (W : DomainH10 I Ω)
    (hW : ∀ v : DomainTestFn I Ω,
      DomainH10.resolventForm h W (DomainH10.ofTest v) =
        ∫ x, f x * v x ∂riemannianVolume I M)
    (p : Ω) :
    ∃ U : Set M, IsOpen U ∧ (p : M) ∈ U ∧ U ⊆ (Ω : Set M) ∧
      ∃ up : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ up U ∧
        DomainH10.toLp W =ᵐ[(riemannianVolume I M).restrict U] up := by
  rcases p with ⟨p, hp⟩
  let L := modelToEuclidean E; let ξ₀ := L (extChartAt I p p)
  obtain ⟨C₁, hC₁, r₀, hr₀, hrt₀, hball₀⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) p
  obtain ⟨r, hr, hcl_r₀, hcl_target, hcl_Ω⟩ := exists_chart_ball_in_domain (I := I) hp hr₀ hrt₀
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball ξ₀ (r / 2), isOpen_ball⟩
  have hB_sub_r : (B : Set _) ⊆ ball ξ₀ r := ball_subset_ball (half_le_self hr.le)
  have hBcl : closure (B : Set _) ⊆ closedBall ξ₀ r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))
  have hU_sub_Ω : chartOpen (I := I) p B ⊆ (Ω : Set M) := fun x ⟨hx_src, ξ, hξ, hEq⟩ ↦ by
    have h1 := hcl_Ω ξ (ball_subset_closedBall (hB_sub_r hξ))
    have hEq' : L.symm ξ = extChartAt I p x := hEq
    rwa [hEq', (extChartAt I p).left_inv hx_src] at h1
  obtain ⟨P, T₀ₗ, A, hP, hbound, hval, hT₀_ae⟩ := exists_test_chart_linearMap (I := I) Ω p B
    (isCompact_closedBall ξ₀ (r / 2)) ball_subset_closedBall hC₁ hrt₀
    (fun ξ hξ ↦ hcl_r₀ (closedBall_subset_closedBall (half_le_self hr.le) hξ))
    (fun y hy ↦ (hball₀ y hy).1)
    (half_pos (chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)))
    (fun y hy ↦ (hball₀ y hy).2.1.le)
  obtain ⟨TB, hTB_smooth, hTB_val⟩ := exists_domainH10_on_chart (I := I) Ω p B P T₀ₗ A hP hbound
    hval hT₀_ae
  have hB_target : ∀ ξ ∈ (B : Set _), L.symm ξ ∈ (extChartAt I p).target :=
    fun _ hξ ↦ hcl_target (ball_subset_closedBall (hB_sub_r hξ))
  obtain ⟨ha_cd, lam, Lam, ha_ell⟩ := chartCoeff_smooth_and_elliptic (I := I) p hr hcl_target
  have hρc_cd := chartDensity_contDiffOn (I := I) p hcl_target
  have hfc_cd : ContDiffOn ℝ ∞ (chartPullbackFn (I := I) p f) (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1 (hf_cd.comp (chartSymm_contMDiffOn (I := I) p hcl_target) hcl_Ω)
  have hB_cpt : IsCompact (closure (B : Set _)) :=
    (isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure hBcl
  have ha_cont : ContinuousOn (chartDivCoeff (I := I) p) (closure (B : Set _)) :=
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn).mono hBcl
  have hc_fn_cd : ContDiffOn ℝ ∞ (fun ξ ↦ (2 / h) * chartDensity (I := I) p ξ)
      (closedBall ξ₀ r) := contDiffOn_const.mul hρc_cd
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt ha_cont continuousOn_const continuousOn_const
  have hc_memLp : MemLp (fun ξ ↦ energyIntegrand (0 : Matrix _ _ ℝ) 0
      ((2 / h) * chartDensity (I := I) p ξ)) ⊤ (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt continuousOn_const continuousOn_const
      (hc_fn_cd.continuousOn.mono hBcl)
  have hac_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0
      ((2 / h) * chartDensity (I := I) p ξ)) ⊤ (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt ha_cont continuousOn_const
      (hc_fn_cd.continuousOn.mono hBcl)
  let fB := fun ξ ↦ (2 / h) * chartDensity (I := I) p ξ * chartPullbackFn (I := I) p f ξ
  have hfB_cd : ContDiffOn ℝ ∞ fB (closedBall ξ₀ r) := hc_fn_cd.mul hfc_cd
  have hfB_memLp : MemLp fB 2 (volume.restrict (B : Set _)) :=
    (hfB_cd.continuousOn.mono hBcl).memLp_restrict_of_subset_isCompact hB_cpt
      B.isOpen.measurableSet subset_closure 2
  have htest : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 (chartDivCoeff (I := I) p) 0 (fun ξ ↦ (2 / h) * chartDensity (I := I) p ξ)
        (TB W) (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ ξ in B, fB ξ * φ ξ := fun φ ↦ by
    obtain ⟨Φ₀, hΦ_comp, hΦ_supp, hΦ_on_B⟩ := exists_chart_lifted_testFunction p B hB_target φ
    let Φ : DomainTestFn I Ω := DomainTestFn.ofSmooth Φ₀ hΦ_comp (hΦ_supp.trans hU_sub_Ω)
    have hΦ_supp' : tsupport (Φ : M → ℝ) ⊆ chartOpen (I := I) p B := by
      simpa only [Φ, DomainTestFn.coe_ofSmooth] using hΦ_supp
    have hΦ_on_B' : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p Φ ξ = φ ξ := fun ξ hξ ↦ by
      simpa only [chartPullbackFn, Φ, DomainTestFn.coe_ofSmooth] using hΦ_on_B ξ hξ
    rw [energyFormH1_add_mass ha_memLp hc_memLp,
      ← chart_dirichletForm_eq W p B hB_target TB (fun u ↦ (hTB_smooth u).2) ha_memLp φ Φ
        hΦ_supp' hΦ_on_B',
      ← chart_massForm_eq W p B hB_target TB (hTB_val W) (2 / h) φ Φ hΦ_supp' hΦ_on_B']
    have hres := congrArg ((2 / h) * ·) (hW Φ)
    have hlin : DomainH10.dirichletForm W (DomainH10.ofTest Φ) +
          (2 / h) * DomainH10.massForm W (DomainH10.ofTest Φ) =
        (2 / h) * DomainH10.resolventForm h W (DomainH10.ofTest Φ) := by
      rw [DomainH10.resolventForm_apply]; field_simp [hh.ne']; ring
    have hset : ∫ x in chartOpen (I := I) p B, (2 / h) * (f x * Φ x) ∂riemannianVolume I M =
        ∫ x, (2 / h) * (f x * Φ x) ∂riemannianVolume I M :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΦ_supp' hm), mul_zero, mul_zero]
    rw [hlin, hres, ← integral_const_mul, ← hset, setIntegral_chartOpen_eq (I := I) p B hB_target]
    refine integral_congr_ae <| Filter.Eventually.mono (ae_restrict_mem B.isOpen.measurableSet)
      fun ξ hξB ↦ ?_
    change chartDensity (I := I) p ξ *
      (2 / h * (chartPullbackFn (I := I) p f ξ * chartPullbackFn (I := I) p Φ ξ)) =
        (2 / h) * chartDensity (I := I) p ξ * chartPullbackFn (I := I) p f ξ * φ ξ
    rw [hΦ_on_B' ξ hξB]; ring
  have hweak_w1p0 := energyFormH1_eq_integral_w1p0_of_testFunction (TB W) hac_memLp hfB_memLp htest
  obtain ⟨gp, hgp_cd, hgp_ae⟩ := (ha_ell.mono_set hB_sub_r).exists_contDiffOn_ae_eq_of_contDiffOn
    (fun i j ↦ (ha_cd i j).mono (hB_sub_r.trans ball_subset_closedBall))
    contDiffOn_const (hc_fn_cd.mono (hB_sub_r.trans ball_subset_closedBall)) (fun x hx ↦ by
      obtain ⟨R₀, hR₀, hR₀B⟩ := nhds_basis_closedBall.mem_iff.1 (B.isOpen.mem_nhds hx)
      exact ⟨⟨ball x R₀, isOpen_ball⟩, mem_ball_self hR₀, fun k ↦
        Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k B.isOpen
          ((hfB_cd.mono (hB_sub_r.trans ball_subset_closedBall)).of_le
            (WithTop.coe_le_coe.mpr le_top))
          (isCompact_closedBall x R₀) ball_subset_closedBall hR₀B⟩) hweak_w1p0
  obtain ⟨up, hup_cd, hup_ae⟩ := transport_local_ae_eq p B hB_target TB W (hTB_val W) gp hgp_cd
    hgp_ae
  exact ⟨chartOpen (I := I) p B, (chartOpen_props (I := I) p B hB_target).1,
    chartOpen_mem_self p rfl (mem_ball_self (half_pos hr)), hU_sub_Ω, up, hup_cd, hup_ae⟩
private lemma weak_resolvent_residual_integral_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} {h : ℝ} {f w : M → ℝ}
    (hf_cd : ContMDiffOn I 𝓘(ℝ) ∞ f Ω) (hw_cd : ContMDiffOn I 𝓘(ℝ) ∞ w Ω)
    (W : DomainH10 I Ω)
    (hw_ae_Ω : DomainH10.toLp W =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w)
    (hW : ∀ v : DomainTestFn I Ω,
      DomainH10.resolventForm h W (DomainH10.ofTest v) =
        ∫ x, f x * v x ∂riemannianVolume I M)
    (φ : DomainTestFn I Ω) :
    ∫ x, (w x - (h / 2) * laplaceBeltrami I w x - f x) * φ x ∂riemannianVolume I M = 0 := by
  obtain ⟨V, χ, hV_open, hsupp_V, hclV_Ω, _, hχ_one, _⟩ :=
    exists_smooth_cutoff_on_domain (I := I) φ.hasCompactSupport.isCompact φ.tsupport_subset
  let w_cut := cutoffMulExtend (Ω : Set M) χ w
  have hw_cut_cd : ContMDiff I 𝓘(ℝ) ∞ w_cut :=
    contMDiff_cutoffMulExtend Ω.isOpen hw_cd χ.contMDiff χ.tsupport_subset
  have hw_cut_eq_V : ∀ x ∈ V, w_cut x = w x := fun x hxV ↦ by
    dsimp only [w_cut]
    rw [cutoffMulExtend_of_mem (hclV_Ω (subset_closure hxV)), hχ_one x hxV, one_mul]
  have hΔ_eq : ∀ x ∈ V, laplaceBeltrami I w_cut x = laplaceBeltrami I w x := fun x hxV ↦
    laplaceBeltrami_congr_nhds (hw_cut_cd.contMDiffAt.of_le (by simp))
      (Filter.eventually_of_mem (hV_open.mem_nhds hxV) hw_cut_eq_V)
  have hdir_φ : DomainH10.dirichletForm W (DomainH10.ofTest φ) =
      -∫ x, DomainH10.toLp W x * laplaceBeltrami I (φ : M → ℝ) x ∂riemannianVolume I M := by
    have hΔφ_mem : MemLp (fun x ↦ laplaceBeltrami I (φ : M → ℝ) x) 2 (riemannianVolume I M) :=
      (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
        (φ.hasCompactSupport.laplaceBeltrami I)
    let Δφ_lp := hΔφ_mem.toLp (fun x ↦ laplaceBeltrami I (φ : M → ℝ) x)
    let ell : DomainH10 I Ω →L[ℝ] ℝ := (innerSL ℝ Δφ_lp).comp DomainH10.toLp
    have hcl : IsClosed {W' : DomainH10 I Ω |
        DomainH10.dirichletForm W' (DomainH10.ofTest φ) = -ell W'} :=
      isClosed_eq ((DomainH10.dirichletForm.flip (DomainH10.ofTest φ)).continuous)
        ell.continuous.neg
    have h1 : DomainH10.dirichletForm W (DomainH10.ofTest φ) = -ell W := by
      refine DomainH10.induction_on W hcl fun u ↦ ?_
      rw [DomainH10.dirichletForm_ofTest]
      have hg := integral_mul_laplaceBeltrami (u.contMDiff.of_le (by simp)) u.hasCompactSupport
        (φ.contMDiff.of_le (by simp))
      have hg' : ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (φ : M → ℝ) x⟫_ℝ
          ∂riemannianVolume I M = -∫ x, u x * laplaceBeltrami I (φ : M → ℝ) x
            ∂riemannianVolume I M := by linarith
      rw [hg']; dsimp only [ell]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [DomainH10.toLp_ofTest_ae_eq u, hΔφ_mem.coeFn_toLp] with x hu hΔ
      rw [RCLike.inner_apply, conj_trivial, hu, hΔ, mul_comm]
    rw [h1]; dsimp only [ell]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hΔφ_mem.coeFn_toLp] with x hΔ
    rw [RCLike.inner_apply, conj_trivial, hΔ]
  have hdir_w : DomainH10.dirichletForm W (DomainH10.ofTest φ) =
      -∫ x, laplaceBeltrami I w x * φ x ∂riemannianVolume I M := by
    rw [hdir_φ]
    have hae1 : (fun x ↦ DomainH10.toLp W x * laplaceBeltrami I (φ : M → ℝ) x) =ᵐ[
        riemannianVolume I M] fun x ↦ w_cut x * laplaceBeltrami I (φ : M → ℝ) x := by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hw_ae_Ω] with x hx
      by_cases hxsupp : x ∈ tsupport (φ : M → ℝ)
      · rw [hx (φ.tsupport_subset hxsupp), hw_cut_eq_V x (hsupp_V hxsupp)]
      · have h0 : laplaceBeltrami I (φ : M → ℝ) x = 0 :=
          (laplaceBeltrami_congr_nhds (φ.contMDiff.contMDiffAt.of_le (by simp))
            (notMem_tsupport_iff_eventuallyEq.mp hxsupp)).trans (by simp)
        rw [h0, mul_zero, mul_zero]
    rw [integral_congr_ae hae1]
    have hgreen_a := integral_mul_laplaceBeltrami (φ.contMDiff.of_le (by simp))
      φ.hasCompactSupport (hw_cut_cd.of_le (by simp))
    have hgreen_b := integral_mul_laplaceBeltrami (hw_cut_cd.of_le (by simp))
      (hasCompactSupport_cutoffMulExtend χ.hasCompactSupport) (φ.contMDiff.of_le (by simp))
    have hcomm : ∫ x, ⟪mgradient I w_cut x, mgradient I (φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M =
        ∫ x, ⟪mgradient I (φ : M → ℝ) x, mgradient I w_cut x⟫_ℝ ∂riemannianVolume I M :=
      integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
    have hswap : -∫ x, w_cut x * laplaceBeltrami I (φ : M → ℝ) x ∂riemannianVolume I M =
        -∫ x, φ x * laplaceBeltrami I w_cut x ∂riemannianVolume I M := by
      linarith [hgreen_a, hgreen_b, hcomm]
    rw [hswap]; congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxsupp : x ∈ tsupport (φ : M → ℝ)
    · dsimp only; rw [hΔ_eq x (hsupp_V hxsupp), mul_comm]
    · dsimp only; rw [image_eq_zero_of_notMem_tsupport hxsupp, zero_mul, mul_zero]
  have hmass_w : DomainH10.massForm W (DomainH10.ofTest φ) =
      ∫ x, w x * φ x ∂riemannianVolume I M := by
    rw [DomainH10.massForm_apply, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hw_ae_Ω,
      DomainH10.toLp_ofTest_ae_eq φ] with x hx hφx
    rw [RCLike.inner_apply, conj_trivial, hφx, mul_comm]
    by_cases hxΩ : x ∈ (Ω : Set M)
    · rw [hx hxΩ]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (φ.tsupport_subset hm), mul_zero, mul_zero]
  have hres := hW φ
  rw [DomainH10.resolventForm_apply, hmass_w, hdir_w] at hres
  have hint_w : Integrable (fun x ↦ w x * φ x) (riemannianVolume I M) := by
    refine (hw_cut_cd.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left |>.congr (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply]
    by_cases hxsupp : x ∈ tsupport (φ : M → ℝ)
    · rw [hw_cut_eq_V x (hsupp_V hxsupp)]
    · rw [image_eq_zero_of_notMem_tsupport hxsupp, mul_zero, mul_zero]
  have hint_Δ : Integrable (fun x ↦ laplaceBeltrami I w x * φ x) (riemannianVolume I M) := by
    refine ((continuous_laplaceBeltrami (hw_cut_cd.of_le (by simp))).mul
      φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left |>.congr
      (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply]
    by_cases hxsupp : x ∈ tsupport (φ : M → ℝ)
    · rw [hΔ_eq x (hsupp_V hxsupp)]
    · rw [image_eq_zero_of_notMem_tsupport hxsupp, mul_zero, mul_zero]
  have hint_f : Integrable (fun x ↦ f x * φ x) (riemannianVolume I M) := by
    let f_cut := cutoffMulExtend (Ω : Set M) χ f
    have hf_cut_cd : ContMDiff I 𝓘(ℝ) ∞ f_cut :=
      contMDiff_cutoffMulExtend Ω.isOpen hf_cd χ.contMDiff χ.tsupport_subset
    refine (hf_cut_cd.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left |>.congr (.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply]
    by_cases hxsupp : x ∈ tsupport (φ : M → ℝ)
    · dsimp only [f_cut]
      rw [cutoffMulExtend_of_mem (φ.tsupport_subset hxsupp), hχ_one x (hsupp_V hxsupp), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxsupp, mul_zero, mul_zero]
  have hsplit : (fun x ↦ (w x - (h / 2) * laplaceBeltrami I w x - f x) * φ x) =
      fun x ↦ (w x * φ x - (h / 2) * (laplaceBeltrami I w x * φ x)) - f x * φ x := by
    ext x; ring
  have hsub1 := integral_sub (hint_w.sub (hint_Δ.const_mul (h / 2))) hint_f
  have hsub2 := integral_sub hint_w (hint_Δ.const_mul (h / 2))
  simp only [Pi.sub_apply, integral_const_mul] at hsub1 hsub2
  rw [hsplit, hsub1, hsub2]; linarith [hres]
/-- **Interior smoothness of weak resolvent solutions**: on an open subset `Ω` of a complete,
smooth boundaryless Lindelöf Riemannian manifold, every weak solution `W ∈ DomainH10 I Ω` of
`resolventForm h W (ofTest v) = ∫ f * v dV` with `f` smooth on `Ω` admits a representative `w`
vanishing outside `Ω`, smooth on `Ω`, agreeing a.e. on `Ω` with `toLp W`, and solving
`w - (h / 2) Δ_M w = f` pointwise on `Ω`. -/
theorem exists_smooth_resolvent_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {Ω : Opens M} {h : ℝ} (hh : 0 < h) {f : M → ℝ} (hf_cd : ContMDiffOn I 𝓘(ℝ) ∞ f Ω) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∀ (W : DomainH10 I Ω),
      (∀ v : DomainTestFn I Ω,
        DomainH10.resolventForm h W (DomainH10.ofTest v) =
          ∫ x, f x * v x ∂riemannianVolume I M) →
      ∃ w : M → ℝ, (∀ x, x ∉ (Ω : Set M) → w x = 0) ∧ ContMDiffOn I 𝓘(ℝ) ∞ w Ω ∧
        DomainH10.toLp W =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w ∧
        ∀ x ∈ (Ω : Set M), w x - (h / 2) * laplaceBeltrami I w x = f x := by
  dsimp only
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro W hW
  choose U hU_open hpU hU_sub up hup_cd hup_ae using
    exists_local_smooth_resolvent_rep hh hf_cd W hW
  have hagree : ∀ p q : Ω, ∀ x ∈ U p ∩ U q, up p x = up q x := by
    intro p q x hx
    have hae : up p =ᵐ[(riemannianVolume I M).restrict (U p ∩ U q)] up q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hup_ae p),
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hup_ae q)] with y hp' hq'
      exact hp'.symm.trans hq'
    by_contra hne
    let W0 := (U p ∩ U q) ∩ (fun y ↦ |up p y - up q y|) ⁻¹' Ioi 0
    have hW0_open : IsOpen W0 := (continuous_abs.comp_continuousOn
      (((hup_cd p).continuousOn.mono inter_subset_left).sub
        ((hup_cd q).continuousOn.mono inter_subset_right))).isOpen_inter_preimage
          ((hU_open p).inter (hU_open q)) isOpen_Ioi
    have hzero_W0 : riemannianVolume I M W0 = 0 := by
      have : ∀ᵐ y ∂(riemannianVolume I M).restrict W0, False := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
          ae_restrict_mem hW0_open.measurableSet] with y hy hyW
        exact lt_irrefl (0 : ℝ) (by simpa [hy] using (hyW.2 : 0 < |up p y - up q y|))
      rw [MeasureTheory.ae_iff] at this
      simpa [Measure.restrict_apply_univ] using this
    exact (hW0_open.measure_pos _ ⟨x, hx, abs_pos.mpr (sub_ne_zero.mpr hne)⟩).ne' hzero_W0
  let w : M → ℝ := fun x ↦ by classical exact if hx : x ∈ (Ω : Set M) then up ⟨x, hx⟩ x else 0
  have hw_out : ∀ x, x ∉ (Ω : Set M) → w x = 0 := fun x hx ↦ by
    dsimp only [w]; exact dite_eq_right hx
  have hw_eq_up : ∀ (p : Ω), ∀ x ∈ U p, w x = up p x := fun p x hx ↦ by
    have hxΩ : x ∈ (Ω : Set M) := hU_sub p hx
    have hdef : w x = up ⟨x, hxΩ⟩ x := by dsimp only [w]; exact dite_eq_left hxΩ
    rw [hdef]; exact hagree ⟨x, hxΩ⟩ p x ⟨hpU ⟨x, hxΩ⟩, hx⟩
  have hw_cd : ContMDiffOn I 𝓘(ℝ) ∞ w Ω := fun x hx ↦
    (((hup_cd ⟨x, hx⟩).contMDiffAt ((hU_open ⟨x, hx⟩).mem_nhds (hpU ⟨x, hx⟩))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hU_open ⟨x, hx⟩).mem_nhds (hpU ⟨x, hx⟩))
        (hw_eq_up ⟨x, hx⟩))).contMDiffWithinAt
  have hw_ae_Ω : DomainH10.toLp W =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w := by
    obtain ⟨S, hS_cnt, hS_cov⟩ := LindelofSpace.elim_nhds_subcover
      (fun p : Ω ↦ Subtype.val ⁻¹' U p)
      fun p ↦ ((hU_open p).preimage continuous_subtypeVal).mem_nhds (hpU p)
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet, MeasureTheory.ae_iff]
    have hsub : {x : M | ¬(x ∈ (Ω : Set M) → DomainH10.toLp W x = w x)} ⊆
        ⋃ p ∈ S, (U p ∩ {x : M | DomainH10.toLp W x ≠ w x}) := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, Classical.not_imp] at hx
      have hx_univ : (⟨x, hx.1⟩ : Ω) ∈ (univ : Set Ω) := mem_univ _
      rw [← hS_cov] at hx_univ
      obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp hx_univ
      exact mem_iUnion₂.mpr ⟨p, hpS, hxp, hx.2⟩
    refine le_antisymm ((measure_mono hsub).trans ((measure_biUnion_le _ hS_cnt _).trans
      (le_of_eq (tsum_eq_zero_iff.mpr fun ⟨p, _⟩ ↦ ?_)))) bot_le
    have h0 := MeasureTheory.ae_iff.mp (by
      filter_upwards [hup_ae p, ae_restrict_mem (hU_open p).measurableSet] with x hx hxU
      rw [hx, hw_eq_up p x hxU] :
        DomainH10.toLp W =ᵐ[(riemannianVolume I M).restrict (U p)] w)
    rwa [Measure.restrict_apply' (hU_open p).measurableSet, inter_comm] at h0
  refine ⟨w, hw_out, hw_cd, hw_ae_Ω, fun x₀ hx₀ ↦ ?_⟩
  let rfun : M → ℝ := fun x ↦ w x - (h / 2) * laplaceBeltrami I w x - f x
  obtain ⟨V₀, χ₀, hV₀_open, hx₀_V₀, hclV₀_Ω, _, hχ₀_one, _⟩ :=
    exists_smooth_cutoff_on_domain (I := I) isCompact_singleton (singleton_subset_iff.mpr hx₀)
  let w_loc := cutoffMulExtend (Ω : Set M) χ₀ w
  let f_loc := cutoffMulExtend (Ω : Set M) χ₀ f
  have hw_loc_cd : ContMDiff I 𝓘(ℝ) ∞ w_loc :=
    contMDiff_cutoffMulExtend Ω.isOpen hw_cd χ₀.contMDiff χ₀.tsupport_subset
  have hf_loc_cd : ContMDiff I 𝓘(ℝ) ∞ f_loc :=
    contMDiff_cutoffMulExtend Ω.isOpen hf_cd χ₀.contMDiff χ₀.tsupport_subset
  have hr_cont_at : ContinuousAt rfun x₀ := by
    have hcont : Continuous (fun x ↦ w_loc x - (h / 2) * laplaceBeltrami I w_loc x - f_loc x) :=
      (hw_loc_cd.continuous.sub (continuous_const.mul
        (continuous_laplaceBeltrami (hw_loc_cd.of_le (by simp))))).sub hf_loc_cd.continuous
    refine hcont.continuousAt.congr ?_
    filter_upwards [hV₀_open.mem_nhds (hx₀_V₀ (mem_singleton x₀))] with x hxV
    have hxΩ : x ∈ (Ω : Set M) := hclV₀_Ω (subset_closure hxV)
    have hweq : w_loc =ᶠ[𝓝 x] w := by
      filter_upwards [hV₀_open.mem_nhds hxV] with y hyV
      dsimp only [w_loc]
      rw [cutoffMulExtend_of_mem (hclV₀_Ω (subset_closure hyV)), hχ₀_one y hyV, one_mul]
    dsimp only [rfun, w_loc, f_loc]
    rw [cutoffMulExtend_of_mem hxΩ, cutoffMulExtend_of_mem hxΩ, hχ₀_one x hxV, one_mul, one_mul,
      laplaceBeltrami_congr_nhds (hw_loc_cd.contMDiffAt.of_le (by simp)) hweq]
  by_contra hne
  have hne' : rfun x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < |rfun x₀| := abs_pos.mpr hne'
  have h0_lt : |rfun x₀ - rfun x₀| < |rfun x₀| / 2 := by
    rw [sub_self, abs_zero]; exact half_pos hpos
  have hnhds_err : ∀ᶠ x in 𝓝 x₀, |rfun x - rfun x₀| < |rfun x₀| / 2 :=
    ((hr_cont_at.sub continuousAt_const).norm).eventually (gt_mem_nhds h0_lt)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Ω.isOpen.mem_nhds hx₀) hnhds_err)
  obtain ⟨η₀, hη_cd, hη_comp, hη_01, hη_one, hη_supp, _⟩ :=
    exists_smooth_radial_bump_ball (I := I) x₀ (r₁ := δ / 2) (r₂ := δ) (half_lt_self hδ_pos)
  let η_sm : C^∞⟮I, M; ℝ⟯ := ⟨η₀, hη_cd⟩
  let φ_test : DomainTestFn I Ω :=
    DomainTestFn.ofSmooth η_sm hη_comp (hη_supp.trans fun x hx ↦ (hδ_ball hx).1)
  have hzero : ∫ x, rfun x * η₀ x ∂riemannianVolume I M = 0 := by
    rw [← weak_resolvent_residual_integral_zero hf_cd hw_cd W hw_ae_Ω hW φ_test]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [φ_test, rfun]; rw [congrFun (DomainTestFn.coe_ofSmooth η_sm _ _) x]; rfl
  have hint_rfun_η : Integrable (fun x ↦ rfun x * η₀ x) (riemannianVolume I M) := by
    obtain ⟨V₁, χ₁, hV₁_open, hsupp_V₁, hclV₁_Ω, _, hχ₁_one, _⟩ :=
      exists_smooth_cutoff_on_domain (I := I) hη_comp.isCompact
        (hη_supp.trans fun x hx ↦ (hδ_ball hx).1)
    let w₁ := cutoffMulExtend (Ω : Set M) χ₁ w
    let f₁ := cutoffMulExtend (Ω : Set M) χ₁ f
    have hw₁_cd := contMDiff_cutoffMulExtend Ω.isOpen hw_cd χ₁.contMDiff χ₁.tsupport_subset
    have hf₁_cd := contMDiff_cutoffMulExtend Ω.isOpen hf_cd χ₁.contMDiff χ₁.tsupport_subset
    let r₁ : M → ℝ := fun x ↦ (w₁ x - (h / 2) * laplaceBeltrami I w₁ x - f₁ x) * η₀ x
    have hr₁_cont : Continuous r₁ := (((hw₁_cd.continuous.sub (continuous_const.mul
      (continuous_laplaceBeltrami (hw₁_cd.of_le (by simp))))).sub hf₁_cd.continuous).mul
      hη_cd.continuous)
    refine (hr₁_cont.integrable_of_hasCompactSupport hη_comp.mul_left).congr (.of_forall fun x ↦ ?_)
    dsimp only [r₁]
    by_cases hxs : x ∈ tsupport η₀
    · have hxV₁ : x ∈ V₁ := hsupp_V₁ hxs
      have hxΩ : x ∈ (Ω : Set M) := (hδ_ball (hη_supp hxs)).1
      have hweq : w₁ =ᶠ[𝓝 x] w := by
        filter_upwards [hV₁_open.mem_nhds hxV₁] with y hyV
        dsimp only [w₁]
        rw [cutoffMulExtend_of_mem (hclV₁_Ω (subset_closure hyV)), hχ₁_one y hyV, one_mul]
      dsimp only [rfun, w₁, f₁]
      rw [cutoffMulExtend_of_mem hxΩ, cutoffMulExtend_of_mem hxΩ, hχ₁_one x hxV₁, one_mul, one_mul,
        laplaceBeltrami_congr_nhds (hw₁_cd.contMDiffAt.of_le (by simp)) hweq]
    · rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero, mul_zero]
  have hmeas_pos : 0 < (riemannianVolume I M).real (ball x₀ (δ / 2)) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨x₀, mem_ball_self (half_pos hδ_pos)⟩).ne'
      ((isCompact_closedBall x₀ (δ / 2)).measure_lt_top.trans_le'
        (measure_mono ball_subset_closedBall)).ne
  have hball_fin : riemannianVolume I M (ball x₀ (δ / 2)) ≠ ⊤ :=
    ((isCompact_closedBall x₀ (δ / 2)).measure_lt_top.trans_le'
      (measure_mono ball_subset_closedBall)).ne
  rcases lt_or_gt_of_ne hne' with hneg | hgt
  · have hlt_all : ∀ x ∈ ball x₀ δ, rfun x < rfun x₀ / 2 := fun x hx ↦ by
      have habs : |rfun x - rfun x₀| < |rfun x₀| / 2 := (hδ_ball hx).2
      rw [abs_of_neg hneg] at habs; linarith [(abs_lt.mp habs).2]
    have hint_neg : Integrable (fun x ↦ (-rfun x) * η₀ x) (riemannianVolume I M) :=
      hint_rfun_η.neg.congr (.of_forall fun x ↦ by simp [Pi.neg_apply, neg_mul])
    have hpos_int : 0 < ∫ x, (-rfun x) * η₀ x ∂riemannianVolume I M := by
      calc 0 < (-rfun x₀ / 2) * (riemannianVolume I M).real (ball x₀ (δ / 2)) :=
            mul_pos (by linarith) hmeas_pos
        _ = ∫ _ in ball x₀ (δ / 2), (-rfun x₀ / 2) ∂riemannianVolume I M := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in ball x₀ (δ / 2), (-rfun x) * η₀ x ∂riemannianVolume I M := by
            refine setIntegral_mono_on (integrableOn_const (hs := hball_fin))
              hint_neg.integrableOn isOpen_ball.measurableSet fun x hx ↦ ?_
            rw [hη_one x (ball_subset_closedBall hx), mul_one]
            linarith [hlt_all x (ball_subset_ball (half_le_self hδ_pos.le) hx)]
        _ ≤ ∫ x, (-rfun x) * η₀ x ∂riemannianVolume I M :=
            setIntegral_le_integral hint_neg (.of_forall fun x ↦ by
              dsimp only; rw [Pi.zero_apply]
              by_cases hxs : x ∈ ball x₀ δ
              · exact mul_nonneg (by linarith [hlt_all x hxs]) (hη_01 x).1
              · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxs (hη_supp hm), mul_zero])
    have hzero' : ∫ x, (-rfun x) * η₀ x ∂riemannianVolume I M = 0 := by
      simp_rw [neg_mul]; rw [integral_neg]
      exact neg_eq_zero.mpr hzero
    exact hpos_int.ne' hzero'
  · have hgt_all : ∀ x ∈ ball x₀ δ, rfun x₀ / 2 < rfun x := fun x hx ↦ by
      have habs : |rfun x - rfun x₀| < |rfun x₀| / 2 := (hδ_ball hx).2
      rw [abs_of_pos hgt] at habs; linarith [(abs_lt.mp habs).1]
    have hpos_int : 0 < ∫ x, rfun x * η₀ x ∂riemannianVolume I M := by
      calc 0 < (rfun x₀ / 2) * (riemannianVolume I M).real (ball x₀ (δ / 2)) :=
            mul_pos (half_pos hgt) hmeas_pos
        _ = ∫ _ in ball x₀ (δ / 2), (rfun x₀ / 2) ∂riemannianVolume I M := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in ball x₀ (δ / 2), rfun x * η₀ x ∂riemannianVolume I M := by
            refine setIntegral_mono_on (integrableOn_const (hs := hball_fin))
              hint_rfun_η.integrableOn isOpen_ball.measurableSet fun x hx ↦ ?_
            rw [hη_one x (ball_subset_closedBall hx), mul_one]
            linarith [hgt_all x (ball_subset_ball (half_le_self hδ_pos.le) hx)]
        _ ≤ ∫ x, rfun x * η₀ x ∂riemannianVolume I M :=
            setIntegral_le_integral hint_rfun_η (.of_forall fun x ↦ by
              dsimp only; rw [Pi.zero_apply]
              by_cases hxs : x ∈ ball x₀ δ
              · exact mul_nonneg (by linarith [hgt_all x hxs]) (hη_01 x).1
              · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxs (hη_supp hm), mul_zero])
    exact hpos_int.ne' hzero

/-- **Local subharmonic pointwise-to-`L²` estimate**: on a complete, smooth boundaryless Lindelöf
Riemannian manifold of positive dimension `1 ≤ finrank ℝ E`, for every `y : M` and `a > 0`, there
exists `C > 0` such that every smooth square-integrable nonnegative subharmonic function `u` on
`ball y a` satisfies `u y ^ 2 ≤ C * ∫ z in ball y a, u z ^ 2 ∂riemannianVolume I M`. -/
theorem exists_subharmonic_sq_le_mul_integral_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hd : 1 ≤ Module.finrank ℝ E) (y : M) {a : ℝ} (ha : 0 < a) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∃ C : ℝ, 0 < C ∧ ∀ u : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ u (ball y a) →
      IntegrableOn (fun z ↦ u z ^ 2) (ball y a) (riemannianVolume I M) →
      (∀ z ∈ ball y a, 0 ≤ u z ∧ 0 ≤ laplaceBeltrami I u z) →
      u y ^ 2 ≤ C * ∫ z in ball y a, u z ^ 2 ∂riemannianVolume I M := by
  dsimp only
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hd⟩⟩
  let L := modelToEuclidean E; let ξ₀ := L (extChartAt I y y)
  obtain ⟨_, _, r₀, hr₀, hrt₀, hball₀⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) y
  have hξ₀_W : ξ₀ ∈ L.symm ⁻¹' ball (extChartAt I y y) r₀ := by
    rw [mem_preimage, L.symm_apply_apply]; exact mem_ball_self hr₀
  have hcont_at : ContinuousAt (fun ξ ↦ (extChartAt I y).symm (L.symm ξ)) ξ₀ := by
    have hsymm : ContinuousAt (extChartAt I y).symm (L.symm ξ₀) := by
      rw [L.symm_apply_apply]; exact continuousAt_extChartAt_symm y
    exact hsymm.comp L.symm.continuous.continuousAt
  have hpre_ball : (fun ξ ↦ (extChartAt I y).symm (L.symm ξ)) ⁻¹' ball y a ∈ 𝓝 ξ₀ := by
    refine hcont_at.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
    dsimp only [ξ₀]; rw [L.symm_apply_apply, extChartAt_to_inv]; exact mem_ball_self ha
  obtain ⟨r, hr, hcl_sub⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem ((isOpen_ball.preimage L.symm.continuous).mem_nhds hξ₀_W) hpre_ball)
  have hcl_target : closedBall ξ₀ r ⊆ L.symm ⁻¹' (extChartAt I y).target :=
    fun ξ hξ ↦ hrt₀ (hcl_sub hξ).1
  have hcl_ball : ∀ ξ ∈ closedBall ξ₀ r, (extChartAt I y).symm (L.symm ξ) ∈ ball y a :=
    fun ξ hξ ↦ (hcl_sub hξ).2
  let ρ_min := chartVolumeDensity (I := I) y y / 2
  have hρ_min_pos : 0 < ρ_min :=
    half_pos (chartVolumeDensity_pos y (FiberBundle.mem_baseSet_trivializationAt' y))
  have hρ_ge : ∀ ξ ∈ closedBall ξ₀ r, ρ_min ≤ chartDensity (I := I) y ξ :=
    fun ξ hξ ↦ (hball₀ (L.symm ξ) (hcl_sub hξ).1).2.1.le
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball ξ₀ (r / 2), isOpen_ball⟩
  have hB_sub_r : (B : Set _) ⊆ ball ξ₀ r := ball_subset_ball (half_le_self hr.le)
  have hBcl : closure (B : Set _) ⊆ closedBall ξ₀ r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))
  have hB_target : ∀ ξ ∈ (B : Set _), L.symm ξ ∈ (extChartAt I y).target :=
    fun _ hξ ↦ hcl_target (ball_subset_closedBall (hB_sub_r hξ))
  have hU_sub_ball : chartOpen (I := I) y B ⊆ ball y a := by
    rintro z ⟨hz_src, ξ, hξ, hEq⟩
    have h1 := hcl_ball ξ (ball_subset_closedBall (hB_sub_r hξ))
    rwa [show L.symm ξ = extChartAt I y z from hEq, (extChartAt I y).left_inv hz_src] at h1
  obtain ⟨ha_cd, lam, Lam, ha_ell⟩ := chartCoeff_smooth_and_elliptic (I := I) y hr hcl_target
  have hB_cpt : IsCompact (closure (B : Set _)) :=
    (isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure hBcl
  have ha_cont : ContinuousOn (chartDivCoeff (I := I) y) (closure (B : Set _)) :=
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn).mono hBcl
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) y ξ) 0 0) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt ha_cont continuousOn_const continuousOn_const
  obtain ⟨D, hD_pos, hDG⟩ := exists_ae_value_le_add_mul_rpow_mul_sqrt_setIntegral
    (mu := volume) (ι := Fin (Module.finrank ℝ E)) (lam := lam) (Lam := Lam)
  let R₁ := r / 4; have hR₁_pos : 0 < R₁ := by positivity
  have hball_R₁ : ball ξ₀ R₁ ⊆ (B : Set _) := ball_subset_ball (by dsimp only [R₁]; linarith)
  let K_factor := D * R₁ ^ (-(Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) / 2)
  have hK_pos : 0 < K_factor := mul_pos hD_pos (Real.rpow_pos_of_pos hR₁_pos _)
  refine ⟨K_factor ^ 2 / ρ_min, by positivity, fun u hu_cd hu_int hu_sub ↦ ?_⟩
  let u_c := chartPullbackFn (I := I) y u
  have hu_c_cd : ContDiffOn ℝ ∞ u_c (closedBall ξ₀ r) :=
    contMDiffOn_iff_contDiffOn.1 (hu_cd.comp (chartSymm_contMDiffOn (I := I) y hcl_target) hcl_ball)
  obtain ⟨U, hU_val, hU_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (U := ball ξ₀ r) (Omega := B) (p := 2) (mu := volume) isOpen_ball
    ((hu_c_cd.mono ball_subset_closedBall).of_le (by simp))
    (isCompact_closedBall ξ₀ (r / 2)) ball_subset_closedBall
    (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨χE_euc, hχ_euc_cd, _, hχ_euc_supp, hχ_euc_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (s := ball ξ₀ r)
      (t := closedBall ξ₀ (r / 2)) isOpen_ball isClosed_closedBall
      (closedBall_subset_ball (half_lt_self hr))
  let χE : E → ℝ := fun z ↦ χE_euc (L z)
  have hχE_supp : tsupport χE ⊆ L.symm '' closedBall ξ₀ r := by
    rw [tsupport, show Function.support χE = L.toHomeomorph ⁻¹' Function.support χE_euc from rfl,
      ← L.toHomeomorph.preimage_closure, show closure (Function.support χE_euc) =
        closure (ball ξ₀ r) by rw [hχ_euc_supp]]
    exact fun z hz ↦ ⟨L z, closure_ball_subset_closedBall hz, L.symm_apply_apply z⟩
  have hχE_comp : HasCompactSupport χE :=
    ((isCompact_closedBall ξ₀ r).image L.symm.continuous).of_isClosed_subset
      (isClosed_tsupport χE) hχE_supp
  obtain ⟨χM, hχM_cd, _, hχM_supp, hχM_eq⟩ := exists_contMDiff_comp_extChartAt_symm_eq
    (hχ_euc_cd.comp L.contDiff) hχE_comp
    (fun z hz ↦ by obtain ⟨ξ, hξ, rfl⟩ := hχE_supp hz; exact hcl_target hξ)
  have hχM_supp_ball : tsupport χM ⊆ ball y a := by
    refine hχM_supp.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ξ, hξ, rfl⟩ := hχE_supp hz
    exact hcl_ball ξ hξ
  let u_cut := cutoffMulExtend (ball y a) χM u
  have hu_cut_cd : ContMDiff I 𝓘(ℝ) ∞ u_cut :=
    contMDiff_cutoffMulExtend isOpen_ball hu_cd hχM_cd hχM_supp_ball
  have hu_cut_eq_U : ∀ z ∈ chartOpen (I := I) y B, u_cut z = u z := by
    rintro z ⟨hz_src, ξ, hξ, hEq⟩
    have hz_ball : z ∈ ball y a := hU_sub_ball ⟨hz_src, ξ, hξ, hEq⟩
    have hχ1 : χM z = 1 := by
      have ht : L.symm ξ ∈ (extChartAt I y).target := hB_target ξ hξ
      have hEq' : L.symm ξ = extChartAt I y z := hEq
      have hzs : z = (extChartAt I y).symm (L.symm ξ) := by
        rw [hEq', (extChartAt I y).left_inv hz_src]
      rw [hzs, hχM_eq (L.symm ξ) ht]
      change χE_euc (L (L.symm ξ)) = 1
      rw [L.apply_symm_apply]
      exact (hχ_euc_one ξ).mp (ball_subset_closedBall hξ)
    dsimp only [u_cut]
    rw [cutoffMulExtend_of_mem hz_ball, hχ1, one_mul]
  have hΔ_eq_U : ∀ z ∈ chartOpen (I := I) y B, laplaceBeltrami I u_cut z = laplaceBeltrami I u z :=
    fun z hz ↦ laplaceBeltrami_congr_nhds (hu_cut_cd.contMDiffAt.of_le (by simp))
      (Filter.eventually_of_mem ((chartOpen_props (I := I) y B hB_target).1.mem_nhds hz)
        hu_cut_eq_U)
  let fB : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun ξ ↦ -chartDensity (I := I) y ξ * chartPullbackFn (I := I) y (laplaceBeltrami I u_cut) ξ
  have hfB_cont : ContinuousOn fB (closure (B : Set _)) := by
    have hρ_cd := chartDensity_contDiffOn (I := I) y hcl_target
    have hΔ_cont : ContinuousOn (chartPullbackFn (I := I) y (laplaceBeltrami I u_cut))
        (closedBall ξ₀ r) :=
      (continuous_laplaceBeltrami (hu_cut_cd.of_le (by simp))).comp_continuousOn
        (chartSymm_contMDiffOn (I := I) y hcl_target).continuousOn
    exact (hρ_cd.continuousOn.neg.mul hΔ_cont).mono hBcl
  have hfB_memLp : MemLp fB 2 (volume.restrict (B : Set _)) :=
    hfB_cont.memLp_restrict_of_subset_isCompact hB_cpt B.isOpen.measurableSet subset_closure 2
  have htest_U : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 (chartDivCoeff (I := I) y) 0 0 U (W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ ξ in B, fB ξ * φ ξ := fun φ ↦ by
    obtain ⟨Φ₀, hΦ_comp, hΦ_supp, hΦ_on_B⟩ := exists_chart_lifted_testFunction y B hB_target φ
    have hgreen := integral_mul_laplaceBeltrami (Φ₀.contMDiff.of_le (by simp)) hΦ_comp
      (hu_cut_cd.of_le (by simp))
    have hlhs : ∫ z, ⟪mgradient I (Φ₀ : M → ℝ) z, mgradient I u_cut z⟫_ℝ ∂riemannianVolume I M =
        energyFormH1 (chartDivCoeff (I := I) y) 0 0 U (W1p.ofTestFunctionₗ volume B 2 φ) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) y B)
          fun z hz ↦ by
            rw [mgradient_eq_zero_of_notMem_tsupport_domain fun hm ↦ hz (hΦ_supp hm),
              inner_zero_left],
        setIntegral_chartOpen_eq (I := I) y B hB_target, energyFormH1_def]
      have hφ_grad : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict (B : Set _)]
          ∇ (φ : EuclideanSpace ℝ _ → ℝ) :=
        W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := B) (p := 2) φ ▸
          gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ
      have hgrad_Φ : ∀ ξ ∈ (B : Set _), ∇ (chartPullbackFn (I := I) y Φ₀) ξ =
          ∇ (φ : EuclideanSpace ℝ _ → ℝ) ξ := fun ξ hξ ↦ by
        have hev : chartPullbackFn (I := I) y Φ₀ =ᶠ[𝓝 ξ] (φ : EuclideanSpace ℝ _ → ℝ) :=
          Filter.eventually_of_mem (B.isOpen.mem_nhds hξ) fun ξ' hξ' ↦ hΦ_on_B ξ' hξ'
        rw [gradient, gradient, hev.fderiv_eq]
      have hgrad_u : ∀ ξ ∈ (B : Set _), ∇ (chartPullbackFn (I := I) y u_cut) ξ =
          ∇ u_c ξ := fun ξ hξ ↦ by
        have hev : chartPullbackFn (I := I) y u_cut =ᶠ[𝓝 ξ] u_c := by
          filter_upwards [B.isOpen.mem_nhds hξ] with ξ' hξ'
          have ht : L.symm ξ' ∈ (extChartAt I y).target := hB_target ξ' hξ'
          have hzU : (extChartAt I y).symm (L.symm ξ') ∈ chartOpen (I := I) y B :=
            ⟨(extChartAt I y).map_target ht, ξ', hξ', by rw [(extChartAt I y).right_inv ht]⟩
          exact hu_cut_eq_U _ hzU
        rw [gradient, gradient, hev.fderiv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hU_grad, hφ_grad, ae_restrict_mem B.isOpen.measurableSet] with ξ hgu hgφ hξB
      have ht : L.symm ξ ∈ (extChartAt I y).target := hB_target ξ hξB
      have hinner := inner_mgradient_inChart (I := I) y ((extChartAt I y).map_target ht)
        ⟨u_cut, hu_cut_cd⟩ Φ₀
      dsimp only at hinner
      simp only [ContMDiffMap.coeFn_mk] at hinner
      rw [real_inner_comm] at hinner
      rw [(extChartAt I y).right_inv ht, L.apply_symm_apply] at hinner
      change _ * ⟪mgradient I (Φ₀ : M → ℝ) _, mgradient I u_cut _⟫_ℝ = _
      rw [hinner, hgrad_Φ ξ hξB, hgrad_u ξ hξB]
      simp only [energyIntegrand_apply, jetField_apply, Pi.zero_apply, driftForm_apply,
        massForm_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply, hgu, hgφ]
      dsimp only [chartDivCoeff]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hrhs : -∫ z, Φ₀ z * laplaceBeltrami I u_cut z ∂riemannianVolume I M =
        ∫ ξ in B, fB ξ * φ ξ := by
      rw [← integral_neg,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) y B) fun z hz ↦
          by rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hΦ_supp hm), zero_mul, neg_zero],
        setIntegral_chartOpen_eq (I := I) y B hB_target]
      refine integral_congr_ae <| Filter.Eventually.mono (ae_restrict_mem B.isOpen.measurableSet)
        fun ξ hξB ↦ ?_
      dsimp only [fB, chartPullbackFn]; rw [show Φ₀ _ = _ from hΦ_on_B ξ hξB]; ring
    linarith [hgreen, hlhs, hrhs]
  have hw1p0_sub : ∀ v : W1p0 volume B 2,
      (∀ᵐ ξ ∂volume.restrict (B : Set _), 0 ≤ W1p.value (v : W1p volume B 2) ξ) →
      energyFormH1 (chartDivCoeff (I := I) y) 0 0 U (v : W1p volume B 2) ≤ 0 := by
    intro v hv_nn
    rw [energyFormH1_eq_integral_w1p0_of_testFunction (b := 0) (c := 0) U ha_memLp hfB_memLp
      htest_U v]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hv_nn, ae_restrict_mem B.isOpen.measurableSet] with ξ hvξ hξB
    have ht : L.symm ξ ∈ (extChartAt I y).target := hB_target ξ hξB
    let z := (extChartAt I y).symm (L.symm ξ)
    have hzU : z ∈ chartOpen (I := I) y B :=
      ⟨(extChartAt I y).map_target ht, ξ, hξB, by rw [(extChartAt I y).right_inv ht]⟩
    have hΔ_nn : 0 ≤ laplaceBeltrami I u_cut z := by
      rw [hΔ_eq_U z hzU]; exact (hu_sub z (hU_sub_ball hzU)).2
    have hρ_nn : 0 ≤ chartDensity (I := I) y ξ :=
      (hρ_ge ξ (ball_subset_closedBall (hB_sub_r hξB))).trans' hρ_min_pos.le
    dsimp only [fB, chartPullbackFn]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hvξ
  let _ : PseudoMetrizableSpace
      (Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace
      (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ))
  have ha_aesm : AEStronglyMeasurable (chartDivCoeff (I := I) y) (volume.restrict (B : Set _)) :=
    (ha_cont.mono subset_closure).aestronglyMeasurable B.isOpen.measurableSet
  have hae_dg := hDG (Omega := B) (k := 0) (x₀ := ξ₀) (R := R₁) (ha_ell.mono_set hB_sub_r)
    ha_aesm hw1p0_sub hR₁_pos hball_R₁
  have hhalf_sub_B : ball ξ₀ (R₁ / 2) ⊆ (B : Set _) :=
    (ball_subset_ball (half_le_self hR₁_pos.le)).trans hball_R₁
  have hint_eq : ∫ ξ in ball ξ₀ R₁, max (W1p.value U ξ - 0) 0 ^ 2 ∂volume =
      ∫ ξ in ball ξ₀ R₁, u_c ξ ^ 2 ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_R₁ hU_val,
      ae_restrict_mem measurableSet_ball] with ξ hval hξ
    have hz_ball : (extChartAt I y).symm (L.symm ξ) ∈ ball y a :=
      hcl_ball ξ (ball_subset_closedBall (hB_sub_r (hball_R₁ hξ)))
    have hu_nn : 0 ≤ u_c ξ := (hu_sub _ hz_ball).1
    rw [hval, sub_zero, max_eq_left hu_nn]
  let M_bound := K_factor * √(∫ ξ in ball ξ₀ R₁, u_c ξ ^ 2 ∂volume)
  have hae_uc : ∀ᵐ ξ ∂volume.restrict (ball ξ₀ (R₁ / 2)), u_c ξ ≤ M_bound := by
    filter_upwards [hae_dg, ae_restrict_of_ae_restrict_of_subset hhalf_sub_B hU_val] with ξ h1 h2
    rw [← h2]; simpa only [zero_add, hint_eq] using h1
  have huc_ξ₀ : u_c ξ₀ ≤ M_bound := by
    by_contra hgt; rw [not_le] at hgt
    let W_bad := ball ξ₀ (R₁ / 2) ∩ (fun ξ ↦ u_c ξ - M_bound) ⁻¹' Ioi 0
    have huc_cont : ContinuousOn u_c (ball ξ₀ (R₁ / 2)) :=
      hu_c_cd.continuousOn.mono (hhalf_sub_B.trans (hB_sub_r.trans ball_subset_closedBall))
    have hW_open : IsOpen W_bad :=
      (huc_cont.sub continuousOn_const).isOpen_inter_preimage isOpen_ball isOpen_Ioi
    have hzero_W : volume W_bad = 0 := by
      have : ∀ᵐ ξ ∂volume.restrict W_bad, False := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_uc,
          ae_restrict_mem hW_open.measurableSet] with ξ hle hξW
        exact not_lt_of_ge hle (sub_pos.mp hξW.2)
      rw [MeasureTheory.ae_iff] at this
      simpa [Measure.restrict_apply_univ] using this
    exact (hW_open.measure_pos _ ⟨ξ₀, mem_ball_self (half_pos hR₁_pos), sub_pos.mpr hgt⟩).ne'
      hzero_W
  have huy_eq : u_c ξ₀ = u y := by
    dsimp only [u_c, chartPullbackFn, ξ₀]; rw [L.symm_apply_apply, extChartAt_to_inv]
  rw [huy_eq] at huc_ξ₀
  have huy_nn : 0 ≤ u y := (hu_sub y (mem_ball_self ha)).1
  have hsq_uy : u y ^ 2 ≤ K_factor ^ 2 * ∫ ξ in ball ξ₀ R₁, u_c ξ ^ 2 ∂volume := by
    calc u y ^ 2 ≤ M_bound ^ 2 := pow_le_pow_left₀ huy_nn huc_ξ₀ 2
      _ = K_factor ^ 2 * √(∫ ξ in ball ξ₀ R₁, u_c ξ ^ 2 ∂volume) ^ 2 := mul_pow _ _ 2
      _ = K_factor ^ 2 * ∫ ξ in ball ξ₀ R₁, u_c ξ ^ 2 ∂volume := by
          rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have huc2_int_B : IntegrableOn (fun ξ ↦ u_c ξ ^ 2) (B : Set _) volume :=
    ((hu_c_cd.continuousOn.pow 2).mono hBcl).integrableOn_compact hB_cpt |>.mono_set subset_closure
  have hρ_uc2_int_B : IntegrableOn
      (fun ξ ↦ chartDensity (I := I) y ξ * chartPullbackFn (I := I) y (fun z ↦ u z ^ 2) ξ)
      (B : Set _) volume :=
    (((chartDensity_contDiffOn (I := I) y hcl_target).continuousOn.mul
      (hu_c_cd.continuousOn.pow 2)).mono hBcl).integrableOn_compact hB_cpt |>.mono_set
      subset_closure
  have hint_le_B : ∫ ξ in ball ξ₀ R₁, u_c ξ ^ 2 ∂volume ≤ ∫ ξ in B, u_c ξ ^ 2 ∂volume :=
    setIntegral_mono_set huc2_int_B (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hball_R₁)
  have hint_B_le_chart : ρ_min * ∫ ξ in B, u_c ξ ^ 2 ∂volume ≤
      ∫ z in chartOpen (I := I) y B, u z ^ 2 ∂riemannianVolume I M := by
    rw [setIntegral_chartOpen_eq (I := I) y B hB_target, ← integral_const_mul]
    refine setIntegral_mono_on (huc2_int_B.const_mul ρ_min) hρ_uc2_int_B B.isOpen.measurableSet
      fun ξ hξB ↦ ?_
    dsimp only [u_c, chartPullbackFn]
    exact mul_le_mul_of_nonneg_right (hρ_ge ξ (ball_subset_closedBall (hB_sub_r hξB)))
      (sq_nonneg _)
  have hint_chart_le_ball : ∫ z in chartOpen (I := I) y B, u z ^ 2 ∂riemannianVolume I M ≤
      ∫ z in ball y a, u z ^ 2 ∂riemannianVolume I M :=
    setIntegral_mono_set hu_int (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hU_sub_ball)
  have hdiv_le : ∫ ξ in B, u_c ξ ^ 2 ∂volume ≤
      (1 / ρ_min) * ∫ z in ball y a, u z ^ 2 ∂riemannianVolume I M := by
    rw [one_div_mul_eq_div, le_div_iff₀' hρ_min_pos]
    exact hint_B_le_chart.trans hint_chart_le_ball
  calc u y ^ 2 ≤ K_factor ^ 2 * ∫ ξ in B, u_c ξ ^ 2 ∂volume :=
        hsq_uy.trans (mul_le_mul_of_nonneg_left hint_le_B (sq_nonneg _))
    _ ≤ K_factor ^ 2 * ((1 / ρ_min) * ∫ z in ball y a, u z ^ 2 ∂riemannianVolume I M) :=
        mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg _)
    _ = (K_factor ^ 2 / ρ_min) * ∫ z in ball y a, u z ^ 2 ∂riemannianVolume I M := by ring

end InteriorSmoothnessAndSubharmonic
end PaperLib.ProbabilityTheory
end
end
