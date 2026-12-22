/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeSobolev
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra
import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
import PaperLib.Geometry.Riemannian.HodgeCompactness
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Weitzenbock
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# Spectral Theory of the Laplace–Beltrami Operator on Closed Riemannian Manifolds

This module develops the foundational spectral theory of the Laplace–Beltrami operator
`TauCeti.Manifold.laplaceBeltrami` on compact connected boundaryless Riemannian manifolds,
built on `HodgeSobolev`, `HodgeCompactness`, `SobolevCalculus.Elliptic`, and
`TauCeti.Analysis.InnerProductSpace.Variational`.

## Main declarations

* `TauCeti.exists_smoothForm_of_weak_hodgeLaplacian_eigenform`: weak `L²` eigenforms of the
  Hodge Laplacian on a closed oriented Riemannian manifold are represented by smooth eigenforms.
* `TauCeti.Manifold.firstLaplaceEigenvalue`: the first positive Laplace–Beltrami eigenvalue,
  defined as the infimum of `∫ ‖∇ f‖² / ∫ f²` over nonzero smooth mean-zero functions.
* `TauCeti.Manifold.firstLaplaceEigenvalue_def`, `firstLaplaceEigenvalue_nonneg`,
  `firstLaplaceEigenvalue_le_rayleighQuotient`, `firstLaplaceEigenvalue_le_of_isEigenfunction`,
  `firstLaplaceEigenvalue_mul_integral_sq_le`, `exists_smooth_mean_zero_ne_zero`:
  variational API and sharp Poincaré inequality.
* `TauCeti.Manifold.pos_of_isEigenfunction_mean_zero`,
  `TauCeti.Manifold.exists_firstEigenfunction_laplaceBeltrami`,
  `TauCeti.Manifold.firstLaplaceEigenvalue_pos`: attainment by a nonzero smooth mean-zero
  eigenfunction and strict positivity on a closed connected oriented manifold of dimension `m ≥ 1`.
* `TauCeti.Manifold.le_firstLaplaceEigenvalue_of_forall_eigenvalue_ge`,
  `TauCeti.Manifold.mul_integral_sq_le_integral_norm_sq_mgradient_of_eigenvalue_ge`:
  eigenvalue-to-Poincaré transfer from any uniform lower bound on smooth mean-zero eigenfunctions.
* `TauCeti.Manifold.firstLaplaceEigenvalue_rescale_const`: constant metric rescaling law
  `λ₁(c g) = c⁻¹ λ₁(g)` for `c > 0` (complementing
  `Bundle.ContMDiffRiemannianMetric.laplaceBeltrami_rescale_const`).
* `TauCeti.Manifold.firstLaplaceEigenvalue_of_riemannianIsometry`: invariance of
  `firstLaplaceEigenvalue` under smooth Riemannian isometries.

## References

* Mingwei Wang, Xiaokui Yang, *First eigenvalue estimates on complete Kähler manifolds*,
  arXiv:2507.09203 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module PaperLib Set
open scoped ContDiff Manifold InnerProductSpace Topology ENNReal SchwartzMap
  BesselPotentialSpace Real

namespace TauCeti

/-! ### Section 1: Weak eigenform elliptic regularity -/

section WeakEigenformRegularity

variable {m k : ℕ}

private theorem besselPotential_inclusion_injective {r s : ℝ} (h : r ≤ s) :
    Function.Injective
      (BesselPotentialSpace.inclusion (E := CoordinateSpace m) (G := FormFiber m k) (p := 2) h) :=
  fun u v huv ↦ BesselPotentialSpace.ext <| by
    rw [← BesselPotentialSpace.toDistr_inclusion h u,
      ← BesselPotentialSpace.toDistr_inclusion h v, huv]

private theorem inclusion_smulLeftCLM {r s : ℝ} (h : r ≤ s) (φ : 𝓢(CoordinateSpace m, ℂ))
    (u : H^{s}(CoordinateSpace m, FormFiber m k)) :
    BesselPotentialSpace.inclusion h (BesselPotentialSpace.smulLeftCLM s φ u) =
      BesselPotentialSpace.smulLeftCLM r φ (BesselPotentialSpace.inclusion h u) :=
  BesselPotentialSpace.ext <| by
    simp [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_smulLeftCLM]

private theorem smulLeftCLM_smulLeftCLM_of_eq_one (s : ℝ)
    (φ ψ : 𝓢(CoordinateSpace m, ℂ)) (h : ∀ y, φ y ≠ 0 → ψ y = 1)
    (u : H^{s}(CoordinateSpace m, FormFiber m k)) :
    BesselPotentialSpace.smulLeftCLM s φ (BesselPotentialSpace.smulLeftCLM s ψ u) =
      BesselPotentialSpace.smulLeftCLM s φ u := by
  refine BesselPotentialSpace.ext <| DFunLike.ext _ _ fun ζ ↦ ?_
  simp only [BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1; refine SchwartzMap.ext fun y ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, smul_eq_mul]
  by_cases hφ : φ y = 0 <;> simp [hφ, h y]

private def singleSchwartz (s : FormIdx m k) (ψ : 𝓢(CoordinateSpace m, ℂ)) :
    𝓢(CoordinateSpace m, FormFiber m k) :=
  SchwartzMap.postcompCLM
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (EuclideanSpace.single s (1 : ℂ)))
    ψ

private theorem exists_smooth_rep_of_sobolev_lifts
    (v₀ : H^{0}(CoordinateSpace m, FormFiber m k))
    (hlift : ∀ j : ℕ, ∃ w : H^{(j : ℝ)}(CoordinateSpace m, FormFiber m k),
      BesselPotentialSpace.inclusion (Nat.cast_nonneg j) w = v₀) :
    ∃ g : CoordinateSpace m → FormFiber m k,
      ContDiff ℝ ∞ g ∧ (v₀.toLp : CoordinateSpace m → FormFiber m k) =ᵐ[volume] g := by
  have hCN : ∀ N : ℕ, ∃ g : CoordinateSpace m → FormFiber m k,
      ContDiff ℝ N g ∧ (v₀.toLp : CoordinateSpace m → FormFiber m k) =ᵐ[volume] g := fun N ↦ by
    obtain ⟨w, hw⟩ := hlift (m + N + 1)
    have hd :
        (v₀.toLp : TemperedDistribution (CoordinateSpace m) (FormFiber m k)) = w.toDistr := by
      have h0 :
          v₀.toDistr = (v₀.toLp : TemperedDistribution (CoordinateSpace m) (FormFiber m k)) := by
        simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using
          v₀.bessel_toDistr_eq_toLp
      rw [← h0, ← hw, BesselPotentialSpace.toDistr_inclusion]
    refine (hd ▸ w.memSobolev_toDistr).exists_contDiff_ae_eq ?_
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  obtain ⟨g, hg0, hgae⟩ := hCN 0
  refine ⟨g, contDiff_infty.2 fun N ↦ ?_, hgae⟩
  obtain ⟨gN, hgN, hgNae⟩ := hCN N
  rwa [(hg0.continuous.ae_eq_iff_eq volume hgN.continuous).1 (hgae.symm.trans hgNae)]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {l : ℕ} {o : Manifold.Orientation I M (Fin m)}

private theorem toDistr_weightSchwartz_apply [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) (r : ℝ) (η : SmoothForm I M ℝ k)
    (ψ : 𝓢(CoordinateSpace m, ℂ)) (s : FormIdx m k) :
    ((SchwartzMap.toBesselPotentialSpaceCLM r 2 (weightSchwartz c hkl η)).toDistr ψ) s =
      (hodgeInner o η (testForm c (fiberRe m k) (singleSchwartz s ψ)) : ℂ) +
        Complex.I * (hodgeInner o η (testForm c (fiberIm m k) (singleSchwartz s ψ)) : ℂ) := by
  let w := weightSchwartz c hkl η
  let v := singleSchwartz s ψ
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  have hint : Integrable (fun y ↦ ψ y • w y) := by
    have hEq' : (fun y ↦ ψ y • w y) =
        ⇑(SchwartzMap.smulLeftCLM (FormFiber m k) (ψ : CoordinateSpace m → ℂ) w) :=
      funext fun y ↦ (SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth w y).symm
    rw [hEq']
    exact (SchwartzMap.smulLeftCLM (FormFiber m k) (ψ : CoordinateSpace m → ℂ) w).integrable
  change (EuclideanSpace.proj s) (∫ y, ψ y • w y) = _
  rw [← (EuclideanSpace.proj s).integral_comp_comm hint]
  have hsupp : ∀ y ∉ Metric.closedBall c.center (7 * c.R / 16), w y = 0 := fun y hy ↦ by
    have hb0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this; exact hy this
    ext t; simp [w, weightSchwartz_apply, hb0]
  have hdot_int (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ)) :
      Integrable (fun y ↦ ∑ t : FormIdx m k, (w y t).re * T (v y) t) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c.center (7 * c.R / 16))
        fun y hy ↦ by by_contra hnot; apply hy; simp [hsupp y hnot])
  have hre_int := hdot_int (fiberRe m k)
  have him_int := hdot_int (fiberIm m k)
  have hEq : (fun y ↦ (EuclideanSpace.proj s) (ψ y • w y)) =
      fun y ↦ Complex.ofRealCLM (∑ t : FormIdx m k, (w y t).re * fiberRe m k (v y) t) +
        Complex.I * Complex.ofRealCLM (∑ t : FormIdx m k, (w y t).re * fiberIm m k (v y) t) := by
    funext y; simp only [Complex.ofRealCLM_apply]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum : ∑ t : FormIdx m k,
          (((w y t).re : ℂ) * (fiberRe m k (v y) t : ℂ) +
            Complex.I * (((w y t).re : ℂ) * (fiberIm m k (v y) t : ℂ))) =
        ∑ t : FormIdx m k, w y t * v y t :=
      Finset.sum_congr rfl fun t _ ↦ by
        have hw_im : (w y t).im = 0 := by simp [w, weightSchwartz_apply, realToFiber_apply]
        apply Complex.ext <;> simp [hw_im, fiberRe_apply, fiberIm_apply]
    rw [hsum]
    have hsingle : ∑ t : FormIdx m k, w y t * v y t = ψ y * w y s := by
      have hterm : ∀ t, w y t * v y t = if t = s then ψ y * w y s else 0 := fun t ↦ by
        simp only [v, singleSchwartz, SchwartzMap.postcompCLM_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.single_apply]
        split_ifs with hts <;> simp [hts, mul_comm]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsingle]; simp
  rw [hEq, integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int]
  simp only [Complex.ofRealCLM_apply]
  rw [integral_weightSchwartz_dot_eq_hodgeInner c hkl η (fiberRe m k) v,
    integral_weightSchwartz_dot_eq_hodgeInner c hkl η (fiberIm m k) v]

/-- Compactly supported order-`0` matrix multiplier symbol representing `u ↦ W(y) u` on the
neighborhood where `bumpLoc c = 1`. -/
private def weightOpSymbol (c : HodgeChart I o) (hkl : k + l = m) :
    Symbol m (FormFiber m k) (FormFiber m k) 0 :=
  Symbol.ofSpatial
    (fun y ↦ complexifyCLM m k k (bumpLoc c y • (bumpCut c y • c.weightMat k y)))
    ((complexifyCLM m k k).contDiff.comp ((bumpLoc c).contDiff.fun_smul
      (contDiff_bump_smul (bumpCut c) (by rw [bumpCut_rOut]; linarith [c.hR_pos])
        (c.contDiffOn_weightMat hkl))))

private theorem coefficient_weightOpSymbol (c : HodgeChart I o) (hkl : k + l = m)
    (p : CoordinateSpace m × CoordinateSpace m) :
    (weightOpSymbol c hkl).coefficient p =
      complexifyCLM m k k (bumpLoc c p.1 • (bumpCut c p.1 • c.weightMat k p.1)) :=
  Symbol.coefficient_ofSpatial _ _ p

private theorem hasCompactSpatialSupport_weightOpSymbol (c : HodgeChart I o) (hkl : k + l = m) :
    (weightOpSymbol c hkl).HasCompactSpatialSupport := by
  rw [weightOpSymbol, Symbol.hasCompactSpatialSupport_ofSpatial_iff]
  exact HasCompactSupport.of_support_subset_isCompact (bumpLoc c).hasCompactSupport.isCompact
    fun y hy ↦ by
      by_contra hnot
      apply hy
      simp [image_eq_zero_of_notMem_tsupport hnot]

private theorem quantizeSobolev_weightOpSymbol_coordSchwartz (c : HodgeChart I o)
    (hkl : k + l = m) (φ : SmoothForm I M ℝ k) :
    (weightOpSymbol c hkl).quantizeSobolev (hasCompactSpatialSupport_weightOpSymbol c hkl) 0
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (coordSchwartz c (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
            (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) φ)) =
      SchwartzMap.toBesselPotentialSpaceCLM (0 - 0) 2 (weightSchwartz c hkl φ) := by
  refine BesselPotentialSpace.ext <| DFunLike.ext _ _ fun ψ ↦ ?_
  rw [Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (.of_forall fun y ↦ congrArg (ψ y • ·) ?_)
  have hcoeff : (weightOpSymbol c hkl).coefficient =
      fun p : CoordinateSpace m × CoordinateSpace m ↦
        complexifyCLM m k k (bumpLoc c p.1 • (bumpCut c p.1 • c.weightMat k p.1)) :=
    funext (coefficient_weightOpSymbol c hkl)
  rw [hcoeff, quantizeSchwartzValue_comp_fst
      (fun y ↦ complexifyCLM m k k (bumpLoc c y • (bumpCut c y • c.weightMat k y))) _ y,
    weightSchwartz_apply]
  by_cases hloc : y ∈ Metric.closedBall c.center (7 * c.R / 16)
  · have hblend1 : bumpBlend c y = 1 := (bumpBlend c).one_of_mem_closedBall
      (by rw [bumpBlend_rIn]
          exact Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hloc)
    have hcut1 : bumpCut c y = 1 := (bumpCut c).one_of_mem_closedBall
      (by rw [bumpCut_rIn]
          exact Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hloc)
    rw [coordSchwartz_apply, hblend1, hcut1, one_smul, one_smul, map_smul, smul_apply,
      complexifyCLM_realToFiber]
  · have h0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this
      exact hloc this
    simp [h0]

private theorem quantizeSobolev_localSymbol_localizeH_eq_eigen
    [BoundarylessManifold I M] [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) (u : HodgeL2 o hkl) (lam : ℝ)
    (hweak : ∀ φ : SmoothForm I M ℝ k,
      ⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ = lam * ⟪u, toH o hkl φ⟫_ℝ) :
    let u₀ := localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
      (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) u
    (c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 0 u₀ =
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) - 2 ≤ 0 - 0)
        ((lam : ℂ) •
          (weightOpSymbol c hkl).quantizeSobolev
            (hasCompactSpatialSupport_weightOpSymbol c hkl) 0 u₀) := by
  intro u₀
  refine BesselPotentialSpace.ext <| DFunLike.ext _ _ fun ψ ↦ ?_
  have hcont_eval (r : ℝ) : Continuous
      (fun w : H^{r}(CoordinateSpace m, FormFiber m k) ↦ w.toDistr ψ) := by
    have hEq : (fun w : H^{r}(CoordinateSpace m, FormFiber m k) ↦ w.toDistr ψ) =
        (((ContinuousLinearMap.lsmul ℂ ℂ).flip.besselPotentialPairing r 2 2).flip
          (SchwartzMap.toBesselPotentialSpaceCLM (-r) 2 ψ)) :=
      funext fun w ↦ BesselPotentialSpace.toDistr_apply_eq_besselPotentialPairing 2 w ψ
    rw [hEq]
    exact ContinuousLinearMap.continuous _
  rw [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_smul, smul_apply]
  ext s
  have hL_coord :
      (((c.localSymbol hkl).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_localSymbol hkl) 0 u₀).toDistr ψ) s =
        (⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl
            (testForm c (fiberRe m k) (singleSchwartz s ψ)))⟫_ℝ : ℂ) +
        Complex.I * (⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl
            (testForm c (fiberIm m k) (singleSchwartz s ψ)))⟫_ℝ : ℂ) := by
    have hcontL : Continuous (fun v : HodgeL2 o hkl ↦
        (((c.localSymbol hkl).toSymbol.quantizeSobolev
            (c.hasCompactSpatialSupport_localSymbol hkl) 0
            (localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
              (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) v)
          ).toDistr ψ) s) :=
      (EuclideanSpace.proj s).continuous.comp <| (hcont_eval (0 - 2)).comp <|
        (((c.localSymbol hkl).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_localSymbol hkl) 0).continuous.comp
          (ContinuousLinearMap.continuous _))
    dsimp only [u₀]
    refine (denseRange_toH o hkl).induction_on u (isClosed_eq hcontL (by fun_prop)) fun φ ↦ ?_
    rw [localizeH_toH, quantizeSobolev_localSymbol_coordSchwartz c hkl 0 φ,
      toDistr_weightSchwartz_apply c hkl (0 - 2) _ ψ s, inner_toH, inner_toH,
      hodgeInner_hodgeLaplacian_comm o hkl φ, hodgeInner_hodgeLaplacian_comm o hkl φ]
  have hR_coord :
      (((weightOpSymbol c hkl).quantizeSobolev
          (hasCompactSpatialSupport_weightOpSymbol c hkl) 0 u₀).toDistr ψ) s =
        (⟪u, toH o hkl (testForm c (fiberRe m k) (singleSchwartz s ψ))⟫_ℝ : ℂ) +
        Complex.I * (⟪u, toH o hkl (testForm c (fiberIm m k) (singleSchwartz s ψ))⟫_ℝ : ℂ) := by
    have hcontR : Continuous (fun v : HodgeL2 o hkl ↦
        (((weightOpSymbol c hkl).quantizeSobolev
            (hasCompactSpatialSupport_weightOpSymbol c hkl) 0
            (localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
              (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) v)
          ).toDistr ψ) s) :=
      (EuclideanSpace.proj s).continuous.comp <| (hcont_eval (0 - 0)).comp <|
        (((weightOpSymbol c hkl).quantizeSobolev
          (hasCompactSpatialSupport_weightOpSymbol c hkl) 0).continuous.comp
          (ContinuousLinearMap.continuous _))
    dsimp only [u₀]
    refine (denseRange_toH o hkl).induction_on u (isClosed_eq hcontR (by fun_prop)) fun φ ↦ ?_
    rw [localizeH_toH, quantizeSobolev_weightOpSymbol_coordSchwartz c hkl φ,
      toDistr_weightSchwartz_apply c hkl (0 - 0) φ ψ s, inner_toH, inner_toH]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [hL_coord, hR_coord, hweak, hweak]
  push_cast
  ring

private theorem quantizeSobolev_localSymbol_smulLeftCLM_zero
    (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (w : H^{0}(CoordinateSpace m, FormFiber m k)) :
    (c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 0
        (BesselPotentialSpace.smulLeftCLM 0 (realToComplexSchwartz η hη hηs) w) =
      BesselPotentialSpace.smulLeftCLM (0 - 2) (realToComplexSchwartz η hη hηs)
        ((c.localSymbol hkl).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_localSymbol hkl) 0 w) +
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) - 2 ≤ 0 - 1)
        ((c.commSymbol hkl η hη).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0 w) := by
  let ηC := realToComplexSchwartz η hη hηs
  let ηR : 𝓢(CoordinateSpace m, ℝ) := hηs.toSchwartzMap hη
  let T₁ : H^{0}(CoordinateSpace m, FormFiber m k) →L[ℂ]
      H^{0 - 2}(CoordinateSpace m, FormFiber m k) :=
    ((c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 0
      ).comp (BesselPotentialSpace.smulLeftCLM 0 ηC)
  let T₂ : H^{0}(CoordinateSpace m, FormFiber m k) →L[ℂ]
      H^{0 - 2}(CoordinateSpace m, FormFiber m k) :=
    (BesselPotentialSpace.smulLeftCLM (0 - 2) ηC).comp
      ((c.localSymbol hkl).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_localSymbol hkl) 0) +
    (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) - 2 ≤ 0 - 1)).comp
      ((c.commSymbol hkl η hη).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0)
  suffices hT : T₁ = T₂ from DFunLike.congr_fun hT w
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext <| DFunLike.ext _ _ fun φ ↦ ?_
  simp only [T₁, T₂, add_apply, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
    smulLeftCLM_toBesselPotentialSpaceCLM,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  have hsm_eq : SchwartzMap.smulLeftCLM (FormFiber m k) (ηC : CoordinateSpace m → ℂ) u =
      SchwartzMap.smulLeftCLM (FormFiber m k) (ηR : CoordinateSpace m → ℝ) u :=
    SchwartzMap.ext fun x ↦ by
      rw [SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply ηR.hasTemperateGrowth]
      simp [ηC, ηR]
  have hint1 : Integrable (fun x ↦
      (SchwartzMap.smulLeftCLM ℂ (ηC : CoordinateSpace m → ℂ) φ) x •
        quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u x) :=
    ((SchwartzMap.smulLeftCLM ℂ (ηC : CoordinateSpace m → ℂ) φ).continuous.fun_smul
      (c.continuous_quantizeSchwartzValue_localSymbol hkl u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηs.isCompact fun x hx ↦ by
        by_contra hnot; apply hx; dsimp only
        rw [SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth]
        simp [ηC, image_eq_zero_of_notMem_tsupport hnot])
  have hint2 : Integrable (fun x ↦
      φ x • quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u x) :=
    (φ.continuous.fun_smul (c.continuous_quantizeSchwartzValue_commSymbol
      hkl η hη hηs u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηs.isCompact fun x hx ↦ by
        by_contra hnot; apply hx; dsimp only
        rw [c.quantizeSchwartzValue_commSymbol_eq_zero_of_notMem_tsupport hkl η hη hηs u hnot,
          smul_zero])
  rw [hsm_eq, ← integral_add hint1 hint2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [c.quantizeSchwartzValue_localSymbol_smul_real hkl η hη hηs u x, smul_add,
    SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth]
  simp only [ηC, realToComplexSchwartz_apply, smul_eq_mul, mul_smul,
    ← Complex.coe_algebraMap, algebraMap_smul, smul_comm (φ x) (η x)]

private theorem quantizeSobolev_weightOpSymbol_smulLeftCLM_zero
    (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (w : H^{0}(CoordinateSpace m, FormFiber m k)) :
    (weightOpSymbol c hkl).quantizeSobolev (hasCompactSpatialSupport_weightOpSymbol c hkl) 0
        (BesselPotentialSpace.smulLeftCLM 0 (realToComplexSchwartz η hη hηs) w) =
      BesselPotentialSpace.smulLeftCLM (0 - 0) (realToComplexSchwartz η hη hηs)
        ((weightOpSymbol c hkl).quantizeSobolev
          (hasCompactSpatialSupport_weightOpSymbol c hkl) 0 w) := by
  let ηC := realToComplexSchwartz η hη hηs
  suffices hT : ((weightOpSymbol c hkl).quantizeSobolev
      (hasCompactSpatialSupport_weightOpSymbol c hkl) 0).comp
      (BesselPotentialSpace.smulLeftCLM 0 ηC) =
    (BesselPotentialSpace.smulLeftCLM (0 - 0) ηC).comp
      ((weightOpSymbol c hkl).quantizeSobolev
        (hasCompactSpatialSupport_weightOpSymbol c hkl) 0) from DFunLike.congr_fun hT w
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext <| DFunLike.ext _ _ fun φ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
    TemperedDistribution.smulLeftCLM_apply_apply, smulLeftCLM_toBesselPotentialSpaceCLM,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hcoeff : (weightOpSymbol c hkl).coefficient =
      fun p : CoordinateSpace m × CoordinateSpace m ↦
        complexifyCLM m k k (bumpLoc c p.1 • (bumpCut c p.1 • c.weightMat k p.1)) :=
    funext (coefficient_weightOpSymbol c hkl)
  rw [hcoeff,
    quantizeSchwartzValue_comp_fst
      (fun y ↦ complexifyCLM m k k (bumpLoc c y • (bumpCut c y • c.weightMat k y))) _ x,
    quantizeSchwartzValue_comp_fst
      (fun y ↦ complexifyCLM m k k (bumpLoc c y • (bumpCut c y • c.weightMat k y))) u x,
    SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply ηC.hasTemperateGrowth, map_smul,
    smul_smul, smul_smul, mul_comm (φ x) (ηC x), smul_eq_mul]

private theorem quantizeSobolev_commSymbol_smulLeftCLM_zero
    (c : HodgeChart I o) (hkl : k + l = m)
    (η ψ : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ)
    (h1 : ∀ x ∈ tsupport η, ∀ᶠ y in 𝓝 x, ψ y = 1)
    (w : H^{0}(CoordinateSpace m, FormFiber m k)) :
    (c.commSymbol hkl η hη).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0
        (BesselPotentialSpace.smulLeftCLM 0 (realToComplexSchwartz ψ hψ hψs) w) =
      (c.commSymbol hkl η hη).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0 w := by
  let ψC := realToComplexSchwartz ψ hψ hψs
  suffices hT : ((c.commSymbol hkl η hη).toSymbol.quantizeSobolev
      (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0).comp
      (BesselPotentialSpace.smulLeftCLM 0 ψC) =
    (c.commSymbol hkl η hη).toSymbol.quantizeSobolev
      (c.hasCompactSpatialSupport_commSymbol hkl hη hηs) 0 from DFunLike.congr_fun hT w
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext <| DFunLike.ext _ _ fun φ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smulLeftCLM_toBesselPotentialSpaceCLM,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  refine integral_congr_ae (.of_forall fun x ↦ congrArg (φ x • ·) ?_)
  by_cases hx : x ∈ tsupport η
  · refine c.quantizeSchwartzValue_commSymbol_congr_nhds hkl η hη hηs _ u ?_
    filter_upwards [h1 x hx] with y hy
    rw [SchwartzMap.smulLeftCLM_apply_apply ψC.hasTemperateGrowth]
    simp [ψC, hy]
  · rw [c.quantizeSchwartzValue_commSymbol_eq_zero_of_notMem_tsupport hkl η hη hηs _ hx,
      c.quantizeSchwartzValue_commSymbol_eq_zero_of_notMem_tsupport hkl η hη hηs u hx]

private theorem exists_sobolev_lift_smulLeftCLM_eigen
    (c : HodgeChart I o) (hkl : k + l = m) (hm : m ≠ 0) (lam : ℝ)
    (u₀ : H^{0}(CoordinateSpace m, FormFiber m k))
    (hPDE : (c.localSymbol hkl).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_localSymbol hkl) 0 u₀ =
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) - 2 ≤ 0 - 0)
        ((lam : ℂ) • (weightOpSymbol c hkl).quantizeSobolev
          (hasCompactSpatialSupport_weightOpSymbol c hkl) 0 u₀)) :
    ∀ (j : ℕ) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < 3 * c.R / 8 →
      ∀ (χ : ContDiffBump c.center), χ.rIn = r₁ → χ.rOut = r₂ →
        ∃ w : H^{(j : ℝ)}(CoordinateSpace m, FormFiber m k),
          BesselPotentialSpace.inclusion (Nat.cast_nonneg j) w =
            BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz χ) u₀ := by
  intro j
  induction j with
  | zero =>
    intro r₁ r₂ _ _ _ χ _ _
    exact ⟨BesselPotentialSpace.inclusion (by simp : ((0 : ℕ) : ℝ) ≤ 0)
      (BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz χ) u₀),
      BesselPotentialSpace.ext (by simp)⟩
  | succ j ih =>
    intro r₁ r₂ hr₁ hr₁₂ hr₂ χ hχIn hχOut
    let δ : ℝ := (3 * c.R / 8 - r₂) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let η : ContDiffBump c.center :=
      { rIn := r₂, rOut := r₂ + δ, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    let ψ : ContDiffBump c.center :=
      { rIn := r₂ + 2 * δ, rOut := r₂ + 5 * δ / 2, rIn_pos := by linarith,
        rIn_lt_rOut := by linarith }
    obtain ⟨w_j, hw_j⟩ := ih (r₂ + 2 * δ) (r₂ + 5 * δ / 2) (by linarith) (by linarith)
      (by dsimp only [δ]; linarith) ψ rfl rfl
    let ηC := bumpToComplexSchwartz η
    let ψC := bumpToComplexSchwartz ψ
    let χC := bumpToComplexSchwartz χ
    let v_j : H^{(j : ℝ)}(CoordinateSpace m, FormFiber m k) :=
      BesselPotentialSpace.smulLeftCLM (j : ℝ) ηC w_j
    have hbump_eq : ∀ b : ContDiffBump c.center,
        bumpToComplexSchwartz b = realToComplexSchwartz b b.contDiff b.hasCompactSupport :=
      fun b ↦ SchwartzMap.ext fun y ↦ by simp
    have hv_j0 : BesselPotentialSpace.inclusion (Nat.cast_nonneg j) v_j =
        BesselPotentialSpace.smulLeftCLM 0 ηC u₀ := by
      rw [inclusion_smulLeftCLM, hw_j]
      refine smulLeftCLM_smulLeftCLM_of_eq_one 0 ηC ψC (fun y hy ↦ ?_) u₀
      have hmem := tsupport_bumpToComplexSchwartz_subset η (subset_tsupport _ hy)
      simp [ψC, ψ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by linarith) hmem)]
    have hcomm_loc : (c.commSymbol hkl η η.contDiff).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport) 0 u₀ =
      (c.commSymbol hkl η η.contDiff).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport) 0
        (BesselPotentialSpace.smulLeftCLM 0 ψC u₀) := by
      dsimp only [ψC]; rw [hbump_eq]; symm
      refine quantizeSobolev_commSymbol_smulLeftCLM_zero c hkl η ψ η.contDiff η.hasCompactSupport
        ψ.contDiff ψ.hasCompactSupport (fun x hx ↦ ?_) u₀
      rw [η.tsupport_eq] at hx
      have hsub : r₂ + δ < r₂ + 2 * δ := by linarith
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball hsub hx)] with y hy
      exact ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    let f_j : H^{((j + 1 : ℕ) : ℝ) - 2}(CoordinateSpace m, FormFiber m k) :=
      BesselPotentialSpace.inclusion (by push_cast; linarith : ((j + 1 : ℕ) : ℝ) - 2 ≤ (j : ℝ) - 0)
        ((lam : ℂ) • (weightOpSymbol c hkl).quantizeSobolev
          (hasCompactSpatialSupport_weightOpSymbol c hkl) (j : ℝ) v_j) +
      BesselPotentialSpace.inclusion (by push_cast; linarith : ((j + 1 : ℕ) : ℝ) - 2 ≤ (j : ℝ) - 1)
        ((c.commSymbol hkl η η.contDiff).toSymbol.quantizeSobolev
          (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport) (j : ℝ) w_j)
    have hOp_eq : (c.localSymbol hkl).toSymbol.quantizeSobolev
        (c.hasCompactSpatialSupport_localSymbol hkl) (j : ℝ) v_j =
      BesselPotentialSpace.inclusion
        (by push_cast; linarith : (j : ℝ) - 2 ≤ ((j + 1 : ℕ) : ℝ) - 2) f_j := by
      refine besselPotential_inclusion_injective
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : (0 : ℝ) - 2 ≤ (j : ℝ) - 2) ?_
      have hL := DFunLike.congr_fun (Symbol.inclusion_comp_quantizeSobolev
        (c.hasCompactSpatialSupport_localSymbol hkl) (Nat.cast_nonneg (α := ℝ) j)) v_j
      have hW := DFunLike.congr_fun (Symbol.inclusion_comp_quantizeSobolev
        (hasCompactSpatialSupport_weightOpSymbol c hkl) (Nat.cast_nonneg (α := ℝ) j)) v_j
      have hC := DFunLike.congr_fun (Symbol.inclusion_comp_quantizeSobolev
        (c.hasCompactSpatialSupport_commSymbol hkl η.contDiff η.hasCompactSupport)
        (Nat.cast_nonneg (α := ℝ) j)) w_j
      simp only [ContinuousLinearMap.comp_apply] at hL hW hC
      rw [hL, hv_j0]
      dsimp only [ηC]
      rw [hbump_eq, quantizeSobolev_localSymbol_smulLeftCLM_zero c hkl
          η η.contDiff η.hasCompactSupport u₀, ← hbump_eq, hPDE]
      simp only [f_j, map_add, map_smul, BesselPotentialSpace.inclusion_inclusion]
      rw [← inclusion_smulLeftCLM, hbump_eq,
        ← quantizeSobolev_weightOpSymbol_smulLeftCLM_zero c hkl η η.contDiff η.hasCompactSupport u₀,
        ← hbump_eq, ← hv_j0, hcomm_loc, ← hw_j, ← hC,
        BesselPotentialSpace.inclusion_inclusion]
      have hW' := congrArg (BesselPotentialSpace.inclusion
        (by norm_num : (0 : ℝ) - 2 ≤ 0 - 0)) hW
      simp only [BesselPotentialSpace.inclusion_inclusion] at hW'
      rw [hW']
    have hχ_supp : tsupport (χC : CoordinateSpace m → ℂ) ⊆ Metric.ball c.center (3 * c.R / 8) :=
      (tsupport_bumpToComplexSchwartz_subset χ).trans
        (Metric.closedBall_subset_ball (by rw [hχOut]; exact hr₂))
    obtain ⟨w_next, hw_next⟩ :=
      ClassicalSymbol.exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq
        (c.isElliptic_ellipticSymbol hkl hm)
        (c.hasCompactSpatialSupport_localSymbol hkl)
        (hasCompactSupport_bumpToComplexSchwartz χ)
        (c.localSymbol_eventuallyEq_ellipticSymbol hkl hχ_supp)
        (by push_cast; linarith : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ)) hOp_eq
    refine ⟨w_next, ?_⟩
    calc BesselPotentialSpace.inclusion (Nat.cast_nonneg (j + 1)) w_next
        = BesselPotentialSpace.inclusion (Nat.cast_nonneg j)
            (BesselPotentialSpace.inclusion (by push_cast; linarith) w_next) := by
          rw [BesselPotentialSpace.inclusion_inclusion]
      _ = BesselPotentialSpace.smulLeftCLM 0 χC
            (BesselPotentialSpace.inclusion (Nat.cast_nonneg j) v_j) := by
          rw [hw_next, inclusion_smulLeftCLM]
      _ = BesselPotentialSpace.smulLeftCLM 0 χC u₀ := by
          rw [hv_j0]
          refine smulLeftCLM_smulLeftCLM_of_eq_one 0 χC ηC (fun y hy ↦ ?_) u₀
          have hmem : y ∈ Metric.closedBall c.center r₂ := by
            have := tsupport_bumpToComplexSchwartz_subset χ (subset_tsupport _ hy)
            rwa [hχOut] at this
          simp [ηC, η.one_of_mem_closedBall hmem]

/-- **Elliptic regularity for weak Hodge Laplacian eigenforms**: if `u : HodgeL2 o hkl` satisfies
`⟪u, toH (Δ φ)⟫ = lam * ⟪u, toH φ⟫` for every smooth `k`-form `φ`, then `u = toH α` for a smooth
`k`-form `α` solving `Δ α = lam • α`. -/
theorem exists_smoothForm_of_weak_hodgeLaplacian_eigenform
    [BoundarylessManifold I M] [CompactSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u : HodgeL2 o hkl) (lam : ℝ)
    (hweak : ∀ φ : SmoothForm I M ℝ k,
      ⟪u, toH o hkl (SmoothForm.hodgeLaplacian o hkl φ)⟫_ℝ = lam * ⟪u, toH o hkl φ⟫_ℝ) :
    ∃ α : SmoothForm I M ℝ k, toH o hkl α = u ∧ SmoothForm.hodgeLaplacian o hkl α = lam • α := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨cov⟩ := exists_hodgeCover o
  let θ₁ : ∀ i : Fin cov.N, ContDiffBump (cov.chart i).center := fun i ↦
    { rIn := (cov.chart i).R / 4, rOut := 5 * (cov.chart i).R / 16,
      rIn_pos := by linarith [(cov.chart i).hR_pos],
      rIn_lt_rOut := by linarith [(cov.chart i).hR_pos] }
  let θ₂ : ∀ i : Fin cov.N, ContDiffBump (cov.chart i).center := fun i ↦
    { rIn := (cov.chart i).R / 8, rOut := 3 * (cov.chart i).R / 16,
      rIn_pos := by linarith [(cov.chart i).hR_pos],
      rIn_lt_rOut := by linarith [(cov.chart i).hR_pos] }
  have hchart_rep : ∀ i : Fin cov.N, ∃ u_i : 𝓢(CoordinateSpace m, FormFiber m k),
      localizeH (cov.chart i) hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * (cov.chart i).R / 16)
        (by linarith [(cov.chart i).hR_pos]) (by rw [(θ₂ i).tsupport_eq]) u =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2 u_i := fun i ↦ by
    let c := cov.chart i
    let u₀ := localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
      (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) u
    have hPDE := quantizeSobolev_localSymbol_localizeH_eq_eigen c hkl u lam hweak
    obtain ⟨g, hg_sm, hg_ae⟩ := exists_smooth_rep_of_sobolev_lifts _ fun j ↦
      exists_sobolev_lift_smulLeftCLM_eigen c hkl (NeZero.ne m) lam u₀ hPDE
        j (c.R / 4) (5 * c.R / 16) (by linarith [c.hR_pos]) (by linarith [c.hR_pos])
        (by linarith [c.hR_pos]) (θ₁ i) rfl rfl
    let u_i : 𝓢(CoordinateSpace m, FormFiber m k) :=
      HasCompactSupport.toSchwartzMap (f := fun y ↦ θ₂ i y • g y)
        ((θ₂ i).hasCompactSupport.smul_right) ((θ₂ i).contDiff.fun_smul hg_sm)
    refine ⟨u_i, ?_⟩
    have hloc_eq : localizeH c hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * c.R / 16)
        (by linarith [c.hR_pos]) (by rw [(θ₂ i).tsupport_eq]) u =
      BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₂ i))
        (BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i)) u₀) := by
      let L₂ := localizeH c hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * c.R / 16)
        (by linarith [c.hR_pos]) (by rw [(θ₂ i).tsupport_eq])
      let L₁ := localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
        (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut])
      let M₂ := BesselPotentialSpace.smulLeftCLM (E := CoordinateSpace m) (F := FormFiber m k) 0
        (bumpToComplexSchwartz (θ₂ i))
      let M₁ := BesselPotentialSpace.smulLeftCLM (E := CoordinateSpace m) (F := FormFiber m k) 0
        (bumpToComplexSchwartz (θ₁ i))
      change L₂ u = M₂ (M₁ (L₁ u))
      have hcontR : Continuous (fun v : HodgeL2 o hkl ↦ M₂ (M₁ (L₁ v))) :=
        M₂.continuous.comp (M₁.continuous.comp L₁.continuous)
      refine (denseRange_toH o hkl).induction_on u (isClosed_eq L₂.continuous hcontR) fun φ ↦ ?_
      change L₂ (toH o hkl φ) = M₂ (M₁ (L₁ (toH o hkl φ)))
      dsimp only [L₂, L₁, M₂, M₁]
      rw [localizeH_toH, localizeH_toH, smulLeftCLM_toBesselPotentialSpaceCLM,
        smulLeftCLM_toBesselPotentialSpaceCLM]
      congr 1; refine SchwartzMap.ext fun y ↦ ?_
      rw [SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (θ₂ i)).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (θ₁ i)).hasTemperateGrowth,
        bumpToComplexSchwartz_apply, bumpToComplexSchwartz_apply, coordSchwartz_apply,
        coordSchwartz_apply]
      by_cases hy : y ∈ Metric.closedBall c.center (3 * c.R / 16)
      · have h1 : θ₁ i y = 1 := (θ₁ i).one_of_mem_closedBall
          (Metric.closedBall_subset_closedBall (by dsimp only [θ₁, c]; linarith [c.hR_pos]) hy)
        have hb : bumpBlend c y = 1 := by
          refine (bumpBlend c).one_of_mem_closedBall ?_
          rw [bumpBlend_rIn]
          exact Metric.closedBall_subset_closedBall (by dsimp only [c]; linarith [c.hR_pos]) hy
        simp [h1, hb, ← Complex.coe_algebraMap, algebraMap_smul]
      · have h0 : θ₂ i y = 0 := by
          by_contra hne
          have : y ∈ tsupport (θ₂ i) := subset_tsupport _ hne
          rw [(θ₂ i).tsupport_eq] at this; exact hy this
        simp [h0]
    rw [hloc_eq]
    refine BesselPotentialSpace.ext <| DFunLike.ext _ _ fun ψ ↦ ?_
    have h0 :
        (BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i)) u₀).toDistr =
        ((BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i)) u₀).toLp :
          TemperedDistribution (CoordinateSpace m) (FormFiber m k)) := by
      simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using
        BesselPotentialSpace.bessel_toDistr_eq_toLp
          (BesselPotentialSpace.smulLeftCLM 0 (bumpToComplexSchwartz (θ₁ i)) u₀)
    rw [BesselPotentialSpace.toDistr_smulLeftCLM, TemperedDistribution.smulLeftCLM_apply_apply,
      h0, Lp.toTemperedDistribution_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with y hy
    rw [SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (θ₂ i)).hasTemperateGrowth,
      bumpToComplexSchwartz_apply, hy]
    simp only [u_i, HasCompactSupport.toSchwartzMap_toFun, smul_eq_mul, mul_smul,
      ← Complex.coe_algebraMap, algebraMap_smul]
    exact smul_comm (θ₂ i y) (ψ y) (g y)
  choose u_chart hu_chart using hchart_rep
  let α : SmoothForm I M ℝ k :=
    ∑ i : Fin cov.N, (cov.chart i).coordToForm
      (bumpForRadius (cov.chart i) (r := (cov.chart i).R / 8)
        (by linarith [(cov.chart i).hR_pos]))
      (bumpForRadius_rOut_lt _ _)
      (fun y ↦ cov.weight i y • fiberRe m k (u_chart i y))
      ((cov.hweight_smooth i).fun_smul ((fiberRe m k).contDiff.comp (u_chart i).smooth'))
  have hα : toH o hkl α = u := by
    rw [map_sum]
    have hterm : ∀ i : Fin cov.N,
        toH o hkl ((cov.chart i).coordToForm
          (bumpForRadius (cov.chart i) (r := (cov.chart i).R / 8)
            (by linarith [(cov.chart i).hR_pos]))
          (bumpForRadius_rOut_lt _ _)
          (fun y ↦ cov.weight i y • fiberRe m k (u_chart i y))
          ((cov.hweight_smooth i).fun_smul ((fiberRe m k).contDiff.comp (u_chart i).smooth'))) =
        reconstructH (cov.chart i) hkl (cov.weight i) (cov.hweight_smooth i)
          (by linarith [(cov.chart i).hR_pos]) (cov.hweight_supp i)
          (localizeH (cov.chart i) hkl (θ₂ i) (θ₂ i).contDiff (r := 3 * (cov.chart i).R / 16)
            (by linarith [(cov.chart i).hR_pos]) (by rw [(θ₂ i).tsupport_eq]) u) := fun i ↦ by
      rw [hu_chart i, reconstructH_toBesselPotentialSpaceCLM]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    exact sum_reconstructH_localizeH cov hkl (fun i ↦ θ₂ i) (fun i ↦ (θ₂ i).contDiff)
      (fun i ↦ 3 * (cov.chart i).R / 16) (fun i ↦ by linarith [(cov.chart i).hR_pos])
      (fun i ↦ by rw [(θ₂ i).tsupport_eq])
      (fun i y hy ↦ (θ₂ i).one_of_mem_closedBall hy) u
  refine ⟨α, hα, toH_injective o hkl ?_⟩
  have hdiff_zero : toH o hkl (SmoothForm.hodgeLaplacian o hkl α - lam • α) = 0 := by
    have hinner0 (d : SmoothForm I M ℝ k) :
        ⟪toH o hkl (SmoothForm.hodgeLaplacian o hkl α - lam • α), toH o hkl d⟫_ℝ = 0 := by
      rw [map_sub, map_smul, inner_sub_left, inner_smul_left, inner_toH,
        hodgeInner_hodgeLaplacian_comm o hkl α d, ← inner_toH o hkl, hα, hweak d]
      simp
    exact norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      rw [← real_inner_self_eq_norm_sq]; exact hinner0 _
  rwa [map_sub, sub_eq_zero] at hdiff_zero

end WeakEigenformRegularity

/-! ### Section 2: Rayleigh quotient and the first positive Laplace–Beltrami eigenvalue -/

namespace Manifold

section FirstEigenvalueDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **first positive Laplace–Beltrami eigenvalue** of a Riemannian manifold `M`, defined as
the infimum of the Rayleigh quotient `∫ ‖∇ f‖² / ∫ f²` over all nonzero smooth mean-zero
functions `f : M → ℝ`. -/
@[expose] def firstLaplaceEigenvalue : ℝ :=
  sInf { r : ℝ | ∃ (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
    (∫ x, f x ∂riemannianVolume I M = 0) ∧ (∃ x, f x ≠ 0) ∧
    r = (∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M) /
          (∫ x, f x ^ 2 ∂riemannianVolume I M) }

/-- Definitional unfolding of `firstLaplaceEigenvalue`. -/
theorem firstLaplaceEigenvalue_def :
    firstLaplaceEigenvalue I M =
      sInf { r : ℝ | ∃ (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
        (∫ x, f x ∂riemannianVolume I M = 0) ∧ (∃ x, f x ≠ 0) ∧
        r = (∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M) /
              (∫ x, f x ^ 2 ∂riemannianVolume I M) } :=
  rfl

/-- Every Rayleigh quotient is nonnegative, so `0 ≤ firstLaplaceEigenvalue I M`. -/
theorem firstLaplaceEigenvalue_nonneg : 0 ≤ firstLaplaceEigenvalue I M := by
  rw [firstLaplaceEigenvalue_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ div_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

end FirstEigenvalueDef

section FirstEigenvalueBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Upper bound on `firstLaplaceEigenvalue` by the Rayleigh quotient of any nonzero smooth
mean-zero function. -/
theorem firstLaplaceEigenvalue_le_rayleighQuotient [LindelofSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hmean : ∫ x, f x ∂riemannianVolume I M = 0) (hnz : ∃ x, f x ≠ 0) :
    firstLaplaceEigenvalue I M ≤
      (∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M) /
        (∫ x, f x ^ 2 ∂riemannianVolume I M) :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ div_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)⟩
    ⟨f, hf, hmean, hnz, rfl⟩

/-- Sharp Poincaré inequality with constant `firstLaplaceEigenvalue I M`: for every smooth
mean-zero function `f` on a compact Riemannian manifold `M`,
`firstLaplaceEigenvalue I M * ∫ f² ≤ ∫ ‖∇ f‖²`. -/
theorem firstLaplaceEigenvalue_mul_integral_sq_le [CompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hmean : ∫ x, f x ∂riemannianVolume I M = 0) :
    firstLaplaceEigenvalue I M * ∫ x, f x ^ 2 ∂riemannianVolume I M ≤
      ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
  by_cases hnz : ∃ x, f x ≠ 0
  · obtain ⟨x₀, hx₀⟩ := hnz
    have hpos : 0 < ∫ x, f x ^ 2 ∂riemannianVolume I M :=
      (hf.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (sq_pos_of_ne_zero hx₀).ne'
    exact (le_div_iff₀ hpos).mp (firstLaplaceEigenvalue_le_rayleighQuotient hf hmean ⟨x₀, hx₀⟩)
  · push Not at hnz
    have hf0 : (fun x ↦ f x ^ 2) = fun _ ↦ 0 := funext fun x ↦ by simp [hnz x]
    rw [hf0, integral_zero, mul_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Any eigenvalue of a nonzero smooth mean-zero Laplace–Beltrami eigenfunction bounds
`firstLaplaceEigenvalue` from above. -/
theorem firstLaplaceEigenvalue_le_of_isEigenfunction [T2Space M] [IsManifold I ∞ M]
    [I.Boundaryless] [CompactSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {lam : ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hmean : ∫ x, f x ∂riemannianVolume I M = 0) (hnz : ∃ x, f x ≠ 0)
    (heig : ∀ x, laplaceBeltrami I f x = -lam * f x) :
    firstLaplaceEigenvalue I M ≤ lam := by
  obtain ⟨x₀, hx₀⟩ := hnz
  have hpos : 0 < ∫ x, f x ^ 2 ∂riemannianVolume I M :=
    (hf.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (sq_pos_of_ne_zero hx₀).ne'
  have hle := firstLaplaceEigenvalue_le_rayleighQuotient hf hmean ⟨x₀, hx₀⟩
  have henergy : ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M =
      lam * ∫ x, f x ^ 2 ∂riemannianVolume I M :=
    integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
      (hf.of_le (by simp)) (HasCompactSupport.of_compactSpace _) heig
  rwa [henergy, mul_div_cancel_right₀ _ hpos.ne'] at hle

/-- Every nonempty positive-dimensional compact boundaryless smooth Riemannian manifold admits
a nonzero smooth function of mean zero. -/
theorem exists_smooth_mean_zero_ne_zero [T2Space M] [IsManifold I ∞ M]
    [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (hdim : 0 < Module.finrank ℝ E) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∫ x, f x ∂riemannianVolume I M = 0) ∧ (∃ x, f x ≠ 0) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let e := extChartAt I x₀
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_extChartAt_target x₀) (e x₀) (mem_extChartAt_target x₀)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let b : ContDiffBump (e x₀) :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let g : M → ℝ := fun x ↦ if x ∈ e.source then b (e x) else 0
  have hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g := by
    have hsupp_sub : tsupport b ⊆ e.target := by
      rw [b.tsupport_eq]
      exact (Metric.closedBall_subset_ball (by dsimp only [b]; linarith)).trans hr_sub
    have hclosed : IsClosed (e.symm '' tsupport b) :=
      (b.hasCompactSupport.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt_symm x₀).mono hsupp_sub)).isClosed
    intro x
    by_cases hx : x ∈ e.source
    · refine (b.contDiff.comp_contMDiffAt
        (contMDiffAt_extChartAt' (I := I) (by simpa only [e, extChartAt_source] using hx))
        ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz
      simp only [g, e, hz, ↓reduceIte, Function.comp_apply]
    · have hnot : x ∉ e.symm '' tsupport b :=
        fun ⟨y, hy, hyx⟩ ↦ hx (hyx ▸ e.map_target (hsupp_sub hy))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with z hz
      by_cases hzs : z ∈ e.source
      · have hnot_b : e z ∉ tsupport b := fun hmem ↦ hz ⟨e z, hmem, e.left_inv hzs⟩
        simp [g, hzs, image_eq_zero_of_notMem_tsupport hnot_b]
      · simp [g, hzs]
  let y₁ : E := e x₀ + ((3 * r / 4) / ‖v‖) • v
  have hy₁_dist : dist y₁ (e x₀) = 3 * r / 4 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  have hy₁_tgt : y₁ ∈ e.target := hr_sub (by rw [Metric.mem_ball, hy₁_dist]; linarith)
  have hg_x₀ : g x₀ = 1 := by
    have hx₀_src : x₀ ∈ e.source := mem_extChartAt_source x₀
    simp [g, hx₀_src,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp only [b]; linarith))]
  have hg_x₁ : g (e.symm y₁) = 0 := by
    have hb0 : b y₁ = 0 := by
      by_contra hne
      have : y₁ ∈ tsupport b := subset_tsupport _ hne
      rw [b.tsupport_eq, Metric.mem_closedBall, hy₁_dist] at this
      dsimp only [b] at this; linarith
    simp [g, e.map_target hy₁_tgt, e.right_inv hy₁_tgt, hb0]
  let V := riemannianTotalVolume I M
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  let c : ℝ := V⁻¹ * ∫ x, g x ∂riemannianVolume I M
  refine ⟨fun x ↦ g x - c, hg_smooth.sub contMDiff_const, ?_, ?_⟩
  · have hg_int : Integrable g (riemannianVolume I M) :=
      hg_smooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hg_int (integrable_const c), integral_const, smul_eq_mul,
      ← riemannianTotalVolume_def]
    dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul, sub_self]
  · by_cases h0 : g x₀ - c = 0
    · exact ⟨e.symm y₁, by linarith [hg_x₀, hg_x₁]⟩
    · exact ⟨x₀, h0⟩

end FirstEigenvalueBasic

/-! ### Section 3: Existence of the first eigenfunction and eigenvalue-to-Poincaré transfer -/

section ExistenceAndTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {m : ℕ}

omit [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem hodgeInner_zero_eq_integral (o : Manifold.Orientation I M (Fin m))
    (α β : SmoothForm I M ℝ 0) :
    hodgeInner o α β = ∫ x, (α.val x 0) * (β.val x 0) ∂riemannianVolume I M := by
  rw [hodgeInner_def]
  have hpt : ∀ x,
      alternatingFormInner (TangentSpace I x) 0 (α.val x) (β.val x) = α.val x 0 * β.val x 0 := by
    intro x
    let _ : Unique (Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I x))) 0) :=
      ⟨⟨⟨∅, by simp⟩⟩, fun s ↦ Subtype.ext (Finset.card_eq_zero.mp s.property)⟩
    rw [alternatingFormInner_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x))]
    change ∑ _ : Set.powersetCard (Fin (Module.finrank ℝ (TangentSpace I x))) 0, _ = _
    rw [Fintype.sum_unique]
    congr 1 <;> (congr 1; ext i; exact i.elim0)
  simp_rw [hpt]
  have hα : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ α.val x 0) :=
    isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)
  have hβ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ β.val x 0) :=
    isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction β.val ▸ β.isSmoothForm)
  exact integralTopForm_smul_riemannianVolumeForm o (hα.continuous.mul hβ.continuous)
    (HasCompactSupport.of_compactSpace _)

private theorem hodgeDirichlet_ofFunction_self [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    hodgeDirichlet o h0m (toV o h0m (SmoothForm.ofFunction ⟨f, hf⟩))
        (toV o h0m (SmoothForm.ofFunction ⟨f, hf⟩)) =
      ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
  rw [hodgeDirichlet_toV, hodgeInner_zero_eq_integral]
  have hval (x : M) : (SmoothForm.ofFunction ⟨f, hf⟩).val x 0 = f x :=
    congrFun (SmoothForm.ofFunction_apply_zero ⟨f, hf⟩) x
  have hlap (x : M) : (SmoothForm.hodgeLaplacian o h0m (SmoothForm.ofFunction ⟨f, hf⟩)).val x 0 =
      -laplaceBeltrami I f x := by
    have h := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o h0m
      (SmoothForm.ofFunction ⟨f, hf⟩)) x
    have h0 := congrFun (congrArg DFunLike.coe h) (0 : Fin 0 → TangentSpace I x)
    simpa only [RoughForm.ofFunction_apply, Pi.neg_apply, hval] using h0
  have hfun : (fun x ↦
      (SmoothForm.hodgeLaplacian o h0m (SmoothForm.ofFunction ⟨f, hf⟩)).val x 0 *
        (SmoothForm.ofFunction ⟨f, hf⟩).val x 0) = fun x ↦ -(f x * laplaceBeltrami I f x) :=
    funext fun x ↦ by rw [hlap x, hval x]; ring
  rw [hfun, integral_neg, integral_mul_laplaceBeltrami (hf.of_le (by simp))
      (HasCompactSupport.of_compactSpace f) (hf.of_le (by simp))]
  simp only [neg_neg, real_inner_self_eq_norm_sq]

/-- Any nonzero smooth mean-zero eigenfunction `Δ_g f = -μ f` on a compact connected manifold
has strictly positive eigenvalue `0 < μ`. -/
theorem pos_of_isEigenfunction_mean_zero [ConnectedSpace M]
    {f : M → ℝ} {μ : ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hmean : ∫ x, f x ∂riemannianVolume I M = 0) (hnz : ∃ x, f x ≠ 0)
    (heig : ∀ x, laplaceBeltrami I f x = -μ * f x) : 0 < μ := by
  obtain ⟨x₀, hx₀⟩ := hnz
  have hpos_int : 0 < ∫ x, f x ^ 2 ∂riemannianVolume I M :=
    (hf.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (sq_pos_of_ne_zero hx₀).ne'
  have henergy := integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
    (hf.of_le (by simp)) (HasCompactSupport.of_compactSpace f) heig
  have hnonneg : 0 ≤ μ := by
    by_contra hlt; push Not at hlt
    have : ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M < 0 := by
      rw [henergy]; exact mul_neg_of_neg_of_pos hlt hpos_int
    linarith [integral_nonneg (μ := riemannianVolume I M) fun x ↦ sq_nonneg ‖mgradient I f x‖]
  rcases eq_or_lt_of_le hnonneg with rfl | hpos
  · exfalso
    have hconst : ∀ x, f x = f x₀ := fun x ↦
      apply_eq_of_laplaceBeltrami_eq_zero (hf.of_le (by simp)) (fun y ↦ by simpa using heig y) x x₀
    have hint_eq : ∫ x, f x ∂riemannianVolume I M = riemannianTotalVolume I M * f x₀ := by
      simp_rw [hconst]; rw [integral_const, smul_eq_mul, riemannianTotalVolume_def]
    rw [hmean] at hint_eq
    exact hx₀ ((mul_eq_zero.mp hint_eq.symm).resolve_left
      (riemannianTotalVolume_pos (I := I) (M := M)).ne')
  · exact hpos

/-- **Existence and attainment of the first positive Laplace–Beltrami eigenfunction**:
on a compact connected boundaryless oriented Riemannian manifold `M` of positive dimension,
`firstLaplaceEigenvalue I M` is strictly positive and attained by a nonzero smooth mean-zero
eigenfunction `f` solving `laplaceBeltrami I f x = -(firstLaplaceEigenvalue I M) * f x`. -/
theorem exists_firstEigenfunction_laplaceBeltrami [ConnectedSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) :
    0 < firstLaplaceEigenvalue I M ∧
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∃ x, f x ≠ 0) ∧
        (∫ x, f x ∂riemannianVolume I M = 0) ∧
        ∀ x, laplaceBeltrami I f x = -(firstLaplaceEigenvalue I M) * f x := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have h0m : 0 + m = m := Nat.zero_add m
  have hdim : 0 < Module.finrank ℝ E := by
    have hcard : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
    rw [hcard]; exact Nat.pos_of_ne_zero (NeZero.ne m)
  let oneForm : SmoothForm I M ℝ 0 := SmoothForm.ofFunction ⟨fun _ ↦ 1, contMDiff_const⟩
  have hone_val (x : M) : oneForm.val x 0 = 1 :=
    congrFun (SmoothForm.ofFunction_apply_zero ⟨fun _ ↦ 1, contMDiff_const⟩) x
  let ell : HodgeH1 o h0m →L[ℝ] ℝ := (innerSL ℝ (toH o h0m oneForm)).comp (hodgeInc o h0m)
  let V₀ : Submodule ℝ (HodgeH1 o h0m) := LinearMap.ker ell.toLinearMap
  have hV₀_closed : IsClosed (V₀ : Set (HodgeH1 o h0m)) :=
    isClosed_eq ell.continuous continuous_const
  let _ : CompleteSpace V₀ := hV₀_closed.completeSpace_coe
  let J₀ : V₀ →L[ℝ] HodgeL2 o h0m := (hodgeInc o h0m).comp V₀.subtypeL
  have hJ₀_comp : IsCompactOperator J₀ := (isCompactOperator_hodgeInc o h0m).comp_clm V₀.subtypeL
  let B₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ := (innerSL ℝ).bilinearComp V₀.subtypeL V₀.subtypeL
  have hB₀_symm : ∀ u v : V₀, B₀ u v = B₀ v u := fun u v ↦ by
    simp [B₀, real_inner_comm]
  have hB₀_coerc : IsCoercive B₀ :=
    ⟨1, one_pos, fun u ↦ by simp [B₀, sq]⟩
  have hJ₀_ne : J₀ ≠ 0 := by
    obtain ⟨g, hg_sm, hg_mean, ⟨x₀, hx₀⟩⟩ := exists_smooth_mean_zero_ne_zero (I := I) (M := M) hdim
    let αg : SmoothForm I M ℝ 0 := SmoothForm.ofFunction ⟨g, hg_sm⟩
    have hαg_val (x : M) : αg.val x 0 = g x :=
      congrFun (SmoothForm.ofFunction_apply_zero ⟨g, hg_sm⟩) x
    have hmem : toV o h0m αg ∈ V₀ := by
      change ⟪toH o h0m oneForm, hodgeInc o h0m (toV o h0m αg)⟫_ℝ = 0
      rw [hodgeInc_toV, inner_toH, hodgeInner_zero_eq_integral]
      simpa only [hone_val, hαg_val, one_mul] using hg_mean
    intro hzero
    have hval : toH o h0m αg = 0 := by
      simpa [J₀, hodgeInc_toV] using DFunLike.congr_fun hzero ⟨toV o h0m αg, hmem⟩
    have hα0 : αg = 0 := toH_injective o h0m (hval.trans (map_zero _).symm)
    have hval0 : αg.val x₀ 0 = 0 :=
      congrFun (congrArg DFunLike.coe (congrFun (congrArg Subtype.val hα0) x₀)) 0
    exact hx₀ (by rwa [hαg_val] at hval0)
  obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ :=
    hB₀_coerc.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ₀_comp hB₀_symm hJ₀_ne
  let μ : ℝ := ‖hB₀_coerc.formSolutionOperator J₀‖⁻¹
  let lam : ℝ := μ - 1
  have hdir_V₀ (v : V₀) :
      hodgeDirichlet o h0m (u₀ : HodgeH1 o h0m) (v : HodgeH1 o h0m) =
        lam * ⟪hodgeInc o h0m (u₀ : HodgeH1 o h0m), hodgeInc o h0m (v : HodgeH1 o h0m)⟫_ℝ := by
    have he : ⟪(u₀ : HodgeH1 o h0m), (v : HodgeH1 o h0m)⟫_ℝ =
        μ * ⟪hodgeInc o h0m (u₀ : HodgeH1 o h0m), hodgeInc o h0m (v : HodgeH1 o h0m)⟫_ℝ := hu₀_eig v
    rw [hodgeDirichlet_apply]; dsimp only [lam]; linarith
  have hu₀_orth : ⟪hodgeInc o h0m (u₀ : HodgeH1 o h0m), toH o h0m oneForm⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact u₀.property
  have hone_lap : SmoothForm.hodgeLaplacian o h0m oneForm = 0 := Subtype.ext <| by
    rw [SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami]
    have hfn : (fun x ↦ oneForm.val x 0) = fun _ ↦ (1 : ℝ) := funext hone_val
    rw [hfn]
    funext x; ext v
    simp [RoughForm.ofFunction_apply, laplaceBeltrami_const]
  have hV_pos : 0 < hodgeInner o oneForm oneForm := by
    rw [hodgeInner_zero_eq_integral]
    simp_rw [hone_val, mul_one]
    rw [MeasureTheory.integral_const (1 : ℝ), smul_eq_mul, mul_one, ← riemannianTotalVolume_def]
    exact riemannianTotalVolume_pos
  have hweak (φ : SmoothForm I M ℝ 0) :
      ⟪hodgeInc o h0m (u₀ : HodgeH1 o h0m), toH o h0m (SmoothForm.hodgeLaplacian o h0m φ)⟫_ℝ =
        lam * ⟪hodgeInc o h0m (u₀ : HodgeH1 o h0m), toH o h0m φ⟫_ℝ := by
    rw [← hodgeDirichlet_toV_right o h0m (u₀ : HodgeH1 o h0m) φ]
    let c : ℝ := hodgeInner o oneForm φ / hodgeInner o oneForm oneForm
    let φ₀ : SmoothForm I M ℝ 0 := φ - c • oneForm
    have hφ₀_mem : toV o h0m φ₀ ∈ V₀ := by
      change ⟪toH o h0m oneForm, hodgeInc o h0m (toV o h0m φ₀)⟫_ℝ = 0
      rw [hodgeInc_toV, map_sub, map_smul, inner_sub_right, inner_smul_right, inner_toH, inner_toH]
      dsimp only [c]; rw [div_mul_cancel₀ _ hV_pos.ne', sub_self]
    have hdir_one : hodgeDirichlet o h0m (u₀ : HodgeH1 o h0m) (toV o h0m oneForm) = 0 := by
      rw [hodgeDirichlet_toV_right, hone_lap, map_zero, inner_zero_right]
    have hsplit : φ = φ₀ + c • oneForm := by simp [φ₀]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    rw [map_add, map_smul, map_add, map_smul, map_add, map_smul, hdir_one, smul_zero, add_zero,
      inner_add_right, inner_smul_right, hu₀_orth, mul_zero, add_zero]
    simpa [hodgeInc_toV] using hdir_V₀ ⟨toV o h0m φ₀, hφ₀_mem⟩
  obtain ⟨α, hα_eq, hα_lap⟩ :=
    exists_smoothForm_of_weak_hodgeLaplacian_eigenform o h0m (hodgeInc o h0m u₀) lam hweak
  let f : M → ℝ := fun x ↦ α.val x 0
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f :=
    isSmoothForm_ofFunction_iff.1 (RoughForm.eq_ofFunction α.val ▸ α.isSmoothForm)
  have hf_mean : ∫ x, f x ∂riemannianVolume I M = 0 := by
    have h0 : hodgeInner o α oneForm = 0 := by rw [← inner_toH o h0m, hα_eq, hu₀_orth]
    simpa only [f, hone_val, mul_one, h0] using (hodgeInner_zero_eq_integral o α oneForm).symm
  have hf_nz : ∃ x, f x ≠ 0 := by
    by_contra hall; push Not at hall
    have hα0 : α = 0 := Subtype.ext <| funext fun x ↦ by
      ext v; rw [show v = 0 by ext i; exact i.elim0]; exact hall x
    exact hu₀_ne <| Subtype.ext <| hodgeInc_injective o h0m <| by
      rw [← hα_eq, hα0, map_zero, ZeroMemClass.coe_zero, map_zero]
  have hf_eig : ∀ x, laplaceBeltrami I f x = -lam * f x := fun x ↦ by
    have h1 := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o h0m α) x
    have h2 := congrFun (congrArg Subtype.val hα_lap) x
    have h3 := congrFun (congrArg DFunLike.coe (h1.symm.trans h2)) (0 : Fin 0 → TangentSpace I x)
    simp only [RoughForm.ofFunction_apply, Pi.neg_apply, SetLike.val_smul, Pi.smul_apply,
      smul_apply, smul_eq_mul] at h3
    dsimp only [f] at *; linarith
  have hlam_pos : 0 < lam := pos_of_isEigenfunction_mean_zero hf_sm hf_mean hf_nz hf_eig
  have hlam_eq : lam = firstLaplaceEigenvalue I M := by
    apply le_antisymm
    · rw [firstLaplaceEigenvalue_def]
      refine le_csInf ⟨_, f, hf_sm, hf_mean, hf_nz, rfl⟩ ?_
      rintro r ⟨g, hg_sm, hg_mean, ⟨y₀, hy₀⟩, rfl⟩
      have hpos_g : 0 < ∫ x, g x ^ 2 ∂riemannianVolume I M :=
        (hg_sm.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
          (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (sq_pos_of_ne_zero hy₀).ne'
      rw [le_div_iff₀ hpos_g]
      let αg : SmoothForm I M ℝ 0 := SmoothForm.ofFunction ⟨g, hg_sm⟩
      have hαg_val (x : M) : αg.val x 0 = g x :=
        congrFun (SmoothForm.ofFunction_apply_zero ⟨g, hg_sm⟩) x
      have hg_mem : toV o h0m αg ∈ V₀ := by
        change ⟪toH o h0m oneForm, hodgeInc o h0m (toV o h0m αg)⟫_ℝ = 0
        rw [hodgeInc_toV, inner_toH, hodgeInner_zero_eq_integral]
        simpa only [hone_val, hαg_val, one_mul] using hg_mean
      have hray := hB₀_coerc.inv_norm_formSolutionOperator_mul_norm_apply_sq_le J₀ hB₀_symm
        ⟨toV o h0m αg, hg_mem⟩
      change μ * ‖hodgeInc o h0m (toV o h0m αg)‖ ^ 2 ≤
        ⟪toV o h0m αg, toV o h0m αg⟫_ℝ at hray
      have hnorm_id := norm_sq_eq_hodgeDirichlet_add o h0m (toV o h0m αg)
      rw [one_mul, one_mul] at hnorm_id
      rw [real_inner_self_eq_norm_sq, hnorm_id,
        hodgeDirichlet_ofFunction_self o h0m hg_sm, hodgeInc_toV, norm_toH_sq,
        hodgeInner_zero_eq_integral] at hray
      have hsq : ∫ x, αg.val x 0 * αg.val x 0 ∂riemannianVolume I M =
          ∫ x, g x ^ 2 ∂riemannianVolume I M :=
        integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hαg_val x, sq])
      rw [hsq] at hray; dsimp only [lam] at *; linarith
    · exact firstLaplaceEigenvalue_le_of_isEigenfunction hf_sm hf_mean hf_nz hf_eig
  rw [← hlam_eq]
  exact ⟨hlam_pos, f, hf_sm, hf_nz, hf_mean, hf_eig⟩

/-- Positivity of `firstLaplaceEigenvalue` on a compact connected boundaryless oriented Riemannian
manifold of positive dimension. -/
theorem firstLaplaceEigenvalue_pos [ConnectedSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) : 0 < firstLaplaceEigenvalue I M :=
  (exists_firstEigenfunction_laplaceBeltrami o).1

/-- **Eigenvalue-to-first-eigenvalue transfer**: if every nonzero smooth mean-zero eigenfunction
with `Δ_g f = -μ f` satisfies `c ≤ μ`, then `c ≤ firstLaplaceEigenvalue I M`. -/
theorem le_firstLaplaceEigenvalue_of_forall_eigenvalue_ge [ConnectedSpace M] [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) {c : ℝ}
    (hspec : ∀ (f : M → ℝ) (μ : ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      (∫ x, f x ∂riemannianVolume I M = 0) → (∃ x, f x ≠ 0) →
      (∀ x, laplaceBeltrami I f x = -μ * f x) → c ≤ μ) :
    c ≤ firstLaplaceEigenvalue I M := by
  obtain ⟨-, f, hf_sm, hf_nz, hf_mean, hf_eig⟩ := exists_firstEigenfunction_laplaceBeltrami o
  exact hspec f (firstLaplaceEigenvalue I M) hf_sm hf_mean hf_nz hf_eig

/-- **Eigenvalue-to-Poincaré transfer**: if every nonzero smooth mean-zero eigenfunction
with `Δ_g f = -μ f` satisfies `c ≤ μ`, then every smooth mean-zero function `ψ` satisfies
`c * ∫ ψ² ≤ ∫ ‖∇ ψ‖²`. -/
theorem mul_integral_sq_le_integral_norm_sq_mgradient_of_eigenvalue_ge
    [ConnectedSpace M] [NeZero m] (o : Manifold.Orientation I M (Fin m)) {c : ℝ}
    (hspec : ∀ (f : M → ℝ) (μ : ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      (∫ x, f x ∂riemannianVolume I M = 0) → (∃ x, f x ≠ 0) →
      (∀ x, laplaceBeltrami I f x = -μ * f x) → c ≤ μ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hmean : ∫ x, ψ x ∂riemannianVolume I M = 0) :
    c * ∫ x, ψ x ^ 2 ∂riemannianVolume I M ≤
      ∫ x, ‖mgradient I ψ x‖ ^ 2 ∂riemannianVolume I M :=
  (mul_le_mul_of_nonneg_right (le_firstLaplaceEigenvalue_of_forall_eigenvalue_ge o hspec)
    (integral_nonneg fun _ ↦ sq_nonneg _)).trans
    (firstLaplaceEigenvalue_mul_integral_sq_le hψ hmean)

end ExistenceAndTransfer

/-! ### Section 4: Constant metric rescaling law and isometry invariance -/

section Rescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [LindelofSpace M]

/-- **Metric rescaling law for `firstLaplaceEigenvalue`**: scaling a smooth Riemannian metric `g`
by a constant factor `c > 0` scales `firstLaplaceEigenvalue` by `c⁻¹`.
(For the operator itself, see `Bundle.ContMDiffRiemannianMetric.laplaceBeltrami_rescale_const`.) -/
theorem firstLaplaceEigenvalue_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    firstLaplaceEigenvalue I (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) =
      c⁻¹ * firstLaplaceEigenvalue I (WithMetric g) := by
  let g_c := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hc _
  have hmean_iff (u : M → ℝ) :
      (∫ x, u x.ofWithMetric ∂riemannianVolume I (WithMetric g_c) = 0) ↔
        (∫ x, u x.ofWithMetric ∂riemannianVolume I (WithMetric g) = 0) := by
    rw [WithMetric.integral_riemannianVolume_rescale (g := g) (f := fun _ ↦ c)
      (hf := contMDiff_const) (hf_pos := fun _ ↦ hc) u]
    simp only [smul_eq_mul, integral_const_mul]
    exact mul_eq_zero_iff_left hα_pos.ne'
  have hquot (u : M → ℝ) :
      (∫ x, ‖mgradient I (u ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂riemannianVolume I (WithMetric g_c)) /
        (∫ x, (u x.ofWithMetric) ^ 2 ∂riemannianVolume I (WithMetric g_c)) =
      c⁻¹ * ((∫ x, ‖mgradient I (u ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂riemannianVolume I (WithMetric g)) /
        (∫ x, (u x.ofWithMetric) ^ 2 ∂riemannianVolume I (WithMetric g))) := by
    have hnum : ∫ x, ‖mgradient I (u ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂riemannianVolume I (WithMetric g_c) =
        α * (c⁻¹ * ∫ x, ‖mgradient I (u ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂riemannianVolume I (WithMetric g)) := by
      let ψ : M → ℝ := fun y ↦
        c⁻¹ * ‖mgradient I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g y)‖ ^ 2
      have hpt : (fun x : WithMetric g_c ↦ ‖mgradient I (u ∘ WithMetric.ofWithMetric) x‖ ^ 2) =
          fun x ↦ ψ x.ofWithMetric := funext fun x ↦ by
        dsimp only [ψ]
        simp_rw [← real_inner_self_eq_norm_sq]
        simpa only [WithMetric.toWithMetric_ofWithMetric] using
          WithMetric.inner_mgradient_rescale (g := g) (f := fun _ ↦ c)
            (hf := contMDiff_const) (hf_pos := fun _ ↦ hc) u u x.ofWithMetric
      rw [hpt, WithMetric.integral_riemannianVolume_rescale (g := g) (f := fun _ ↦ c)
        (hf := contMDiff_const) (hf_pos := fun _ ↦ hc) ψ]
      simp only [ψ, smul_eq_mul, integral_const_mul]; rfl
    have hden : ∫ x, (u x.ofWithMetric) ^ 2 ∂riemannianVolume I (WithMetric g_c) =
        α * ∫ x, (u x.ofWithMetric) ^ 2 ∂riemannianVolume I (WithMetric g) := by
      simpa only [smul_eq_mul, integral_const_mul] using
        WithMetric.integral_riemannianVolume_rescale (g := g) (f := fun _ ↦ c)
          (hf := contMDiff_const) (hf_pos := fun _ ↦ hc) (fun y ↦ u y ^ 2)
    rw [hnum, hden, mul_div_mul_left _ _ hα_pos.ne', mul_div_assoc]
  rw [firstLaplaceEigenvalue_def, firstLaplaceEigenvalue_def,
    ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (inv_nonneg.mpr hc.le)]
  congr 1; ext r; constructor
  · rintro ⟨f, hf, hmean, ⟨x, hx⟩, rfl⟩
    let u : M → ℝ := fun y ↦ f (WithMetric.toWithMetric g_c y)
    have hf_eq : f = u ∘ WithMetric.ofWithMetric := funext fun z ↦ by simp [u]
    refine ⟨_, ⟨u ∘ WithMetric.ofWithMetric,
      hf.comp (WithMetric.contMDiff_toWithMetric.comp WithMetric.contMDiff_ofWithMetric),
      (hmean_iff u).mp (by simpa [hf_eq] using hmean),
      ⟨WithMetric.toWithMetric g x.ofWithMetric, by simpa [u] using hx⟩, rfl⟩, ?_⟩
    simpa [hf_eq] using (hquot u).symm
  · rintro ⟨_, ⟨f, hf, hmean, ⟨x, hx⟩, rfl⟩, rfl⟩
    let u : M → ℝ := fun y ↦ f (WithMetric.toWithMetric g y)
    have hf_eq : f = u ∘ WithMetric.ofWithMetric := funext fun z ↦ by simp [u]
    refine ⟨u ∘ WithMetric.ofWithMetric,
      hf.comp (WithMetric.contMDiff_toWithMetric.comp WithMetric.contMDiff_ofWithMetric),
      (hmean_iff u).mpr (by simpa [hf_eq] using hmean),
      ⟨WithMetric.toWithMetric g_c x.ofWithMetric, by simpa [u] using hx⟩, ?_⟩
    simpa [hf_eq] using (hquot u).symm

end Rescale

section Isometry

private theorem rayleighQuotient_set_subset_of_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₁ : Type*} [TopologicalSpace H₁] {I : ModelWithCorners ℝ E H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I 1 M₁]
    [MeasurableSpace M₁] [BorelSpace M₁] [LindelofSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M₁ ↦ TangentSpace I x)]
    {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners ℝ E H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold J 1 M₂]
    [MeasurableSpace M₂] [BorelSpace M₂] [LindelofSpace M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun y : M₂ ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M₁ M₂) :
    { r : ℝ | ∃ (f : M₂ → ℝ), ContMDiff J 𝓘(ℝ) ∞ f ∧
      (∫ y, f y ∂riemannianVolume J M₂ = 0) ∧ (∃ y, f y ≠ 0) ∧
      r = (∫ y, ‖mgradient J f y‖ ^ 2 ∂riemannianVolume J M₂) /
            (∫ y, f y ^ 2 ∂riemannianVolume J M₂) } ⊆
    { r : ℝ | ∃ (f : M₁ → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∫ x, f x ∂riemannianVolume I M₁ = 0) ∧ (∃ x, f x ≠ 0) ∧
      r = (∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M₁) /
            (∫ x, f x ^ 2 ∂riemannianVolume I M₁) } := by
  rintro r ⟨f, hf, hmean, ⟨y₀, hy₀⟩, rfl⟩
  have hmp := Φ.measurePreserving_riemannianVolume
  have hemb := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  refine ⟨f ∘ Φ, hf.comp Φ.isLocalRiemannianIsometry.contMDiff, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, hmp.integral_comp hemb f] using hmean
  · exact ⟨Φ.symm y₀, by simpa using hy₀⟩
  · have hgrad : (fun x ↦ ‖mgradient I (f ∘ Φ) x‖ ^ 2) =
        fun x ↦ ‖mgradient J f (Φ x)‖ ^ 2 := funext fun x ↦ by
      rw [← Φ.norm_mfderiv x,
        Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp
          ((hf.mdifferentiable (by simp)) (Φ x))]
    rw [hgrad, ← hmp.integral_comp hemb (fun y ↦ ‖mgradient J f y‖ ^ 2)]
    congr 1
    simpa only [Function.comp_apply] using (hmp.integral_comp hemb (fun y ↦ f y ^ 2)).symm

/-- **Isometry invariance of `firstLaplaceEigenvalue`**: a smooth Riemannian isometry
`Φ : RiemannianIsometry I J M₁ M₂` preserves `firstLaplaceEigenvalue`. -/
theorem firstLaplaceEigenvalue_of_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₁ : Type*} [TopologicalSpace H₁] {I : ModelWithCorners ℝ E H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I 1 M₁]
    [MeasurableSpace M₁] [BorelSpace M₁] [LindelofSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M₁ ↦ TangentSpace I x)]
    {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners ℝ E H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold J 1 M₂]
    [MeasurableSpace M₂] [BorelSpace M₂] [LindelofSpace M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun y : M₂ ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M₁ M₂) :
    firstLaplaceEigenvalue I M₁ = firstLaplaceEigenvalue J M₂ := by
  rw [firstLaplaceEigenvalue_def, firstLaplaceEigenvalue_def]
  exact congrArg sInf (Set.Subset.antisymm
    (rayleighQuotient_set_subset_of_riemannianIsometry Φ.symm)
    (rayleighQuotient_set_subset_of_riemannianIsometry Φ))

end Isometry

end Manifold

end TauCeti
