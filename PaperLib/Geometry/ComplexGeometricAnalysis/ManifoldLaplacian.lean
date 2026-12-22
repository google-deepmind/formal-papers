/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldHolder
public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldPoisson

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Coordinate Laplacian and Continuous Linear Operators on Manifold Hölder Spaces

This module expresses the Laplace–Beltrami operator `Δ_g` of a smooth Riemannian manifold `(M, g)`
in the Euclidean coordinates of a `ManifoldAtlas`, extends its principal and drift coefficients
smoothly to all of `ℝ^d` preserving uniform ellipticity, and constructs the continuous linear
operators needed for global Schauder theory on `ManifoldCkHolder k A α`:

1. **Coordinate formula for `Δ_g`** (`chartLaplaceDrift`, `laplaceBeltrami_comp_chartInv`):
   expresses `Δ_g u` in Euclidean chart coordinates as `∑_{k,l} g^{kl} ∂_k ∂_l u_c + b_c · ∇u_c`.
2. **Global elliptic cutoff extensions** (`chartCoeffA`, `chartCoeffB`, `posDef_chartCoeffA`,
   `exists_uniformlyEllipticOn_chartCoeffA`): smooth globally uniformly elliptic extensions on each
   atlas chart.
3. **Continuous linear operators** (`chartLaplaceOpCLM`, `laplaceBeltramiCLM`, `avgCLM`,
   `halfLaplaceSubAvgCLM`): constructs `Δ_g : ManifoldCkHolder 2 A α →L[ℝ] ManifoldCkHolder 0 A α`,
   the Riemannian average functional, and the shifted half-Laplacian `(1/2) Δ_g - avg_g`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Manifold Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

private lemma natCast_le_infty_lap (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

/-! ### Part 1: Coordinate Formula for the Laplace–Beltrami Operator -/

section CoordinateLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma mvfderiv_chartLocalFrame_eq_fderiv_comp_chartInv {p : M} {u : M → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (Module.finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target)
    (_hu : MDifferentiableAt I 𝓘(ℝ) u (chartInvMap (I := I) p y))
    (k : Fin (Module.finrank ℝ E)) :
    mvfderiv I u (chartInvMap (I := I) p y)
        (chartLocalFrame (I := I) p k (chartInvMap (I := I) p y)) =
      fderiv ℝ (u ∘ chartInvMap (I := I) p) y (EuclideanSpace.single k (1 : ℝ)) := by
  have hcomp : u ∘ chartInvMap (I := I) p =
      (u ∘ (extChartAt I p).symm) ∘ (Module.finBasis ℝ E).euclideanEquivL.symm :=
    funext fun w ↦ congrArg u (chartInvMap_apply (I := I) p w)
  rw [hcomp, (Module.finBasis ℝ E).euclideanEquivL.symm.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Module.Basis.euclideanEquivL_symm_single]
  have hsrc : chartInvMap (I := I) p y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I), chartInvMap_apply]
    exact (extChartAt I p).map_target hy
  rw [chartLocalFrame_def,
    (Module.finBasis ℝ E).mvfderiv_localFrame_trivializationAt_eq_fderivWithin p hsrc u k,
    I.range_eq_univ, fderivWithin_univ, extChartAt_chartInvMap hy]

/-- The first-order drift vector field of the Laplace–Beltrami operator in the Euclidean chart
coordinates `chartInvMap p`. -/
def chartLaplaceDrift (p : M) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ∑ l : Fin (Module.finrank ℝ E),
    ((chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))⁻¹ *
      ∑ k : Fin (Module.finrank ℝ E),
        fderiv ℝ (fun w ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p w) *
            chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) k l) y
          (EuclideanSpace.single k (1 : ℝ))) •
      EuclideanSpace.single l (1 : ℝ)

omit [I.Boundaryless] [T2Space M] in
lemma contDiffOn_chartInvGramMatrix_entry (p : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hΩ : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y ↦ chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y) k l) Ω := by
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    have h : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
    simpa only [h] using (inferInstance : IsManifold I ∞ M)
  have hmaps_base : MapsTo (chartInvMap (I := I) p) Ω
      (trivializationAt E (TangentSpace I) p).baseSet :=
    mapsTo_chartInvMap_baseSet p hΩ
  exact ((contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) p k l).comp
    (contMDiffOn_chartInvMap p hΩ) hmaps_base).contDiffOn

omit [I.Boundaryless] [T2Space M] in
lemma contDiffOn_chartLaplaceDrift (p : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ_open : IsOpen Ω)
    (hΩ : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartLaplaceDrift (I := I) p) Ω := by
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    have h : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
    simpa only [h] using (inferInstance : IsManifold I ∞ M)
  have hmaps_base : MapsTo (chartInvMap (I := I) p) Ω
      (trivializationAt E (TangentSpace I) p).baseSet :=
    mapsTo_chartInvMap_baseSet p hΩ
  have hρ : ContDiffOn ℝ ∞
      (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) Ω :=
    ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp
      (contMDiffOn_chartInvMap p hΩ) hmaps_base).contDiffOn
  have hρ_inv : ContDiffOn ℝ ∞
      (fun y ↦ (chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))⁻¹) Ω :=
    hρ.inv fun y hy ↦ (chartVolumeDensity_pos p (hmaps_base hy)).ne'
  refine ContDiffOn.sum fun l _ ↦ ?_
  refine (hρ_inv.mul (ContDiffOn.sum fun k _ ↦ ?_)).smul contDiffOn_const
  have hcd : ContDiffOn ℝ ∞ (fun w ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p w) *
      chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) k l) Ω :=
    hρ.mul (contDiffOn_chartInvGramMatrix_entry p hΩ k l)
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ (fun w ↦
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p w) *
        chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) k l)) Ω :=
    (hcd.fderivWithin hΩ_open.uniqueDiffOn (m := ∞) (by simp)).congr fun y hy ↦
      (fderivWithin_of_isOpen hΩ_open hy).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp_contDiffOn
    hdf

omit [T2Space M] in
/-- **Non-divergence coordinate formula for `Δ_g`**: on any open Euclidean chart domain `Ω`, the
Laplace–Beltrami operator of a `C²` function `u` is `∑_{k,l} g^{kl} ∂_k ∂_l u_c + b_c · ∇u_c`. -/
theorem laplaceBeltrami_comp_chartInv (p : M)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ_open : IsOpen Ω)
    (hΩ : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ Ω) :
    laplaceBeltrami I u (chartInvMap (I := I) p y) =
      ∑ k, ∑ l, chartInvGramMatrix (I := I) p (chartInvMap (I := I) p y) k l *
          fderiv ℝ (fderiv ℝ (u ∘ chartInvMap (I := I) p)) y
            (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) +
        fderiv ℝ (u ∘ chartInvMap (I := I) p) y (chartLaplaceDrift (I := I) p y) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (natCast_le_infty_lap 2)
  let _ : IsManifold I ((1 : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := ∞) (by norm_cast)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (natCast_le_infty_lap 1)
  have hbase : MapsTo (chartInvMap (I := I) p) Ω
      (trivializationAt E (TangentSpace I) p).baseSet :=
    mapsTo_chartInvMap_baseSet p hΩ
  have hρ_pos : 0 < chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) :=
    chartVolumeDensity_pos p (hbase hy)
  have hdiv := chartVolumeDensity_mul_divergence (I := I) p (hbase hy)
    (mdifferentiable_mgradient (I := I) hu (chartInvMap (I := I) p y))
  rw [← laplaceBeltrami_def] at hdiv
  let uc := u ∘ chartInvMap (I := I) p
  have huc : ContDiffOn ℝ 2 uc Ω :=
    (hu.comp_contMDiffOn ((contMDiffOn_chartInvMap p hΩ).of_le
      (natCast_le_infty_lap 2))).contDiffOn
  have huc_d1 : DifferentiableAt ℝ uc y :=
    (huc.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by norm_num)
  have huc_d2 : DifferentiableAt ℝ (fderiv ℝ uc) y :=
    ((huc.contDiffAt (hΩ_open.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  let coeff (k l : Fin (Module.finrank ℝ E))
      (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
    chartVolumeDensity (I := I) p (chartInvMap (I := I) p w) *
      chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) k l
  have hcoeff_cd : ∀ k l, ContDiffOn ℝ ∞ (coeff k l) Ω := fun k l ↦ by
    let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      have h : (∞ : WithTop ℕ∞) + 1 = ∞ := by norm_cast
      simpa only [h] using (inferInstance : IsManifold I ∞ M)
    have hρ_cd : ContDiffOn ℝ ∞
        (fun w ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p w)) Ω :=
      ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) p).comp
        (contMDiffOn_chartInvMap p hΩ) hbase).contDiffOn
    exact hρ_cd.mul (contDiffOn_chartInvGramMatrix_entry p hΩ k l)
  let F : Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun k w ↦ ∑ l, coeff k l w * fderiv ℝ uc w (EuclideanSpace.single l (1 : ℝ))
  have hF_eq : ∀ k, ∀ w ∈ Ω,
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p w) *
        (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
          (chartInvMap (I := I) p w) (mgradient I u (chartInvMap (I := I) p w)) = F k w := by
    intro k w hw
    have hsrc : chartInvMap (I := I) p w ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I), chartInvMap_apply]
      exact (extChartAt I p).map_target (hΩ hw)
    rw [mgradient_def, rieszDual_eq_sum_chartLocalFrame (I := I) p hsrc, map_sum]
    have hsum :
        (∑ i : Fin (Module.finrank ℝ E),
          (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
            (chartInvMap (I := I) p w)
            (((chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) *ᵥ
              fun l ↦ mvfderiv I u (chartInvMap (I := I) p w)
                (chartLocalFrame (I := I) p l (chartInvMap (I := I) p w))) i) •
              chartLocalFrame (I := I) p i (chartInvMap (I := I) p w))) =
        (chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) *ᵥ
          fun l ↦ mvfderiv I u (chartInvMap (I := I) p w)
            (chartLocalFrame (I := I) p l (chartInvMap (I := I) p w))) k := by
      have hterm_i : ∀ i : Fin (Module.finrank ℝ E),
          (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k
            (chartInvMap (I := I) p w)
            (((chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) *ᵥ
              fun l ↦ mvfderiv I u (chartInvMap (I := I) p w)
                (chartLocalFrame (I := I) p l (chartInvMap (I := I) p w))) i) •
              chartLocalFrame (I := I) p i (chartInvMap (I := I) p w)) =
          if k = i then
            (chartInvGramMatrix (I := I) p (chartInvMap (I := I) p w) *ᵥ
              fun l ↦ mvfderiv I u (chartInvMap (I := I) p w)
                (chartLocalFrame (I := I) p l (chartInvMap (I := I) p w))) i
          else 0 := fun i ↦ by
        rw [map_smul, smul_eq_mul]
        have hlc : (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E)
            k (chartInvMap (I := I) p w)
            (chartLocalFrame (I := I) p i (chartInvMap (I := I) p w)) =
            if k = i then 1 else 0 := by
          rw [chartLocalFrame_def (I := I) p]
          exact localFrameCoeff_localFrame (Module.finBasis ℝ E) (hbase hw) k i
        rw [hlc]
        split_ifs <;> simp
      simp_rw [hterm_i]
      simp
    rw [hsum, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mvfderiv_chartLocalFrame_eq_fderiv_comp_chartInv (hΩ hw)
      (hu.mdifferentiableAt (by simp)) l, ← mul_assoc]
  have hterm : ∀ k,
      mvfderiv I (fun z ↦ chartVolumeDensity (I := I) p z *
          (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k z
            (mgradient I u z))
        (chartInvMap (I := I) p y) (chartLocalFrame (I := I) p k (chartInvMap (I := I) p y)) =
      ∑ l, (fderiv ℝ (coeff k l) y (EuclideanSpace.single k (1 : ℝ)) *
          fderiv ℝ uc y (EuclideanSpace.single l (1 : ℝ)) +
        coeff k l y *
          fderiv ℝ (fderiv ℝ uc) y (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single l (1 : ℝ))) := by
    intro k
    have hρ_md : MDifferentiableAt I 𝓘(ℝ) (chartVolumeDensity (I := I) p)
        (chartInvMap (I := I) p y) :=
      ((contMDiffOn_chartVolumeDensity (I := I) (n := 1) p).contMDiffAt
        ((trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
          (hbase hy))).mdifferentiableAt one_ne_zero
    have hcoeff_md : MDifferentiableAt I 𝓘(ℝ)
        (fun z ↦ (trivializationAt E (TangentSpace I) p).localFrameCoeff I
          (Module.finBasis ℝ E) k z (mgradient I u z)) (chartInvMap (I := I) p y) :=
      mdifferentiableAt_localFrameCoeff (Module.finBasis ℝ E) (hbase hy)
        (mdifferentiable_mgradient (I := I) hu (chartInvMap (I := I) p y)) k
    have hprod_md : MDifferentiableAt I 𝓘(ℝ)
        (fun z ↦ chartVolumeDensity (I := I) p z *
          (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k z
            (mgradient I u z)) (chartInvMap (I := I) p y) :=
      hρ_md.mul hcoeff_md
    rw [mvfderiv_chartLocalFrame_eq_fderiv_comp_chartInv (hΩ hy) hprod_md k]
    have hev : (fun z ↦ chartVolumeDensity (I := I) p z *
        (trivializationAt E (TangentSpace I) p).localFrameCoeff I (Module.finBasis ℝ E) k z
          (mgradient I u z)) ∘ chartInvMap (I := I) p =ᶠ[𝓝 y] F k :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Ω, hΩ_open.mem_nhds hy, fun w hw ↦ hF_eq k w hw⟩
    rw [hev.fderiv_eq]
    have hfd_F : HasFDerivAt (F k)
        (∑ l, ((coeff k l y) •
            ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ uc) y)) +
          (fderiv ℝ uc y (EuclideanSpace.single l (1 : ℝ))) •
            fderiv ℝ (coeff k l) y)) y := by
      refine HasFDerivAt.fun_sum fun l _ ↦ ?_
      have ha_d : HasFDerivAt (coeff k l) (fderiv ℝ (coeff k l) y) y :=
        (((hcoeff_cd k l).contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt
      have hdu_d : HasFDerivAt (fun w ↦ fderiv ℝ uc w (EuclideanSpace.single l (1 : ℝ)))
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ uc) y)) y :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt.comp y
          huc_d2.hasFDerivAt
      exact ha_d.mul hdu_d
    rw [hfd_F.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  have hmul_eq : chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
      laplaceBeltrami I u (chartInvMap (I := I) p y) =
      ∑ k, ∑ l, (fderiv ℝ (coeff k l) y (EuclideanSpace.single k (1 : ℝ)) *
          fderiv ℝ uc y (EuclideanSpace.single l (1 : ℝ)) +
        coeff k l y *
          fderiv ℝ (fderiv ℝ uc) y (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single l (1 : ℝ))) := by
    rw [hdiv]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have hlap : laplaceBeltrami I u (chartInvMap (I := I) p y) =
      (chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))⁻¹ *
        ∑ k, ∑ l, (fderiv ℝ (coeff k l) y (EuclideanSpace.single k (1 : ℝ)) *
          fderiv ℝ uc y (EuclideanSpace.single l (1 : ℝ)) +
        coeff k l y *
          fderiv ℝ (fderiv ℝ uc) y (EuclideanSpace.single k (1 : ℝ))
            (EuclideanSpace.single l (1 : ℝ))) := by
    rw [← hmul_eq, inv_mul_cancel_left₀ hρ_pos.ne']
  rw [hlap]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [coeff]
    rw [← mul_assoc, inv_mul_cancel_left₀ hρ_pos.ne']
  · rw [chartLaplaceDrift, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [coeff]
    ring

omit [T2Space M] in
lemma laplaceBeltrami_eq_zero_of_eventuallyEq_zero {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) {x : M} (h0 : u =ᶠ[𝓝 x] 0) :
    laplaceBeltrami I u x = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (Module.finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I x).target
  have hΩ_open : IsOpen Ω :=
    (isOpen_extChartAt_target x).preimage (Module.finBasis ℝ E).euclideanEquivL.symm.continuous
  have hΩ_maps : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I x).target :=
    fun _ hy ↦ hy
  let y₀ := (Module.finBasis ℝ E).euclideanEquivL (extChartAt I x x)
  have hy₀ : y₀ ∈ Ω := by
    change (Module.finBasis ℝ E).euclideanEquivL.symm
        ((Module.finBasis ℝ E).euclideanEquivL (extChartAt I x x)) ∈
      (extChartAt I x).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target x
  have hinv_y₀ : chartInvMap (I := I) x y₀ = x := by
    rw [chartInvMap_apply]
    simp [y₀]
  have hcont : ContinuousAt (chartInvMap (I := I) x) y₀ :=
    (continuousOn_chartInvMap x hΩ_maps).continuousAt (hΩ_open.mem_nhds hy₀)
  have h0_c : u ∘ chartInvMap (I := I) x =ᶠ[𝓝 y₀] 0 :=
    (hcont.tendsto.eventually (hinv_y₀ ▸ h0)).mono fun _ hw ↦ hw
  have hfd1 : fderiv ℝ (u ∘ chartInvMap (I := I) x) =ᶠ[𝓝 y₀] 0 := by
    filter_upwards [h0_c.eventuallyEq_nhds] with w hw
    exact hw.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
  have hfd2 : fderiv ℝ (fderiv ℝ (u ∘ chartInvMap (I := I) x)) y₀ = 0 :=
    hfd1.fderiv_eq.trans (fderiv_const_apply (0 : _))
  rw [← hinv_y₀, laplaceBeltrami_comp_chartInv x hΩ_open hΩ_maps hu hy₀, hfd1.eq_of_nhds, hfd2]
  simp

omit [I.Boundaryless] [T2Space M] in
lemma laplaceBeltrami_finset_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) 2 (f i)) (x : M) :
    laplaceBeltrami I (fun z ↦ ∑ i ∈ s, f i z) x = ∑ i ∈ s, laplaceBeltrami I (f i) x := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (natCast_le_infty_lap 2)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (natCast_le_infty_lap 1)
  induction s using Finset.induction_on with
  | empty =>
    exact laplaceBeltrami_zero I x
  | insert a s ha ih =>
    have hfa : ContMDiff I 𝓘(ℝ) 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContMDiff I 𝓘(ℝ) 2 (fun z ↦ ∑ i ∈ s, f i z) :=
      ContMDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      funext z
      exact Finset.sum_insert ha
    rw [hsum, laplaceBeltrami_add I hfa hfs x, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end CoordinateLaplacian

/-! ### Part 2: Smooth Global Elliptic Cutoff Extensions on Each Atlas Chart -/

section GlobalChartCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def chartCoeffBump (A : ManifoldAtlas I M) (i : Fin A.count) :
    ContDiffBump (A.chartOrigin i) where
  rIn := A.radius i
  rOut := 3 / 2 * A.radius i
  rIn_pos := A.radius_pos i
  rIn_lt_rOut := by linarith [A.radius_pos i]

/-- Smooth globally uniformly elliptic extension of `g^{kl}` on chart `i`, agreeing with
`chartInvGramMatrix` on `A.chartClosedBall i` and equal to the identity outside
`A.chartClosedBall2 i`. -/
def chartCoeffA (A : ManifoldAtlas I M) (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  1 + (A.chartBall3 i).indicator (fun w ↦
    chartCoeffBump A i w •
      (chartInvGramMatrix (I := I) (A.center i) (chartInvMap (I := I) (A.center i) w) - 1)) y

/-- Smooth compactly supported extension of the drift `chartLaplaceDrift` on chart `i`, agreeing
with `chartLaplaceDrift` on `A.chartClosedBall i` and vanishing outside `A.chartClosedBall2 i`. -/
def chartCoeffB (A : ManifoldAtlas I M) (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (A.chartBall3 i).indicator
    (fun w ↦ chartCoeffBump A i w • chartLaplaceDrift (I := I) (A.center i) w) y

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma chartCoeffBump_eq_one_of_mem_chartClosedBall (A : ManifoldAtlas I M)
    (i : Fin A.count) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ A.chartClosedBall i) : chartCoeffBump A i y = 1 :=
  (chartCoeffBump A i).one_of_mem_closedBall ((A.mem_chartClosedBall i).1 hy)

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma chartCoeffBump_eq_zero_of_notMem_chartBall2 (A : ManifoldAtlas I M)
    (i : Fin A.count) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ A.chartBall2 i) : chartCoeffBump A i y = 0 := by
  apply (chartCoeffBump A i).zero_of_le_dist
  have hge : 2 * A.radius i ≤ dist y (A.chartOrigin i) := by
    rw [A.mem_chartBall2 i, not_lt] at hy
    exact hy
  have hpos := A.radius_pos i
  change 3 / 2 * A.radius i ≤ dist y (A.chartOrigin i)
  linarith

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma chartCoeffA_eq_of_mem_chartClosedBall (A : ManifoldAtlas I M) (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartClosedBall i) :
    chartCoeffA A i y =
      chartInvGramMatrix (I := I) (A.center i) (chartInvMap (I := I) (A.center i) y) := by
  have hy3 : y ∈ A.chartBall3 i :=
    (A.chartBall2_subset_chartBall3 i) ((A.chartClosedBall_subset_chartBall2 i) hy)
  rw [chartCoeffA, indicator_of_mem hy3, chartCoeffBump_eq_one_of_mem_chartClosedBall A i hy,
    one_smul, add_sub_cancel]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma chartCoeffB_eq_of_mem_chartClosedBall (A : ManifoldAtlas I M) (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartClosedBall i) :
    chartCoeffB A i y = chartLaplaceDrift (I := I) (A.center i) y := by
  have hy3 : y ∈ A.chartBall3 i :=
    (A.chartBall2_subset_chartBall3 i) ((A.chartClosedBall_subset_chartBall2 i) hy)
  rw [chartCoeffB, indicator_of_mem hy3, chartCoeffBump_eq_one_of_mem_chartClosedBall A i hy,
    one_smul]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma chartCoeffA_eq_one_of_notMem_chartBall2 (A : ManifoldAtlas I M) (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∉ A.chartBall2 i) :
    chartCoeffA A i y = 1 := by
  rw [chartCoeffA]
  by_cases hy3 : y ∈ A.chartBall3 i
  · rw [indicator_of_mem hy3, chartCoeffBump_eq_zero_of_notMem_chartBall2 A i hy, zero_smul,
      add_zero]
  · rw [indicator_of_notMem hy3, add_zero]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma chartCoeffB_eq_zero_of_notMem_chartBall2 (A : ManifoldAtlas I M) (i : Fin A.count)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∉ A.chartBall2 i) :
    chartCoeffB A i y = 0 := by
  rw [chartCoeffB]
  by_cases hy3 : y ∈ A.chartBall3 i
  · rw [indicator_of_mem hy3, chartCoeffBump_eq_zero_of_notMem_chartBall2 A i hy, zero_smul]
  · rw [indicator_of_notMem hy3]

omit [I.Boundaryless] [T2Space M] in
lemma contDiff_chartCoeffA_entry (A : ManifoldAtlas I M) (i : Fin A.count)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (fun y ↦ chartCoeffA A i y k l) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ A.chartBall3 i
  · have hη : ContDiff ℝ ∞ (chartCoeffBump A i) := (chartCoeffBump A i).contDiff
    have hg : ContDiffOn ℝ ∞
        (fun w ↦ chartInvGramMatrix (I := I) (A.center i)
          (chartInvMap (I := I) (A.center i) w) k l)
        (A.chartBall3 i) :=
      contDiffOn_chartInvGramMatrix_entry (A.center i) (A.mapsTo_chartBall3 i) k l
    have hcd : ContDiffOn ℝ ∞ (fun w ↦ (1 : Matrix _ _ ℝ) k l + chartCoeffBump A i w *
        (chartInvGramMatrix (I := I) (A.center i) (chartInvMap (I := I) (A.center i) w) k l -
          (1 : Matrix _ _ ℝ) k l)) (A.chartBall3 i) :=
      contDiffOn_const.add (hη.contDiffOn.mul (hg.sub contDiffOn_const))
    refine (hcd.contDiffAt ((A.isOpen_chartBall3 i).mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [(A.isOpen_chartBall3 i).mem_nhds hy] with w hw
    simp [chartCoeffA, indicator_of_mem hw]
  · have hnot : y ∉ A.chartClosedBall2 i :=
      fun h ↦ hy (A.chartClosedBall2_subset_chartBall3 i h)
    have hopen : IsOpen (A.chartClosedBall2 i)ᶜ :=
      (A.isCompact_chartClosedBall2 i).isClosed.isOpen_compl
    refine (contDiffAt_const (c := (1 : Matrix _ _ ℝ) k l)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hnot] with w hw
    have hw2 : w ∉ A.chartBall2 i := fun h ↦ hw (by
      rw [A.mem_chartBall2 i] at h
      rw [A.mem_chartClosedBall2 i]
      exact h.le)
    rw [chartCoeffA_eq_one_of_notMem_chartBall2 A i hw2]

omit [I.Boundaryless] [T2Space M] in
lemma contDiff_chartCoeffB (A : ManifoldAtlas I M) (i : Fin A.count) :
    ContDiff ℝ ∞ (chartCoeffB A i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ A.chartBall3 i
  · have hη : ContDiff ℝ ∞ (chartCoeffBump A i) := (chartCoeffBump A i).contDiff
    have hb : ContDiffOn ℝ ∞ (chartLaplaceDrift (I := I) (A.center i)) (A.chartBall3 i) :=
      contDiffOn_chartLaplaceDrift (A.center i) (A.isOpen_chartBall3 i) (A.mapsTo_chartBall3 i)
    refine ((hη.contDiffOn.smul hb).contDiffAt
      ((A.isOpen_chartBall3 i).mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [(A.isOpen_chartBall3 i).mem_nhds hy] with w hw
    rw [chartCoeffB, indicator_of_mem hw]
    rfl
  · have hnot : y ∉ A.chartClosedBall2 i :=
      fun h ↦ hy (A.chartClosedBall2_subset_chartBall3 i h)
    have hopen : IsOpen (A.chartClosedBall2 i)ᶜ :=
      (A.isCompact_chartClosedBall2 i).isClosed.isOpen_compl
    refine (contDiffAt_const (c := (0 : _))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hnot] with w hw
    have hw2 : w ∉ A.chartBall2 i := fun h ↦ hw (by
      rw [A.mem_chartBall2 i] at h
      rw [A.mem_chartClosedBall2 i]
      exact h.le)
    rw [chartCoeffB_eq_zero_of_notMem_chartBall2 A i hw2]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma posDef_chartCoeffA (A : ManifoldAtlas I M) (i : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (chartCoeffA A i y).PosDef := by
  rw [chartCoeffA]
  by_cases hy : y ∈ A.chartBall3 i
  · rw [indicator_of_mem hy]
    have hbase : chartInvMap (I := I) (A.center i) y ∈
        (trivializationAt E (TangentSpace I) (A.center i)).baseSet :=
      mapsTo_chartInvMap_baseSet (A.center i) (A.mapsTo_chartBall3 i) hy
    have hGinv : (chartInvGramMatrix (I := I) (A.center i)
        (chartInvMap (I := I) (A.center i) y)).PosDef := by
      rw [chartInvGramMatrix_def]
      exact (posDef_chartGramMatrix (A.center i) hbase).inv
    have h1 : (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).PosDef :=
      Matrix.PosDef.one
    have hrew : (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) +
        chartCoeffBump A i y •
          (chartInvGramMatrix (I := I) (A.center i) (chartInvMap (I := I) (A.center i) y) - 1) =
        chartCoeffBump A i y •
          chartInvGramMatrix (I := I) (A.center i) (chartInvMap (I := I) (A.center i) y) +
        (1 - chartCoeffBump A i y) • 1 := by
      ext k l
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hrew]
    have h0 : 0 ≤ chartCoeffBump A i y := (chartCoeffBump A i).nonneg
    have hle1 : chartCoeffBump A i y ≤ 1 := (chartCoeffBump A i).le_one
    rcases h0.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_smul, zero_add, sub_zero, one_smul]
      exact h1
    · rcases hle1.eq_or_lt with hone | hlt1
      · rw [hone, one_smul, sub_self, zero_smul, add_zero]
        exact hGinv
      · exact (hGinv.smul hpos).add (h1.smul (sub_pos.2 hlt1))
  · rw [indicator_of_notMem hy, add_zero]
    exact Matrix.PosDef.one

omit [I.Boundaryless] [T2Space M] in
lemma exists_uniformlyEllipticOn_chartCoeffA (A : ManifoldAtlas I M) (i : Fin A.count) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn univ (chartCoeffA A i) lam Lam := by
  have hcont : Continuous (chartCoeffA A i) :=
    continuous_pi fun k ↦ continuous_pi fun l ↦ (contDiff_chartCoeffA_entry A i k l).continuous
  obtain ⟨lam₀, Lam₀, hEll₀⟩ := TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef
    (A.isCompact_chartClosedBall2 i) hcont.continuousOn fun y _ ↦ posDef_chartCoeffA A i y
  obtain ⟨hlam₀, hle₀, hpt₀⟩ := TauCeti.PDE.uniformlyEllipticOn_iff.1 hEll₀
  refine ⟨min lam₀ 1, max Lam₀ 1, TauCeti.PDE.uniformlyEllipticOn_iff.2 ⟨lt_min hlam₀ zero_lt_one,
    (min_le_left _ _).trans (hle₀.trans (le_max_left _ _)), fun y _ ↦ ?_⟩⟩
  by_cases hy : y ∈ A.chartClosedBall2 i
  · obtain ⟨hlo, hhi⟩ := hpt₀ hy
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hlo ξ)
    · exact (hhi η ξ).trans (by gcongr; exact le_max_left _ _)
  · have hy2 : y ∉ A.chartBall2 i := fun h ↦ hy (by
      rw [A.mem_chartBall2 i] at h; rw [A.mem_chartClosedBall2 i]; exact h.le)
    rw [chartCoeffA_eq_one_of_notMem_chartBall2 A i hy2]
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · have hq : (1 : Matrix _ _ ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
        rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      rw [hq]
      exact mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)
    · have hcs : |η ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ ξ)| ≤ ‖η‖ * ‖ξ‖ := by
        rw [Matrix.one_mulVec]
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
          abs_real_inner_le_norm η ξ
      calc |η ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ ξ)| ≤ 1 * ‖η‖ * ‖ξ‖ := by simpa using hcs
        _ ≤ max Lam₀ 1 * ‖η‖ * ‖ξ‖ := by gcongr; exact le_max_right _ _

/-- Any smooth function constant outside a compact set is globally bounded and `α`-Hölder. -/
private lemma exists_bound_and_holderWith_of_contDiff_const_outside {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {c : F}
    (hc : ∀ y ∉ K, f y = c) :
    ∃ M H : ℝ≥0, (∀ y, ‖f y‖ ≤ M) ∧ HolderWith H α f := by
  obtain ⟨B₀, hB₀⟩ := (hK.image hf.continuous.norm).bddAbove
  obtain ⟨B₁, hB₁⟩ := (hK.image (hf.continuous_fderiv one_ne_zero).norm).bddAbove
  let N₀ : ℝ≥0 := (max (max B₀ ‖c‖) 0).toNNReal
  let N₁ : ℝ≥0 := (max B₁ 0).toNNReal
  have hN₀ : ∀ y, ‖f y‖ ≤ N₀ := fun y ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    by_cases hy : y ∈ K
    · exact ((hB₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)).trans (le_max_left _ _)
    · rw [hc y hy]
      exact (le_max_right _ _).trans (le_max_left _ _)
  have hN₁ : ∀ y, ‖fderiv ℝ f y‖ ≤ N₁ := fun y ↦ by
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    by_cases hy : y ∈ K
    · exact (hB₁ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    · have hev : f =ᶠ[𝓝 y] fun _ ↦ c :=
        Filter.eventuallyEq_iff_exists_mem.2
          ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hy, fun z hz ↦ hc z hz⟩
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right _ _
  exact ⟨N₀, N₁ + 2 * N₀, hN₀,
    holderWith_of_norm_le_of_norm_fderiv_le hα1 (hf.differentiable one_ne_zero) hN₀ hN₁⟩

omit [T2Space M] in
/-- The `(k, l)` entry of the chart principal-symbol matrix `chartCoeffA` packaged as a
`C^α` Hölder function. -/
def chartCoeffAHolder (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.count) (k l : Fin (Module.finrank ℝ E)) :
    HolderSpace α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
  let hex := exists_bound_and_holderWith_of_contDiff_const_outside hα1
    ((contDiff_chartCoeffA_entry A i k l).of_le (natCast_le_infty_lap 1))
    (A.isCompact_chartClosedBall2 i) (c := (1 : Matrix _ _ ℝ) k l) fun y hy ↦ by
      have hy2 : y ∉ A.chartBall2 i := fun h ↦ hy (by
        rw [A.mem_chartBall2 i] at h; rw [A.mem_chartClosedBall2 i]; exact h.le)
      rw [chartCoeffA_eq_one_of_notMem_chartBall2 A i hy2]
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y ↦ chartCoeffA A i y k l) (contDiff_chartCoeffA_entry A i k l).continuous
      hex.choose hex.choose_spec.choose_spec.1)
    (by
      simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        hex.choose_spec.choose_spec.2.memHolder)

omit [I.Boundaryless] [T2Space M] in
lemma chartCoeffAHolder_apply (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.count) (k l : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartCoeffAHolder A hα1 i k l y = chartCoeffA A i y k l := by
  dsimp only [chartCoeffAHolder]
  rw [HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

omit [T2Space M] in
/-- The chart first-order drift vector `chartCoeffB` packaged as a `C^α` Hölder function. -/
def chartCoeffBHolder (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.count) :
    HolderSpace α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  let hex := exists_bound_and_holderWith_of_contDiff_const_outside hα1
    ((contDiff_chartCoeffB A i).of_le (natCast_le_infty_lap 1))
    (A.isCompact_chartClosedBall2 i) (c := (0 : _)) fun y hy ↦ by
      have hy2 : y ∉ A.chartBall2 i := fun h ↦ hy (by
        rw [A.mem_chartBall2 i] at h; rw [A.mem_chartClosedBall2 i]; exact h.le)
      exact chartCoeffB_eq_zero_of_notMem_chartBall2 A i hy2
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (chartCoeffB A i) (contDiff_chartCoeffB A i).continuous
      hex.choose hex.choose_spec.choose_spec.1)
    (by
      simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        hex.choose_spec.choose_spec.2.memHolder)

omit [I.Boundaryless] [T2Space M] in
lemma chartCoeffBHolder_apply (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.count) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartCoeffBHolder A hα1 i y = chartCoeffB A i y := by
  dsimp only [chartCoeffBHolder]
  rw [HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

end GlobalChartCoefficients

/-! ### Part 3: Continuous Linear Operators `laplaceBeltramiCLM` and `avgCLM` -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def evalMultilinearCLM {k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Fin k → G) : (G [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun m ↦ m v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ r : Fin k, ‖v r‖) fun m ↦ by
      change ‖m v‖ ≤ (∏ r : Fin k, ‖v r‖) * ‖m‖
      rw [mul_comm]
      exact m.le_opNorm v

private lemma evalMultilinearCLM_apply {k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : Fin k → G) (m : G [×k]→L[ℝ] ℝ) :
    evalMultilinearCLM v m = m v :=
  rfl

private def ck2FDerivCLM {d : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) :
    CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  let toH : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ →
      HolderSpace α (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun f ↦
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (f : _ → ℝ))
        f.contDiff_fderiv.continuous ‖f‖ fun y ↦
          (f.norm_fderiv_le_iteratedFDeriv_one y).trans (f.norm_iteratedFDeriv_le 1))
      (by
        simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
          (holderWith_of_norm_le_of_norm_fderiv_le hα1
            (f.contDiff_fderiv.differentiable (by norm_num))
            (N₀ := ‖f‖₊) (N₁ := ‖f‖₊)
            (fun y ↦ (f.norm_fderiv_le_iteratedFDeriv_one y).trans (f.norm_iteratedFDeriv_le 1))
            (fun y ↦ (f.norm_fderiv_fderiv_le_iteratedFDeriv_two y).trans
              (f.norm_iteratedFDeriv_le 2))).memHolder)
  have htoH_apply : ∀ f y, toH f y = fderiv ℝ (f : _ → ℝ) y := fun f y ↦ by
    dsimp only [toH]
    rw [HolderSpace.ofBoundedContinuousFunction_apply]
    rfl
  LinearMap.mkContinuous
    { toFun := toH
      map_add' := fun f g ↦ HolderSpace.ext fun y ↦ by
        rw [htoH_apply, HolderSpace.add_apply, htoH_apply, htoH_apply, CkHolderSpace.coe_add]
        exact fderiv_add (f.contDiff.differentiable (by norm_num) y)
          (g.contDiff.differentiable (by norm_num) y)
      map_smul' := fun c f ↦ HolderSpace.ext fun y ↦ by
        rw [htoH_apply, RingHom.id_apply, HolderSpace.smul_apply, htoH_apply,
          CkHolderSpace.coe_smul]
        exact fderiv_const_smul (f.contDiff.differentiable (by norm_num) y) c }
    4 fun f ↦ by
      have hH := holderWith_of_norm_le_of_norm_fderiv_le hα1
        (f.contDiff_fderiv.differentiable (by norm_num))
        (N₀ := ‖f‖₊) (N₁ := ‖f‖₊)
        (fun y ↦ (f.norm_fderiv_le_iteratedFDeriv_one y).trans (f.norm_iteratedFDeriv_le 1))
        (fun y ↦ (f.norm_fderiv_fderiv_le_iteratedFDeriv_two y).trans
          (f.norm_iteratedFDeriv_le 2))
      have hle := HolderSpace.norm_le_of_norm_le_of_holderWith (f := toH f) (M := ‖f‖)
        (K := ‖f‖₊ + 2 * ‖f‖₊) (norm_nonneg f)
        (fun x ↦ by
          rw [htoH_apply f x]
          exact (f.norm_fderiv_le_iteratedFDeriv_one x).trans (f.norm_iteratedFDeriv_le 1))
        (by convert hH using 1; funext x; exact htoH_apply f x)
      push_cast at hle
      change ‖toH f‖ ≤ 4 * ‖f‖
      linarith

private lemma ck2FDerivCLM_apply {d : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    (f : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ck2FDerivCLM hα1 f y = fderiv ℝ (f : _ → ℝ) y := by
  dsimp only [ck2FDerivCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

private def ck2SecondEntryCLM {d : ℕ} {α : ℝ≥0} (k l : Fin d) :
    CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ :=
  let ev := evalMultilinearCLM (k := 2) (G := EuclideanSpace ℝ (Fin d))
    ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single l (1 : ℝ)]
  ((ContinuousLinearMap.id ℝ _).compHolder₂ (HolderSpace.const ev)).comp
    (CkHolderSpace.iteratedFDerivHolderL (k := 2) (α := α))

private lemma ck2SecondEntryCLM_apply {d : ℕ} {α : ℝ≥0} (k l : Fin d)
    (f : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin d)) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ck2SecondEntryCLM k l f y =
      fderiv ℝ (fderiv ℝ (f : _ → ℝ)) y
        (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
  dsimp only [ck2SecondEntryCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compHolder₂_apply,
    HolderSpace.const_apply, ContinuousLinearMap.id_apply,
    CkHolderSpace.iteratedFDerivHolderL_apply, CkHolderSpace.iteratedFDerivHolder_apply,
    evalMultilinearCLM_apply, iteratedFDeriv_two_apply]
  rfl

omit [T2Space M] in
/-- The global chart elliptic operator `f ↦ ∑_{k,l} a^{kl} ∂_k ∂_l f + b · ∇f` on chart `i`. -/
def chartLaplaceOpCLM (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.count) :
    CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ →L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
  (∑ k, ∑ l,
    ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (chartCoeffAHolder A hα1 i k l)).comp
      (ck2SecondEntryCLM k l)) +
  ((ContinuousLinearMap.id ℝ _).compHolder₂.flip (chartCoeffBHolder A hα1 i)).comp
    (ck2FDerivCLM hα1)

omit [I.Boundaryless] [T2Space M] in
theorem chartLaplaceOpCLM_apply (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.count)
    (f : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartLaplaceOpCLM A hα1 i f y =
      ∑ k, ∑ l, chartCoeffA A i y k l *
          fderiv ℝ (fderiv ℝ (f : _ → ℝ)) y
            (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) +
        fderiv ℝ (f : _ → ℝ) y (chartCoeffB A i y) := by
  have heval : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
      (g : Fin (Module.finrank ℝ E) →
        HolderSpace α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ),
      (∑ r ∈ s, g r) y = ∑ r ∈ s, g r y := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, HolderSpace.add_apply, ih, Finset.sum_insert ha]
  dsimp only [chartLaplaceOpCLM]
  rw [FunLike.coe_add, Pi.add_apply, HolderSpace.add_apply,
    FunLike.coe_sum, Finset.sum_apply, heval]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply, heval]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compHolder₂_apply,
      chartCoeffAHolder_apply, ck2SecondEntryCLM_apply]
    rfl
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
      ck2FDerivCLM_apply, chartCoeffBHolder_apply]

/-- Restriction of `chartLaplaceOpCLM` on `u.chart i` to the supported Hölder submodule. -/
def chartLaplaceSupportedCLM (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.count) :
    ManifoldCkHolder 2 A α →L[ℝ] supportedHolderSubmodule (Y := ℝ) α (A.chartSupport i) :=
  let L := (chartLaplaceOpCLM A hα1 i).comp (ManifoldCkHolder.chartCLM 2 A α i)
  have hsupp : ∀ u : ManifoldCkHolder 2 A α,
      L u ∈ supportedHolderSubmodule (Y := ℝ) α (A.chartSupport i) := fun u ↦ by
    rw [mem_supportedHolderSubmodule_iff]
    intro y hy
    have hLu : (L u : _ → ℝ) y = chartLaplaceOpCLM A hα1 i (u.chart i) y := by
      dsimp only [L]
      rw [ContinuousLinearMap.comp_apply, ManifoldCkHolder.chartCLM_apply]
    rw [hLu, chartLaplaceOpCLM_apply]
    have h0 : (u.chart i : _ → ℝ) =ᶠ[𝓝 y] 0 :=
      Filter.eventuallyEq_iff_exists_mem.2
        ⟨(A.chartSupport i)ᶜ, (A.isClosed_chartSupport i).isOpen_compl.mem_nhds hy,
          fun z hz ↦ u.chart_eq_zero_of_notMem i hz⟩
    have h1 : fderiv ℝ (u.chart i : _ → ℝ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [h0.eventuallyEq_nhds] with w hw
      exact hw.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    have h2 : fderiv ℝ (fderiv ℝ (u.chart i : _ → ℝ)) y = 0 :=
      h1.fderiv_eq.trans (fderiv_const_apply (0 : _))
    rw [h1.eq_of_nhds, h2]
    simp
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨L u, hsupp u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add L u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul L c u) }
    ‖L‖ fun u ↦ L.le_opNorm u

omit [I.Boundaryless] [T2Space M] in
lemma chartLaplaceSupportedCLM_apply (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.count) (u : ManifoldCkHolder 2 A α) :
    (chartLaplaceSupportedCLM A hα1 i u :
      HolderSpace α (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ) =
      chartLaplaceOpCLM A hα1 i (u.chart i) := by
  change ((chartLaplaceOpCLM A hα1 i).comp (ManifoldCkHolder.chartCLM 2 A α i)) u = _
  rw [ContinuousLinearMap.comp_apply, ManifoldCkHolder.chartCLM_apply]

/-- The Laplace–Beltrami operator `Δ_g` as a continuous linear map
`ManifoldCkHolder 2 A α →L[ℝ] ManifoldCkHolder 0 A α`. -/
def laplaceBeltramiCLM (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ManifoldCkHolder 2 A α →L[ℝ] ManifoldCkHolder 0 A α :=
  (ManifoldCkHolder.ofSupportedPieces A A.chartSupport A.isCompact_chartSupport
    (fun j ↦ (A.chartSupport_subset_chartBall j).trans
      ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))
    α hα1).comp (ContinuousLinearMap.pi fun j ↦ chartLaplaceSupportedCLM A hα1 j)

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma coe_eq_sum_pushforward {k : ℕ} {A : ManifoldAtlas I M} {α : ℝ≥0}
    (u : ManifoldCkHolder k A α) :
    (u : M → ℝ) = fun z ↦ ∑ j : Fin A.count, A.pushforward j (u.chart j) z := by
  funext z
  have h := congrFun (A.reassemble_loc (u : M → ℝ)).symm z
  rw [h, A.reassemble_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (u.chart j : _ → ℝ) = A.loc (u : M → ℝ) j := funext (u.chart_apply_eq_loc j)
  rw [hj]

@[simp]
theorem laplaceBeltramiCLM_apply (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : ManifoldCkHolder 2 A α) (x : M) :
    laplaceBeltramiCLM A hα1 u x = laplaceBeltrami I (u : M → ℝ) x := by
  rw [laplaceBeltramiCLM, ContinuousLinearMap.comp_apply,
    ManifoldCkHolder.ofSupportedPieces_apply]
  have hu_eq : (u : M → ℝ) = fun z ↦ ∑ j : Fin A.count, A.pushforward j (u.chart j) z :=
    coe_eq_sum_pushforward u
  have hpush_md : ∀ j : Fin A.count, ContMDiff I 𝓘(ℝ) 2 (A.pushforward j (u.chart j)) := fun j ↦
    A.pushforward_contMDiff (natCast_le_infty_lap 2) j (A.isCompact_chartSupport j)
      ((A.chartSupport_subset_chartBall j).trans
        ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))
      (u.chart j).contDiff (fun y hy ↦ u.chart_eq_zero_of_notMem j hy)
  rw [hu_eq, laplaceBeltrami_finset_sum Finset.univ _ (fun j _ ↦ hpush_md j) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpiece : ∀ y,
      (((ContinuousLinearMap.pi fun r ↦ chartLaplaceSupportedCLM A hα1 r) u j :
        supportedHolderSubmodule (Y := ℝ) α (A.chartSupport j)) :
        HolderSpace α _ ℝ) y = chartLaplaceOpCLM A hα1 j (u.chart j) y := fun y ↦ by
    rw [ContinuousLinearMap.pi_apply, chartLaplaceSupportedCLM_apply]
  by_cases hx : x ∈ A.chartOpen3 j
  · rw [A.pushforward_of_mem j _ hx, hpiece]
    let y := A.chartCoord j x
    have hy3 : y ∈ A.chartBall3 j := A.chartCoord_mem_chartBall3 j hx
    have hinv : chartInvMap (I := I) (A.center j) y = x := A.chartInv_chartCoord j hx
    by_cases hys : y ∈ A.chartSupport j
    · have hcl : y ∈ A.chartClosedBall j :=
        A.chartBall_subset_chartClosedBall j (A.chartSupport_subset_chartBall j hys)
      rw [chartLaplaceOpCLM_apply, chartCoeffA_eq_of_mem_chartClosedBall A j hcl,
        chartCoeffB_eq_of_mem_chartClosedBall A j hcl, ← hinv,
        laplaceBeltrami_comp_chartInv (A.center j) (A.isOpen_chartBall3 j)
          (A.mapsTo_chartBall3 j) (hpush_md j) hy3]
      have hev : A.pushforward j (u.chart j) ∘ chartInvMap (I := I) (A.center j) =ᶠ[𝓝 y]
          (u.chart j : _ → ℝ) := by
        filter_upwards [(A.isOpen_chartBall3 j).mem_nhds hy3] with w hw
        have hwcl3 : w ∈ A.chartClosedBall3 j := A.chartBall3_subset_chartClosedBall3 j hw
        have hwopen3 : chartInvMap (I := I) (A.center j) w ∈ A.chartOpen3 j := by
          rw [A.chartOpen3_eq_inter j]
          refine ⟨A.chartInv_mem_source_of_mem j hwcl3, ?_⟩
          simpa only [mem_preimage, A.chartCoord_chartInv j hwcl3] using hw
        dsimp only [Function.comp_apply]
        rw [A.pushforward_of_mem j _ hwopen3, A.chartCoord_chartInv j hwcl3]
      have hfd1 : fderiv ℝ (A.pushforward j (u.chart j) ∘ chartInvMap (I := I) (A.center j)) =ᶠ[𝓝 y]
          fderiv ℝ (u.chart j : _ → ℝ) := by
        filter_upwards [hev.eventuallyEq_nhds] with w hw
        exact hw.fderiv_eq
      rw [hfd1.eq_of_nhds, hfd1.fderiv_eq,
        A.chartCoord_chartInv j (A.chartBall3_subset_chartClosedBall3 j hy3)]
    · have hL0 : chartLaplaceOpCLM A hα1 j (u.chart j) y = 0 := by
        simpa only [chartLaplaceSupportedCLM_apply] using
          mem_supportedHolderSubmodule_iff.1 (chartLaplaceSupportedCLM A hα1 j u).property y hys
      rw [hL0]
      symm
      apply laplaceBeltrami_eq_zero_of_eventuallyEq_zero (hpush_md j)
      have hT_closed : IsClosed (chartInvMap (I := I) (A.center j) '' A.chartSupport j) :=
        ((A.isCompact_chartSupport j).image_of_continuousOn
          (continuousOn_chartInvMap (A.center j) ((A.mapsTo_chartBall j).mono_left
            (A.chartSupport_subset_chartBall j)))).isClosed
      have hnotT : x ∉ chartInvMap (I := I) (A.center j) '' A.chartSupport j := by
        rintro ⟨w, hw, hweq⟩
        have hwcl3 : w ∈ A.chartClosedBall3 j :=
          A.chartBall3_subset_chartClosedBall3 j
            ((A.chartBall2_subset_chartBall3 j)
              ((A.chartBall_subset_chartBall2 j) (A.chartSupport_subset_chartBall j hw)))
        have hwy : w = y := by
          simpa [y, ← hweq] using (A.chartCoord_chartInv j hwcl3).symm
        exact hys (hwy ▸ hw)
      filter_upwards [hT_closed.isOpen_compl.mem_nhds hnotT] with z hz
      by_cases hz3 : z ∈ A.chartOpen3 j
      · rw [A.pushforward_of_mem j _ hz3]
        apply u.chart_eq_zero_of_notMem j
        intro hmem
        exact hz ⟨A.chartCoord j z, hmem, A.chartInv_chartCoord j hz3⟩
      · exact A.pushforward_of_notMem j _ hz3
  · rw [A.pushforward_of_notMem j _ hx]
    symm
    apply laplaceBeltrami_eq_zero_of_eventuallyEq_zero (hpush_md j)
    have hT_closed : IsClosed (chartInvMap (I := I) (A.center j) '' A.chartSupport j) :=
      ((A.isCompact_chartSupport j).image_of_continuousOn
        (continuousOn_chartInvMap (A.center j) ((A.mapsTo_chartBall j).mono_left
          (A.chartSupport_subset_chartBall j)))).isClosed
    have hnotT : x ∉ chartInvMap (I := I) (A.center j) '' A.chartSupport j := by
      rintro ⟨w, hw, hweq⟩
      have hw3 : w ∈ A.chartBall3 j :=
        (A.chartBall2_subset_chartBall3 j)
          ((A.chartBall_subset_chartBall2 j) (A.chartSupport_subset_chartBall j hw))
      have hwcl3 : w ∈ A.chartClosedBall3 j := A.chartBall3_subset_chartClosedBall3 j hw3
      have hopen3 : chartInvMap (I := I) (A.center j) w ∈ A.chartOpen3 j := by
        rw [A.chartOpen3_eq_inter j]
        refine ⟨A.chartInv_mem_source_of_mem j hwcl3, ?_⟩
        simpa only [mem_preimage, A.chartCoord_chartInv j hwcl3] using hw3
      exact hx (hweq ▸ hopen3)
    filter_upwards [hT_closed.isOpen_compl.mem_nhds hnotT] with z hz
    by_cases hz3 : z ∈ A.chartOpen3 j
    · rw [A.pushforward_of_mem j _ hz3]
      apply u.chart_eq_zero_of_notMem j
      intro hmem
      exact hz ⟨A.chartCoord j z, hmem, A.chartInv_chartCoord j hz3⟩
    · exact A.pushforward_of_notMem j _ hz3

theorem laplaceBeltrami_eq_sum_pushforward_chartLaplaceOp (A : ManifoldAtlas I M) {α : ℝ≥0}
    (hα1 : α ≤ 1) (u : ManifoldCkHolder 2 A α) (x : M) :
    laplaceBeltrami I (u : M → ℝ) x =
      ∑ j : Fin A.count, A.pushforward j (chartLaplaceOpCLM A hα1 j (u.chart j)) x := by
  rw [← laplaceBeltramiCLM_apply A hα1 u x, laplaceBeltramiCLM, ContinuousLinearMap.comp_apply,
    ManifoldCkHolder.ofSupportedPieces_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (((ContinuousLinearMap.pi fun r ↦ chartLaplaceSupportedCLM A hα1 r) u j :
      supportedHolderSubmodule (Y := ℝ) α (A.chartSupport j)) :
      HolderSpace α _ ℝ) = chartLaplaceOpCLM A hα1 j (u.chart j) := by
    rw [ContinuousLinearMap.pi_apply, chartLaplaceSupportedCLM_apply]
  rw [hp]

section AverageOperator

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma riemannianVolume_real_univ_pos [Nonempty M] :
    0 < (riemannianVolume I M).real univ := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hpos : (0 : ENNReal) < riemannianVolume I M univ :=
    isOpen_univ.measure_pos _ ⟨x₀, mem_univ x₀⟩
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Riemannian mean-value functional `u ↦ vol(M)⁻¹ ∫_M u dV_g` as a continuous linear
functional on `ManifoldCkHolder k A α`. -/
def avgCLM (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) :
    ManifoldCkHolder k A α →L[ℝ] ℝ :=
  let V : ℝ := (riemannianVolume I M).real univ
  LinearMap.mkContinuous
    { toFun := fun u ↦ V⁻¹ * ∫ x, u x ∂riemannianVolume I M
      map_add' := fun u v ↦ by
        simp only [ManifoldCkHolder.add_apply]
        rw [integral_add
          (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          mul_add]
      map_smul' := fun c u ↦ by
        simp only [ManifoldCkHolder.smul_apply, RingHom.id_apply, smul_eq_mul, integral_const_mul]
        ring }
    (A.count : ℝ) fun u ↦ by
      change |V⁻¹ * ∫ x, u x ∂riemannianVolume I M| ≤ (A.count : ℝ) * ‖u‖
      have hVnn : 0 ≤ V := ENNReal.toReal_nonneg
      rw [abs_mul, abs_inv, abs_of_nonneg hVnn]
      have hint : |∫ x, u x ∂riemannianVolume I M| ≤ V * (A.count * ‖u‖) := by
        have h1 := norm_integral_le_of_norm_le_const (μ := riemannianVolume I M)
          (f := (u : M → ℝ)) (C := (A.count : ℝ) * ‖u‖)
          (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using u.norm_apply_le x)
        simpa [V, Real.norm_eq_abs, mul_comm] using h1
      by_cases hV : V = 0
      · rw [hV, inv_zero, zero_mul]
        positivity
      · have hVpos : 0 < V := lt_of_le_of_ne hVnn (Ne.symm hV)
        calc V⁻¹ * |∫ x, u x ∂riemannianVolume I M|
            ≤ V⁻¹ * (V * (A.count * ‖u‖)) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hVpos.le)
          _ = A.count * ‖u‖ := inv_mul_cancel_left₀ hV _

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma avgCLM_apply (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) (u : ManifoldCkHolder k A α) :
    avgCLM k A α u = ((riemannianVolume I M).real univ)⁻¹ * ∫ x, u x ∂riemannianVolume I M := by
  dsimp only [avgCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
lemma avgCLM_constCLM [Nonempty M] (k : ℕ) (A : ManifoldAtlas I M) (α : ℝ≥0) (hα1 : α ≤ 1)
    (c : ℝ) : avgCLM k A α (ManifoldCkHolder.constCLM k A α hα1 c) = c := by
  have hVpos : 0 < (riemannianVolume I M).real univ := riemannianVolume_real_univ_pos (I := I)
  rw [avgCLM_apply]
  simp only [ManifoldCkHolder.constCLM_apply, integral_const, smul_eq_mul]
  exact inv_mul_cancel_left₀ hVpos.ne' c

/-- The shifted half-Laplacian `ψ ↦ (1/2) Δ_g ψ - avg_g(ψ)` on `ManifoldCkHolder`. -/
def halfLaplaceSubAvgCLM (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ManifoldCkHolder 2 A α →L[ℝ] ManifoldCkHolder 0 A α :=
  (1 / 2 : ℝ) • laplaceBeltramiCLM A hα1 -
    (ManifoldCkHolder.constCLM 0 A α hα1).comp (avgCLM 2 A α)

@[simp]
theorem halfLaplaceSubAvgCLM_apply (A : ManifoldAtlas I M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : ManifoldCkHolder 2 A α) (x : M) :
    halfLaplaceSubAvgCLM A hα1 u x =
      (1 / 2 : ℝ) * laplaceBeltrami I (u : M → ℝ) x - avgCLM 2 A α u := by
  rw [halfLaplaceSubAvgCLM, FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply, ManifoldCkHolder.sub_apply,
    ManifoldCkHolder.smul_apply, laplaceBeltramiCLM_apply, ManifoldCkHolder.constCLM_apply]

end AverageOperator

end Operators

end TauCeti.Manifold

end
