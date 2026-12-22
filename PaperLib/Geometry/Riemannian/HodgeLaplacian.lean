/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeChart

import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Coordinate Hodge Laplacian and elliptic classical symbols

This module computes the coordinate differential expressions of the exterior derivative `d`,
codifferential `d*`, and Hodge Laplacian `Δ = d d* + d* d` in a `HodgeChart`, proves that the
principal symbol of `Δ` is a strictly positive scalar multiple of the identity, and constructs the
globally elliptic order-`2` classical symbol `ellipticSymbol` for `W ∘ Δ`, its compactly supported
localization `localSymbol`, and its first-order commutator `commSymbol` with a smooth real cutoff.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped ContDiff Manifold RealInnerProductSpace SchwartzMap Topology

namespace PaperLib.HodgeChart

open TauCeti

/-! ### Section 1: Coordinate `d`, `d*`, `Δ`, and scalar principal symbol -/

section DiffAndLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

private theorem fderiv_single_eq_iteratedFDeriv_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : CoordinateSpace m → F} {y : CoordinateSpace m}
    (hf : ContDiffAt ℝ 2 f y) (i j : Fin m) :
    fderiv ℝ (fun y' ↦ fderiv ℝ f y' (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1) =
      iteratedFDeriv ℝ 2 f y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  rw [iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y' ↦ fderiv ℝ f y' (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) y)) y :=
    (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
      y hfd.hasFDerivAt
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using
    congrArg (fun L : CoordinateSpace m →L[ℝ] F ↦ L (EuclideanSpace.single i 1)) hcomp.fderiv

private theorem contDiffOn_fderiv_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (CoordinateSpace m)} (hs : IsOpen s) {f : CoordinateSpace m → F}
    (hf : ContDiffOn ℝ ∞ f s) (j : Fin m) :
    ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) s := fun y hy ↦ by
  have hat : ContDiffAt ℝ ∞ f y := hf.contDiffAt (hs.mem_nhds hy)
  have hc : ContDiffAt ℝ ∞
      (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))) (fderiv ℝ f y) :=
    (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt
  exact (hc.comp y (hat.fderiv_right (m := ∞) (by simp))).contDiffWithinAt

private theorem differentiableAt_fderiv_single {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : CoordinateSpace m → F} {y : CoordinateSpace m}
    (hf : ContDiffAt ℝ 2 f y) (j : Fin m) :
    DifferentiableAt ℝ (fun y' ↦ fderiv ℝ f y' (EuclideanSpace.single j 1)) y :=
  (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))).differentiableAt.comp
    y ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

/-- Constant matrix representing exterior multiplication by the `j`-th coordinate covector
`bE.coord j` in `FormIdx` coordinates. -/
def diffMat (bE : Module.Basis (Fin m) ℝ E) (k : ℕ) (j : Fin m) :
    (FormIdx m k → ℝ) →L[ℝ] (FormIdx m (k + 1) → ℝ) :=
  ((formCoordEquiv bE (k + 1)).toLinearMap ∘ₗ
    extMult k (bE.coord j).toContinuousLinearMap ∘ₗ
    (formCoordEquiv bE k).symm.toLinearMap).toContinuousLinearMap

@[simp]
theorem diffMat_apply (bE : Module.Basis (Fin m) ℝ E) (k : ℕ) (j : Fin m)
    (v : FormIdx m k → ℝ) :
    diffMat bE k j v =
      formCoordEquiv bE (k + 1)
        (extMult k (bE.coord j).toContinuousLinearMap ((formCoordEquiv bE k).symm v)) :=
  (rfl)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem formInBall_mextDeriv (c : HodgeChart I o)
    (φ : SmoothForm I M ℝ k) {y : CoordinateSpace m} (hy : y ∈ Metric.ball c.center c.R) :
    c.formInBall (mextDerivₗ I k φ).val y =
      ∑ j : Fin m,
        diffMat c.bE k j (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single j 1)) := by
  have hy2 : y ∈ Metric.closedBall c.center c.R := Metric.ball_subset_closedBall hy
  have hz_int : c.toModel y ∈ interior (extChartAt I c.x₀).target :=
    c.toModel_mem_interior_target hy2
  have hz_tgt : c.toModel y ∈ (extChartAt I c.x₀).target := interior_subset hz_int
  have hrange : range I ∈ 𝓝 (c.toModel y) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hz_int)
      (interior_subset.trans (extChartAt_target_subset_range c.x₀))
  let xm : M := (extChartAt I c.x₀).symm (c.toModel y)
  have hdiff_self : DifferentiableWithinAt ℝ (RoughForm.inChartAt (I := I) φ.val xm) (range I)
      (extChartAt I xm xm) :=
    ((φ.isSmoothForm.contDiffWithinAt_inChartAt_self xm).of_le (by simp)
      ).differentiableWithinAt one_ne_zero
  have _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let φc : E → E [⋀^Fin k]→L[ℝ] ℝ := RoughForm.inChartAt (I := I) φ.val c.x₀
  have htoModel : c.toModel = (eCoord c.bE).symm := funext c.toModel_apply
  have hform_eq : c.formInBall φ.val = (formCoordEquiv c.bE k) ∘ fun y' ↦ φc (c.toModel y') :=
    funext fun y' ↦ c.formInBall_apply φ.val y'
  have hdiff_inChart : DifferentiableAt ℝ φc (c.toModel y) :=
    ((φ.isSmoothForm.contDiffOn_inChartAt_interior_target c.x₀).contDiffAt
      (isOpen_interior.mem_nhds hz_int)).differentiableAt (by simp)
  have hdiff_toModel : HasFDerivAt c.toModel (eCoord c.bE).symm.toContinuousLinearMap y := by
    rw [htoModel]
    exact (eCoord c.bE).symm.hasFDerivAt
  have hdiff_comp : HasFDerivAt (fun y' ↦ φc (c.toModel y'))
      ((fderiv ℝ φc (c.toModel y)).comp (eCoord c.bE).symm.toContinuousLinearMap) y :=
    hdiff_inChart.hasFDerivAt.comp y hdiff_toModel
  have hfd_formInBall : ∀ j : Fin m,
      (formCoordEquiv c.bE k).symm
        (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single j 1)) =
      fderiv ℝ φc (c.toModel y) (c.bE j) := fun j ↦ by
    have h1 : fderiv ℝ (c.formInBall φ.val) y =
        (formCoordEquiv c.bE k).toContinuousLinearMap.comp
          ((fderiv ℝ φc (c.toModel y)).comp (eCoord c.bE).symm.toContinuousLinearMap) := by
      rw [hform_eq]
      exact ((formCoordEquiv c.bE k).hasFDerivAt.comp y hdiff_comp).fderiv
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, eCoord_symm_single]
  have hext_eq : extDerivWithin φc (range I) (c.toModel y) = extDeriv φc (c.toModel y) := by
    rw [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds hrange]
  ext s
  rw [c.formInBall_apply, mextDerivₗ_apply, RoughForm.inChartAt_mextDeriv φ.val hz_tgt hdiff_self,
    hext_eq, formCoordEquiv_apply, extDeriv_apply hdiff_inChart, Finset.sum_apply]
  have hrhs : ∀ j : Fin m,
      diffMat c.bE k j (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single j 1)) s =
      ∑ r : Fin (k + 1), (-1 : ℝ) ^ r.val •
        ((c.bE.coord j (c.bE (powersetCard.ofFinEmbEquiv.symm s r))) •
          (fderiv ℝ φc (c.toModel y) (c.bE j)
            (r.removeNth (c.bE ∘ powersetCard.ofFinEmbEquiv.symm s)))) := fun j ↦ by
    rw [diffMat_apply, formCoordEquiv_apply, extMult_apply, hfd_formInBall]
    rfl
  simp_rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsingle : ∀ j : Fin m,
      c.bE.coord j (c.bE (powersetCard.ofFinEmbEquiv.symm s r)) =
      if j = powersetCard.ofFinEmbEquiv.symm s r then 1 else 0 := fun j ↦ by
    simp [c.bE.coord_apply, c.bE.repr_self, Finsupp.single_apply]
  simp_rw [hsingle, ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  let ev : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ E ℝ (r.removeNth (c.bE ∘ powersetCard.ofFinEmbEquiv.symm s))
  have heval : HasFDerivAt (ev ∘ φc) (ev.comp (fderiv ℝ φc (c.toModel y))) (c.toModel y) :=
    ev.hasFDerivAt.comp (c.toModel y) hdiff_inChart.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (c.bE (powersetCard.ofFinEmbEquiv.symm s r)))
    heval.fderiv

/-- Principal first-order coefficient of the codifferential `d*` in coordinates. -/
def codiffA (c : HodgeChart I o) (hkl : k + 1 + l = m) (j : Fin m) (y : CoordinateSpace m) :
    (FormIdx m (k + 1) → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  (-1 : ℝ) ^ (m * (k + 2) + 1) •
    (c.starMat (show l + 1 + k = m by omega) y).comp
      ((diffMat c.bE l j).comp (c.starMat hkl y))

/-- Zeroth-order coefficient of the codifferential `d*` in coordinates. -/
def codiffB (c : HodgeChart I o) (hkl : k + 1 + l = m) (y : CoordinateSpace m) :
    (FormIdx m (k + 1) → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  (-1 : ℝ) ^ (m * (k + 2) + 1) •
    ∑ j : Fin m, (c.starMat (show l + 1 + k = m by omega) y).comp
      ((diffMat c.bE l j).comp (fderiv ℝ (c.starMat hkl) y (EuclideanSpace.single j 1)))

theorem contDiffOn_codiffA [T2Space M] (c : HodgeChart I o) (hkl : k + 1 + l = m) (j : Fin m) :
    ContDiffOn ℝ ∞ (c.codiffA hkl j) (Metric.ball c.center c.R) := by
  have h1 := c.contDiffOn_starMat (show l + 1 + k = m by omega)
  have h2 := c.contDiffOn_starMat hkl
  have hcomp1 : ContDiffOn ℝ ∞ (fun y ↦ (diffMat c.bE l j).comp (c.starMat hkl y))
      (Metric.ball c.center c.R) :=
    (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m l → ℝ)
      (FormIdx m (l + 1) → ℝ) (diffMat c.bE l j)).contDiff.comp_contDiffOn h2
  have hcomp2 : ContDiffOn ℝ ∞
      (fun y ↦ (c.starMat (show l + 1 + k = m by omega) y).comp
        ((diffMat c.bE l j).comp (c.starMat hkl y)))
      (Metric.ball c.center c.R) :=
    (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m (l + 1) → ℝ)
      (FormIdx m k → ℝ)).isBoundedBilinearMap.contDiff.comp_contDiffOn (h1.prodMk hcomp1)
  exact hcomp2.const_smul _

theorem contDiffOn_codiffB [T2Space M] (c : HodgeChart I o) (hkl : k + 1 + l = m) :
    ContDiffOn ℝ ∞ (c.codiffB hkl) (Metric.ball c.center c.R) := by
  have h1 := c.contDiffOn_starMat (show l + 1 + k = m by omega)
  have h2 := c.contDiffOn_starMat hkl
  refine (ContDiffOn.sum fun j _ ↦ ?_).const_smul _
  have hfd : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (c.starMat hkl) y (EuclideanSpace.single j 1))
      (Metric.ball c.center c.R) :=
    contDiffOn_fderiv_single Metric.isOpen_ball h2 j
  have hcomp1 : ContDiffOn ℝ ∞
      (fun y ↦ (diffMat c.bE l j).comp (fderiv ℝ (c.starMat hkl) y (EuclideanSpace.single j 1)))
      (Metric.ball c.center c.R) :=
    (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m l → ℝ)
      (FormIdx m (l + 1) → ℝ) (diffMat c.bE l j)).contDiff.comp_contDiffOn hfd
  exact (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m (l + 1) → ℝ)
    (FormIdx m k → ℝ)).isBoundedBilinearMap.contDiff.comp_contDiffOn (h1.prodMk hcomp1)

theorem formInBall_codifferential [T2Space M] (c : HodgeChart I o)
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) {y : CoordinateSpace m}
    (hy : y ∈ Metric.ball c.center c.R) :
    c.formInBall (SmoothForm.codifferential o hkl β).val y =
      (∑ j : Fin m, c.codiffA hkl j y
        (fderiv ℝ (c.formInBall β.val) y (EuclideanSpace.single j 1))) +
        c.codiffB hkl y (c.formInBall β.val y) := by
  have hy2 : y ∈ Metric.ball c.center c.R := hy
  have hy2c : y ∈ Metric.closedBall c.center c.R := Metric.ball_subset_closedBall hy2
  have hlk : l + 1 + k = m := by omega
  rw [SmoothForm.codifferential_apply o hkl hlk]
  change c.formInBall
      ((-1 : ℝ) ^ (m * (k + 2) + 1) •
        (SmoothForm.hodgeStar o hlk (mextDerivₗ I l (SmoothForm.hodgeStar o hkl β))).val) y = _
  rw [c.formInBall_smul, c.formInBall_hodgeStar hlk _ hy2c, c.formInBall_mextDeriv _ hy2]
  have hstar_eq : c.formInBall (SmoothForm.hodgeStar o hkl β).val =ᶠ[𝓝 y]
      fun y' ↦ c.starMat hkl y' (c.formInBall β.val y') := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy2] with y' hy'
    exact c.formInBall_hodgeStar hkl β (Metric.ball_subset_closedBall hy')
  have hfd_S : DifferentiableAt ℝ (c.starMat hkl) y :=
    ((c.contDiffOn_starMat hkl).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have hfd_β : DifferentiableAt ℝ (c.formInBall β.val) y :=
    ((c.contDiffOn_formInBall β).contDiffAt (Metric.isOpen_ball.mem_nhds hy2)).differentiableAt
      (by simp)
  have hprod : ∀ j : Fin m,
      fderiv ℝ (c.formInBall (SmoothForm.hodgeStar o hkl β).val) y (EuclideanSpace.single j 1) =
      c.starMat hkl y (fderiv ℝ (c.formInBall β.val) y (EuclideanSpace.single j 1)) +
        fderiv ℝ (c.starMat hkl) y (EuclideanSpace.single j 1) (c.formInBall β.val y) := fun j ↦ by
    rw [hstar_eq.fderiv_eq, fderiv_clm_apply hfd_S hfd_β]
    simp [ContinuousLinearMap.flip_apply]
  simp_rw [hprod, map_add, Finset.sum_add_distrib, map_add, smul_add, codiffA, codiffB,
    map_sum, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Finset.smul_sum]

/-- Helper for second-order coefficients of `d* d` in coordinates. -/
private def dstarDA (c : HodgeChart I o) (hkl : k + (l + 1) = m) (i j : Fin m)
    (y : CoordinateSpace m) : (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  (c.codiffA (show k + 1 + l = m by omega) i y).comp (diffMat c.bE k j)

private def dstarDB (c : HodgeChart I o) (hkl : k + (l + 1) = m) (j : Fin m)
    (y : CoordinateSpace m) : (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  (c.codiffB (show k + 1 + l = m by omega) y).comp (diffMat c.bE k j)

/-- Helper for second-order coefficients of `d d*` in coordinates. -/
private def dDstarA (c : HodgeChart I o) (hkl : k + 1 + l = m) (i j : Fin m)
    (y : CoordinateSpace m) : (FormIdx m (k + 1) → ℝ) →L[ℝ] (FormIdx m (k + 1) → ℝ) :=
  (diffMat c.bE k i).comp (c.codiffA hkl j y)

private def dDstarB (c : HodgeChart I o) (hkl : k + 1 + l = m) (j : Fin m)
    (y : CoordinateSpace m) : (FormIdx m (k + 1) → ℝ) →L[ℝ] (FormIdx m (k + 1) → ℝ) :=
  (∑ i : Fin m, (diffMat c.bE k i).comp
      (fderiv ℝ (c.codiffA hkl j) y (EuclideanSpace.single i 1))) +
    (diffMat c.bE k j).comp (c.codiffB hkl y)

private def dDstarC (c : HodgeChart I o) (hkl : k + 1 + l = m) (y : CoordinateSpace m) :
    (FormIdx m (k + 1) → ℝ) →L[ℝ] (FormIdx m (k + 1) → ℝ) :=
  ∑ i : Fin m, (diffMat c.bE k i).comp
    (fderiv ℝ (c.codiffB hkl) y (EuclideanSpace.single i 1))

private theorem formInBall_codifferential_mextDeriv [T2Space M]
    (c : HodgeChart I o) (hkl : k + (l + 1) = m) (φ : SmoothForm I M ℝ k)
    {y : CoordinateSpace m} (hy : y ∈ Metric.ball c.center c.R) :
    c.formInBall (SmoothForm.codifferential o (show k + 1 + l = m by omega)
        (mextDerivₗ I k φ)).val y =
      (∑ i : Fin m, ∑ j : Fin m, c.dstarDA hkl i j y
        (iteratedFDeriv ℝ 2 (c.formInBall φ.val) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) +
      (∑ j : Fin m, c.dstarDB hkl j y
        (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single j 1))) := by
  have hy2 : y ∈ Metric.ball c.center c.R := hy
  rw [c.formInBall_codifferential _ _ hy, c.formInBall_mextDeriv φ hy2]
  have hd_eq : c.formInBall (mextDerivₗ I k φ).val =ᶠ[𝓝 y]
      fun y' ↦ ∑ j : Fin m, diffMat c.bE k j
        (fderiv ℝ (c.formInBall φ.val) y' (EuclideanSpace.single j 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy2] with y' hy'
    exact c.formInBall_mextDeriv φ hy'
  have hφ2 : ContDiffAt ℝ 2 (c.formInBall φ.val) y :=
    ((c.contDiffOn_formInBall φ).contDiffAt (Metric.isOpen_ball.mem_nhds hy2)).of_le (by simp)
  have hfd_j : ∀ j : Fin m,
      DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (c.formInBall φ.val) y'
          (EuclideanSpace.single j 1)) y :=
    fun j ↦ differentiableAt_fderiv_single hφ2 j
  have hterm : ∀ i : Fin m,
      fderiv ℝ (c.formInBall (mextDerivₗ I k φ).val) y (EuclideanSpace.single i 1) =
      ∑ j : Fin m, diffMat c.bE k j
        (iteratedFDeriv ℝ 2 (c.formInBall φ.val) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := fun i ↦ by
    have hdiff_term : ∀ j : Fin m, DifferentiableAt ℝ
        (fun y' ↦ diffMat c.bE k j (fderiv ℝ (c.formInBall φ.val) y' (EuclideanSpace.single j 1)))
        y := fun j ↦ (diffMat c.bE k j).differentiableAt.comp y (hfd_j j)
    rw [hd_eq.fderiv_eq, fderiv_fun_sum fun j _ ↦ hdiff_term j, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : HasFDerivAt
        (fun y' ↦ diffMat c.bE k j (fderiv ℝ (c.formInBall φ.val) y' (EuclideanSpace.single j 1)))
        ((diffMat c.bE k j).comp
          (fderiv ℝ (fun y' ↦ fderiv ℝ (c.formInBall φ.val) y' (EuclideanSpace.single j 1)) y)) y :=
      (diffMat c.bE k j).hasFDerivAt.comp y (hfd_j j).hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, fderiv_single_eq_iteratedFDeriv_two hφ2 i j]
  simp_rw [hterm, map_sum, dstarDA, dstarDB, ContinuousLinearMap.comp_apply]

private theorem formInBall_mextDeriv_codifferential [T2Space M]
    (c : HodgeChart I o) (hkl : k + 1 + l = m) (φ : SmoothForm I M ℝ (k + 1))
    {y : CoordinateSpace m} (hy : y ∈ Metric.ball c.center c.R) :
    c.formInBall (mextDerivₗ I k (SmoothForm.codifferential o hkl φ)).val y =
      (∑ i : Fin m, ∑ j : Fin m, c.dDstarA hkl i j y
        (iteratedFDeriv ℝ 2 (c.formInBall φ.val) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) +
      (∑ j : Fin m, c.dDstarB hkl j y
        (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single j 1))) +
      c.dDstarC hkl y (c.formInBall φ.val y) := by
  have hy2 : y ∈ Metric.ball c.center c.R := hy
  rw [c.formInBall_mextDeriv _ hy2]
  have hcod_eq : c.formInBall (SmoothForm.codifferential o hkl φ).val =ᶠ[𝓝 y]
      fun y' ↦ (∑ j : Fin m, c.codiffA hkl j y'
        (fderiv ℝ (c.formInBall φ.val) y' (EuclideanSpace.single j 1))) +
        c.codiffB hkl y' (c.formInBall φ.val y') := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y' hy'
    exact c.formInBall_codifferential hkl φ hy'
  have hφ2 : ContDiffAt ℝ 2 (c.formInBall φ.val) y :=
    ((c.contDiffOn_formInBall φ).contDiffAt (Metric.isOpen_ball.mem_nhds hy2)).of_le (by simp)
  have hfd_φ : DifferentiableAt ℝ (c.formInBall φ.val) y := hφ2.differentiableAt (by norm_num)
  have hfd_j : ∀ j : Fin m,
      DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (c.formInBall φ.val) y'
          (EuclideanSpace.single j 1)) y :=
    fun j ↦ differentiableAt_fderiv_single hφ2 j
  have hfd_A : ∀ j : Fin m, DifferentiableAt ℝ (c.codiffA hkl j) y := fun j ↦
    ((c.contDiffOn_codiffA hkl j).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have hfd_B : DifferentiableAt ℝ (c.codiffB hkl) y :=
    ((c.contDiffOn_codiffB hkl).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
      (by simp)
  have hterm : ∀ i : Fin m,
      fderiv ℝ (c.formInBall (SmoothForm.codifferential o hkl φ).val) y
          (EuclideanSpace.single i 1) =
      (∑ j : Fin m, (c.codiffA hkl j y
          (iteratedFDeriv ℝ 2 (c.formInBall φ.val) y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        fderiv ℝ (c.codiffA hkl j) y (EuclideanSpace.single i 1)
          (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single j 1)))) +
      (c.codiffB hkl y (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single i 1)) +
        fderiv ℝ (c.codiffB hkl) y (EuclideanSpace.single i 1) (c.formInBall φ.val y)) := fun i ↦ by
    rw [hcod_eq.fderiv_eq,
      fderiv_fun_add
        (DifferentiableAt.fun_sum fun j _ ↦ (hfd_A j).clm_apply (hfd_j j))
        (hfd_B.clm_apply hfd_φ),
      add_apply, fderiv_fun_sum fun j _ ↦ (hfd_A j).clm_apply (hfd_j j), sum_apply,
      fderiv_clm_apply hfd_B hfd_φ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_clm_apply (hfd_A j) (hfd_j j)]
      simp [ContinuousLinearMap.flip_apply, fderiv_single_eq_iteratedFDeriv_two hφ2 i j]
  simp_rw [hterm, map_add, map_sum, map_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ diffMat c.bE k i (fderiv ℝ (c.codiffA hkl j) y (EuclideanSpace.single i 1)
      (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single j 1))))]
  simp only [dDstarA, dDstarB, dDstarC, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    Finset.sum_add_distrib]
  abel

/-- Second-order coefficient matrix `lapA` of the Hodge Laplacian in coordinates. -/
def lapA (c : HodgeChart I o) :
    ∀ {k l : ℕ}, k + l = m → Fin m → Fin m → CoordinateSpace m →
      (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ)
  | 0, 0, _, _, _, _ => 0
  | 0, _ + 1, hkl, i, j, y => c.dstarDA hkl i j y
  | _ + 1, 0, hkl, i, j, y => c.dDstarA hkl i j y
  | _ + 1, _ + 1, hkl, i, j, y => c.dstarDA hkl i j y + c.dDstarA (by omega) i j y

/-- First-order coefficient matrix `lapB` of the Hodge Laplacian in coordinates. -/
def lapB (c : HodgeChart I o) :
    ∀ {k l : ℕ}, k + l = m → Fin m → CoordinateSpace m →
      (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ)
  | 0, 0, _, _, _ => 0
  | 0, _ + 1, hkl, j, y => c.dstarDB hkl j y
  | _ + 1, 0, hkl, j, y => c.dDstarB hkl j y
  | _ + 1, _ + 1, hkl, j, y => c.dstarDB hkl j y + c.dDstarB (by omega) j y

/-- Zeroth-order coefficient matrix `lapC` of the Hodge Laplacian in coordinates. -/
def lapC (c : HodgeChart I o) :
    ∀ {k l : ℕ}, k + l = m → CoordinateSpace m →
      (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ)
  | 0, 0, _, _ => 0
  | 0, _ + 1, _, _ => 0
  | _ + 1, 0, hkl, y => c.dDstarC hkl y
  | _ + 1, _ + 1, hkl, y => c.dDstarC (by omega) y

private theorem contDiffOn_dstarDA [T2Space M] (c : HodgeChart I o) (hkl : k + (l + 1) = m)
    (i j : Fin m) : ContDiffOn ℝ ∞ (c.dstarDA hkl i j) (Metric.ball c.center c.R) :=
  ((ContinuousLinearMap.compL ℝ (FormIdx m k → ℝ) (FormIdx m (k + 1) → ℝ)
    (FormIdx m k → ℝ)).flip (diffMat c.bE k j)).contDiff.comp_contDiffOn
    (c.contDiffOn_codiffA (by omega) i)

private theorem contDiffOn_dstarDB [T2Space M] (c : HodgeChart I o) (hkl : k + (l + 1) = m)
    (j : Fin m) : ContDiffOn ℝ ∞ (c.dstarDB hkl j) (Metric.ball c.center c.R) :=
  ((ContinuousLinearMap.compL ℝ (FormIdx m k → ℝ) (FormIdx m (k + 1) → ℝ)
    (FormIdx m k → ℝ)).flip (diffMat c.bE k j)).contDiff.comp_contDiffOn
    (c.contDiffOn_codiffB (by omega))

private theorem contDiffOn_dDstarA [T2Space M] (c : HodgeChart I o) (hkl : k + 1 + l = m)
    (i j : Fin m) : ContDiffOn ℝ ∞ (c.dDstarA hkl i j) (Metric.ball c.center c.R) :=
  (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m k → ℝ)
    (FormIdx m (k + 1) → ℝ) (diffMat c.bE k i)).contDiff.comp_contDiffOn
    (c.contDiffOn_codiffA hkl j)

private theorem contDiffOn_dDstarB [T2Space M] (c : HodgeChart I o) (hkl : k + 1 + l = m)
    (j : Fin m) : ContDiffOn ℝ ∞ (c.dDstarB hkl j) (Metric.ball c.center c.R) := by
  refine (ContDiffOn.sum fun i _ ↦ ?_).add ?_
  · have hfd : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (c.codiffA hkl j) y (EuclideanSpace.single i 1))
        (Metric.ball c.center c.R) :=
      contDiffOn_fderiv_single Metric.isOpen_ball (c.contDiffOn_codiffA hkl j) i
    exact (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m k → ℝ)
      (FormIdx m (k + 1) → ℝ) (diffMat c.bE k i)).contDiff.comp_contDiffOn hfd
  · exact (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m k → ℝ)
      (FormIdx m (k + 1) → ℝ) (diffMat c.bE k j)).contDiff.comp_contDiffOn
      (c.contDiffOn_codiffB hkl)

private theorem contDiffOn_dDstarC [T2Space M] (c : HodgeChart I o) (hkl : k + 1 + l = m) :
    ContDiffOn ℝ ∞ (c.dDstarC hkl) (Metric.ball c.center c.R) := by
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hfd : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (c.codiffB hkl) y (EuclideanSpace.single i 1))
      (Metric.ball c.center c.R) :=
    contDiffOn_fderiv_single Metric.isOpen_ball (c.contDiffOn_codiffB hkl) i
  exact (ContinuousLinearMap.compL ℝ (FormIdx m (k + 1) → ℝ) (FormIdx m k → ℝ)
    (FormIdx m (k + 1) → ℝ) (diffMat c.bE k i)).contDiff.comp_contDiffOn hfd

theorem contDiffOn_lapA [T2Space M] (c : HodgeChart I o) (hkl : k + l = m) (i j : Fin m) :
    ContDiffOn ℝ ∞ (c.lapA hkl i j) (Metric.ball c.center c.R) := by
  rcases k with _ | k <;> rcases l with _ | l
  · exact contDiffOn_const
  · exact c.contDiffOn_dstarDA hkl i j
  · exact c.contDiffOn_dDstarA hkl i j
  · exact (c.contDiffOn_dstarDA hkl i j).add (c.contDiffOn_dDstarA (by omega) i j)

theorem contDiffOn_lapB [T2Space M] (c : HodgeChart I o) (hkl : k + l = m) (j : Fin m) :
    ContDiffOn ℝ ∞ (c.lapB hkl j) (Metric.ball c.center c.R) := by
  rcases k with _ | k <;> rcases l with _ | l
  · exact contDiffOn_const
  · exact c.contDiffOn_dstarDB hkl j
  · exact c.contDiffOn_dDstarB hkl j
  · exact (c.contDiffOn_dstarDB hkl j).add (c.contDiffOn_dDstarB (by omega) j)

theorem contDiffOn_lapC [T2Space M] (c : HodgeChart I o) (hkl : k + l = m) :
    ContDiffOn ℝ ∞ (c.lapC hkl) (Metric.ball c.center c.R) := by
  rcases k with _ | k <;> rcases l with _ | l
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact c.contDiffOn_dDstarC hkl
  · exact c.contDiffOn_dDstarC (by omega)

theorem formInBall_hodgeLaplacian [T2Space M] (c : HodgeChart I o)
    (hkl : k + l = m) (φ : SmoothForm I M ℝ k) {y : CoordinateSpace m}
    (hy : y ∈ Metric.ball c.center c.R) :
    c.formInBall (SmoothForm.hodgeLaplacian o hkl φ).val y =
      (∑ i : Fin m, ∑ j : Fin m, c.lapA hkl i j y
        (iteratedFDeriv ℝ 2 (c.formInBall φ.val) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])) +
      (∑ i : Fin m, c.lapB hkl i y
        (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single i 1))) +
      c.lapC hkl y (c.formInBall φ.val y) := by
  rcases k with _ | k <;> rcases l with _ | l
  · rw [SmoothForm.hodgeLaplacian_zero_zero]
    simp only [lapA, lapB, lapC, zero_apply, Finset.sum_const_zero, add_zero]
    exact c.formInBall_zero y
  · rw [SmoothForm.hodgeLaplacian_zero_add_one o hkl (by omega)]
    simp only [lapA, lapB, lapC, zero_apply, add_zero]
    exact c.formInBall_codifferential_mextDeriv hkl φ hy
  · rw [SmoothForm.hodgeLaplacian_add_one_zero]
    simp only [lapA, lapB, lapC]
    exact c.formInBall_mextDeriv_codifferential hkl φ hy
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl (by omega), SmoothForm.add_toRoughForm,
      c.formInBall_add, c.formInBall_codifferential_mextDeriv hkl φ hy,
      c.formInBall_mextDeriv_codifferential (by omega) φ hy]
    simp only [lapA, lapB, lapC, add_apply, Finset.sum_add_distrib]
    abel

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **Scalar principal symbol of the Hodge Laplacian in coordinates**: in positive dimension
`m ≠ 0`, at every `y ∈ closedBall c.center R` and `ξ ≠ 0`, `- ∑ i j, (ξ_i ξ_j) • lapA i j y`
is a strictly positive scalar multiple of the identity. -/
theorem lapA_principal_eq (c : HodgeChart I o) (hkl : k + l = m) (hm : m ≠ 0)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center c.R)
    {ξ : CoordinateSpace m} (hξ : ξ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      -(∑ i : Fin m, ∑ j : Fin m,
        (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
          c.lapA hkl i j y) =
      r • ContinuousLinearMap.id ℝ (FormIdx m k → ℝ) := by
  let _ := o.fact_finrank_tangentSpace (c.toManifold y)
  let aT : TangentSpace I (c.toManifold y) →L[ℝ] ℝ :=
    ((innerSL ℝ ξ).comp (eCoord c.bE).toContinuousLinearMap).comp
      (c.tangentEquiv hy).symm.toContinuousLinearMap
  let u : TangentSpace I (c.toManifold y) :=
    (InnerProductSpace.toDual ℝ (TangentSpace I (c.toManifold y))).symm aT
  have haT : innerSL ℝ u = aT :=
    (InnerProductSpace.toDual ℝ (TangentSpace I (c.toManifold y))).apply_symm_apply aT
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hξ
    have h0 : aT = 0 := by rw [← haT, hu0, map_zero]
    ext i
    have hi := congrArg (fun f : TangentSpace I (c.toManifold y) →L[ℝ] ℝ ↦
      f (c.tangentEquiv hy (c.bE i))) h0
    simp only [aT, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, eCoord_basis, innerSL_apply_apply,
      zero_apply] at hi
    simpa [EuclideanSpace.inner_single_right] using hi
  have hsum_diff : ∀ (p : ℕ) (v : FormIdx m p → ℝ),
      (∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ • diffMat c.bE p i) v =
      c.fiberEquiv (p + 1) hy (extMult p aT ((c.fiberEquiv p hy).symm v)) := by
    intro p v
    funext s
    simp only [sum_apply, smul_apply, diffMat_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcongr : c.fiberEquiv (p + 1) hy (extMult p aT ((c.fiberEquiv p hy).symm v)) s =
        ∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ *
          formCoordEquiv c.bE (p + 1)
            (extMult p (c.bE.coord i).toContinuousLinearMap
              ((formCoordEquiv c.bE p).symm v)) s := by
      have haT_eq : aT.comp (c.tangentEquiv hy).toContinuousLinearMap =
          ∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ •
            (c.bE.coord i).toContinuousLinearMap := by
        ext w
        simp only [aT, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, innerSL_apply_apply, sum_apply, smul_apply,
          LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
        rw [eCoord_eq_sum_single c.bE w, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right]
        ring
      rw [c.fiberEquiv_apply (p + 1) hy, formCoordEquiv_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, extMult_apply]
      simp_rw [formCoordEquiv_apply, extMult_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have harg : aT (c.tangentEquiv hy (c.bE (powersetCard.ofFinEmbEquiv.symm s r))) =
          ∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ *
            c.bE.coord i (c.bE (powersetCard.ofFinEmbEquiv.symm s r)) := by
        have := congrArg (fun L : E →L[ℝ] ℝ ↦
          L (c.bE (powersetCard.ofFinEmbEquiv.symm s r))) haT_eq
        simpa [sum_apply, smul_apply, smul_eq_mul] using this
      have hval : ((c.fiberEquiv p hy).symm v)
          (r.removeNth (fun j ↦ c.tangentEquiv hy (c.bE (powersetCard.ofFinEmbEquiv.symm s j)))) =
          ((formCoordEquiv c.bE p).symm v)
            (r.removeNth (c.bE ∘ powersetCard.ofFinEmbEquiv.symm s)) := by
        rw [c.fiberEquiv_symm_apply p hy]
        congr 1
        funext a
        simp [Fin.removeNth]
      simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        LinearMap.coe_toContinuousLinearMap', harg, hval, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact hcongr.symm
  have hsum_codiff : ∀ {p q : ℕ} (hpq : p + 1 + q = m) (v : FormIdx m (p + 1) → ℝ),
      (∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ • c.codiffA hpq i y) v =
      c.fiberEquiv p hy
        (codiffSymbol (o.orientationAt (c.toManifold y)) hpq aT
          ((c.fiberEquiv (p + 1) hy).symm v)) := by
    intro p q hpq v
    have hD := hsum_diff q (c.starMat hpq y v)
    simp only [codiffA, sum_apply, smul_apply, ContinuousLinearMap.comp_apply] at hD ⊢
    simp_rw [smul_comm (⟪ξ, _⟫) ((-1 : ℝ) ^ (m * (p + 2) + 1))]
    rw [codiffSymbol_apply, ← Finset.smul_sum]
    have hpull : ∑ x : Fin m, ⟪ξ, EuclideanSpace.single x (1 : ℝ)⟫ •
        c.starMat (show q + 1 + p = m by omega) y (diffMat c.bE q x (c.starMat hpq y v)) =
        c.starMat (show q + 1 + p = m by omega) y
          (∑ x : Fin m, ⟪ξ, EuclideanSpace.single x (1 : ℝ)⟫ •
            diffMat c.bE q x (c.starMat hpq y v)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ (map_smul _ _ _).symm
    rw [hpull, hD, c.starMat_apply_of_mem (show q + 1 + p = m by omega) hy,
      c.starMat_apply_of_mem hpq hy, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, map_smul]
  have hprod_dstarD : ∀ {p q : ℕ} (hpq : p + (q + 1) = m) (v : FormIdx m p → ℝ),
      (∑ i : Fin m, ∑ j : Fin m,
        (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
          c.dstarDA hpq i j y) v =
      c.fiberEquiv p hy
        (codiffSymbol (o.orientationAt (c.toManifold y)) (k := p) (l := q) (by omega) aT
          (extMult p aT ((c.fiberEquiv p hy).symm v))) := by
    intro p q hpq v
    have hfac : (∑ i : Fin m, ∑ j : Fin m,
          (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
            c.dstarDA hpq i j y) v =
        (∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ •
          c.codiffA (k := p) (l := q) (by omega) i y)
          ((∑ j : Fin m, ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ • diffMat c.bE p j) v) := by
      simp only [dstarDA, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [hfac, hsum_diff p v, hsum_codiff (p := p) (q := q) (by omega),
      ContinuousLinearEquiv.symm_apply_apply]
  have hprod_dDstar : ∀ {p q : ℕ} (hpq : p + 1 + q = m) (v : FormIdx m (p + 1) → ℝ),
      (∑ i : Fin m, ∑ j : Fin m,
        (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
          c.dDstarA hpq i j y) v =
      c.fiberEquiv (p + 1) hy
        (extMult p aT
          (codiffSymbol (o.orientationAt (c.toManifold y)) hpq aT
            ((c.fiberEquiv (p + 1) hy).symm v))) := by
    intro p q hpq v
    have hfac : (∑ i : Fin m, ∑ j : Fin m,
          (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
            c.dDstarA hpq i j y) v =
        (∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ • diffMat c.bE p i)
          ((∑ j : Fin m, ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ • c.codiffA hpq j y) v) := by
      simp only [dDstarA, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [hfac, hsum_codiff hpq v, hsum_diff p, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨‖u‖ ^ 2, sq_pos_of_pos (norm_pos_iff.2 hu_ne), ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hconj :
      (-(∑ i : Fin m, ∑ j : Fin m,
        (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
          c.lapA hkl i j y)) v =
      c.fiberEquiv k hy
        (hodgeLaplacianSymbol (o.orientationAt (c.toManifold y)) hkl aT
          ((c.fiberEquiv k hy).symm v)) := by
    rcases k with _ | k <;> rcases l with _ | l
    · exact absurd (by omega : m = 0) hm
    · simp only [lapA, laplacianSymbol_zero_add_one, neg_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, map_neg, hprod_dstarD hkl v]
    · simp only [lapA, laplacianSymbol_add_one_zero, neg_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, map_neg, hprod_dDstar hkl v]
    · simp only [lapA, laplacianSymbol_add_one_add_one, smul_add, Finset.sum_add_distrib,
        neg_apply, add_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        map_neg, map_add, hprod_dstarD hkl v, hprod_dDstar (by omega) v]
  rw [hconj, ← haT, laplacianSymbol_eq_norm_sq_smul _ hkl hm u]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, smul_apply, ContinuousLinearMap.id_apply]

end DiffAndLaplacian

/-! ### Section 2: Globally elliptic symbol and compactly supported localization -/

end PaperLib.HodgeChart

namespace PaperLib

open TauCeti

section BumpLadder

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] {m : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Coefficient cutoff bump equal to `1` on `closedBall c.center (3*R/4)` and supported in
`ball c.center (7*R/8)`. -/
def bumpCut (c : HodgeChart I o) : ContDiffBump c.center where
  rIn := 3 * c.R / 4
  rOut := 7 * c.R / 8
  rIn_pos := by linarith [c.hR_pos]
  rIn_lt_rOut := by linarith [c.hR_pos]

/-- Elliptic blending bump equal to `1` on `closedBall c.center (R/2)` and supported in
`ball c.center (5*R/8)`. -/
def bumpBlend (c : HodgeChart I o) : ContDiffBump c.center where
  rIn := c.R / 2
  rOut := 5 * c.R / 8
  rIn_pos := by linarith [c.hR_pos]
  rIn_lt_rOut := by linarith [c.hR_pos]

/-- Localization bump equal to `1` on `closedBall c.center (3*R/8)` and supported in
`ball c.center (7*R/16)`. -/
def bumpLoc (c : HodgeChart I o) : ContDiffBump c.center where
  rIn := 3 * c.R / 8
  rOut := 7 * c.R / 16
  rIn_pos := by linarith [c.hR_pos]
  rIn_lt_rOut := by linarith [c.hR_pos]

theorem bumpCut_rIn (c : HodgeChart I o) : (bumpCut c).rIn = 3 * c.R / 4 := (rfl)

theorem bumpCut_rOut (c : HodgeChart I o) : (bumpCut c).rOut = 7 * c.R / 8 := (rfl)

theorem bumpBlend_rIn (c : HodgeChart I o) : (bumpBlend c).rIn = c.R / 2 := (rfl)

theorem bumpBlend_rOut (c : HodgeChart I o) : (bumpBlend c).rOut = 5 * c.R / 8 := (rfl)

theorem bumpLoc_rIn (c : HodgeChart I o) : (bumpLoc c).rIn = 3 * c.R / 8 := (rfl)

theorem bumpLoc_rOut (c : HodgeChart I o) : (bumpLoc c).rOut = 7 * c.R / 16 := (rfl)

end BumpLadder

end PaperLib

namespace PaperLib.HodgeChart

open TauCeti

section ChartSymbols

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Cut-off weight matrix `bumpCut c y • c.weightMat k y`, smooth on all of `CoordinateSpace m`. -/
private def weightCut (c : HodgeChart I o) (k : ℕ) (y : CoordinateSpace m) :
    (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  bumpCut c y • c.weightMat k y

private theorem contDiff_weightCut (c : HodgeChart I o) (hkl : k + l = m) :
    ContDiff ℝ ∞ (c.weightCut k) :=
  contDiff_bump_smul (bumpCut c) (by rw [bumpCut_rOut]; linarith [c.hR_pos])
    (c.contDiffOn_weightMat hkl)

private def lapACut (c : HodgeChart I o) (hkl : k + l = m) (i j : Fin m) (y : CoordinateSpace m) :
    (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  bumpCut c y • c.lapA hkl i j y

private def lapBCut (c : HodgeChart I o) (hkl : k + l = m) (i : Fin m) (y : CoordinateSpace m) :
    (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  bumpCut c y • c.lapB hkl i y

private def lapCCut (c : HodgeChart I o) (hkl : k + l = m) (y : CoordinateSpace m) :
    (FormIdx m k → ℝ) →L[ℝ] (FormIdx m k → ℝ) :=
  bumpCut c y • c.lapC hkl y

private theorem contDiff_lapACut (c : HodgeChart I o) (hkl : k + l = m) (i j : Fin m) :
    ContDiff ℝ ∞ (c.lapACut hkl i j) :=
  contDiff_bump_smul (bumpCut c) (by rw [bumpCut_rOut]; linarith [c.hR_pos])
    (c.contDiffOn_lapA hkl i j)

private theorem contDiff_lapBCut (c : HodgeChart I o) (hkl : k + l = m) (i : Fin m) :
    ContDiff ℝ ∞ (c.lapBCut hkl i) :=
  contDiff_bump_smul (bumpCut c) (by rw [bumpCut_rOut]; linarith [c.hR_pos])
    (c.contDiffOn_lapB hkl i)

private theorem contDiff_lapCCut (c : HodgeChart I o) (hkl : k + l = m) :
    ContDiff ℝ ∞ (c.lapCCut hkl) :=
  contDiff_bump_smul (bumpCut c) (by rw [bumpCut_rOut]; linarith [c.hR_pos])
    (c.contDiffOn_lapC hkl)

/-- Second-order blended elliptic coefficient `A_tilde i j y` for `W ∘ Δ` blended with `-Δ_eucl`. -/
def ellA (c : HodgeChart I o) (hkl : k + l = m) (i j : Fin m) (y : CoordinateSpace m) :
    FormFiber m k →L[ℂ] FormFiber m k :=
  complexifyCLM m k k
    (bumpBlend c y • ((c.weightCut k y).comp (c.lapACut hkl i j y)) -
      (1 - bumpBlend c y) • (if i = j then ContinuousLinearMap.id ℝ _ else 0))

/-- First-order blended elliptic coefficient `B_tilde i y` for `W ∘ Δ`. -/
def ellB (c : HodgeChart I o) (hkl : k + l = m) (i : Fin m) (y : CoordinateSpace m) :
    FormFiber m k →L[ℂ] FormFiber m k :=
  complexifyCLM m k k (bumpBlend c y • ((c.weightCut k y).comp (c.lapBCut hkl i y)))

/-- Zeroth-order blended elliptic coefficient `C_tilde y` for `W ∘ Δ`. -/
def ellC (c : HodgeChart I o) (hkl : k + l = m) (y : CoordinateSpace m) :
    FormFiber m k →L[ℂ] FormFiber m k :=
  complexifyCLM m k k (bumpBlend c y • ((c.weightCut k y).comp (c.lapCCut hkl y)))

theorem contDiff_ellA (c : HodgeChart I o) (hkl : k + l = m) (i j : Fin m) :
    ContDiff ℝ ∞ (c.ellA hkl i j) := by
  have hcomp : ContDiff ℝ ∞ (fun y ↦ (c.weightCut k y).comp (c.lapACut hkl i j y)) :=
    (ContinuousLinearMap.compL ℝ (FormIdx m k → ℝ) (FormIdx m k → ℝ)
      (FormIdx m k → ℝ)).isBoundedBilinearMap.contDiff.comp
      ((c.contDiff_weightCut hkl).prodMk (c.contDiff_lapACut hkl i j))
  exact (complexifyCLM m k k).contDiff.comp
    (((bumpBlend c).contDiff.fun_smul hcomp).sub
      ((contDiff_const.sub (bumpBlend c).contDiff).fun_smul contDiff_const))

theorem contDiff_ellB (c : HodgeChart I o) (hkl : k + l = m) (i : Fin m) :
    ContDiff ℝ ∞ (c.ellB hkl i) := by
  have hcomp : ContDiff ℝ ∞ (fun y ↦ (c.weightCut k y).comp (c.lapBCut hkl i y)) :=
    (ContinuousLinearMap.compL ℝ (FormIdx m k → ℝ) (FormIdx m k → ℝ)
      (FormIdx m k → ℝ)).isBoundedBilinearMap.contDiff.comp
      ((c.contDiff_weightCut hkl).prodMk (c.contDiff_lapBCut hkl i))
  exact (complexifyCLM m k k).contDiff.comp ((bumpBlend c).contDiff.fun_smul hcomp)

theorem contDiff_ellC (c : HodgeChart I o) (hkl : k + l = m) :
    ContDiff ℝ ∞ (c.ellC hkl) := by
  have hcomp : ContDiff ℝ ∞ (fun y ↦ (c.weightCut k y).comp (c.lapCCut hkl y)) :=
    (ContinuousLinearMap.compL ℝ (FormIdx m k → ℝ) (FormIdx m k → ℝ)
      (FormIdx m k → ℝ)).isBoundedBilinearMap.contDiff.comp
      ((c.contDiff_weightCut hkl).prodMk (c.contDiff_lapCCut hkl))
  exact (complexifyCLM m k k).contDiff.comp ((bumpBlend c).contDiff.fun_smul hcomp)

/-- Globally elliptic order-`2` classical symbol matching `W ∘ Δ` on `closedBall c.center (R/2)`. -/
def ellipticSymbol (c : HodgeChart I o) (hkl : k + l = m) :
    ClassicalSymbol m (FormFiber m k) (FormFiber m k) 2 :=
  diffOp2Symbol (c.ellA hkl) (c.contDiff_ellA hkl)
    (c.ellB hkl) (c.contDiff_ellB hkl) (c.ellC hkl) (c.contDiff_ellC hkl)

/-- Compactly supported localization `bumpLoc c • ellipticSymbol` matching `W ∘ Δ` on
`closedBall c.center (3*R/8)`. -/
def localSymbol (c : HodgeChart I o) (hkl : k + l = m) :
    ClassicalSymbol m (FormFiber m k) (FormFiber m k) 2 :=
  diffOp2Symbol
    (fun i j y ↦ bumpLoc c y • c.ellA hkl i j y)
    (fun i j ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellA hkl i j))
    (fun i y ↦ bumpLoc c y • c.ellB hkl i y)
    (fun i ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellB hkl i))
    (fun y ↦ bumpLoc c y • c.ellC hkl y)
    ((bumpLoc c).contDiff.fun_smul (c.contDiff_ellC hkl))

/-- First-order commutator symbol `[localSymbol, η]` for a smooth real cutoff `η`. -/
def commSymbol (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) :
    ClassicalSymbol m (FormFiber m k) (FormFiber m k) 1 :=
  commDiffOp2Symbol
    (fun i j y ↦ bumpLoc c y • c.ellA hkl i j y)
    (fun i j ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellA hkl i j))
    (fun i y ↦ bumpLoc c y • c.ellB hkl i y)
    (fun i ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellB hkl i))
    η hη

theorem hasCompactSpatialSupport_localSymbol (c : HodgeChart I o) (hkl : k + l = m) :
    (c.localSymbol hkl).toSymbol.HasCompactSpatialSupport :=
  hasCompactSpatialSupport_diffOp2Symbol _ _ _ _ _ _
    (fun _ _ ↦ (bumpLoc c).hasCompactSupport.smul_right)
    (fun _ ↦ (bumpLoc c).hasCompactSupport.smul_right)
    (bumpLoc c).hasCompactSupport.smul_right

theorem hasCompactSpatialSupport_commSymbol (c : HodgeChart I o) (hkl : k + l = m)
    {η : CoordinateSpace m → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η) :
    (c.commSymbol hkl η hη).toSymbol.HasCompactSpatialSupport :=
  hasCompactSpatialSupport_commDiffOp2Symbol _ _ _ _ η hη hηs

/-- **Global ellipticity** of `c.ellipticSymbol hkl` in positive dimension `m ≠ 0`. -/
theorem isElliptic_ellipticSymbol (c : HodgeChart I o) (hkl : k + l = m) (hm : m ≠ 0) :
    (c.ellipticSymbol hkl).IsElliptic := by
  rw [ClassicalSymbol.isElliptic_iff]
  intro y ξ hξ
  rw [ellipticSymbol, coefficient_principal_diffOp2Symbol_of_ne_zero _ _ _ _ _ _ y hξ]
  have hre_smul : ∀ (a : ℝ) (L : FormFiber m k →L[ℂ] FormFiber m k),
      (-((a : ℝ) : ℂ)) • L = (-a : ℝ) • L := fun a L ↦ by
    ext z s; simp [Complex.real_smul]
  have hreal : (∑ i : Fin m, ∑ j : Fin m,
        (-(((⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ *
          ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ : ℝ) : ℂ))) • c.ellA hkl i j y) =
      complexifyCLM m k k
        (bumpBlend c y • ((c.weightCut k y).comp
            (-(∑ i : Fin m, ∑ j : Fin m,
              (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
                c.lapACut hkl i j y))) +
          ((1 - bumpBlend c y) * ‖ξ‖ ^ 2) • ContinuousLinearMap.id ℝ (FormIdx m k → ℝ)) := by
    have hnorm : ∑ i : Fin m, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ *
        ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [EuclideanSpace.inner_single_right, sq]
    simp_rw [hre_smul, ellA, ← map_smul, ← map_sum]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    have h1 : (∑ i : Fin m, ∑ j : Fin m,
        (-(⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫)) •
          (bumpBlend c y • (c.weightCut k y).comp (c.lapACut hkl i j y))) v =
        bumpBlend c y • (c.weightCut k y) (-(∑ i : Fin m, ∑ j : Fin m,
          (⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫) •
            c.lapACut hkl i j y) v) := by
      simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
      simp only [map_neg, map_sum, map_smul, neg_smul, smul_neg, Finset.sum_neg_distrib,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
    have h2 : (∑ i : Fin m, ∑ j : Fin m,
        (-(⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫)) •
          ((1 - bumpBlend c y) •
            (if i = j then ContinuousLinearMap.id ℝ (FormIdx m k → ℝ) else 0))) v =
        -(((1 - bumpBlend c y) * ‖ξ‖ ^ 2) • v) := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Finset.sum_smul]
      rw [← neg_smul]
      congr 1
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hnorm, mul_comm]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h1, h2, sub_neg_eq_add]
  rw [hreal]
  refine isInvertible_of_re_inner_pos _ fun z hz ↦ ?_
  rw [re_inner_complexifyCLM_self]
  have hnorm_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hξ)
  have hz_or : fiberRe m k z ≠ 0 ∨ fiberIm m k z ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hz
    rw [fiber_eq_realToFiber_add m k z, hboth.1, hboth.2]
    simp
  have hsum_sq_nonneg : ∀ v : FormIdx m k → ℝ, 0 ≤ ∑ s, v s * v s := fun v ↦
    Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _
  have hsum_sq_pos : ∀ {v : FormIdx m k → ℝ}, v ≠ 0 → 0 < ∑ s, v s * v s := fun {v} hv ↦ by
    have ⟨s, hs⟩ : ∃ s, v s ≠ 0 := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun t _ ↦ mul_self_nonneg _) ⟨s, Finset.mem_univ s, mul_self_pos.2 hs⟩
  by_cases hψ : bumpBlend c y = 0
  · simp only [hψ, zero_smul, zero_add, sub_zero, one_mul, smul_apply,
      ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      show ∀ a b c : ℝ, a * (b * c) = b * (a * c) by intro a b c; ring]
    rcases hz_or with hre | him
    · exact add_pos_of_pos_of_nonneg (mul_pos hnorm_pos (hsum_sq_pos hre))
        (mul_nonneg hnorm_pos.le (hsum_sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hnorm_pos.le (hsum_sq_nonneg _))
        (mul_pos hnorm_pos (hsum_sq_pos him))
  · have hψ_pos : 0 < bumpBlend c y := lt_of_le_of_ne (bumpBlend c).nonneg (Ne.symm hψ)
    have hy_blend : y ∈ Metric.ball c.center (5 * c.R / 8) := by
      have : y ∈ Function.support (bumpBlend c) := hψ
      rwa [(bumpBlend c).support_eq, bumpBlend_rOut] at this
    have hy_cut : y ∈ Metric.closedBall c.center (3 * c.R / 4) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [c.hR_pos]) hy_blend)
    have hy2 : y ∈ Metric.closedBall c.center c.R :=
      Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hy_cut
    have hcut1 : bumpCut c y = 1 := (bumpCut c).one_of_mem_closedBall (by rwa [bumpCut_rIn])
    have hW : c.weightCut k y = c.weightMat k y := by simp [weightCut, hcut1]
    have hL : ∀ i j, c.lapACut hkl i j y = c.lapA hkl i j y := fun i j ↦ by simp [lapACut, hcut1]
    obtain ⟨r, hr_pos, hr_eq⟩ := c.lapA_principal_eq hkl hm hy2 hξ
    simp_rw [hW, hL, hr_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul]
    have h1sub : 0 ≤ (1 - bumpBlend c y) * ‖ξ‖ ^ 2 :=
      mul_nonneg (sub_nonneg.2 (bumpBlend c).le_one) hnorm_pos.le
    have hquad_eq : ∀ v : FormIdx m k → ℝ,
        ∑ s, v s * ((bumpBlend c y * r) • c.weightMat k y +
          ((1 - bumpBlend c y) * ‖ξ‖ ^ 2) • ContinuousLinearMap.id ℝ (FormIdx m k → ℝ)) v s =
        (bumpBlend c y * r) * (∑ s, v s * c.weightMat k y v s) +
          ((1 - bumpBlend c y) * ‖ξ‖ ^ 2) * (∑ s, v s * v s) := fun v ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hquad_nonneg : ∀ v : FormIdx m k → ℝ,
        0 ≤ ∑ s, v s * ((bumpBlend c y * r) • c.weightMat k y +
          ((1 - bumpBlend c y) * ‖ξ‖ ^ 2) • ContinuousLinearMap.id ℝ (FormIdx m k → ℝ)) v s :=
      fun v ↦ by
      rw [hquad_eq]
      refine add_nonneg ?_ (mul_nonneg h1sub (hsum_sq_nonneg v))
      by_cases hv : v = 0
      · simp [hv]
      · exact mul_nonneg (mul_pos hψ_pos hr_pos).le (c.weightMat_pos k hy2 hv).le
    have hquad_pos : ∀ {v : FormIdx m k → ℝ}, v ≠ 0 →
        0 < ∑ s, v s * ((bumpBlend c y * r) • c.weightMat k y +
          ((1 - bumpBlend c y) * ‖ξ‖ ^ 2) • ContinuousLinearMap.id ℝ (FormIdx m k → ℝ)) v s :=
      fun {v} hv ↦ by
      rw [hquad_eq]
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hψ_pos hr_pos) (c.weightMat_pos k hy2 hv))
        (mul_nonneg h1sub (hsum_sq_nonneg v))
    rcases hz_or with hre | him
    · exact add_pos_of_pos_of_nonneg (hquad_pos hre) (hquad_nonneg _)
    · exact add_pos_of_nonneg_of_pos (hquad_nonneg _) (hquad_pos him)

theorem localSymbol_coefficient_eq_ellipticSymbol (c : HodgeChart I o) (hkl : k + l = m)
    {y : CoordinateSpace m} (hy : y ∈ Metric.closedBall c.center (3 * c.R / 8))
    (ξ : CoordinateSpace m) :
    (c.localSymbol hkl).toSymbol.coefficient (y, ξ) =
      (c.ellipticSymbol hkl).toSymbol.coefficient (y, ξ) := by
  have h1 : bumpLoc c y = 1 := (bumpLoc c).one_of_mem_closedBall (by rwa [bumpLoc_rIn])
  simp only [localSymbol, ellipticSymbol, coefficient_diffOp2Symbol, h1, one_smul]

theorem localSymbol_eventuallyEq_ellipticSymbol (c : HodgeChart I o) (hkl : k + l = m)
    {χ : CoordinateSpace m → ℂ} (hχ : tsupport χ ⊆ Metric.ball c.center (3 * c.R / 8)) :
    ∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ∀ ξ,
      (c.localSymbol hkl).toSymbol.coefficient (y, ξ) =
        (c.ellipticSymbol hkl).toSymbol.coefficient (y, ξ) := by
  intro x hx
  filter_upwards [Metric.isOpen_ball.mem_nhds (hχ hx)] with y hy ξ
  exact c.localSymbol_coefficient_eq_ellipticSymbol hkl (Metric.ball_subset_closedBall hy) ξ

/-- Evaluating `Op(localSymbol)` on a Schwartz function agreeing with `realToFiber ∘ formInBall φ`
on `ball c.center (R/2)` yields `bumpLoc • realToFiber (W (formInBall (Δ φ)))` everywhere. -/
theorem quantizeSchwartzValue_localSymbol (c : HodgeChart I o)
    (hkl : k + l = m) (φ : SmoothForm I M ℝ k)
    (u : 𝓢(CoordinateSpace m, FormFiber m k))
    (hu : ∀ y ∈ Metric.ball c.center (c.R / 2), u y = realToFiber m k (c.formInBall φ.val y))
    (y : CoordinateSpace m) :
    quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u y =
      bumpLoc c y • realToFiber m k
        (c.weightMat k y (c.formInBall (SmoothForm.hodgeLaplacian o hkl φ).val y)) := by
  rw [localSymbol, quantizeSchwartzValue_diffOp2Symbol]
  by_cases hloc : y ∈ Metric.closedBall c.center (7 * c.R / 16)
  · have hy_half : y ∈ Metric.ball c.center (c.R / 2) :=
      Metric.closedBall_subset_ball (by linarith [c.hR_pos]) hloc
    have hy_blend : y ∈ Metric.closedBall c.center (c.R / 2) :=
      Metric.ball_subset_closedBall hy_half
    have hy_cut : y ∈ Metric.closedBall c.center (3 * c.R / 4) :=
      Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hy_blend
    have hy_R : y ∈ Metric.ball c.center c.R :=
      Metric.closedBall_subset_ball (by linarith [c.hR_pos]) hy_cut
    have hblend1 : bumpBlend c y = 1 :=
      (bumpBlend c).one_of_mem_closedBall (by rwa [bumpBlend_rIn])
    have hcut1 : bumpCut c y = 1 := (bumpCut c).one_of_mem_closedBall (by rwa [bumpCut_rIn])
    have hev : (u : CoordinateSpace m → FormFiber m k) =ᶠ[𝓝 y]
        (realToFiber m k) ∘ c.formInBall φ.val := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_half] with z hz
      exact hu z hz
    have hφ2 : ContDiffAt ℝ 2 (c.formInBall φ.val) y :=
      ((c.contDiffOn_formInBall φ).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith [c.hR_pos]) hy_R))).of_le
        (by simp)
    have hfd1 : ∀ i : Fin m,
        fderiv ℝ (u : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single i 1) =
        realToFiber m k (fderiv ℝ (c.formInBall φ.val) y (EuclideanSpace.single i 1)) := fun i ↦ by
      rw [hev.fderiv_eq,
        ((realToFiber m k).hasFDerivAt.comp y (hφ2.differentiableAt (by norm_num)).hasFDerivAt
          ).fderiv,
        ContinuousLinearMap.comp_apply]
    have hfd2 : ∀ i j : Fin m,
        iteratedFDeriv ℝ 2 (u : CoordinateSpace m → FormFiber m k) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        realToFiber m k (iteratedFDeriv ℝ 2 (c.formInBall φ.val) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) := fun i j ↦ by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds,
        (realToFiber m k).iteratedFDeriv_comp_left hφ2 le_rfl]
      rfl
    have hA_eq : ∀ i j, c.ellA hkl i j y =
        complexifyCLM m k k ((c.weightMat k y).comp (c.lapA hkl i j y)) := fun i j ↦ by
      simp [ellA, weightCut, lapACut, hblend1, hcut1]
    have hB_eq : ∀ i, c.ellB hkl i y =
        complexifyCLM m k k ((c.weightMat k y).comp (c.lapB hkl i y)) := fun i ↦ by
      simp [ellB, weightCut, lapBCut, hblend1, hcut1]
    have hC_eq : c.ellC hkl y =
        complexifyCLM m k k ((c.weightMat k y).comp (c.lapC hkl y)) := by
      simp [ellC, weightCut, lapCCut, hblend1, hcut1]
    simp_rw [smul_apply, hA_eq, hB_eq, hC_eq, hfd1, hfd2, hu y hy_half,
      complexifyCLM_realToFiber, ContinuousLinearMap.comp_apply, ← Finset.smul_sum, ← smul_add,
      ← map_sum, ← map_add]
    rw [c.formInBall_hodgeLaplacian hkl φ hy_R]
  · have h0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this
      exact hloc this
    simp [h0]

/-- Commutator identity for `c.localSymbol hkl` against a compactly supported smooth real cutoff
`η` on Schwartz functions. -/
theorem quantizeSchwartzValue_localSymbol_smul_real (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (u : 𝓢(CoordinateSpace m, FormFiber m k)) (x : CoordinateSpace m) :
    quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient
        (SchwartzMap.smulLeftCLM (FormFiber m k)
          ((hηs.toSchwartzMap hη : 𝓢(CoordinateSpace m, ℝ)) : CoordinateSpace m → ℝ) u) x =
      η x • quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u x +
        quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u x := by
  let ηR : 𝓢(CoordinateSpace m, ℝ) := hηs.toSchwartzMap hη
  have hηR_eq : (ηR : CoordinateSpace m → ℝ) = η :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hcomm_eq : commDiffOp2Symbol
      (fun i j y ↦ bumpLoc c y • c.ellA hkl i j y)
      (fun i j ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellA hkl i j))
      (fun i y ↦ bumpLoc c y • c.ellB hkl i y)
      (fun i ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellB hkl i))
      ηR (ηR.smooth ⊤) = c.commSymbol hkl η hη := by
    rw [commSymbol]
    have hcongr : ∀ (f g : CoordinateSpace m → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g),
        f = g → commDiffOp2Symbol
          (fun i j y ↦ bumpLoc c y • c.ellA hkl i j y)
          (fun i j ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellA hkl i j))
          (fun i y ↦ bumpLoc c y • c.ellB hkl i y)
          (fun i ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellB hkl i)) f hf =
        commDiffOp2Symbol
          (fun i j y ↦ bumpLoc c y • c.ellA hkl i j y)
          (fun i j ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellA hkl i j))
          (fun i y ↦ bumpLoc c y • c.ellB hkl i y)
          (fun i ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellB hkl i)) g hg := by
      rintro f _ hf hg rfl; rfl
    exact hcongr _ _ _ _ hηR_eq
  have h := quantizeSchwartzValue_diffOp2Symbol_smul_real
    (fun i j y ↦ bumpLoc c y • c.ellA hkl i j y)
    (fun i j ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellA hkl i j))
    (fun i y ↦ bumpLoc c y • c.ellB hkl i y)
    (fun i ↦ (bumpLoc c).contDiff.fun_smul (c.contDiff_ellB hkl i))
    (fun y ↦ bumpLoc c y • c.ellC hkl y)
    ((bumpLoc c).contDiff.fun_smul (c.contDiff_ellC hkl))
    ηR u x
  rw [localSymbol, h, hcomm_eq, hηR_eq]

/-- Pointwise locality of `quantizeSchwartzValue (c.localSymbol hkl)`. -/
theorem quantizeSchwartzValue_localSymbol_congr_nhds (c : HodgeChart I o) (hkl : k + l = m)
    (u₁ u₂ : 𝓢(CoordinateSpace m, FormFiber m k)) {x : CoordinateSpace m}
    (hev : (u₁ : CoordinateSpace m → FormFiber m k) =ᶠ[𝓝 x]
      (u₂ : CoordinateSpace m → FormFiber m k)) :
    quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u₁ x =
      quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u₂ x := by
  rw [localSymbol, quantizeSchwartzValue_diffOp2Symbol, quantizeSchwartzValue_diffOp2Symbol,
    hev.eq_of_nhds, hev.fderiv_eq, (Filter.EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds]

/-- `quantizeSchwartzValue (c.localSymbol hkl)` vanishes on `0`. -/
theorem quantizeSchwartzValue_localSymbol_zero (c : HodgeChart I o) (hkl : k + l = m)
    (x : CoordinateSpace m) :
    quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient 0 x = 0 := by
  rw [localSymbol, quantizeSchwartzValue_diffOp2Symbol]
  have h0 : ((0 : 𝓢(CoordinateSpace m, FormFiber m k)) : CoordinateSpace m → FormFiber m k) =
      fun _ ↦ 0 := rfl
  rw [h0, fderiv_const_apply, iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0)]
  simp

/-- Continuity of `quantizeSchwartzValue (c.localSymbol hkl) u`. -/
theorem continuous_quantizeSchwartzValue_localSymbol (c : HodgeChart I o) (hkl : k + l = m)
    (u : 𝓢(CoordinateSpace m, FormFiber m k)) :
    Continuous (quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u) := by
  have hEq : quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u =
      fun x ↦
        (∑ i : Fin m, ∑ j : Fin m, (bumpLoc c x • c.ellA hkl i j x)
          (iteratedFDeriv ℝ 2 (u : CoordinateSpace m → FormFiber m k) x
            ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])) +
        (∑ i : Fin m, (bumpLoc c x • c.ellB hkl i x)
          (fderiv ℝ (u : CoordinateSpace m → FormFiber m k) x
            (EuclideanSpace.single i (1 : ℝ)))) +
        (bumpLoc c x • c.ellC hkl x) (u x) := by
    funext x
    rw [localSymbol, quantizeSchwartzValue_diffOp2Symbol]
  rw [hEq]
  have hu1 : Continuous (fderiv ℝ (u : CoordinateSpace m → FormFiber m k)) :=
    u.smooth'.continuous_fderiv (by simp)
  have hu2 : Continuous (iteratedFDeriv ℝ 2 (u : CoordinateSpace m → FormFiber m k)) :=
    u.smooth'.continuous_iteratedFDeriv (by simp)
  have hsum_cont : ∀ (s : Finset (Fin m)) (f : Fin m → CoordinateSpace m → FormFiber m k),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s f hf ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hterm2 : ∀ i j : Fin m, Continuous (fun x ↦ (bumpLoc c x • c.ellA hkl i j x)
      (iteratedFDeriv ℝ 2 (u : CoordinateSpace m → FormFiber m k) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])) := fun i j ↦
    ((bumpLoc c).contDiff.fun_smul (c.contDiff_ellA hkl i j)).continuous.clm_apply
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace m) (FormFiber m k)
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]).continuous.comp hu2)
  have hterm1 : ∀ i : Fin m, Continuous (fun x ↦ (bumpLoc c x • c.ellB hkl i x)
      (fderiv ℝ (u : CoordinateSpace m → FormFiber m k) x
        (EuclideanSpace.single i (1 : ℝ)))) := fun i ↦
    ((bumpLoc c).contDiff.fun_smul (c.contDiff_ellB hkl i)).continuous.clm_apply
      (hu1.clm_apply continuous_const)
  have hsum2 : Continuous (fun x ↦ ∑ i : Fin m, ∑ j : Fin m, (bumpLoc c x • c.ellA hkl i j x)
      (iteratedFDeriv ℝ 2 (u : CoordinateSpace m → FormFiber m k) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])) :=
    hsum_cont Finset.univ
      (fun i x ↦ ∑ j : Fin m, (bumpLoc c x • c.ellA hkl i j x)
        (iteratedFDeriv ℝ 2 (u : CoordinateSpace m → FormFiber m k) x
          ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]))
      fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦ hterm2 i j
  have hsum1 : Continuous (fun x ↦ ∑ i : Fin m, (bumpLoc c x • c.ellB hkl i x)
      (fderiv ℝ (u : CoordinateSpace m → FormFiber m k) x
        (EuclideanSpace.single i (1 : ℝ)))) :=
    hsum_cont Finset.univ _ fun i _ ↦ hterm1 i
  have hterm0 : Continuous (fun x ↦ (bumpLoc c x • c.ellC hkl x) (u x)) :=
    ((bumpLoc c).contDiff.fun_smul (c.contDiff_ellC hkl)).continuous.clm_apply u.continuous
  exact (hsum2.fun_add hsum1).fun_add hterm0

/-- Continuity of `quantizeSchwartzValue (c.commSymbol hkl η hη) u` for compactly supported `η`. -/
theorem continuous_quantizeSchwartzValue_commSymbol (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (u : 𝓢(CoordinateSpace m, FormFiber m k)) :
    Continuous (quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u) := by
  have hEq : quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u =
      fun x ↦ quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient
          (SchwartzMap.smulLeftCLM (FormFiber m k)
            ((hηs.toSchwartzMap hη : 𝓢(CoordinateSpace m, ℝ)) : CoordinateSpace m → ℝ) u) x -
        η x • quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient u x := by
    funext x
    rw [c.quantizeSchwartzValue_localSymbol_smul_real hkl η hη hηs u x, add_sub_cancel_left]
  rw [hEq]
  exact (c.continuous_quantizeSchwartzValue_localSymbol hkl _).fun_sub
    (hη.continuous.fun_smul (c.continuous_quantizeSchwartzValue_localSymbol hkl u))

/-- Support vanishing of `quantizeSchwartzValue (c.commSymbol hkl η hη) u` outside `tsupport η`. -/
theorem quantizeSchwartzValue_commSymbol_eq_zero_of_notMem_tsupport
    (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (u : 𝓢(CoordinateSpace m, FormFiber m k)) {x : CoordinateSpace m}
    (hx : x ∉ tsupport η) :
    quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u x = 0 := by
  let ηR : 𝓢(CoordinateSpace m, ℝ) := hηs.toSchwartzMap hη
  have hmem : (tsupport η)ᶜ ∈ 𝓝 x := (isClosed_tsupport η).isOpen_compl.mem_nhds hx
  have hev : (SchwartzMap.smulLeftCLM (FormFiber m k) (ηR : CoordinateSpace m → ℝ) u :
      CoordinateSpace m → FormFiber m k) =ᶠ[𝓝 x]
      ((0 : 𝓢(CoordinateSpace m, FormFiber m k)) : CoordinateSpace m → FormFiber m k) := by
    filter_upwards [hmem] with y hy
    have hy0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [SchwartzMap.smulLeftCLM_apply_apply ηR.hasTemperateGrowth]
    simp [ηR, hy0]
  have hloc0 : quantizeSchwartzValue (c.localSymbol hkl).toSymbol.coefficient
      (SchwartzMap.smulLeftCLM (FormFiber m k) (ηR : CoordinateSpace m → ℝ) u) x = 0 := by
    rw [c.quantizeSchwartzValue_localSymbol_congr_nhds hkl _ 0 hev,
      c.quantizeSchwartzValue_localSymbol_zero hkl x]
  have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hsm := c.quantizeSchwartzValue_localSymbol_smul_real hkl η hη hηs u x
  rw [hloc0, hη0, zero_smul, zero_add] at hsm
  exact hsm.symm

/-- Pointwise locality of `quantizeSchwartzValue (c.commSymbol hkl η hη)`. -/
theorem quantizeSchwartzValue_commSymbol_congr_nhds
    (c : HodgeChart I o) (hkl : k + l = m)
    (η : CoordinateSpace m → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : HasCompactSupport η)
    (u₁ u₂ : 𝓢(CoordinateSpace m, FormFiber m k)) {x : CoordinateSpace m}
    (hev : (u₁ : CoordinateSpace m → FormFiber m k) =ᶠ[𝓝 x]
      (u₂ : CoordinateSpace m → FormFiber m k)) :
    quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u₁ x =
      quantizeSchwartzValue (c.commSymbol hkl η hη).toSymbol.coefficient u₂ x := by
  let ηR : 𝓢(CoordinateSpace m, ℝ) := hηs.toSchwartzMap hη
  have hev' : (SchwartzMap.smulLeftCLM (FormFiber m k) (ηR : CoordinateSpace m → ℝ) u₁ :
      CoordinateSpace m → FormFiber m k) =ᶠ[𝓝 x]
      (SchwartzMap.smulLeftCLM (FormFiber m k) (ηR : CoordinateSpace m → ℝ) u₂ :
      CoordinateSpace m → FormFiber m k) := by
    filter_upwards [hev] with y hy
    rw [SchwartzMap.smulLeftCLM_apply_apply ηR.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply ηR.hasTemperateGrowth, hy]
  have h1 := c.quantizeSchwartzValue_localSymbol_smul_real hkl η hη hηs u₁ x
  have h2 := c.quantizeSchwartzValue_localSymbol_smul_real hkl η hη hηs u₂ x
  have hl1 := c.quantizeSchwartzValue_localSymbol_congr_nhds hkl u₁ u₂ hev
  have hl2 := c.quantizeSchwartzValue_localSymbol_congr_nhds hkl _ _ hev'
  rw [hl2, hl1] at h1
  exact add_left_cancel (h1.symm.trans h2)

end ChartSymbols

end PaperLib.HodgeChart
