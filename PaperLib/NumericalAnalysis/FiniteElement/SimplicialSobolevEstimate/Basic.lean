module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simplicial Chart Bounds, Poincaré–Wirtinger, Trace, and Polynomial Inverse Inequalities

Develops foundational finite element analysis estimates on nondegenerate `d`-simplices
`T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d` (`[NeZero d]`) under Ciarlet shape
regularity `IsShapeRegularSimplex T σ`:

1. **Affine chart operator norms and Jacobian determinant bounds**: `simplexOpens T`, operator
   norm bounds on `(simplexChart T).linear` and its inverse, and two-sided bounds on
   `|LinearMap.det (simplexChart T).linear.toLinearMap|` and `volume.real T.closedInterior`.
2. **Simplicial Poincaré–Wirtinger inequality**: `L^p` (`1 ≤ p < ∞`) and `L^2` deviation from the
   simplex average bounded by `σ ^ d * Metric.diam T.closedInterior` times the gradient norm.
3. **Simplicial continuous trace inequality**: multiplicative `L^2(∂T)` and `L^2(F_i)` trace
   inequalities for `ContDiff ℝ 1` and `W^{1,2}(Ω_T)` functions.
4. **Simplicial polynomial inverse inequalities**: `H^m`–`L^2` (`iteratedFDeriv ℝ m` and
   `fderiv`) and `L^∞`–`L^2` inverse inequalities on `T.closedInterior`.
-/

@[expose] public section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient Pointwise RealInnerProductSpace Topology
/-! ### 1. Open Simplex Domain, Affine Chart Norms, and Determinant Bounds -/

section SimplexChartBounds

variable {d : ℕ}

/-- The interior `interior T.closedInterior` packaged as `Opens (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def simplexOpens (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.openPolyhedronOpens (simplexOutwardNormal T) (simplexFacetThreshold T)

theorem simplexOpens_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexOpens T =
      TauCeti.openPolyhedronOpens (simplexOutwardNormal T) (simplexFacetThreshold T) := rfl

@[simp, grind =]
theorem coe_simplexOpens [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) = interior T.closedInterior := by
  rw [simplexOpens_def, TauCeti.coe_openPolyhedronOpens,
    interior_closedInterior_eq_openPolyhedron]

theorem isBounded_simplexOpens [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsBounded (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) :=
  (coe_simplexOpens T).symm ▸ isBounded_interior_closedInterior T

theorem isBounded_openPolyhedron_simplex [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsBounded (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)) :=
  interior_closedInterior_eq_openPolyhedron T ▸ isBounded_interior_closedInterior T

theorem ae_eq_volume_simplexOpens [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] T.closedInterior :=
  (coe_simplexOpens T).symm ▸ ae_eq_volume_interior_closedInterior T

theorem convex_simplexOpens (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Convex ℝ (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [simplexOpens_def, TauCeti.coe_openPolyhedronOpens]; exact TauCeti.convex_openPolyhedron _ _

theorem nonempty_simplexOpens [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  (coe_simplexOpens T).symm ▸ nonempty_interior_closedInterior T

theorem volume_simplexOpens_ne_zero [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
  ((simplexOpens T).isOpen.measure_pos volume (nonempty_simplexOpens T)).ne'

theorem volume_closedInterior_pos [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < volume.real T.closedInterior := by
  rw [← measureReal_congr (ae_eq_volume_simplexOpens T)]
  exact ENNReal.toReal_pos (volume_simplexOpens_ne_zero T)
    (isBounded_simplexOpens T).measure_lt_top.ne

/-- The continuous linear equivalence underlying an affine equivalence on `EuclideanSpace`. -/
noncomputable def affineLinearCLE (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ]
    EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  { A.linear with
    continuous_toFun := A.linear.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := A.linear.symm.toLinearMap.continuous_of_finiteDimensional }

private lemma simplexChart_linear_apply_single (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (j : Fin d) :
    (simplexChart T).linear (EuclideanSpace.single j (1 : ℝ)) =
      T.points j.succ - T.points 0 := by
  have h0 : (simplexChart T) 0 = T.points 0 := by
    simpa [refSimplex_points_zero] using simplexChart_apply_vertex T 0
  have hj : (simplexChart T) (EuclideanSpace.single j (1 : ℝ)) = T.points j.succ := by
    simpa [refSimplex_points_succ] using simplexChart_apply_vertex T j.succ
  have hv := (simplexChart T).map_vadd (0 : EuclideanSpace ℝ (Fin d))
    (EuclideanSpace.single j (1 : ℝ))
  simp only [vadd_eq_add, add_zero, h0, hj] at hv
  exact eq_sub_of_add_eq hv.symm

/-- Operator norm bound on the linear part of `simplexChart T`. -/
theorem norm_simplexChart_linear_le (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ‖(simplexChart T).linear.toLinearMap.toContinuousLinearMap‖ ≤
      Real.sqrt (d : ℝ) * Metric.diam T.closedInterior := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hu : u = ∑ j : Fin d, u.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
  have hAu : (simplexChart T).linear.toLinearMap.toContinuousLinearMap u =
      ∑ j : Fin d, u.ofLp j • (T.points j.succ - T.points 0) := by
    conv_lhs => rw [hu]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul]; congr 1; exact simplexChart_linear_apply_single T j
  have hcs : (∑ j : Fin d, |u.ofLp j|) ≤ Real.sqrt (d : ℝ) * ‖u‖ := by
    simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
        (fun _ ↦ (1 : ℝ)) (fun j ↦ |u.ofLp j|)
  have hpt : ∀ j : Fin d, ‖T.points j.succ - T.points 0‖ ≤ Metric.diam T.closedInterior := by
    intro j; rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
      (T.point_mem_closedInterior j.succ) (T.point_mem_closedInterior 0)
  calc ‖(simplexChart T).linear.toLinearMap.toContinuousLinearMap u‖
      = ‖∑ j : Fin d, u.ofLp j • (T.points j.succ - T.points 0)‖ := by rw [hAu]
    _ ≤ ∑ j : Fin d, |u.ofLp j| * ‖T.points j.succ - T.points 0‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs])
    _ ≤ (∑ j : Fin d, |u.ofLp j|) * Metric.diam T.closedInterior := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hpt j) (abs_nonneg _)
    _ ≤ Real.sqrt (d : ℝ) * Metric.diam T.closedInterior * ‖u‖ :=
        (mul_le_mul_of_nonneg_right hcs Metric.diam_nonneg).trans_eq (by ring)

/-- Upper bound `Metric.diam (refSimplex d).closedInterior ≤ 2`. -/
theorem diam_refSimplex_le_two (d : ℕ) : Metric.diam (refSimplex d).closedInterior ≤ 2 := by
  refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
  have hnorm : ∀ z ∈ (refSimplex d).closedInterior, ‖z‖ ≤ 1 := by
    rintro z ⟨w, hw1, hw01, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hw1.le)
    rw [norm_smul, Real.norm_of_nonneg (hw01 i).1]
    refine mul_le_of_le_one_right (hw01 i).1 ?_
    cases i using Fin.cases <;> simp [refSimplex_points_succ]
  exact (dist_eq_norm x y).trans_le
    ((norm_sub_le x y).trans (by linarith [hnorm x hx, hnorm y hy]))

/-- Inverse operator norm bound on `(simplexChart T).symm` under `IsShapeRegularSimplex T σ`. -/
theorem norm_simplexChart_symm_linear_le [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) :
    ‖(simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap‖ ≤
      2 * σ * (Metric.diam T.closedInterior)⁻¹ := by
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r : ℝ := simplexInradius T
    have hr_pos : 0 < r := simplexInradius_pos T
    let c : EuclideanSpace ℝ (Fin d) := simplexIncenter T
    let y : EuclideanSpace ℝ (Fin d) := c + (r / ‖v‖) • v
    have hy_T : y ∈ T.closedInterior := closedBall_simplexIncenter_subset_closedInterior T <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr_pos.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
    have hmem_ref : ∀ z ∈ T.closedInterior,
        (simplexChart T).symm z ∈ (refSimplex d).closedInterior := fun z hz ↦ by
      rw [← image_closedInterior_simplexChart T] at hz
      rcases hz with ⟨u, hu, rfl⟩; simpa using hu
    have hdiff : (simplexChart T).symm y - (simplexChart T).symm c =
        (r / ‖v‖) • (simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap v := by
      have hvadd := (simplexChart T).symm.map_vadd c ((r / ‖v‖) • v)
      simp only [vadd_eq_add] at hvadd
      change (simplexChart T).symm ((r / ‖v‖) • v + c) =
        (simplexChart T).symm.linear ((r / ‖v‖) • v) + (simplexChart T).symm c at hvadd
      rw [show y = (r / ‖v‖) • v + c by rw [add_comm], hvadd, add_sub_cancel_right, map_smul]; rfl
    have hdist_ref : (r / ‖v‖) *
        ‖(simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap v‖ ≤ 2 := by
      calc (r / ‖v‖) * ‖(simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap v‖
          = dist ((simplexChart T).symm y) ((simplexChart T).symm c) := by
            rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hr_pos.le hv_pos.le)]
        _ ≤ Metric.diam (refSimplex d).closedInterior :=
            Metric.dist_le_diam_of_mem (isBounded_closedInterior (refSimplex d))
              (hmem_ref y hy_T) (hmem_ref c (simplexIncenter_mem_closedInterior T))
        _ ≤ 2 := diam_refSimplex_le_two d
    have hinv_r : r⁻¹ ≤ σ * (Metric.diam T.closedInterior)⁻¹ := by
      rw [← one_div, le_mul_inv_iff₀ hdiam_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ hr_pos]
      linarith [show Metric.diam T.closedInterior ≤ σ * r from hσ]
    calc ‖(simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap v‖
        = r⁻¹ * ((r / ‖v‖) *
            ‖(simplexChart T).symm.linear.toLinearMap.toContinuousLinearMap v‖) * ‖v‖ := by
          field_simp [hr_pos.ne', hv_pos.ne']
      _ ≤ (σ * (Metric.diam T.closedInterior)⁻¹) * 2 * ‖v‖ := by gcongr
      _ = 2 * σ * (Metric.diam T.closedInterior)⁻¹ * ‖v‖ := by ring

private lemma volume_real_closedBall_eq [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  simp only [Measure.real_def, Measure.addHaar_closedBall_eq_addHaar_ball volume,
    Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr d)]

/-- Upper bound on `volume.real T.closedInterior` in terms of `Metric.diam T.closedInterior`. -/
theorem volume_real_closedInterior_le [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume.real T.closedInterior ≤
      (Metric.diam T.closedInterior) ^ d *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hsub : T.closedInterior ⊆ Metric.closedBall (T.points 0) (Metric.diam T.closedInterior) :=
    fun _ hx ↦ Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx
      (T.point_mem_closedInterior 0)
  exact (measureReal_mono hsub (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq
    (volume_real_closedBall_eq (T.points 0) Metric.diam_nonneg)

/-- Lower bound on `volume.real T.closedInterior` under `IsShapeRegularSimplex T σ`. -/
theorem le_volume_real_closedInterior [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) :
    (Metric.diam T.closedInterior / σ) ^ d *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume.real T.closedInterior := by
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have hmeas_le : volume.real (Metric.closedBall (simplexIncenter T) (simplexInradius T)) ≤
      volume.real T.closedInterior :=
    measureReal_mono (closedBall_simplexIncenter_subset_closedInterior T)
      (isCompact_closedInterior T).measure_lt_top.ne
  rw [volume_real_closedBall_eq (simplexIncenter T) (simplexInradius_pos T).le] at hmeas_le
  have hr_ge : Metric.diam T.closedInterior / σ ≤ simplexInradius T :=
    (div_le_iff₀ hσ_pos).mpr (by simpa [mul_comm] using hσ)
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg Metric.diam_nonneg hσ_pos.le) hr_ge d)
    measureReal_nonneg).trans hmeas_le

private lemma volume_real_closedInterior_eq_abs_det_mul
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume.real T.closedInterior =
      |LinearMap.det (simplexChart T).linear.toLinearMap| *
        volume.real (refSimplex d).closedInterior := by
  simpa [setIntegral_const, smul_eq_mul, mul_one] using
    setIntegral_closedInterior_eq_det_simplexChart_mul T (fun _ ↦ (1 : ℝ))

/-- Upper bound on `|LinearMap.det (simplexChart T).linear.toLinearMap|`. -/
theorem abs_det_simplexChart_le [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    |LinearMap.det (simplexChart T).linear.toLinearMap| ≤
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
        volume.real (refSimplex d).closedInterior) * (Metric.diam T.closedInterior) ^ d := by
  have hle := volume_real_closedInterior_le T
  rw [volume_real_closedInterior_eq_abs_det_mul T] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ (volume_closedInterior_pos (refSimplex d))]
  linarith [mul_comm (Metric.diam T.closedInterior ^ d)
    (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))]

/-- Lower bound on `|LinearMap.det (simplexChart T).linear.toLinearMap|` under
`IsShapeRegularSimplex T σ`. -/
theorem le_abs_det_simplexChart [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) :
    (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
        (σ ^ d * volume.real (refSimplex d).closedInterior)) *
        (Metric.diam T.closedInterior) ^ d ≤
      |LinearMap.det (simplexChart T).linear.toLinearMap| := by
  have href_pos : 0 < volume.real (refSimplex d).closedInterior :=
    volume_closedInterior_pos (refSimplex d)
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have hge := le_volume_real_closedInterior hσ
  rw [volume_real_closedInterior_eq_abs_det_mul T, div_pow] at hge
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (pow_pos hσ_pos d) href_pos)]
  calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (Metric.diam T.closedInterior) ^ d
      = ((Metric.diam T.closedInterior) ^ d / σ ^ d *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) * σ ^ d := by
        field_simp [hσ_pos.ne']
    _ ≤ (|LinearMap.det (simplexChart T).linear.toLinearMap| *
          volume.real (refSimplex d).closedInterior) * σ ^ d :=
        mul_le_mul_of_nonneg_right hge (pow_nonneg hσ_pos.le d)
    _ = |LinearMap.det (simplexChart T).linear.toLinearMap| *
          (σ ^ d * volume.real (refSimplex d).closedInterior) := by ring

end SimplexChartBounds

/-! ### 2. Simplicial Poincaré–Wirtinger Inequality -/

section SimplicialPoincare

variable {d : ℕ}

private lemma poincare_const_le_simplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        Metric.diam (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1) /
        volume.real (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) ≤
      σ ^ d * Metric.diam T.closedInterior := by
  have hr_pos : 0 < simplexInradius T := simplexInradius_pos T
  have hvol_low : (simplexInradius T) ^ d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume.real (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) := by
    have hsub : Metric.ball (simplexIncenter T) (simplexInradius T) ⊆
        (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [coe_simplexOpens]
      exact interior_maximal (Metric.ball_subset_closedBall.trans
        (closedBall_simplexIncenter_subset_closedInterior T)) Metric.isOpen_ball
    simpa [Measure.real_def, Measure.addHaar_ball volume (simplexIncenter T) hr_pos.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr_pos.le d)] using
      measureReal_mono (μ := volume) hsub (isBounded_simplexOpens T).measure_lt_top.ne
  have hdiam_le : Metric.diam (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) ≤
      Metric.diam T.closedInterior := by
    rw [coe_simplexOpens]; exact Metric.diam_mono interior_subset (isBounded_closedInterior T)
  have hvol_pos : 0 < volume.real (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (volume_simplexOpens_ne_zero T)
      (isBounded_simplexOpens T).measure_lt_top.ne
  have h1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        Metric.diam (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1) /
        volume.real (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) ≤
      (Metric.diam T.closedInterior / simplexInradius T) ^ d * Metric.diam T.closedInterior := by
    rw [div_le_iff₀ hvol_pos]
    calc volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            Metric.diam (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) ^ (d + 1)
        ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            Metric.diam T.closedInterior ^ (d + 1) := by gcongr
      _ = ((Metric.diam T.closedInterior / simplexInradius T) ^ d *
            Metric.diam T.closedInterior) *
            ((simplexInradius T) ^ d *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          rw [div_pow, pow_succ]; field_simp [hr_pos.ne']
      _ ≤ ((Metric.diam T.closedInterior / simplexInradius T) ^ d *
            Metric.diam T.closedInterior) *
            volume.real (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) := by gcongr
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg Metric.diam_nonneg hr_pos.le) ((div_le_iff₀ hr_pos).mpr hσ) d)
    Metric.diam_nonneg)

/-- **Simplicial Poincaré–Wirtinger inequality** in `W^{1,p}` (`1 ≤ p ≤ ∞`) on a shape-regular
`d`-simplex `T`. -/
theorem eLpNorm_sub_setAverage_le_simplex [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (v : TauCeti.W1p volume (simplexOpens T) p) :
    eLpNorm (fun x ↦ TauCeti.W1p.value v x - ⨍ y in T.closedInterior, TauCeti.W1p.value v y) p
        (volume.restrict (simplexOpens T)) ≤
      ENNReal.ofReal (σ ^ d * Metric.diam T.closedInterior) * ‖TauCeti.W1p.gradient v‖ₑ := by
  have havg : (⨍ y in T.closedInterior, TauCeti.W1p.value v y) =
      ⨍ y in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))), TauCeti.W1p.value v y := by
    simp only [setAverage_eq, Measure.restrict_congr_set (ae_eq_volume_simplexOpens T)]
  rw [havg]
  have hpw := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex (Omega := simplexOpens T)
    (S := (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) (convex_simplexOpens T)
    (isBounded_simplexOpens T) subset_rfl (volume_simplexOpens_ne_zero T) v
  rw [finrank_euclideanSpace_fin] at hpw
  exact hpw.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (poincare_const_le_simplex hσ)) bot_le)

/-- **Simplicial $L^2$ Poincaré–Wirtinger inequality** in `W^{1,2}` on a shape-regular
`d`-simplex.
-/
theorem sqrt_setIntegral_sub_setAverage_sq_le_simplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (v : TauCeti.W1p volume (simplexOpens T) 2) :
    Real.sqrt (∫ x in T.closedInterior,
        (TauCeti.W1p.value v x - ⨍ y in T.closedInterior, TauCeti.W1p.value v y) ^ 2) ≤
      σ ^ d * Metric.diam T.closedInterior * ‖TauCeti.W1p.gradient v‖ := by
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have : IsFiniteMeasure (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_simplexOpens T).measure_lt_top⟩
  let c : ℝ := ⨍ y in T.closedInterior, TauCeti.W1p.value v y
  have h := eLpNorm_sub_setAverage_le_simplex hσ v
  have hlhs : ‖TauCeti.W1p.value v - Lp.const 2 (volume.restrict (simplexOpens T)) c‖ₑ =
      eLpNorm (fun x ↦ TauCeti.W1p.value v x - c) 2 (volume.restrict (simplexOpens T)) :=
    (TauCeti.eLpNorm_sub_const_eq_enorm c (TauCeti.W1p.value v)).symm
  have hrhs : ENNReal.ofReal (σ ^ d * Metric.diam T.closedInterior) * ‖TauCeti.W1p.gradient v‖ₑ =
      ENNReal.ofReal (σ ^ d * Metric.diam T.closedInterior * ‖TauCeti.W1p.gradient v‖) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  rw [← hlhs, hrhs, ← ofReal_norm] at h
  have hsq : ∫ x in T.closedInterior, (TauCeti.W1p.value v x - c) ^ 2 =
      ‖TauCeti.W1p.value v - Lp.const 2 (volume.restrict (simplexOpens T)) c‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← setIntegral_congr_set (ae_eq_volume_simplexOpens T)]
    let uLp : Lp ℝ 2 (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) :=
      TauCeti.W1p.value v
    let cLp : Lp ℝ 2 (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) :=
      Lp.const 2 (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) c
    have hsub := MeasureTheory.Lp.coeFn_sub uLp cLp
    have hconst := MeasureTheory.Lp.coeFn_const 2
      (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) c
    refine integral_congr_ae ?_
    filter_upwards [hsub, hconst] with x h1 h2
    change (uLp x - c) ^ 2 = ‖(uLp - cLp : _) x‖ ^ 2
    rw [h1, Pi.sub_apply, h2, Function.const_apply, Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- **Simplicial $L^2$ Poincaré–Wirtinger inequality** for `ContDiff ℝ 1` functions on
`T.closedInterior`. -/
theorem setIntegral_sub_setAverage_sq_le_simplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    ∫ x in T.closedInterior, (f x - ⨍ y in T.closedInterior, f y) ^ 2 ≤
      (σ ^ d * Metric.diam T.closedInterior) ^ 2 *
        ∫ x in T.closedInterior, ‖fderiv ℝ f x‖ ^ 2 := by
  have havg : (⨍ y in T.closedInterior, f y) =
      ⨍ y in (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))), f y := by
    simp only [setAverage_eq, Measure.restrict_congr_set (ae_eq_volume_simplexOpens T)]
  rw [← setIntegral_congr_set (ae_eq_volume_simplexOpens T),
    ← setIntegral_congr_set (ae_eq_volume_simplexOpens T), havg]
  have hpw := TauCeti.setIntegral_norm_sub_setAverage_sq_le_of_convex (μ := volume)
    (Ω := (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))))
    (S := (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))))
    (convex_simplexOpens T) (isBounded_simplexOpens T) hf subset_rfl
    (volume_simplexOpens_ne_zero T)
  rw [finrank_euclideanSpace_fin] at hpw
  simp only [Real.norm_eq_abs, sq_abs] at hpw
  exact hpw.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (poincare_const_le_simplex hσ) 2)
    (integral_nonneg fun _ ↦ sq_nonneg _))

end SimplicialPoincare

/-! ### 3. Simplicial Continuous Trace Inequality -/

section SimplicialContinuousTrace

variable {d : ℕ}

private lemma integral_abs_mul_fderiv_le
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 1 p) :
    ∫ x in T.closedInterior, |p x| * ‖fderiv ℝ p x‖ ≤
      Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2) *
        Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ p x‖ ^ 2) := by
  have hmem1 : MemLp (fun x ↦ |p x|) 2 (volume.restrict T.closedInterior) :=
    hp.continuous.abs.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedInterior T)
      (isClosed_closedInterior T).measurableSet subset_rfl 2
  have hmem2 : MemLp (fun x ↦ ‖fderiv ℝ p x‖) 2 (volume.restrict T.closedInterior) :=
    (hp.continuous_fderiv one_ne_zero).norm.continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedInterior T) (isClosed_closedInterior T).measurableSet subset_rfl 2
  have hhc : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
  simpa [Real.rpow_two, one_div, Real.sqrt_eq_rpow] using
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict T.closedInterior) hhc
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa using hmem1) (by simpa using hmem2)

/-- **Single-face multiplicative $L^2$ trace inequality** for `ContDiff ℝ 1` functions on a
shape-regular `d`-simplex. -/
theorem setIntegral_simplexFace_sq_le_simplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 1 p) :
    ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      σ * max (d : ℝ) 2 *
        (Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ p x‖ ^ 2) +
          (Metric.diam T.closedInterior)⁻¹ * Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2)) *
        Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2) := by
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have halt_pos : 0 < simplexAltitude T i := simplexAltitude_pos T i
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have hint_sq : IntegrableOn (fun x ↦ (p x) ^ 2) T.closedInterior volume :=
    (hp.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior T)
  have hint_abs : IntegrableOn (fun x ↦ |p x| * ‖fderiv ℝ p x‖) T.closedInterior volume :=
    (hp.continuous.abs.mul
      (hp.continuous_fderiv one_ne_zero).norm).continuousOn.integrableOn_compact
      (isCompact_closedInterior T)
  have hpt : ∀ x ∈ T.closedInterior,
      (d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i) ≤
        (d : ℝ) * (p x) ^ 2 + (2 * Metric.diam T.closedInterior) * (|p x| * ‖fderiv ℝ p x‖) := by
    intro x hx
    have hdist : ‖x - T.points i‖ ≤ Metric.diam T.closedInterior := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx
        (T.point_mem_closedInterior i)
    have h1 : 2 * p x * fderiv ℝ p x (x - T.points i) ≤
        (2 * Metric.diam T.closedInterior) * (|p x| * ‖fderiv ℝ p x‖) := by
      calc 2 * p x * fderiv ℝ p x (x - T.points i)
          ≤ 2 * |p x| * |fderiv ℝ p x (x - T.points i)| :=
            (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos (by norm_num)])
        _ ≤ 2 * |p x| * (‖fderiv ℝ p x‖ * Metric.diam T.closedInterior) := by
            gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left hdist (norm_nonneg (fderiv ℝ p x)))
        _ = (2 * Metric.diam T.closedInterior) * (|p x| * ‖fderiv ℝ p x‖) := by ring
    linarith
  have hint_lhs : IntegrableOn
      (fun x ↦ (d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i))
      T.closedInterior volume :=
    ((continuous_const.mul (hp.continuous.pow 2)).add ((continuous_const.mul hp.continuous).mul
      ((hp.continuous_fderiv one_ne_zero).clm_apply
        (continuous_id.sub continuous_const)))).continuousOn.integrableOn_compact
      (isCompact_closedInterior T)
  set S := Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2)
  set G := Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ p x‖ ^ 2)
  have hS_sq : ∫ x in T.closedInterior, (p x) ^ 2 = S * S :=
    (Real.mul_self_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hmono : simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      (d : ℝ) * (S * S) + (2 * Metric.diam T.closedInterior) * (S * G) := by
    rw [simplexAltitude_mul_setIntegral_simplexFace_sq T i hp]
    refine (setIntegral_mono_on hint_lhs ((hint_sq.const_mul _).add (hint_abs.const_mul _))
      (isClosed_closedInterior T).measurableSet hpt).trans ?_
    change ∫ x in T.closedInterior,
        ((fun x ↦ (d : ℝ) * (p x) ^ 2) x +
          (fun x ↦ (2 * Metric.diam T.closedInterior) * (|p x| * ‖fderiv ℝ p x‖)) x) ≤ _
    rw [integral_add (hint_sq.const_mul _) (hint_abs.const_mul _),
      integral_const_mul, integral_const_mul, ← hS_sq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_abs_mul_fderiv_le T hp)
      (by positivity))
  have hAlt : (simplexAltitude T i)⁻¹ ≤ σ * (Metric.diam T.closedInterior)⁻¹ := by
    have h1 := diam_le_mul_simplexAltitude_of_isShapeRegularSimplex hσ i
    rw [← one_div, le_mul_inv_iff₀ hdiam_pos, div_mul_eq_mul_div, one_mul, div_le_iff₀ halt_pos]
    linarith
  have hlin : (d : ℝ) * ((Metric.diam T.closedInterior)⁻¹ * S) + 2 * G ≤
      max (d : ℝ) 2 * (G + (Metric.diam T.closedInterior)⁻¹ * S) := by
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hG0 : 0 ≤ G := Real.sqrt_nonneg _
    calc (d : ℝ) * ((Metric.diam T.closedInterior)⁻¹ * S) + 2 * G
        ≤ max (d : ℝ) 2 * ((Metric.diam T.closedInterior)⁻¹ * S) + max (d : ℝ) 2 * G := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = _ := by ring
  calc ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1]
      = (simplexAltitude T i)⁻¹ *
          (simplexAltitude T i * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1]) := by
        rw [← mul_assoc, inv_mul_cancel₀ halt_pos.ne', one_mul]
    _ ≤ (σ * (Metric.diam T.closedInterior)⁻¹) *
          ((d : ℝ) * (S * S) + (2 * Metric.diam T.closedInterior) * (S * G)) :=
        mul_le_mul hAlt hmono (mul_nonneg halt_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
          (by positivity)
    _ = σ * ((d : ℝ) * ((Metric.diam T.closedInterior)⁻¹ * S) + 2 * G) * S := by
        field_simp [hdiam_pos.ne']
    _ ≤ σ * (max (d : ℝ) 2 * (G + (Metric.diam T.closedInterior)⁻¹ * S)) * S := by gcongr
    _ = σ * max (d : ℝ) 2 * (G + (Metric.diam T.closedInterior)⁻¹ * S) * S := by ring

/-- **Full-boundary multiplicative $L^2$ trace inequality** on `frontier T.closedInterior` for
`ContDiff ℝ 1` functions on a shape-regular `d`-simplex. -/
theorem setIntegral_frontier_sq_le_simplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 1 p) :
    ∫ x in frontier T.closedInterior, (p x) ^ 2 ∂μHE[d - 1] ≤
      ((d : ℝ) + 1) * σ * max (d : ℝ) 2 *
        (Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ p x‖ ^ 2) +
          (Metric.diam T.closedInterior)⁻¹ * Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2)) *
        Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2) := by
  have hint_fr : IntegrableOn (fun x ↦ (p x) ^ 2) (frontier T.closedInterior) μHE[d - 1] := by
    have hfr_fin : μHE[d - 1] (frontier T.closedInterior) < (∞ : ℝ≥0∞) := by
      rw [frontier_closedInterior_eq_iUnion_simplexFace]
      exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _)
        (ENNReal.sum_lt_top.mpr fun i _ ↦ euclideanHausdorffMeasure_simplexFace_lt_top T i)
    obtain ⟨M, hM⟩ := ((isCompact_closedInterior T).of_isClosed_subset isClosed_frontier
      ((isClosed_closedInterior T).frontier_eq ▸ sdiff_subset)).exists_bound_of_continuousOn
      (hp.continuous.pow 2).continuousOn
    exact Measure.integrableOn_of_bounded hfr_fin.ne (hp.continuous.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' isClosed_frontier.measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ hM x hx))
  rw [setIntegral_frontier_closedInterior_eq_sum T hint_fr]
  calc ∑ i : Fin (d + 1), ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[d - 1]
      ≤ ∑ _i : Fin (d + 1), σ * max (d : ℝ) 2 *
          (Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ p x‖ ^ 2) +
            (Metric.diam T.closedInterior)⁻¹ * Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2)) *
          Real.sqrt (∫ x in T.closedInterior, (p x) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ setIntegral_simplexFace_sq_le_simplex hσ i hp
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring

private lemma frontier_openPolyhedron_simplex_eq [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    frontier (TauCeti.openPolyhedron (simplexOutwardNormal T) (simplexFacetThreshold T)) =
      frontier T.closedInterior := by
  rw [← interior_closedInterior_eq_openPolyhedron T,
    isOpen_interior.frontier_eq, closure_interior_closedInterior T,
    (isClosed_closedInterior T).frontier_eq]

private lemma norm_trace_sq_le_of_setIntegral_bound [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {s : Set (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (tr : TauCeti.W1p volume (simplexOpens T) 2 →L[ℝ] Lp ℝ 2 (ν.restrict s)) (C : ℝ)
    (htr_smooth : ∀ φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      (tr (TauCeti.W1p.restrictL (le_top : simplexOpens T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) : _ → ℝ)
        =ᵐ[ν.restrict s] (φ : _ → ℝ))
    (hbound : ∀ φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ∫ x in s, ((φ : _ → ℝ) x) ^ 2 ∂ν ≤
        C * (Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2) +
          (Metric.diam T.closedInterior)⁻¹ *
            Real.sqrt (∫ x in T.closedInterior, ((φ : _ → ℝ) x) ^ 2)) *
          Real.sqrt (∫ x in T.closedInterior, ((φ : _ → ℝ) x) ^ 2))
    (u : TauCeti.W1p volume (simplexOpens T) 2) :
    ‖tr u‖ ^ 2 ≤ C * (‖TauCeti.W1p.gradient u‖ +
      (Metric.diam T.closedInterior)⁻¹ * ‖TauCeti.W1p.value u‖) * ‖TauCeti.W1p.value u‖ := by
  have hclosed : IsClosed {w : TauCeti.W1p volume (simplexOpens T) 2 |
      ‖tr w‖ ^ 2 ≤ C * (‖TauCeti.W1p.gradient w‖ +
        (Metric.diam T.closedInterior)⁻¹ * ‖TauCeti.W1p.value w‖) * ‖TauCeti.W1p.value w‖} := by
    have hg : Continuous fun w : TauCeti.W1p volume (simplexOpens T) 2 ↦ TauCeti.W1p.gradient w :=
      (TauCeti.W1p.gradient (mu := volume) (Omega := simplexOpens T) (p := 2)).continuous
    have hv : Continuous fun w : TauCeti.W1p volume (simplexOpens T) 2 ↦ TauCeti.W1p.value w :=
      (TauCeti.W1p.value (mu := volume) (Omega := simplexOpens T) (p := 2)).continuous
    exact isClosed_le (tr.continuous.norm.pow 2)
      ((continuous_const.mul (hg.norm.add (continuous_const.mul hv.norm))).mul hv.norm)
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
    (F := EuclideanSpace ℝ (Fin d)) (p := 2) ENNReal.ofNat_ne_top
    (ν := simplexOutwardNormal T) (c := simplexFacetThreshold T)
    (isBounded_openPolyhedron_simplex T)
  refine DenseRange.induction_on hd u hclosed fun φ ↦ ?_
  let w : TauCeti.W1p volume (simplexOpens T) 2 :=
    TauCeti.W1p.restrictL (le_top : simplexOpens T ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hval_ae := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae
    (mu := volume) (U := simplexOpens T) (p := 2) le_top φ
  have hgrad_ae : TauCeti.W1p.gradient w =ᵐ[volume.restrict (simplexOpens T)]
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (TauCeti.W1p.gradient_restrictL_ae le_top _).trans <| by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono
        (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl))
  have htr_norm : ‖tr w‖ ^ 2 = ∫ x in s, ((φ : _ → ℝ) x) ^ 2 ∂ν := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((htr_smooth φ).mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
  have hval_norm : ‖TauCeti.W1p.value w‖ =
      Real.sqrt (∫ x in T.closedInterior, ((φ : _ → ℝ) x) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← setIntegral_congr_set (ae_eq_volume_simplexOpens T)]
    congr 1; exact integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hgrad_norm : ‖TauCeti.W1p.gradient w‖ =
      Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← setIntegral_congr_set (ae_eq_volume_simplexOpens T)]
    congr 1; exact integral_congr_ae (hgrad_ae.mono fun x hx ↦ by
      dsimp only; rw [hx, TauCeti.norm_gradient_eq_norm_fderiv])
  change ‖tr w‖ ^ 2 ≤ C * (‖TauCeti.W1p.gradient w‖ +
    (Metric.diam T.closedInterior)⁻¹ * ‖TauCeti.W1p.value w‖) * ‖TauCeti.W1p.value w‖
  rw [htr_norm, hval_norm, hgrad_norm]; exact hbound φ

/-- **Sobolev `W^{1,2}` full-boundary multiplicative trace inequality** on a shape-regular
`d`-simplex. -/
theorem norm_polyhedronFrontierTrace_sq_le_simplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ)
    (u : TauCeti.W1p volume (simplexOpens T) 2) :
    ‖TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_openPolyhedron_simplex T) u‖ ^ 2 ≤
      ((d : ℝ) + 1) * σ * max (d : ℝ) 2 *
        (‖TauCeti.W1p.gradient u‖ +
          (Metric.diam T.closedInterior)⁻¹ * ‖TauCeti.W1p.value u‖) *
        ‖TauCeti.W1p.value u‖ :=
  norm_trace_sq_le_of_setIntegral_bound T
    (TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_openPolyhedron_simplex T))
    (((d : ℝ) + 1) * σ * max (d : ℝ) 2)
    (fun φ ↦ TauCeti.W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn (p := 2)
      ENNReal.ofNat_ne_top (isBounded_openPolyhedron_simplex T) φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae
        (mu := volume) (U := simplexOpens T) (p := 2) le_top φ))
    (fun φ ↦ by
      rw [finrank_euclideanSpace_fin, frontier_openPolyhedron_simplex_eq T]
      exact setIntegral_frontier_sq_le_simplex hσ (φ.contDiff.of_le (by simp)))
    u

/-- **Sobolev `W^{1,2}` single-face multiplicative trace inequality** on a shape-regular
`d`-simplex. -/
theorem norm_polyhedronFacetTrace_sq_le_simplex [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {σ : ℝ}
    (hσ : IsShapeRegularSimplex T σ) (i : Fin (d + 1))
    (u : TauCeti.W1p volume (simplexOpens T) 2) :
    ‖TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_openPolyhedron_simplex T) i u‖ ^ 2 ≤
      σ * max (d : ℝ) 2 *
        (‖TauCeti.W1p.gradient u‖ +
          (Metric.diam T.closedInterior)⁻¹ * ‖TauCeti.W1p.value u‖) *
        ‖TauCeti.W1p.value u‖ :=
  norm_trace_sq_le_of_setIntegral_bound T
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_openPolyhedron_simplex T) i)
    (σ * max (d : ℝ) 2)
    (fun φ ↦ TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2)
      ENNReal.ofNat_ne_top (isBounded_openPolyhedron_simplex T) i φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae
        (mu := volume) (U := simplexOpens T) (p := 2) le_top φ))
    (fun φ ↦ by
      rw [finrank_euclideanSpace_fin, ← simplexFace_eq_polyhedronFacet T i]
      exact setIntegral_simplexFace_sq_le_simplex hσ i (φ.contDiff.of_le (by simp)))
    u

end SimplicialContinuousTrace

/-! ### 4. Simplicial Polynomial $H^m$–$L^2$ and $L^\infty$–$L^2$ Inverse Inequalities -/

section SimplicialPolynomialInverse

variable {d : ℕ}

private lemma norm_iteratedFDeriv_finset_sum_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ m (f i)) (u : E) :
    ‖iteratedFDeriv ℝ m (∑ i ∈ s, f i) u‖ ≤ ∑ i ∈ s, ‖iteratedFDeriv ℝ m (f i) u‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedFDeriv_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hfi : ContDiff ℝ m (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ContDiff ℝ m (∑ j ∈ s, f j) := by
      have hs : (∑ j ∈ s, f j) = fun x ↦ ∑ j ∈ s, f j x := by ext x; simp
      rw [hs]
      exact ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [iteratedFDeriv_add_apply hfi.contDiffAt hfs.contDiffAt]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Reference-simplex polynomial $H^m$–$L^\infty$ bound for `iteratedFDeriv ℝ m`. -/
theorem exists_refSimplex_iteratedFDeriv_supNorm_le [NeZero d] (k m : ℕ) :
    ∃ C > 0, ∀ {p : EuclideanSpace ℝ (Fin d) → ℝ},
      p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
      ∀ u ∈ (refSimplex d).closedInterior,
        ‖iteratedFDeriv ℝ m p u‖ ≤ C * supNormOn (refSimplex d).closedInterior p := by
  let KHat := (refSimplex d).closedInterior
  have _ : CompactSpace KHat :=
    isCompact_iff_compactSpace.mp (isCompact_closedInterior (refSimplex d))
  let P := Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k
  let b := Module.finBasis ℝ P
  let e : (Fin (Module.finrank ℝ P) → ℝ) ≃ₗ[ℝ] P := b.equivFun.symm
  let ιVal : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(KHat, ℝ) :=
    (polyFunRestrictLM k KHat).comp e.toLinearMap
  have hιVal_inj : Function.Injective ιVal := fun v₁ v₂ hv ↦ e.injective <| Subtype.ext <|
    sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero
      (nonempty_interior_closedInterior (refSimplex d)) (e v₁ - e v₂).property fun x hx ↦
      sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
  obtain ⟨c, _, hc_anti⟩ := ιVal.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιVal_inj)
  let g : Fin (Module.finrank ℝ P) →
      C(KHat, ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ) :=
    fun i ↦ ⟨fun x ↦ iteratedFDeriv ℝ m (b i).val x.val,
      ((analyticOnNhd_of_mem_polyFunSubmodule (b i).property).contDiff.continuous_iteratedFDeriv
        (m := m) le_top).comp continuous_subtypeVal⟩
  let M : ℝ := 1 + ∑ i : Fin (Module.finrank ℝ P), ‖g i‖
  have hM_pos : 0 < M := by positivity
  refine ⟨max 1 (M * (c : ℝ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {p} hp u hu ↦ ?_⟩
  let v := e.symm ⟨p, hp⟩
  have hev : e v = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
  have hp_sum : p = ∑ i : Fin (Module.finrank ℝ P), v i • (b i).val := by
    have h1 : (⟨p, hp⟩ : P) = ∑ i, v i • b i := by
      rw [← hev, show e v = ∑ i, v i • b i from b.equivFun_symm_apply v]
    have h2 := congrArg Subtype.val h1
    simpa [Finset.sum_apply] using h2
  have hderiv_le : ‖iteratedFDeriv ℝ m p u‖ ≤ M * ‖v‖ := by
    calc ‖iteratedFDeriv ℝ m p u‖
        = ‖iteratedFDeriv ℝ m (∑ i : Fin (Module.finrank ℝ P), v i • (b i).val) u‖ := by
          rw [hp_sum]
      _ ≤ ∑ i : Fin (Module.finrank ℝ P), ‖iteratedFDeriv ℝ m (v i • (b i).val) u‖ :=
          norm_iteratedFDeriv_finset_sum_le _ _ _ (fun i _ ↦
            ((analyticOnNhd_of_mem_polyFunSubmodule
                (b i).property).contDiff.of_le le_top).const_smul
              (v i)) u
      _ = ∑ i : Fin (Module.finrank ℝ P), |v i| * ‖iteratedFDeriv ℝ m (b i).val u‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedFDeriv_const_smul_apply (a := v i)
            ((analyticOnNhd_of_mem_polyFunSubmodule (b i).property).contDiff.contDiffAt (n := m)),
            norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin (Module.finrank ℝ P), ‖v‖ * ‖g i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul (norm_le_pi_norm v i)
            (ContinuousMap.norm_coe_le_norm (g i) ⟨u, hu⟩) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ i : Fin (Module.finrank ℝ P), ‖g i‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
  have hval_ge : ‖v‖ ≤ (c : ℝ) * ‖ιVal v‖ := by
    simpa [dist_zero_right, map_zero] using hc_anti.le_mul_dist v 0
  have hval_eq : ‖ιVal v‖ = supNormOn KHat p := by
    have h1 : supNormOn KHat (⟨p, hp⟩ : P).val = ‖polyFunRestrictLM k KHat ⟨p, hp⟩‖ :=
      supNormOn_eq_norm_continuousMap (polyFunRestrictLM k KHat ⟨p, hp⟩) fun _ ↦ rfl
    calc ‖ιVal v‖
        = ‖polyFunRestrictLM k KHat (e v)‖ := rfl
      _ = ‖polyFunRestrictLM k KHat ⟨p, hp⟩‖ := by rw [hev]
      _ = supNormOn KHat p := h1.symm
  calc ‖iteratedFDeriv ℝ m p u‖
      ≤ M * ‖v‖ := hderiv_le
    _ ≤ (M * (c : ℝ)) * supNormOn KHat p := by
        rw [← hval_eq]; nlinarith [mul_le_mul_of_nonneg_left hval_ge hM_pos.le]
    _ ≤ max 1 (M * (c : ℝ)) * supNormOn KHat p :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (supNormOn_nonneg _)

/-- Reference-simplex polynomial $L^\infty$–$L^2$ inequality. -/
theorem exists_refSimplex_supNorm_le_l2 [NeZero d] (k : ℕ) :
    ∃ C > 0, ∀ {p : EuclideanSpace ℝ (Fin d) → ℝ},
      p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
      supNormOn (refSimplex d).closedInterior p ≤
        C * Real.sqrt (∫ u in (refSimplex d).closedInterior, (p u) ^ 2) := by
  let KHat := (refSimplex d).closedInterior
  have hK_comp : IsCompact KHat := isCompact_closedInterior (refSimplex d)
  have hK_int : (interior KHat).Nonempty := nonempty_interior_closedInterior (refSimplex d)
  obtain ⟨C_L1, _, hCL1⟩ := exists_supNormOn_le_integral_abs_polyFunSubmodule
    (E := EuclideanSpace ℝ (Fin d)) volume (2 * k)
    (isClosed_closedInterior (refSimplex d)).measurableSet hK_comp hK_int
  refine ⟨Real.sqrt (max C_L1 1), Real.sqrt_pos.mpr (by positivity), fun {p} hp ↦ ?_⟩
  have hp_sq_mem : (fun u ↦ (p u) ^ 2) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (2 * k) := by
    let e := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).equivFun
    obtain ⟨r, hr, hpr⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hp
    refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr
      ⟨r * r, ?_, fun u ↦ by simp [sq, hpr u]⟩
    rw [MvPolynomial.mem_restrictTotalDegree] at hr ⊢
    exact (MvPolynomial.totalDegree_mul r r).trans (by omega)
  have hbdd_p2 : BddAbove ((fun u ↦ |(p u) ^ 2|) '' KHat) :=
    (hK_comp.image (continuous_abs.comp
      ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous.pow
        2))).bddAbove
  have hle_sqrt : supNormOn KHat p ≤ Real.sqrt (max C_L1 1 * ∫ u in KHat, (p u) ^ 2) :=
    supNormOn_le_of_forall (hK_int.mono interior_subset) fun u hu ↦ by
      have hu2 : |p u| ^ 2 ≤ supNormOn KHat (fun z ↦ (p z) ^ 2) := by
        simpa [sq_abs] using abs_apply_le_supNormOn hbdd_p2 hu
      have heq_abs : (fun z ↦ |(p z) ^ 2|) = fun z ↦ (p z) ^ 2 :=
        funext fun _ ↦ abs_of_nonneg (sq_nonneg _)
      have hCL1_p2 : supNormOn KHat (fun z ↦ (p z) ^ 2) ≤ C_L1 * ∫ z in KHat, (p z) ^ 2 := by
        simpa [heq_abs] using hCL1 (fun z ↦ (p z) ^ 2) hp_sq_mem
      exact (Real.le_sqrt (abs_nonneg _)
        (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))).mpr
        (hu2.trans (hCL1_p2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun _ ↦ sq_nonneg _))))
  exact hle_sqrt.trans_eq (Real.sqrt_mul (by positivity) _)

/-- **Simplicial polynomial $H^m$–$L^2$ inverse inequality** on shape-regular `d`-simplices. -/
theorem exists_simplicial_poly_iteratedFDeriv_l2_inverse [NeZero d] (k m : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ {q : EuclideanSpace ℝ (Fin d) → ℝ},
        q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
        Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ m q x‖ ^ 2) ≤
          C * ((Metric.diam T.closedInterior)⁻¹) ^ m *
            Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) := by
  obtain ⟨C_der, hCder_pos, hCder⟩ := exists_refSimplex_iteratedFDeriv_supNorm_le (d := d) k m
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := exists_refSimplex_supNorm_le_l2 (d := d) k
  let KHat := (refSimplex d).closedInterior
  let V_ref := volume.real KHat
  have hV_pos : 0 < V_ref := volume_closedInterior_pos (refSimplex d)
  let σ₀ : ℝ := max σ 2
  have hσ₀_pos : 0 < σ₀ := by positivity
  let C : ℝ := (2 * σ₀) ^ m * (Real.sqrt V_ref * C_der * C_sup)
  refine ⟨C, by positivity, fun T hσ {q} hq ↦ ?_⟩
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  let A := simplexChart T
  let p : EuclideanSpace ℝ (Fin d) → ℝ := q ∘ A
  have hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
    comp_affineEquiv_mem_polyFunSubmodule A hq
  let e_inv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := affineLinearCLE A.symm
  have hAinv : ∀ y, e_inv y + A.symm 0 = A.symm y := fun y ↦ by
    have hv := A.symm.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at hv
    change A.symm.linear y + A.symm 0 = A.symm y
    rw [← hv]
  have hq_eq : q = (fun z ↦ p (z + A.symm 0)) ∘ e_inv := by
    ext y; change q y = q (A (e_inv y + A.symm 0)); rw [hAinv, AffineEquiv.apply_symm_apply]
  have he_inv_norm : ‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤
      2 * σ₀ * (Metric.diam T.closedInterior)⁻¹ :=
    (norm_simplexChart_symm_linear_le hσ).trans (by gcongr; exact le_max_left σ 2)
  have hpt_deriv : ∀ u ∈ KHat,
      ‖iteratedFDeriv ℝ m q (A u)‖ ^ 2 ≤
        (2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ (2 * m) *
          (C_der * supNormOn KHat p) ^ 2 := fun u hu ↦ by
    have h1 : ‖iteratedFDeriv ℝ m q (A u)‖ ≤
        ‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
          ‖iteratedFDeriv ℝ m p u‖ := by
      rw [hq_eq]
      refine (e_inv.norm_iteratedFDeriv_comp_right_le _ (A u) m).trans_eq ?_
      congr 1
      have hadd : iteratedFDeriv ℝ m (fun z ↦ p (z + A.symm 0)) (e_inv (A u)) =
          iteratedFDeriv ℝ m p (e_inv (A u) + A.symm 0) := by
        ext w; simp [iteratedFDeriv_comp_add_right]
      rw [hadd, hAinv, A.symm_apply_apply]
    have h2 : ‖iteratedFDeriv ℝ m q (A u)‖ ≤
        (2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ m * (C_der * supNormOn KHat p) :=
      h1.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he_inv_norm m) (hCder hp u hu)
        (norm_nonneg _) (by positivity))
    simpa [mul_pow, ← pow_mul, mul_comm m 2] using pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hint_deriv_cont : Continuous (fun u ↦ ‖iteratedFDeriv ℝ m q (A u)‖ ^ 2) :=
    (((analyticOnNhd_of_mem_polyFunSubmodule hq).contDiff.continuous_iteratedFDeriv
      (m := m) le_top).comp A.toContinuousAffineEquiv.continuous).norm.pow 2
  have hsq_sup : (C_der * supNormOn KHat p) ^ 2 ≤
      (C_der * C_sup) ^ 2 * ∫ u in KHat, (p u) ^ 2 := by
    have hle : C_der * supNormOn KHat p ≤
        (C_der * C_sup) * Real.sqrt (∫ u in KHat, (p u) ^ 2) :=
      (mul_le_mul_of_nonneg_left (hCsup hp) hCder_pos.le).trans_eq (by ring)
    calc (C_der * supNormOn KHat p) ^ 2
        ≤ ((C_der * C_sup) * Real.sqrt (∫ u in KHat, (p u) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hCder_pos.le (supNormOn_nonneg _)) hle 2
      _ = (C_der * C_sup) ^ 2 * ∫ u in KHat, (p u) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have h2m : ∀ x : ℝ, x ^ (2 * m) = (x ^ m) ^ 2 := fun x ↦ by rw [mul_comm, pow_mul]
  have hint_bound : ∫ u in KHat, ‖iteratedFDeriv ℝ m q (A u)‖ ^ 2 ≤
      ((2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ m * C_der * C_sup) ^ 2 *
        V_ref * ∫ u in KHat, (p u) ^ 2 := by
    calc ∫ u in KHat, ‖iteratedFDeriv ℝ m q (A u)‖ ^ 2
        ≤ ∫ _u in KHat, (2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ (2 * m) *
            (C_der * supNormOn KHat p) ^ 2 :=
          setIntegral_mono_on
            (hint_deriv_cont.continuousOn.integrableOn_compact (isCompact_closedInterior _))
            (integrableOn_const (isCompact_closedInterior _).measure_lt_top.ne)
            (isClosed_closedInterior _).measurableSet hpt_deriv
      _ = V_ref * ((2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ (2 * m) *
            (C_der * supNormOn KHat p) ^ 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ V_ref * ((2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ (2 * m) *
            ((C_der * C_sup) ^ 2 * ∫ u in KHat, (p u) ^ 2)) := by
          gcongr
      _ = ((2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ m * C_der * C_sup) ^ 2 *
            V_ref * ∫ u in KHat, (p u) ^ 2 := by
          simp only [mul_pow, h2m]; ring
  have hfull : ∫ x in T.closedInterior, ‖iteratedFDeriv ℝ m q x‖ ^ 2 ≤
      (C * ((Metric.diam T.closedInterior)⁻¹) ^ m) ^ 2 * ∫ x in T.closedInterior, (q x) ^ 2 := by
    rw [setIntegral_closedInterior_eq_det_simplexChart_mul T _,
      setIntegral_closedInterior_eq_det_simplexChart_mul T _]
    refine (mul_le_mul_of_nonneg_left hint_bound (abs_det_simplexChart_pos T).le).trans_eq ?_
    change |LinearMap.det (simplexChart T).linear.toLinearMap| *
        (((2 * σ₀ * (Metric.diam T.closedInterior)⁻¹) ^ m * C_der * C_sup) ^ 2 *
          V_ref * ∫ u in (refSimplex d).closedInterior, q ((simplexChart T) u) ^ 2) = _
    dsimp only [C]
    simp only [mul_pow, Real.sq_sqrt hV_pos.le]; ring
  calc Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ m q x‖ ^ 2)
      ≤ Real.sqrt ((C * ((Metric.diam T.closedInterior)⁻¹) ^ m) ^ 2 *
          ∫ x in T.closedInterior, (q x) ^ 2) := Real.sqrt_le_sqrt hfull
    _ = C * ((Metric.diam T.closedInterior)⁻¹) ^ m *
          Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Simplicial polynomial $H^1$–$L^2$ inverse inequality** (`m = 1` specialization). -/
theorem exists_simplicial_poly_fderiv_l2_inverse [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ {q : EuclideanSpace ℝ (Fin d) → ℝ},
        q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
        Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ q x‖ ^ 2) ≤
          C * (Metric.diam T.closedInterior)⁻¹ *
            Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_simplicial_poly_iteratedFDeriv_l2_inverse (d := d) k 1 σ
  exact ⟨C, hC_pos, fun T hσ {q} hq ↦ by
    simpa only [norm_iteratedFDeriv_one, pow_one] using hC T hσ hq⟩

/-- **Simplicial polynomial $L^\infty$–$L^2$ inverse inequality** on shape-regular
`d`-simplices. -/
theorem exists_simplicial_poly_supNorm_le_l2 [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ {q : EuclideanSpace ℝ (Fin d) → ℝ},
        q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →
        supNormOn T.closedInterior q ≤
          C * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
            Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) := by
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := exists_refSimplex_supNorm_le_l2 (d := d) k
  let KHat := (refSimplex d).closedInterior
  have hV_pos : 0 < volume.real KHat := volume_closedInterior_pos (refSimplex d)
  have hball_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩ |>.trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  let σ₀ : ℝ := max σ 2
  have hσ₀_pos : 0 < σ₀ := by positivity
  let c_low : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
    (σ₀ ^ d * volume.real KHat)
  have hc_pos : 0 < c_low := by positivity
  refine ⟨C_sup * (Real.sqrt c_low)⁻¹, by positivity, fun T hσ {q} hq ↦ ?_⟩
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  let A := simplexChart T
  let p : EuclideanSpace ℝ (Fin d) → ℝ := q ∘ A
  have hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
    comp_affineEquiv_mem_polyFunSubmodule A hq
  have hdet_pos : 0 < |LinearMap.det A.linear.toLinearMap| := abs_det_simplexChart_pos T
  have hdet_low : c_low * (Metric.diam T.closedInterior) ^ d ≤
      |LinearMap.det A.linear.toLinearMap| := by
    have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
    have hc_le : c_low ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
        (σ ^ d * volume.real KHat) :=
      div_le_div_of_nonneg_left hball_pos.le (mul_pos (pow_pos hσ_pos d) hV_pos)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ_pos.le (le_max_left σ 2) d) hV_pos.le)
    exact (mul_le_mul_of_nonneg_right hc_le (pow_nonneg hdiam_pos.le d)).trans
      (le_abs_det_simplexChart hσ)
  have hinv_det : (|LinearMap.det A.linear.toLinearMap|)⁻¹ ≤
      c_low⁻¹ * (Metric.diam T.closedInterior) ^ (-(d : ℝ)) := by
    have hpow : ((Metric.diam T.closedInterior) ^ d)⁻¹ =
        (Metric.diam T.closedInterior) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hdiam_pos.le]
    rw [← hpow, ← mul_inv]
    exact inv_anti₀ (mul_pos hc_pos (pow_pos hdiam_pos d)) hdet_low
  have hsqrt_inv : (Real.sqrt |LinearMap.det A.linear.toLinearMap|)⁻¹ ≤
      (Real.sqrt c_low)⁻¹ * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) := by
    have hrhs : Real.sqrt (c_low⁻¹ * (Metric.diam T.closedInterior) ^ (-(d : ℝ))) =
        (Real.sqrt c_low)⁻¹ * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr hc_pos.le), Real.sqrt_inv]
      congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdiam_pos.le]; congr 1; ring
    rw [← Real.sqrt_inv, ← hrhs]
    exact Real.sqrt_le_sqrt hinv_det
  have hint_p_eq : ∫ u in KHat, (p u) ^ 2 =
      (|LinearMap.det A.linear.toLinearMap|)⁻¹ * ∫ x in T.closedInterior, (q x) ^ 2 := by
    change ∫ u in (refSimplex d).closedInterior, q (A u) ^ 2 = _
    rw [setIntegral_closedInterior_eq_det_simplexChart_mul T _, ← mul_assoc,
      inv_mul_cancel₀ hdet_pos.ne', one_mul]
  rw [← image_closedInterior_simplexChart T, supNormOn_image_comp A KHat q,
    image_closedInterior_simplexChart T]
  calc supNormOn KHat p
      ≤ C_sup * Real.sqrt (∫ u in KHat, (p u) ^ 2) := hCsup hp
    _ = C_sup * ((Real.sqrt |LinearMap.det A.linear.toLinearMap|)⁻¹ *
          Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2)) := by
        rw [hint_p_eq, Real.sqrt_mul (inv_nonneg.mpr hdet_pos.le), Real.sqrt_inv]
    _ ≤ C_sup * (((Real.sqrt c_low)⁻¹ * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2)) *
          Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2)) := by
        gcongr
    _ = C_sup * (Real.sqrt c_low)⁻¹ * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ x in T.closedInterior, (q x) ^ 2) := by ring

end SimplicialPolynomialInverse


end FiniteElement
