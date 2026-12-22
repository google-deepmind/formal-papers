/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Distance Subdifferentials, Unbounded-Below Convex Error Bounds, and Linear Covering Moduli

This module develops cone polarity inclusions, convex subdifferential formulas for metric
distance functions, unbounded-below Azé–Corvellec–Ioffe and convex subdifferential global linear
error bounds, and the exact linear covering modulus of continuous linear operators:

1. **Cones and normal cones**: `normalCone_zero_eq_polarCone` and
   `normalCone_subset_polarCone_of_cone` relate `Optimization.normalCone K` to
   `Optimization.polarCone K` for cones `K`.
2. **Distance convexity and subdifferentials**: `convexOn_infDist`,
   `subdifferential_innerₗ_infDist_of_mem`, `subdifferential_innerₗ_infDist_of_notMem`,
   `sub_metricProj_div_mem_normalCone_inter_sphere`, `subdifferential_innerₗ_infDist_subset`, and
   `subdifferential_innerₗ_mul_norm_sub_self`.
3. **Unbounded-below error bounds**: `hasGlobalLinearErrorBound_of_le_descendingSlope_of_lsc`
   drops `BddBelow (Set.range φ)` via truncation `max (φ z) c`; combined with
   `le_descendingSlope_of_forall_mem_subdifferential` and
   `descendingSlope_le_enorm_of_mem_subdifferential`, this yields
   `hasGlobalLinearErrorBound_of_le_norm_subdifferential`,
   `hasGlobalLinearErrorBound_of_le_norm_subdifferential_of_finiteDimensional`, and
   `hasGlobalLinearErrorBound_of_le_infDist_subdifferential_of_finiteDimensional`.
4. **Exact covering bound**: `linearCoveringBound A` with
   `linearCoveringBound_le_norm_adjoint`, `linearCoveringBound_eq_sInf_sphere`,
   `linearCoveringBound_eq_infDist_adjoint_sphere`,
   `exists_mem_sphere_norm_adjoint_eq_linearCoveringBound`, and
   `linearCoveringBound_pos_iff_surjective`.
5. **Witnesses**: `hasGlobalLinearErrorBound_id_real`, `not_hasGlobalLinearErrorBound_const_one`,
   `linearCoveringBound_zero_eq_zero`, `projFin2ToFin1` (`cov = 1`), and
   `inlFin1ToFin2` (`cov = 0`).

## Main declarations

- `VariationalAnalysis.normalCone_zero_eq_polarCone`,
  `VariationalAnalysis.normalCone_subset_polarCone_of_cone`, `VariationalAnalysis.convexOn_infDist`,
  `VariationalAnalysis.subdifferential_innerₗ_infDist_of_mem`,
  `VariationalAnalysis.sub_metricProj_div_mem_normalCone_inter_sphere`,
  `VariationalAnalysis.subdifferential_innerₗ_infDist_of_notMem`,
  `VariationalAnalysis.subdifferential_innerₗ_infDist_subset`,
  `VariationalAnalysis.subdifferential_innerₗ_mul_norm_sub_self`.
- `VariationalAnalysis.hasGlobalLinearErrorBound_of_le_descendingSlope_of_lsc`,
  `VariationalAnalysis.le_descendingSlope_of_forall_mem_subdifferential`,
  `VariationalAnalysis.descendingSlope_le_enorm_of_mem_subdifferential`,
  `VariationalAnalysis.hasGlobalLinearErrorBound_of_le_norm_subdifferential`,
  `VariationalAnalysis.hasGlobalLinearErrorBound_of_le_norm_subdifferential_of_finiteDimensional`,
  `VariationalAnalysis.hasGlobalLinearErrorBound_of_le_infDist_subdifferential_of_finiteDimensional`
  : unbounded-below and subdifferential global linear error bounds.
- `VariationalAnalysis.linearCoveringBound`, `VariationalAnalysis.linearCoveringBound_def`,
  `VariationalAnalysis.linearCoveringBound_nonneg`,
  `VariationalAnalysis.linearCoveringBound_le_opNorm`,
  `VariationalAnalysis.closedBall_subset_image_of_lt_linearCoveringBound`,
  `VariationalAnalysis.le_linearCoveringBound_of_closedBall_subset`,
  `VariationalAnalysis.linearCoveringBound_id`,
  `VariationalAnalysis.linearCoveringBound_le_norm_adjoint`,
  `VariationalAnalysis.linearCoveringBound_eq_sInf_sphere`,
  `VariationalAnalysis.linearCoveringBound_eq_infDist_adjoint_sphere`,
  `VariationalAnalysis.exists_mem_sphere_norm_adjoint_eq_linearCoveringBound`,
  `VariationalAnalysis.linearCoveringBound_pos_iff_surjective`.
- `VariationalAnalysis.hasGlobalLinearErrorBound_id_real`,
  `VariationalAnalysis.not_hasGlobalLinearErrorBound_const_one`,
  `VariationalAnalysis.linearCoveringBound_zero_eq_zero`, `VariationalAnalysis.projFin2ToFin1`,
  `VariationalAnalysis.projFin2ToFin1_def`, `VariationalAnalysis.projFin2ToFin1_apply`,
  `VariationalAnalysis.surjective_projFin2ToFin1`,
  `VariationalAnalysis.linearCoveringBound_projFin2ToFin1`, `VariationalAnalysis.inlFin1ToFin2`,
  `VariationalAnalysis.inlFin1ToFin2_def`, `VariationalAnalysis.inlFin1ToFin2_apply`,
  `VariationalAnalysis.not_surjective_inlFin1ToFin2`,
  `VariationalAnalysis.linearCoveringBound_inlFin1ToFin2`.

## References

* Amos Uderzo, *On a robust approach to "split" feasibility problems: solvability and global
  error bound conditions*, arXiv:2505.01787 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace VariationalAnalysis

/-! ### Cones and Normal Cones -/

section Cones

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At the origin, the convex normal cone `Optimization.normalCone K 0` of any set `K` containing
`0` coincides with the polar cone `Optimization.polarCone K`. -/
theorem normalCone_zero_eq_polarCone {K : Set H} (h0 : (0 : H) ∈ K) :
    Optimization.normalCone K 0 = Optimization.polarCone K := by ext v; simp [h0]

/-- For any cone `K` (closed under nonnegative scalar multiplication), the convex normal cone at
every point `x : H` is contained in `Optimization.polarCone K`. -/
theorem normalCone_subset_polarCone_of_cone {K : Set H}
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) (x : H) :
    Optimization.normalCone K x ⊆ Optimization.polarCone K := by
  intro v hv
  rw [Optimization.mem_normalCone_iff] at hv
  rw [Optimization.mem_polarCone_iff]
  intro y hy
  have h2x : (2 : ℝ) • x ∈ K := hcone 2 zero_le_two x hv.1
  have hvx : ⟪v, x⟫_ℝ ≤ 0 := by
    have hle := hv.2 ((2 : ℝ) • x) h2x; rwa [two_smul, add_sub_cancel_right] at hle
  have hvyx : ⟪v, y - x⟫_ℝ ≤ 0 := hv.2 y hy
  have hadd : ⟪v, y⟫_ℝ = ⟪v, y - x⟫_ℝ + ⟪v, x⟫_ℝ := by rw [← inner_add_right, sub_add_cancel]
  linarith

end Cones

/-! ### Convexity and Moreau–Rockafellar Subdifferential of Metric Distance -/

section InfDistConvex

/-- For any nonempty convex subset `C` of a real normed space, `z ↦ Metric.infDist z C` is convex
on `Set.univ`. -/
theorem convexOn_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun z : E ↦ Metric.infDist z C) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨px, hpx, hdx⟩ := (Metric.infDist_lt_iff hC_ne).1 (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨py, hpy, hdy⟩ := (Metric.infDist_lt_iff hC_ne).1 (lt_add_of_pos_right _ (half_pos hε))
  have hmem : a • px + b • py ∈ C := hC_conv hpx hpy ha hb hab
  have hle : Metric.infDist (a • x + b • y) C ≤ dist (a • x + b • y) (a • px + b • py) :=
    Metric.infDist_le_dist_of_mem hmem
  have hsub : a • x + b • y - (a • px + b • py) = a • (x - px) + b • (y - py) := by
    simp only [smul_sub]; abel
  have hdist : dist (a • x + b • y) (a • px + b • py) ≤ a * dist x px + b * dist y py := by
    rw [dist_eq_norm, hsub, dist_eq_norm, dist_eq_norm]
    calc ‖a • (x - px) + b • (y - py)‖
        ≤ ‖a • (x - px)‖ + ‖b • (y - py)‖ := norm_add_le _ _
      _ = a * ‖x - px‖ + b * ‖y - py‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have ha_le : a * dist x px ≤ a * (Metric.infDist x C + ε / 2) :=
    mul_le_mul_of_nonneg_left hdx.le ha
  have hb_le : b * dist y py ≤ b * (Metric.infDist y C + ε / 2) :=
    mul_le_mul_of_nonneg_left hdy.le hb
  have heps : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
  linarith

end InfDistConvex

section InfDistSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_sub_le_infDist_of_mem_normalCone {C : Set H} {p v : H}
    (hv : v ∈ Optimization.normalCone C p) (hnorm : ‖v‖ ≤ 1) (z : H) :
    ⟪v, z - p⟫_ℝ ≤ Metric.infDist z C := by
  rw [Optimization.mem_normalCone_iff] at hv
  refine (Metric.le_infDist ⟨p, hv.1⟩).2 fun y hy ↦ ?_
  have hsplit : ⟪v, z - p⟫_ℝ = ⟪v, z - y⟫_ℝ + ⟪v, y - p⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have h1 : ⟪v, z - y⟫_ℝ ≤ dist z y := by
    rw [dist_eq_norm]
    calc ⟪v, z - y⟫_ℝ ≤ ‖v‖ * ‖z - y‖ := real_inner_le_norm v (z - y)
      _ ≤ 1 * ‖z - y‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖z - y‖ := one_mul _
  linarith [hv.2 y hy]

/-- At any point `x ∈ C`, the convex subdifferential of `z ↦ Metric.infDist z C` equals
`Optimization.normalCone C x ∩ Metric.closedBall 0 1`. -/
theorem subdifferential_innerₗ_infDist_of_mem {C : Set H} {x : H} (hx : x ∈ C) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (Metric.infDist z C : EReal)) x =
      Optimization.normalCone C x ∩ Metric.closedBall 0 1 := by
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_inter_iff, Metric.infDist_zero_of_mem hx]
  simp only [zero_add, innerₗ_apply_apply]
  constructor
  · intro hv
    rw [Optimization.mem_normalCone_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨⟨hx, fun y hy ↦ ?_⟩, ?_⟩
    · have hy' := hv y; rwa [Metric.infDist_zero_of_mem hy, real_inner_comm] at hy'
    · have hself := hv (x + v)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
      have hdist : Metric.infDist (x + v) C ≤ ‖v‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x + v) hx
      have hsq : ‖v‖ ^ 2 ≤ ‖v‖ := hself.trans hdist
      rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
      · linarith
      · nlinarith
  · rintro ⟨hv, hnorm⟩ z
    rw [Metric.mem_closedBall, dist_zero_right] at hnorm; rw [real_inner_comm]
    exact inner_sub_le_infDist_of_mem_normalCone hv hnorm z

private lemma infDist_eq_norm_sub_metricProj [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.infDist x C = ‖x - Optimization.metricProj C x‖ := by
  set p := Optimization.metricProj C x
  refine le_antisymm ?_ ((Metric.le_infDist hC_ne).2 fun y hy ↦ ?_)
  · simpa [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (Optimization.metricProj_mem hC_ne hC_closed hC_conv x)
  · have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero hC_ne hC_closed hC_conv x hy
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hid : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
        rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
      linarith [sq_nonneg ‖y - p‖]
    rw [dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- For a nonempty closed convex set `C` in a complete real inner product space and `x ∉ C`, the
normalized projection residual `(Metric.infDist x C)⁻¹ • (x - Optimization.metricProj C x)` belongs
to `Optimization.normalCone C (Optimization.metricProj C x) ∩ Metric.sphere 0 1`. -/
theorem sub_metricProj_div_mem_normalCone_inter_sphere [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x : H} (hx : x ∉ C) :
    (Metric.infDist x C)⁻¹ • (x - Optimization.metricProj C x) ∈
      Optimization.normalCone C (Optimization.metricProj C x) ∩ Metric.sphere 0 1 := by
  have hd_pos : 0 < Metric.infDist x C := (hC_closed.notMem_iff_infDist_pos hC_ne).1 hx
  have hd_eq : Metric.infDist x C = ‖x - Optimization.metricProj C x‖ :=
    infDist_eq_norm_sub_metricProj hC_ne hC_closed hC_conv x
  refine ⟨⟨Optimization.metricProj_mem hC_ne hC_closed hC_conv x, fun y hy ↦ ?_⟩, ?_⟩
  · rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd_pos.le)
      (Optimization.inner_sub_metricProj_le_zero hC_ne hC_closed hC_conv x hy)
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le),
      ← hd_eq, inv_mul_cancel₀ hd_pos.ne']

/-- For a nonempty closed convex set `C` in a complete real inner product space and `x ∉ C`, the
convex subdifferential of `z ↦ Metric.infDist z C` at `x` is the singleton
`{(Metric.infDist x C)⁻¹ • (x - Optimization.metricProj C x)}`. -/
theorem subdifferential_innerₗ_infDist_of_notMem [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x : H} (hx : x ∉ C) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (Metric.infDist z C : EReal)) x =
      {(Metric.infDist x C)⁻¹ • (x - Optimization.metricProj C x)} := by
  set p := Optimization.metricProj C x
  set d := Metric.infDist x C
  set u := d⁻¹ • (x - p)
  have hd_pos : 0 < d := (hC_closed.notMem_iff_infDist_pos hC_ne).1 hx
  have hd_eq : d = ‖x - p‖ := infDist_eq_norm_sub_metricProj hC_ne hC_closed hC_conv x
  have hu_mem := sub_metricProj_div_mem_normalCone_inter_sphere hC_ne hC_closed hC_conv hx
  have hu_norm : ‖u‖ = 1 := by simpa [u, Metric.mem_sphere, dist_zero_right] using hu_mem.2
  ext v
  rw [Set.mem_singleton_iff, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]
  constructor
  · intro hv
    have hv_norm : ‖v‖ ≤ 1 := by
      have hself := hv (x + v)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
      have htri : Metric.infDist (x + v) C ≤ d + ‖v‖ := by
        have hlip := (Metric.lipschitz_infDist_pt C).dist_le_mul (x + v) x
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hlip
        linarith [(le_abs_self _).trans hlip]
      have hsq : ‖v‖ ^ 2 ≤ ‖v‖ := by linarith
      rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
      · linarith
      · nlinarith
    have hv_sq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hp_ineq : d ≤ ⟪v, x - p⟫_ℝ := by
      have hp' := hv p
      rw [Metric.infDist_zero_of_mem (Optimization.metricProj_mem hC_ne hC_closed hC_conv x),
        real_inner_comm] at hp'
      have hneg : ⟪v, p - x⟫_ℝ = -⟪v, x - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      linarith
    have hvu : 1 ≤ ⟪v, u⟫_ℝ := by
      have hmul : d⁻¹ * d ≤ d⁻¹ * ⟪v, x - p⟫_ℝ :=
        mul_le_mul_of_nonneg_left hp_ineq (inv_nonneg.2 hd_pos.le)
      rw [inv_mul_cancel₀ hd_pos.ne'] at hmul
      simpa only [u, real_inner_smul_right] using hmul
    have hdiff_sq : ‖v - u‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu_norm]
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hdiff_sq (sq_nonneg _))))
  · rintro rfl z
    have hlin : d + ⟪u, z - x⟫_ℝ = ⟪u, z - p⟫_ℝ := by
      have hd_sq : d ^ 2 = ⟪x - p, x - p⟫_ℝ := by rw [hd_eq, real_inner_self_eq_norm_sq]
      calc d + ⟪u, z - x⟫_ℝ = d⁻¹ * d ^ 2 + d⁻¹ * ⟪x - p, z - x⟫_ℝ := by
            simp only [u, real_inner_smul_left]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
        _ = d⁻¹ * (⟪x - p, x - p⟫_ℝ + ⟪x - p, z - x⟫_ℝ) := by rw [hd_sq, mul_add]
        _ = d⁻¹ * ⟪x - p, z - p⟫_ℝ := by
            rw [← inner_add_right, show (x - p) + (z - x) = z - p by abel]
        _ = ⟪u, z - p⟫_ℝ := by simp only [u, real_inner_smul_left]
    rw [real_inner_comm]; change d + ⟪u, z - x⟫_ℝ ≤ Metric.infDist z C; rw [hlin]
    exact inner_sub_le_infDist_of_mem_normalCone hu_mem.1 hu_norm.le z

/-- For a nonempty closed convex set `C` in a complete real inner product space, the convex
subdifferential of `z ↦ Metric.infDist z C` at every `x : H` is contained in
`Optimization.normalCone C (Optimization.metricProj C x) ∩ Metric.closedBall 0 1`. -/
theorem subdifferential_innerₗ_infDist_subset [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (Metric.infDist z C : EReal)) x ⊆
      Optimization.normalCone C (Optimization.metricProj C x) ∩ Metric.closedBall 0 1 := by
  by_cases hx : x ∈ C
  · rw [subdifferential_innerₗ_infDist_of_mem hx, Optimization.metricProj_eq_self hx]
  · rw [subdifferential_innerₗ_infDist_of_notMem hC_ne hC_closed hC_conv hx,
      Set.singleton_subset_iff]
    have hmem := sub_metricProj_div_mem_normalCone_inter_sphere hC_ne hC_closed hC_conv hx
    exact ⟨hmem.1, Metric.sphere_subset_closedBall hmem.2⟩

/-- At the basepoint `x₀`, the convex subdifferential of the scaled norm `z ↦ r * ‖z - x₀‖`
(`0 ≤ r`) equals `Metric.closedBall 0 r`. -/
theorem subdifferential_innerₗ_mul_norm_sub_self {r : ℝ} (hr : 0 ≤ r) (x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ((r * ‖z - x₀‖ : ℝ) : EReal)) x₀ =
      Metric.closedBall 0 r := by
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, Metric.mem_closedBall, dist_zero_right]
  simp only [sub_self, norm_zero, mul_zero, zero_add, innerₗ_apply_apply]
  constructor
  · intro hv
    have hself := hv (x₀ + v)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
    · exact h0 ▸ hr
    · exact le_of_mul_le_mul_right (by linarith) hpos
  · intro hv z
    calc ⟪z - x₀, v⟫_ℝ = ⟪v, z - x₀⟫_ℝ := real_inner_comm _ _
      _ ≤ ‖v‖ * ‖z - x₀‖ := real_inner_le_norm v (z - x₀)
      _ ≤ r * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)

end InfDistSubdifferential

/-! ### Unbounded-Below Azé–Corvellec–Ioffe and Convex Subdifferential Global Error Bounds -/

section UnboundedErrorBound

/-- **Unbounded-below Azé–Corvellec–Ioffe metric slope global error bound**: on a nonempty
complete metric space `X`, if `φ : X → ℝ` is lower semicontinuous, `μ > 0`, and every `x : X`
with `c < φ x` satisfies `ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x`,
then `HasGlobalLinearErrorBound φ c μ`, without requiring `BddBelow (Set.range φ)`. -/
theorem hasGlobalLinearErrorBound_of_le_descendingSlope_of_lsc {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {φ : X → ℝ} (hφ : LowerSemicontinuous φ) {c μ : ℝ}
    (hμ : 0 < μ)
    (hslope : ∀ x, c < φ x →
      ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x) :
    HasGlobalLinearErrorBound φ c μ := by
  let ψ : X → ℝ := fun z ↦ max (φ z) c
  have hψ_lsc : LowerSemicontinuous ψ := hφ.sup lowerSemicontinuous_const
  have hψ_bdd : BddBelow (Set.range ψ) := ⟨c, by rintro _ ⟨z, rfl⟩; exact le_max_right _ _⟩
  have hψ_slope : ∀ x, c < ψ x →
      ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (ψ z : EReal)) x := by
    intro x hx
    have hxφ : c < φ x := by
      by_contra hle
      push Not at hle
      have hψx : ψ x = c := max_eq_right hle
      exact hx.ne' hψx
    have hU : φ ⁻¹' Ioi c ∈ 𝓝 x := (hφ.isOpen_preimage c).mem_nhds hxφ
    have hψ_eq : TauCeti.descendingSlope (fun z ↦ (ψ z : EReal)) x =
        TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x := by
      rw [TauCeti.descendingSlope_coe, TauCeti.descendingSlope_coe]
      refine Filter.limsup_congr ?_
      filter_upwards [nhdsWithin_le_nhds hU] with z (hz : c < φ z)
      have hψx : ψ x = φ x := max_eq_left hxφ.le
      have hψz : ψ z = φ z := max_eq_left hz.le
      rw [hψx, hψz]
    rw [hψ_eq]
    exact hslope x hxφ
  have herr_ψ := hasGlobalLinearErrorBound_of_le_descendingSlope hψ_lsc hψ_bdd hμ hψ_slope
  have hsub_eq : {z : X | ψ z ≤ c} = {z : X | φ z ≤ c} := by ext z; simp [ψ]
  refine hasGlobalLinearErrorBound_iff.2 ⟨hsub_eq ▸ herr_ψ.nonempty_sublevel, fun x ↦ ?_⟩
  have hmax : max (ψ x - c) 0 = max (φ x - c) 0 := by
    rcases le_total (φ x) c with hle | hge
    · have hψx : ψ x = c := max_eq_right hle
      rw [hψx, sub_self, max_self, max_eq_right (sub_nonpos.2 hle)]
    · have hψx : ψ x = φ x := max_eq_left hge; rw [hψx]
  rw [← hsub_eq, ← hmax]; exact herr_ψ.mul_infDist_le x

end UnboundedErrorBound

section SubdifferentialErrorBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If every subgradient `v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x` of
a convex function `φ : H → ℝ` on a complete real inner product space satisfies `μ ≤ ‖v‖`, then
`ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x`. -/
theorem le_descendingSlope_of_forall_mem_subdifferential [CompleteSpace H] {φ : H → ℝ}
    (hf : ConvexOn ℝ Set.univ φ) {x : H} {μ : ℝ}
    (hsub : ∀ v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x, μ ≤ ‖v‖) :
    ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x := by
  by_contra hlt
  push Not at hlt
  have hμ_pos : 0 < μ := ENNReal.ofReal_pos.1 (bot_le.trans_lt hlt)
  obtain ⟨r, -, hr_slope, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hr_pos : 0 < r := ENNReal.ofReal_pos.1 (bot_le.trans_lt hr_slope)
  have hr_μ : r < μ := (ENNReal.ofReal_lt_ofReal_iff hμ_pos).1 hr_lt
  have hloc_quot : ∀ᶠ z in 𝓝[≠] x,
      ENNReal.ofReal (φ x - φ z) / edist x z < ENNReal.ofReal r := by
    rw [TauCeti.descendingSlope_coe] at hr_slope
    exact eventually_lt_of_limsup_lt hr_slope
  have hloc_min : IsLocalMin (fun z : H ↦ φ z + r * ‖z - x‖) x := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [eventually_nhdsWithin_iff.1 hloc_quot] with z hz
    by_cases hzx : z = x
    · subst hzx
      exact le_rfl
    · have hz' := hz hzx
      have hdxz0 : edist x z ≠ 0 := (edist_pos.2 (Ne.symm hzx)).ne'
      have hdxzt : edist x z ≠ ⊤ := edist_ne_top x z
      rw [ENNReal.div_lt_iff (Or.inl hdxz0) (Or.inl hdxzt), edist_dist, dist_comm, dist_eq_norm,
        ← ENNReal.ofReal_mul hr_pos.le,
        ENNReal.ofReal_lt_ofReal_iff (mul_pos hr_pos (norm_pos_iff.2 (sub_ne_zero.2 hzx)))] at hz'
      rw [sub_self, norm_zero, mul_zero, add_zero]
      linarith
  have hr_norm_conv : ConvexOn ℝ Set.univ (fun z : H ↦ r * ‖z - x‖) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsub_eq : a • u + b • v - x = a • (u - x) + b • (v - x) := by
      calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
        _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub_eq]
    have htri : ‖a • (u - x) + b • (v - x)‖ ≤ a * ‖u - x‖ + b * ‖v - x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc r * ‖a • (u - x) + b • (v - x)‖
        ≤ r * (a * ‖u - x‖ + b * ‖v - x‖) := mul_le_mul_of_nonneg_left htri hr_pos.le
      _ = a * (r * ‖u - x‖) + b * (r * ‖v - x‖) := by ring
  let g : H → ℝ := fun z ↦ φ z + r * ‖z - x‖
  have hg_conv : ConvexOn ℝ Set.univ g := hf.add hr_norm_conv
  have hg_min : ∀ y : H, g x ≤ g y := fun y ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hloc_min
    by_cases hyx : y = x
    · subst hyx
      exact le_rfl
    · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      let t : ℝ := min 1 (δ / (2 * ‖y - x‖))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have htx_ball : dist ((1 - t) • x + t • y) x < δ := by
        rw [dist_eq_norm, show (1 - t) • x + t • y - x = t • (y - x) by module,
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        have ht_le : t ≤ δ / (2 * ‖y - x‖) := min_le_right _ _
        calc t * ‖y - x‖
            ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right ht_le hnorm_pos.le
          _ = δ / 2 := by field_simp [hnorm_pos.ne']
          _ < δ := half_lt_self hδ
      have hloc_pt : g x ≤ g ((1 - t) • x + t • y) := hball htx_ball
      have hconv_pt := hg_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht_le1) ht_pos.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv_pt
      exact le_of_mul_le_mul_left (by linarith) ht_pos
  let A : Set (H × ℝ) := {p | φ p.1 ≤ p.2}
  let B : Set (H × ℝ) := {p | p.2 < φ x - r * ‖p.1 - x‖}
  have hA_conv : Convex ℝ A := by
    rintro ⟨y₁, t₁⟩ h₁ ⟨y₂, t₂⟩ h₂ a b ha hb hab
    change φ (a • y₁ + b • y₂) ≤ a * t₁ + b * t₂
    have hφ := hf.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at hφ
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  have hB_conv : Convex ℝ B := by
    rintro ⟨y₁, t₁⟩ (h₁ : t₁ < φ x - r * ‖y₁ - x‖) ⟨y₂, t₂⟩ (h₂ : t₂ < φ x - r * ‖y₂ - x‖)
      a b ha hb hab
    change a * t₁ + b * t₂ < φ x - r * ‖a • y₁ + b • y₂ - x‖
    have hnorm := hr_norm_conv.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at hnorm
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_mul, one_mul, zero_add] at hnorm ⊢; linarith
    · have h1' : a * t₁ < a * (φ x - r * ‖y₁ - x‖) := mul_lt_mul_of_pos_left h₁ ha_pos
      have h2' : b * t₂ ≤ b * (φ x - r * ‖y₂ - x‖) := mul_le_mul_of_nonneg_left h₂.le hb
      have hadd : a * φ x + b * φ x = φ x := by rw [← add_mul, hab, one_mul]
      linarith
  have hB_open : IsOpen B :=
    isOpen_lt continuous_snd
      (continuous_const.sub (continuous_const.mul (continuous_fst.sub continuous_const).norm))
  have hdisj : Disjoint B A := Set.disjoint_left.2 fun ⟨y, t⟩ hB hA ↦ by
    have hy : φ x ≤ φ y + r * ‖y - x‖ := by
      simpa [g, sub_self, norm_zero, mul_zero, add_zero] using hg_min y
    change t < φ x - r * ‖y - x‖ at hB
    change φ y ≤ t at hA
    linarith
  obtain ⟨L, α, hLB, hLA⟩ := geometric_hahn_banach_open hB_conv hB_open hA_conv hdisj
  let ℓ : H →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ H ℝ)
  let c : ℝ := L (0, 1)
  have hL_eq : ∀ (y : H) (t : ℝ), L (y, t) = ℓ y + c * t := fun y t ↦ by
    have hdecomp : (y, t) = ContinuousLinearMap.inl ℝ H ℝ y + t • ((0 : H), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hxA : α ≤ ℓ x + c * φ x := by
    have hmem : (x, φ x) ∈ A := le_refl (φ x)
    simpa only [hL_eq] using hLA (x, φ x) hmem
  have hxB : ∀ ε : ℝ, 0 < ε → ℓ x + c * (φ x - ε) < α := fun ε hε ↦ by
    have hmem : (x, φ x - ε) ∈ B := by simp [B, hε]
    simpa only [hL_eq] using hLB (x, φ x - ε) hmem
  have hc_pos : 0 < c := by linarith [hxB 1 zero_lt_one]
  let f : StrongDual ℝ H := (-c⁻¹) • ℓ
  let v : H := (InnerProductSpace.toDual ℝ H).symm f
  have hf_eq : ∀ y : H, ℓ y = -(c * ⟪v, y⟫_ℝ) := fun y ↦ by
    have hfv : ⟪v, y⟫_ℝ = -(c⁻¹ * ℓ y) := by
      rw [show ⟪v, y⟫_ℝ = f y from InnerProductSpace.toDual_symm_apply]
      simp [f]
    rw [hfv, mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hv_mem : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    rw [innerₗ_apply_apply, real_inner_comm]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : (y, φ y) ∈ A := le_refl (φ y)
    have hyA : α ≤ ℓ y + c * φ y := by simpa only [hL_eq] using hLA (y, φ y) hmem
    have hlt : ℓ x + c * (φ x - ε) < ℓ y + c * φ y := (hxB ε hε).trans_le hyA
    rw [hf_eq x, hf_eq y] at hlt
    rw [inner_sub_right]
    nlinarith [hc_pos]
  have hv_norm : ‖v‖ ≤ r := by
    have hfv_le : ∀ y : H, ⟪v, x - y⟫_ℝ ≤ r * ‖y - x‖ := fun y ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hyB : ℓ y + c * (φ x - r * ‖y - x‖ - ε) < α := by
        have hmem : (y, φ x - r * ‖y - x‖ - ε) ∈ B := by
          change φ x - r * ‖y - x‖ - ε < φ x - r * ‖y - x‖
          linarith
        simpa only [hL_eq] using hLB (y, φ x - r * ‖y - x‖ - ε) hmem
      have hlt : ℓ y + c * (φ x - r * ‖y - x‖ - ε) < ℓ x + c * φ x := hyB.trans_le hxA
      rw [hf_eq x, hf_eq y] at hlt
      rw [inner_sub_right]
      nlinarith [hc_pos]
    have hself := hfv_le (x - v)
    rw [sub_sub_cancel, show (x - v) - x = -v by abel, norm_neg,
      real_inner_self_eq_norm_sq] at hself
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
    · linarith
    · nlinarith
  linarith [hsub v hv_mem]

/-- Any subgradient `v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x` bounds
`TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x` above by `‖v‖ₑ`. -/
theorem descendingSlope_le_enorm_of_mem_subdifferential {φ : H → ℝ} {x v : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x) :
    TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x ≤ ‖v‖ₑ := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hv
  refine TauCeti.descendingSlope_le_of_eventually_le ?_
  filter_upwards with y
  have hy : φ x - φ y ≤ ‖v‖ * dist x y := by
    have h1 := hv y
    rw [innerₗ_apply_apply] at h1
    have hsub : φ x - φ y ≤ ⟪v, x - y⟫_ℝ := by
      have hneg : ⟪y - x, v⟫_ℝ = -⟪v, x - y⟫_ℝ := by
        rw [real_inner_comm, ← inner_neg_right, neg_sub]
      linarith
    have hcs : ⟪v, x - y⟫_ℝ ≤ ‖v‖ * dist x y := by
      rw [dist_eq_norm]
      exact real_inner_le_norm v (x - y)
    exact hsub.trans hcs
  rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg v)]
  exact ENNReal.ofReal_le_ofReal hy

/-- **Subdifferential global linear error bound on Hilbert spaces**: if `φ : H → ℝ` is convex and
lower semicontinuous, `μ > 0`, and every subgradient `v ∈ ∂φ(x)` at points with `c < φ x`
satisfies `μ ≤ ‖v‖`, then `HasGlobalLinearErrorBound φ c μ`. -/
theorem hasGlobalLinearErrorBound_of_le_norm_subdifferential [CompleteSpace H] {φ : H → ℝ}
    (hf : ConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) {c μ : ℝ} (hμ : 0 < μ)
    (hsub : ∀ x, c < φ x →
      ∀ v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x, μ ≤ ‖v‖) :
    HasGlobalLinearErrorBound φ c μ :=
  hasGlobalLinearErrorBound_of_le_descendingSlope_of_lsc hlsc hμ fun x hx ↦
    le_descendingSlope_of_forall_mem_subdifferential hf (hsub x hx)

/-- **Finite-dimensional subdifferential global linear error bound**: on a finite-dimensional real
inner product space, automatic continuity of convex functions eliminates the lower semicontinuity
hypothesis. -/
theorem hasGlobalLinearErrorBound_of_le_norm_subdifferential_of_finiteDimensional
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hf : ConvexOn ℝ Set.univ φ) {c μ : ℝ} (hμ : 0 < μ)
    (hsub : ∀ x, c < φ x →
      ∀ v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x, μ ≤ ‖v‖) :
    HasGlobalLinearErrorBound φ c μ :=
  hasGlobalLinearErrorBound_of_le_norm_subdifferential hf
    hf.locallyLipschitz.continuous.lowerSemicontinuous hμ hsub

/-- **Finite-dimensional distance-to-origin subdifferential global linear error bound**: if
`μ ≤ Metric.infDist 0 (∂φ(x))` whenever `c < φ x`, then `HasGlobalLinearErrorBound φ c μ`. -/
theorem hasGlobalLinearErrorBound_of_le_infDist_subdifferential_of_finiteDimensional
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hf : ConvexOn ℝ Set.univ φ) {c μ : ℝ} (hμ : 0 < μ)
    (hsub : ∀ x, c < φ x →
      μ ≤ Metric.infDist (0 : H) (TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x)) :
    HasGlobalLinearErrorBound φ c μ :=
  hasGlobalLinearErrorBound_of_le_norm_subdifferential_of_finiteDimensional hf hμ fun x hx v hv ↦
    (hsub x hx).trans <| (Metric.infDist_le_dist_of_mem hv).trans_eq (dist_zero_left v)

end SubdifferentialErrorBound

/-! ### Exact Covering Bound and Adjoint Sphere Minimum Characterization -/

section LinearCoveringBoundBasic

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- The exact linear covering bound (Banach–Schauder covering modulus) of a continuous linear
operator `A : H₁ →L[ℝ] H₂`: the supremum of radii `σ > 0` such that
`Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1`. -/
noncomputable def linearCoveringBound (A : H₁ →L[ℝ] H₂) : ℝ :=
  sSup {σ : ℝ | 0 < σ ∧ Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1}

/-- Definitional unfolding of `VariationalAnalysis.linearCoveringBound`. -/
theorem linearCoveringBound_def (A : H₁ →L[ℝ] H₂) : linearCoveringBound A =
    sSup {σ : ℝ | 0 < σ ∧ Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1} := rfl

/-- `linearCoveringBound A` is always nonnegative. -/
theorem linearCoveringBound_nonneg (A : H₁ →L[ℝ] H₂) : 0 ≤ linearCoveringBound A :=
  Real.sSup_nonneg fun _ hσ ↦ hσ.1.le

private lemma linearCoveringSet_le_opNorm [Nontrivial H₂] (A : H₁ →L[ℝ] H₂) {σ : ℝ}
    (hσ : 0 < σ ∧ Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1) :
    σ ≤ ‖A‖ := by
  obtain ⟨y, hy⟩ := exists_norm_eq H₂ hσ.1.le
  have hy_ball : y ∈ Metric.closedBall (0 : H₂) σ := by
    rw [Metric.mem_closedBall, dist_zero_right, hy]
  obtain ⟨x, hx_ball, rfl⟩ := hσ.2 hy_ball
  rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
  calc σ = ‖A x‖ := hy.symm
    _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hx_ball (norm_nonneg A)
    _ = ‖A‖ := mul_one _

private lemma bddAbove_linearCoveringSet [Nontrivial H₂] (A : H₁ →L[ℝ] H₂) : BddAbove
    {σ : ℝ | 0 < σ ∧ Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1} :=
  ⟨‖A‖, fun _ hσ ↦ linearCoveringSet_le_opNorm A hσ⟩

/-- When `H₂` is nontrivial, `linearCoveringBound A ≤ ‖A‖`. -/
theorem linearCoveringBound_le_opNorm [Nontrivial H₂] (A : H₁ →L[ℝ] H₂) :
    linearCoveringBound A ≤ ‖A‖ := by
  let S : Set ℝ := {σ | 0 < σ ∧ Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · change sSup S ≤ ‖A‖; rw [hemp, Real.sSup_empty]; exact norm_nonneg A
  · exact csSup_le hne fun σ hσ ↦ linearCoveringSet_le_opNorm A hσ

/-- Any radius `σ < linearCoveringBound A` satisfies
`Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1`. -/
theorem closedBall_subset_image_of_lt_linearCoveringBound {A : H₁ →L[ℝ] H₂} {σ : ℝ}
    (hσ : σ < linearCoveringBound A) :
    Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1 := by
  rcases le_or_gt σ 0 with hle | hpos
  · intro y hy; rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy0 : y = 0 := norm_eq_zero.1 (le_antisymm (hy.trans hle) (norm_nonneg y))
    subst hy0; exact ⟨0, Metric.mem_closedBall_self zero_le_one, A.map_zero⟩
  · let S : Set ℝ :=
      {r : ℝ | 0 < r ∧ Metric.closedBall (0 : H₂) r ⊆ A '' Metric.closedBall (0 : H₁) 1}
    have hs_pos : 0 < sSup S := hpos.trans hσ
    have hne : S.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Real.sSup_empty] at hs_pos; exact lt_irrefl 0 hs_pos
    have hbdd : BddAbove S := by
      by_contra hnbdd; rw [Real.sSup_of_not_bddAbove hnbdd] at hs_pos; exact lt_irrefl 0 hs_pos
    obtain ⟨σ', hσ', hlt⟩ := (lt_csSup_iff hbdd hne).1 hσ
    exact (Metric.closedBall_subset_closedBall hlt.le).trans hσ'.2

/-- When `H₂` is nontrivial, `Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1`
implies `σ ≤ linearCoveringBound A`. -/
theorem le_linearCoveringBound_of_closedBall_subset [Nontrivial H₂] {A : H₁ →L[ℝ] H₂} {σ : ℝ}
    (hsub : Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1) :
    σ ≤ linearCoveringBound A := by
  rcases le_or_gt σ 0 with hle | hpos
  · exact hle.trans (linearCoveringBound_nonneg A)
  · exact le_csSup (bddAbove_linearCoveringSet A) ⟨hpos, hsub⟩

/-- On any nontrivial real normed space `H₁`, `linearCoveringBound (ContinuousLinearMap.id ℝ H₁) =
1`. -/
@[simp]
theorem linearCoveringBound_id [Nontrivial H₁] :
    linearCoveringBound (ContinuousLinearMap.id ℝ H₁) = 1 := by
  refine le_antisymm ?_ (le_linearCoveringBound_of_closedBall_subset ?_)
  · exact (linearCoveringBound_le_opNorm _).trans ContinuousLinearMap.norm_id_le
  · rw [ContinuousLinearMap.coe_id', Set.image_id]

end LinearCoveringBoundBasic

section LinearCoveringBoundBanach

/-- In real Banach spaces with nontrivial codomain `E₂`, positivity of `linearCoveringBound A` is
equivalent to surjectivity of `A`. -/
theorem linearCoveringBound_pos_iff_surjective {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [Nontrivial E₂]
    (A : E₁ →L[ℝ] E₂) :
    0 < linearCoveringBound A ↔ Function.Surjective A := by
  constructor
  · intro hpos y
    have hsub := closedBall_subset_image_of_lt_linearCoveringBound (half_lt_self hpos)
    set σ := linearCoveringBound A / 2
    have hσ : 0 < σ := half_pos hpos
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hy_mem : (σ / ‖y‖) • y ∈ Metric.closedBall (0 : E₂) σ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_pos hσ hy_pos).le, div_mul_cancel₀ _ hy_pos.ne']
      obtain ⟨x, -, hx_eq⟩ := hsub hy_mem
      refine ⟨(‖y‖ / σ) • x, ?_⟩
      rw [map_smul, hx_eq, smul_smul, div_mul_div_cancel₀ hσ.ne', div_self hy_pos.ne', one_smul]
  · intro hsurj
    obtain ⟨C, hC, hpre⟩ := A.exists_preimage_norm_le hsurj
    have hsub : Metric.closedBall (0 : E₂) C⁻¹ ⊆ A '' Metric.closedBall (0 : E₁) 1 := by
      intro y hy; rw [Metric.mem_closedBall, dist_zero_right] at hy
      obtain ⟨x, hAx, hx_le⟩ := hpre y
      refine ⟨x, ?_, hAx⟩; rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖x‖ ≤ C * ‖y‖ := hx_le
        _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hy hC.le
        _ = 1 := mul_inv_cancel₀ hC.ne'
    exact (inv_pos.2 hC).trans_le (le_linearCoveringBound_of_closedBall_subset hsub)

end LinearCoveringBoundBanach

private lemma isClosed_image_closedBall {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (A : H₁ →L[ℝ] H₂) :
    IsClosed (A '' Metric.closedBall (0 : H₁) 1) := by
  let K₁ : Set (WeakSpace ℝ H₁) := toWeakSpace ℝ H₁ '' Metric.closedBall (0 : H₁) 1
  have hK₁ : IsCompact K₁ := TauCeti.isCompact_toWeakSpace_closedBall
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (0 : H₁) 1
  let Aw : WeakSpace ℝ H₁ → WeakSpace ℝ H₂ :=
    fun w ↦ toWeakSpace ℝ H₂ (A ((toWeakSpace ℝ H₁).symm w))
  have hAw_cont : Continuous Aw := by
    rw [continuous_iff_continuousAt]; intro w
    change Tendsto (fun u ↦ toWeakSpace ℝ H₂ (A ((toWeakSpace ℝ H₁).symm u))) (𝓝 w)
      (𝓝 (toWeakSpace ℝ H₂ (A ((toWeakSpace ℝ H₁).symm w))))
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro g
    have h_id : Tendsto (fun u : WeakSpace ℝ H₁ ↦ toWeakSpace ℝ H₁ ((toWeakSpace ℝ H₁).symm u))
        (𝓝 w) (𝓝 (toWeakSpace ℝ H₁ ((toWeakSpace ℝ H₁).symm w))) := by
      simpa only [LinearEquiv.apply_symm_apply] using
        (continuous_id' : Continuous (fun u : WeakSpace ℝ H₁ ↦ u)).tendsto w
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h_id (g.comp A)
  have hK₂_closed : IsClosed (Aw '' K₁) := (hK₁.image hAw_cont).isClosed
  have hpre : (toWeakSpaceCLM ℝ H₂) ⁻¹' (Aw '' K₁) = A '' Metric.closedBall (0 : H₁) 1 := by
    ext y; simp only [Set.mem_preimage, Set.mem_image, K₁, Aw, toWeakSpaceCLM_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, hx, by simpa only [LinearEquiv.symm_apply_apply] using
        (toWeakSpace ℝ H₂).injective hy⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨toWeakSpace ℝ H₁ x, ⟨x, hx, rfl⟩, rfl⟩
  rw [← hpre]; exact hK₂_closed.preimage (toWeakSpaceCLM ℝ H₂).continuous

section LinearCoveringBoundHilbert

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- For every unit vector `u ∈ Metric.sphere (0 : H₂) 1`,
`linearCoveringBound A ≤ ‖ContinuousLinearMap.adjoint A u‖`. -/
theorem linearCoveringBound_le_norm_adjoint (A : H₁ →L[ℝ] H₂) {u : H₂}
    (hu : u ∈ Metric.sphere (0 : H₂) 1) :
    linearCoveringBound A ≤ ‖ContinuousLinearMap.adjoint A u‖ := by
  rw [Metric.mem_sphere, dist_zero_right] at hu
  by_contra hlt; push Not at hlt
  set σ := (‖ContinuousLinearMap.adjoint A u‖ + linearCoveringBound A) / 2
  have hσ_lt : σ < linearCoveringBound A := by dsimp only [σ]; linarith
  have hσ_gt : ‖ContinuousLinearMap.adjoint A u‖ < σ := by dsimp only [σ]; linarith
  have hσ_pos : 0 < σ := (norm_nonneg _).trans_lt hσ_gt
  have hsub := closedBall_subset_image_of_lt_linearCoveringBound hσ_lt
  have hsu_mem : σ • u ∈ Metric.closedBall (0 : H₂) σ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hσ_pos.le, hu,
      mul_one]
  obtain ⟨x, hx_ball, hx_eq⟩ := hsub hsu_mem
  rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
  have hbound : σ ≤ ‖ContinuousLinearMap.adjoint A u‖ := calc
    σ = σ * ‖u‖ ^ 2 := by rw [hu, one_pow, mul_one]
    _ = ⟪σ • u, u⟫_ℝ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    _ = ⟪A x, u⟫_ℝ := by rw [hx_eq]
    _ = ⟪x, ContinuousLinearMap.adjoint A u⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right A x u).symm
    _ ≤ ‖x‖ * ‖ContinuousLinearMap.adjoint A u‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖ContinuousLinearMap.adjoint A u‖ := mul_le_mul_of_nonneg_right hx_ball (norm_nonneg _)
    _ = ‖ContinuousLinearMap.adjoint A u‖ := one_mul _
  linarith

/-- **Hilbert-space adjoint sphere infimum formula**: for every continuous linear map
`A : H₁ →L[ℝ] H₂` between real Hilbert spaces, `linearCoveringBound A` equals the infimum of
`‖ContinuousLinearMap.adjoint A u‖` over the unit sphere `Metric.sphere (0 : H₂) 1`. -/
theorem linearCoveringBound_eq_sInf_sphere (A : H₁ →L[ℝ] H₂) :
    linearCoveringBound A =
      sInf ((fun u : H₂ ↦ ‖ContinuousLinearMap.adjoint A u‖) '' Metric.sphere (0 : H₂) 1) := by
  rcases subsingleton_or_nontrivial H₂ with hsub | hnontriv
  · have : Subsingleton H₂ := hsub
    have hemp : Metric.sphere (0 : H₂) 1 = ∅ := by ext u; simp [Subsingleton.elim u 0]
    rw [hemp, Set.image_empty, Real.sInf_empty]
    have hset : {σ : ℝ | 0 < σ ∧ Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1} =
        Set.Ioi 0 := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro _ y _; rw [Subsingleton.elim y 0]
      exact ⟨0, Metric.mem_closedBall_self zero_le_one, A.map_zero⟩
    rw [linearCoveringBound_def, hset, Real.sSup_of_not_bddAbove (not_bddAbove_Ioi (a := (0 : ℝ)))]
  · have : Nontrivial H₂ := hnontriv
    obtain ⟨u₀, hu₀⟩ := exists_norm_eq H₂ zero_le_one
    have hne : (Metric.sphere (0 : H₂) 1).Nonempty := ⟨u₀, by simpa [dist_zero_right] using hu₀⟩
    have hbdd : BddBelow
        ((fun u : H₂ ↦ ‖ContinuousLinearMap.adjoint A u‖) '' Metric.sphere (0 : H₂) 1) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
    refine le_antisymm (le_csInf (hne.image _) ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact linearCoveringBound_le_norm_adjoint A hu
    · by_contra hlt
      push Not at hlt
      set m := sInf ((fun u : H₂ ↦ ‖ContinuousLinearMap.adjoint A u‖) '' Metric.sphere (0 : H₂) 1)
      set σ := (linearCoveringBound A + m) / 2
      have hσ_pos : 0 < σ := by dsimp only [σ]; linarith [linearCoveringBound_nonneg A]
      have hσ_lt_m : σ < m := by dsimp only [σ]; linarith
      have hsub : Metric.closedBall (0 : H₂) σ ⊆ A '' Metric.closedBall (0 : H₁) 1 := by
        intro y hy
        by_contra hyC
        have hC_conv : Convex ℝ (A '' Metric.closedBall (0 : H₁) 1) :=
          (convex_closedBall (0 : H₁) 1).linear_image A.toLinearMap
        obtain ⟨ℓ, γ, hℓ_lt, hγ_lt⟩ :=
          geometric_hahn_banach_closed_point hC_conv (isClosed_image_closedBall A) hyC
        set v : H₂ := (InnerProductSpace.toDual ℝ H₂).symm ℓ
        have hℓ_eq : ∀ z : H₂, ℓ z = ⟪v, z⟫_ℝ := fun z ↦ by
          rw [← InnerProductSpace.toDual_apply_apply]
          simp [v]
        have h0_mem : (0 : H₂) ∈ A '' Metric.closedBall (0 : H₁) 1 :=
          ⟨0, Metric.mem_closedBall_self zero_le_one, A.map_zero⟩
        have hv_pos : 0 < ‖v‖ := by
          have h0_lt : (0 : ℝ) < γ := by simpa [hℓ_eq] using hℓ_lt 0 h0_mem
          have hy_pos : 0 < ⟪v, y⟫_ℝ := h0_lt.trans (by simpa [hℓ_eq] using hγ_lt)
          exact norm_pos_iff.2 fun hv0 ↦ by simp [hv0] at hy_pos
        set u : H₂ := ‖v‖⁻¹ • v
        have hu_sphere : u ∈ Metric.sphere (0 : H₂) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
        have hu_bound : ∀ x ∈ Metric.closedBall (0 : H₁) 1,
            ⟪ContinuousLinearMap.adjoint A u, x⟫_ℝ < σ := by
          intro x hx
          have hAx := hℓ_lt (A x) ⟨x, hx, rfl⟩
          rw [hℓ_eq] at hAx
          rw [hℓ_eq] at hγ_lt
          have h1 : ⟪u, A x⟫_ℝ < ‖v‖⁻¹ * γ := by
            rw [real_inner_smul_left]
            exact mul_lt_mul_of_pos_left hAx (inv_pos.2 hv_pos)
          have h2 : ‖v‖⁻¹ * γ < ⟪u, y⟫_ℝ := by
            rw [real_inner_smul_left]
            exact mul_lt_mul_of_pos_left hγ_lt (inv_pos.2 hv_pos)
          have h3 : ⟪u, y⟫_ℝ ≤ σ := by
            have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere
            rw [Metric.mem_closedBall, dist_zero_right] at hy
            calc ⟪u, y⟫_ℝ ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
              _ = ‖y‖ := by rw [hu1, one_mul]
              _ ≤ σ := hy
          rw [ContinuousLinearMap.adjoint_inner_left]
          linarith
        have hadj_lt : ‖ContinuousLinearMap.adjoint A u‖ < σ := by
          by_cases hadj0 : ContinuousLinearMap.adjoint A u = 0
          · rwa [hadj0, norm_zero]
          · have hadj_pos : 0 < ‖ContinuousLinearMap.adjoint A u‖ := norm_pos_iff.2 hadj0
            let x : H₁ := ‖ContinuousLinearMap.adjoint A u‖⁻¹ • ContinuousLinearMap.adjoint A u
            have hx_ball : x ∈ Metric.closedBall (0 : H₁) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.2 hadj_pos.le), inv_mul_cancel₀ hadj_pos.ne']
            have hinner : ⟪ContinuousLinearMap.adjoint A u, x⟫_ℝ =
                ‖ContinuousLinearMap.adjoint A u‖ := by
              simp only [x, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
                inv_mul_cancel₀ hadj_pos.ne', one_mul]
            linarith [hu_bound x hx_ball, hinner]
        have hm_le : m ≤ ‖ContinuousLinearMap.adjoint A u‖ := csInf_le hbdd ⟨u, hu_sphere, rfl⟩
        linarith
      have hσ_le : σ ≤ linearCoveringBound A := le_linearCoveringBound_of_closedBall_subset hsub
      dsimp only [σ] at hσ_le
      linarith

/-- **Hilbert-space distance-to-origin characterization**: `linearCoveringBound A` equals the
distance from `0` to `ContinuousLinearMap.adjoint A '' Metric.sphere (0 : H₂) 1`. -/
theorem linearCoveringBound_eq_infDist_adjoint_sphere (A : H₁ →L[ℝ] H₂) :
    linearCoveringBound A =
      Metric.infDist (0 : H₁) (ContinuousLinearMap.adjoint A '' Metric.sphere (0 : H₂) 1) := by
  rw [linearCoveringBound_eq_sInf_sphere]
  rcases subsingleton_or_nontrivial H₂ with hsub | hnontriv
  · have : Subsingleton H₂ := hsub
    have hemp : Metric.sphere (0 : H₂) 1 = ∅ := by ext u; simp [Subsingleton.elim u 0]
    rw [hemp, Set.image_empty, Set.image_empty, Metric.infDist_empty, Real.sInf_empty]
  · have : Nontrivial H₂ := hnontriv
    obtain ⟨u₀, hu₀⟩ := exists_norm_eq H₂ zero_le_one
    have hne : (ContinuousLinearMap.adjoint A '' Metric.sphere (0 : H₂) 1).Nonempty :=
      ⟨ContinuousLinearMap.adjoint A u₀, u₀, by simpa [dist_zero_right] using hu₀, rfl⟩
    have himg : (dist (0 : H₁) ·) '' (ContinuousLinearMap.adjoint A '' Metric.sphere (0 : H₂) 1) =
        (fun u : H₂ ↦ ‖ContinuousLinearMap.adjoint A u‖) '' Metric.sphere (0 : H₂) 1 := by
      ext r; simp [dist_zero_left]
    rw [← himg]; exact (Metric.isGLB_infDist (x := (0 : H₁)) hne).sInf_eq

end LinearCoveringBoundHilbert

section LinearCoveringBoundAttainment

/-- **Attained adjoint sphere minimum**: when `H₂` is nontrivial and finite-dimensional, there
exists `u ∈ Metric.sphere (0 : H₂) 1` attaining `‖ContinuousLinearMap.adjoint A u‖ =
linearCoveringBound A`. -/
theorem exists_mem_sphere_norm_adjoint_eq_linearCoveringBound {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂] [Nontrivial H₂]
    (A : H₁ →L[ℝ] H₂) :
    ∃ u ∈ Metric.sphere (0 : H₂) 1,
      ‖ContinuousLinearMap.adjoint A u‖ = linearCoveringBound A := by
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq H₂ zero_le_one
  have hne : (Metric.sphere (0 : H₂) 1).Nonempty := ⟨u₀, by simpa [dist_zero_right] using hu₀⟩
  have hcpt : IsCompact (Metric.sphere (0 : H₂) 1) := isCompact_sphere (0 : H₂) 1
  have hcont : Continuous (fun u : H₂ ↦ ‖ContinuousLinearMap.adjoint A u‖) :=
    (ContinuousLinearMap.adjoint A).continuous.norm
  obtain ⟨u, hu_sphere, hu_min⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
  refine ⟨u, hu_sphere, ?_⟩; rw [linearCoveringBound_eq_sInf_sphere]
  refine le_antisymm (le_csInf (hne.image _) ?_)
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu_sphere, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩; exact hu_min hv

end LinearCoveringBoundAttainment

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Unbounded-below non-vacuity witness**: on `ℝ`, the identity function `(id : ℝ → ℝ)` is
unbounded below yet satisfies `HasGlobalLinearErrorBound (id : ℝ → ℝ) 0 1`. -/
theorem hasGlobalLinearErrorBound_id_real :
    HasGlobalLinearErrorBound (id : ℝ → ℝ) 0 1 := by
  refine hasGlobalLinearErrorBound_iff.2 ⟨⟨0, by simp⟩, fun x ↦ ?_⟩
  rw [one_mul, sub_zero, id_eq]
  rcases le_or_gt x 0 with hx | hx
  · rw [Metric.infDist_zero_of_mem (by simpa using hx), max_eq_right hx]
  · rw [max_eq_left hx.le]
    have h0 : (0 : ℝ) ∈ {z : ℝ | id z ≤ 0} := by simp
    exact (Metric.infDist_le_dist_of_mem h0).trans (by simp [dist_zero_right, abs_of_pos hx])

/-- **Positivity sharpness witness**: on any normed additive commutative group `H`, the constant
function `Function.const H 1` satisfies `∀ v ∈ ∂φ(x), 0 ≤ ‖v‖` (at `μ = 0`) yet fails
`HasGlobalLinearErrorBound (Function.const H 1) 0 μ` for every `μ : ℝ` because `{z : H | 1 ≤ 0}`
is empty, showing that `0 < μ` cannot be weakened to `0 ≤ μ`. -/
theorem not_hasGlobalLinearErrorBound_const_one (H : Type*) [NormedAddCommGroup H] (μ : ℝ) :
    ¬ HasGlobalLinearErrorBound (Function.const H (1 : ℝ)) 0 μ := by
  intro herr; obtain ⟨_, hz⟩ := herr.nonempty_sublevel; norm_num at hz

/-- On any nontrivial codomain `H₂`, the zero operator has `linearCoveringBound 0 = 0`. -/
@[simp]
theorem linearCoveringBound_zero_eq_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    [Nontrivial H₂] :
    linearCoveringBound (0 : H₁ →L[ℝ] H₂) = 0 := by
  refine le_antisymm ?_ (linearCoveringBound_nonneg 0)
  simpa using linearCoveringBound_le_opNorm (0 : H₁ →L[ℝ] H₂)

/-- Coordinate projection `EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)` sending
`(x₀, x₁)` to `(x₀)`. -/
def projFin2ToFin1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)

/-- Definitional unfolding of `VariationalAnalysis.projFin2ToFin1`. -/
theorem projFin2ToFin1_def (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    projFin2ToFin1 x i = x 0 := rfl

/-- Evaluation of `VariationalAnalysis.projFin2ToFin1` on any coordinate `i : Fin 1`. -/
@[simp, grind =]
theorem projFin2ToFin1_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    projFin2ToFin1 x i = x 0 := rfl

/-- `VariationalAnalysis.projFin2ToFin1` is surjective. -/
theorem surjective_projFin2ToFin1 : Function.Surjective projFin2ToFin1 := fun y ↦
  ⟨WithLp.toLp 2 ![y 0, 0], by ext i; fin_cases i; simp⟩

/-- `VariationalAnalysis.projFin2ToFin1` has exact covering bound `1`. -/
theorem linearCoveringBound_projFin2ToFin1 : linearCoveringBound projFin2ToFin1 = 1 := by
  refine le_antisymm ?_ (le_linearCoveringBound_of_closedBall_subset ?_)
  · refine (linearCoveringBound_le_opNorm projFin2ToFin1).trans ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, projFin2ToFin1_apply]
    linarith [sq_nonneg (x 1)]
  · intro y hy; rw [Metric.mem_closedBall, dist_zero_right] at hy
    refine ⟨WithLp.toLp 2 ![y 0, 0], ?_, by ext i; fin_cases i; simp⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    rw [EuclideanSpace.norm_eq] at hy; simpa [Fin.sum_univ_one, Fin.sum_univ_two] using hy

/-- First-axis embedding `EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`(t)` to `(t, 0)`. -/
def inlFin1ToFin2 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · simpa using PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
      · simpa using continuous_const)

/-- Definitional unfolding of `VariationalAnalysis.inlFin1ToFin2`. -/
theorem inlFin1ToFin2_def (x : EuclideanSpace ℝ (Fin 1)) :
    inlFin1ToFin2 x = WithLp.toLp 2 ![x 0, 0] := rfl

/-- Coordinate evaluation of `VariationalAnalysis.inlFin1ToFin2`. -/
@[simp, grind =]
theorem inlFin1ToFin2_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    inlFin1ToFin2 x i = if i = 0 then x 0 else 0 := by fin_cases i <;> rfl

/-- `VariationalAnalysis.inlFin1ToFin2` is not surjective. -/
theorem not_surjective_inlFin1ToFin2 : ¬ Function.Surjective inlFin1ToFin2 := by
  intro hsurj; obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 ![0, 1])
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx; simp at h1

/-- `VariationalAnalysis.inlFin1ToFin2` has exact covering bound `0`. -/
theorem linearCoveringBound_inlFin1ToFin2 : linearCoveringBound inlFin1ToFin2 = 0 := by
  refine le_antisymm ?_ (linearCoveringBound_nonneg inlFin1ToFin2)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [u, Fin.sum_univ_two]
  have hadj : ContinuousLinearMap.adjoint inlFin1ToFin2 u = 0 := by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, u]
  simpa [hadj] using linearCoveringBound_le_norm_adjoint inlFin1ToFin2 hu

end Witnesses

end VariationalAnalysis
