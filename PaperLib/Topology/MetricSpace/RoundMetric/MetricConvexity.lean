/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.RoundMetric.Defs

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Wong's Completeness Theorem for Menger-Convex Metric Spaces

This module proves Wong's completeness theorem (1966), connecting Menger metric convexity
(`Metric.IsMengerConvex` from `PaperLib.Topology.MetricSpace.MengerConvex`) and geodesic spaces
(`TauCeti.IsGeodesicSpace`) with roundness (`Metric.IsRoundMetricSpace`):
- Every complete Menger-convex metric space contains points of the open metric segment $S(x, y)$
  arbitrarily close to $y$ (`PaperLib.Metric.exists_openMetricSegment_dist_lt`), proved via
  Ekeland's variational principle.
- Consequently, every complete Menger-convex metric space—and in particular every complete
  geodesic metric space—is round
  (`PaperLib.Metric.isRoundMetricSpace_of_completeSpace_of_isMengerConvex`,
  `PaperLib.Metric.instIsRoundMetricSpaceOfCompleteOfMengerConvex`,
  `PaperLib.Metric.isRoundMetricSpace_of_completeSpace_of_isGeodesicSpace`).

## Main results

- `PaperLib.Metric.exists_openMetricSegment_dist_lt`,
  `PaperLib.Metric.isRoundMetricSpace_of_completeSpace_of_isMengerConvex`,
  `PaperLib.Metric.instIsRoundMetricSpaceOfCompleteOfMengerConvex`,
  `PaperLib.Metric.isRoundMetricSpace_of_completeSpace_of_isGeodesicSpace`.

## References

- J. S. W. Wong, *Remarks on Metric Spaces*, Indagationes Mathematicae **28** (1966),
  doi:10.1016/s1385-7258(66)50013-0.
- M. B. Nathanson, *Round Metric Spaces*, Amer. Math. Monthly **82** (1975),
  doi:10.1080/00029890.1975.11993915.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry* (2001), Graduate Studies in
  Mathematics 33, American Mathematical Society, doi:10.1090/gsm/033.
- A. Papadopoulos, *Metric Spaces, Convexity and Nonpositive Curvature* (2014), European
  Mathematical Society, doi:10.4171/132.
* Jitender Singh, T. D. Narang, *Round and sleek subspaces of linear metric spaces and metric
  spaces*, arXiv:2209.03101 (2022) (source licensed under CC BY 4.0).

## Tags

metric space, round metric space, menger convexity, geodesic space, ekeland variational principle
-/

public section

open Metric Set

/-! ### Wong's Theorem via Ekeland's Variational Principle -/

namespace PaperLib.Metric

/-- In a complete Menger-convex metric space, for any distinct points $x \neq y$ and any
$\varepsilon > 0$, the open metric segment $S(x, y)$ contains a point within distance $\varepsilon$
of $y$. -/
theorem exists_openMetricSegment_dist_lt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsMengerConvex X] {x y : X} (hxy : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ openMetricSegment x y, dist z y < ε := by
  by_cases hle : dist x y ≤ ε
  · obtain ⟨z, hzx, hzy, hsum⟩ := IsMengerConvex.exists_strict_between hxy
    have hxz_pos : 0 < dist x z := dist_pos.mpr hzx.symm
    exact ⟨z, mem_openMetricSegment_iff.mpr ⟨hzx, hzy, hsum⟩, by linarith⟩
  · push Not at hle
    by_contra! hno
    let M : Set X := {u : X | dist x u + dist u y = dist x y ∧ ε ≤ dist u y}
    have hM_closed : IsClosed M :=
      (isClosed_eq ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const))
        continuous_const).inter (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have : CompleteSpace M := hM_closed.completeSpace_coe
    let x₀ : M := ⟨x, ⟨by rw [dist_self, zero_add], hle.le⟩⟩
    let φ : M → ℝ := fun u ↦ dist (u : X) y
    have hφ : LowerSemicontinuous φ :=
      (continuous_subtypeVal.dist continuous_const).lowerSemicontinuous
    have hbdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨u, rfl⟩; exact dist_nonneg⟩
    obtain ⟨w, -, hw_min⟩ :=
      hφ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd (ε := 2⁻¹) (by norm_num) x₀
    have hwy : (w : X) ≠ y := dist_pos.mp (hε.trans_le w.property.2)
    obtain ⟨z, hzw, hzy, hwzy⟩ := IsMengerConvex.exists_strict_between hwy
    have hxz_sum : dist x z + dist z y = dist x y := by
      have htri1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have htri2 : dist x z ≤ dist x (w : X) + dist (w : X) z := dist_triangle x (w : X) z
      have hw_sum : dist x (w : X) + dist (w : X) y = dist x y := w.property.1
      linarith
    have hz_ge : ε ≤ dist z y := by
      by_cases hzx : z = x
      · subst hzx; exact hle.le
      · exact hno z (mem_openMetricSegment_iff.mpr ⟨hzx, hzy, hxz_sum⟩)
    let z' : M := ⟨z, hxz_sum, hz_ge⟩
    have hzw' : z' ≠ w := fun h ↦ hzw (congrArg Subtype.val h)
    have hlt := hw_min z' hzw'
    have hdist_eq : dist z' w = dist (w : X) z := dist_comm z (w : X)
    have hwz_pos : 0 < dist (w : X) z := dist_pos.mpr hzw.symm
    change dist (w : X) y < dist z y + 2⁻¹ * dist z' w at hlt
    linarith

/-- **Wong's theorem**: every complete Menger-convex metric space is round. -/
theorem isRoundMetricSpace_of_completeSpace_of_isMengerConvex {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsMengerConvex X] : IsRoundMetricSpace X where
  closure_ball_eq_closedBall x r hr := by
    refine Subset.antisymm closure_ball_subset_closedBall fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; exact subset_closure (mem_ball_self hr)
    · rw [mem_closedBall, dist_comm] at hy
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      obtain ⟨z, hz_seg, hz_lt⟩ := exists_openMetricSegment_dist_lt (Ne.symm hyx) hε
      obtain ⟨-, hzy, hsum⟩ := mem_openMetricSegment_iff.mp hz_seg
      have hzy_pos : 0 < dist z y := dist_pos.mpr hzy
      refine ⟨z, ?_, by rwa [dist_comm]⟩
      rw [mem_ball, dist_comm]
      linarith

/-- **Wong's theorem**: every complete Menger-convex metric space is round. -/
instance (priority := 100) instIsRoundMetricSpaceOfCompleteOfMengerConvex {X : Type*}
    [MetricSpace X] [CompleteSpace X] [IsMengerConvex X] : IsRoundMetricSpace X :=
  isRoundMetricSpace_of_completeSpace_of_isMengerConvex

/-- Every complete geodesic metric space is round. -/
theorem isRoundMetricSpace_of_completeSpace_of_isGeodesicSpace {X : Type*} [MetricSpace X]
    [CompleteSpace X] [TauCeti.IsGeodesicSpace X] : IsRoundMetricSpace X :=
  inferInstance

end PaperLib.Metric
