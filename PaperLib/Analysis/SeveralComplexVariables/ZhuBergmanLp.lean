/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import PaperLib.Analysis.SeveralComplexVariables.UnitBallHolomorphic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Bases

/-!
# Pseudohyperbolic Geometry, Lattice Coverings, and Zhu's Weighted Bergman Embedding (`0 < p ≤ 1`)

This module develops the pseudohyperbolic geometry of the complex unit ball, Bergman ball volume
and weight comparability estimates, subharmonic volume mean-value inequalities, Zorn maximal
separated lattice coverings with uniform bounded multiplicity, and Zhu's weighted Bergman
`L^p → L^1` embedding theorem for `0 < p ≤ 1`:

* Pseudohyperbolic metric properties on the open unit ball `Metric.ball (0 : E) 1` of any complex
  inner product space: symmetry `Complex.norm_ballAutomorphism_comm`, Möbius invariance
  `Complex.norm_ballAutomorphism_comp_ballAutomorphism`, sharp radial bound
  `Complex.norm_ballAutomorphism_le_add_div_one_add_mul`, and the pseudohyperbolic triangle
  inequality `Complex.norm_ballAutomorphism_le_add`.
* Pseudohyperbolic balls `Complex.pseudoHyperbolicBall` with defining API, automorphism-image
  characterization, openness, boundary-distance comparability
  `Complex.one_sub_norm_sq_comparable_on_pseudoHyperbolicBall`, and two-sided volume bounds
  `Complex.unitBallVolume_pseudoHyperbolicBall_bounds`.
* Subharmonic volume mean-value inequality `Complex.norm_rpow_le_integral_pseudoHyperbolicBall`
  for holomorphic functions on `B_n` (`n ≥ 1`, `p > 0`).
* Zorn maximal `r`-separated lattice covering with uniform bounded overlap
  `Complex.exists_maximal_separated_unitBall_covering`.
* Zhu's weighted Bergman `L^p → L^1` embedding theorem (`0 < p ≤ 1`)
  `Complex.integrable_and_integral_weightedBallVolume_rpow_le_of_le_one` and its dual-exponent
  form `Complex.integrable_and_integral_weightedBallVolume_rpow_le_of_le_one'`.

## Main declarations

* `Complex.norm_ballAutomorphism_comm`, `Complex.norm_ballAutomorphism_comp_ballAutomorphism`,
  `Complex.norm_ballAutomorphism_le_add_div_one_add_mul`, `Complex.norm_ballAutomorphism_le_add`.
* `Complex.pseudoHyperbolicBall`, `Complex.pseudoHyperbolicBall_def`,
  `Complex.mem_pseudoHyperbolicBall_iff`, `Complex.pseudoHyperbolicBall_subset_ball`,
  `Complex.self_mem_pseudoHyperbolicBall`, `Complex.pseudoHyperbolicBall_mono`,
  `Complex.mem_pseudoHyperbolicBall_comm`, `Complex.pseudoHyperbolicBall_eq_image`,
  `Complex.isOpen_pseudoHyperbolicBall`,
  `Complex.one_sub_norm_sq_comparable_on_pseudoHyperbolicBall`,
  `Complex.unitBallVolume_real_ball`, `Complex.unitBallVolume_pseudoHyperbolicBall_bounds`.
* `Complex.norm_rpow_le_integral_pseudoHyperbolicBall`.
* `Complex.exists_maximal_separated_unitBall_covering`.
* `Complex.integrable_and_integral_weightedBallVolume_rpow_le_of_le_one`,
  `Complex.integrable_and_integral_weightedBallVolume_rpow_le_of_le_one'`.

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Complex

/-! ### 1. Pseudohyperbolic metric on the complex unit ball -/

section PseudohyperbolicMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Symmetry of the pseudohyperbolic distance**: for `w, z ∈ ball (0 : E) 1`,
`‖ballAutomorphism w z‖ = ‖ballAutomorphism z w‖`. -/
theorem norm_ballAutomorphism_comm {w z : E}
    (hw : w ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖ballAutomorphism w z‖ = ‖ballAutomorphism z w‖ := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 1 - ‖ballAutomorphism w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 :=
    one_sub_norm_sq_ballAutomorphism hw_lt hz_lt
  have h2 : 1 - ‖ballAutomorphism z w‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 :=
    one_sub_norm_sq_ballAutomorphism hz_lt hw_lt
  have hconj : ‖1 - ⟪z, w⟫_ℂ‖ = ‖1 - ⟪w, z⟫_ℂ‖ := by
    have hstar : 1 - ⟪z, w⟫_ℂ = starRingEnd ℂ (1 - ⟪w, z⟫_ℂ) := by
      rw [map_sub, map_one, inner_conj_symm]
    rw [hstar, Complex.norm_conj]
  have hsq : ‖ballAutomorphism w z‖ ^ 2 = ‖ballAutomorphism z w‖ ^ 2 := by
    linarith [show (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - ⟪w, z⟫_ℂ‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ ^ 2 by rw [hconj, mul_comm]]
  nlinarith [norm_nonneg (ballAutomorphism w z), norm_nonneg (ballAutomorphism z w)]

/-- **Möbius invariance of the pseudohyperbolic distance**: for `a, w, z ∈ ball (0 : E) 1`,
`‖ballAutomorphism (ballAutomorphism a w) (ballAutomorphism a z)‖ = ‖ballAutomorphism w z‖`. -/
theorem norm_ballAutomorphism_comp_ballAutomorphism {a w z : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hw : w ∈ Metric.ball (0 : E) 1)
    (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖ballAutomorphism (ballAutomorphism a w) (ballAutomorphism a z)‖ =
      ‖ballAutomorphism w z‖ := by
  refine le_antisymm ?_ ?_
  · exact norm_ballAutomorphism_map_le (differentiableOn_ballAutomorphism ha)
      (mapsTo_ballAutomorphism ha) hw hz
  · have hle := norm_ballAutomorphism_map_le (differentiableOn_ballAutomorphism ha)
      (mapsTo_ballAutomorphism ha) (mapsTo_ballAutomorphism ha hw)
      (mapsTo_ballAutomorphism ha hz)
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hw_le : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    simpa [ballAutomorphism_invol ha_lt hw_le, ballAutomorphism_invol ha_lt hz_le] using hle

/-- **Sharp radial upper bound** for the pseudohyperbolic distance:
for `x, y ∈ ball (0 : E) 1`, `‖ballAutomorphism x y‖ ≤ (‖x‖ + ‖y‖) / (1 + ‖x‖ * ‖y‖)`. -/
theorem norm_ballAutomorphism_le_add_div_one_add_mul {x y : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (hy : y ∈ Metric.ball (0 : E) 1) :
    ‖ballAutomorphism x y‖ ≤ (‖x‖ + ‖y‖) / (1 + ‖x‖ * ‖y‖) := by
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hden_pos : 0 < 1 + ‖x‖ * ‖y‖ := by positivity
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
  have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith
  have hnum_pos : 0 < (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := mul_pos h1x h1y
  have hcs : ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have hinner_pos : 0 < ‖1 - ⟪x, y⟫_ℂ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
    rw [norm_one] at htri
    have hxy_lt1 : ‖x‖ * ‖y‖ < 1 := by nlinarith
    linarith
  have hinner_le : ‖1 - ⟪x, y⟫_ℂ‖ ≤ 1 + ‖x‖ * ‖y‖ := by
    calc ‖1 - ⟪x, y⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪x, y⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ 1 + ‖x‖ * ‖y‖ := by rw [norm_one]; linarith
  have hsq_le : ‖1 - ⟪x, y⟫_ℂ‖ ^ 2 ≤ (1 + ‖x‖ * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ hinner_pos.le hinner_le 2
  have hdiv_le : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / (1 + ‖x‖ * ‖y‖) ^ 2 ≤
      (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / ‖1 - ⟪x, y⟫_ℂ‖ ^ 2 :=
    div_le_div_of_nonneg_left hnum_pos.le (pow_pos hinner_pos 2) hsq_le
  have hid : 1 - ((‖x‖ + ‖y‖) / (1 + ‖x‖ * ‖y‖)) ^ 2 =
      (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / (1 + ‖x‖ * ‖y‖) ^ 2 := by
    field_simp [hden_pos.ne']
    ring
  rw [← one_sub_norm_sq_ballAutomorphism hx_lt hy_lt, ← hid] at hdiv_le
  have hsq : ‖ballAutomorphism x y‖ ^ 2 ≤ ((‖x‖ + ‖y‖) / (1 + ‖x‖ * ‖y‖)) ^ 2 := by
    linarith
  nlinarith [norm_nonneg (ballAutomorphism x y), div_nonneg (add_nonneg hx0 hy0) hden_pos.le]

/-- **Pseudohyperbolic triangle inequality**: for `w, u, z ∈ ball (0 : E) 1`,
`‖ballAutomorphism w z‖ ≤ ‖ballAutomorphism w u‖ + ‖ballAutomorphism u z‖`. -/
theorem norm_ballAutomorphism_le_add {w u z : E}
    (hw : w ∈ Metric.ball (0 : E) 1) (hu : u ∈ Metric.ball (0 : E) 1)
    (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖ballAutomorphism w z‖ ≤ ‖ballAutomorphism w u‖ + ‖ballAutomorphism u z‖ := by
  have huw : ballAutomorphism u w ∈ Metric.ball (0 : E) 1 := mapsTo_ballAutomorphism hu hw
  have huz : ballAutomorphism u z ∈ Metric.ball (0 : E) 1 := mapsTo_ballAutomorphism hu hz
  have hinv := norm_ballAutomorphism_comp_ballAutomorphism hu hw hz
  have hbd := norm_ballAutomorphism_le_add_div_one_add_mul huw huz
  have hden : 1 ≤ 1 + ‖ballAutomorphism u w‖ * ‖ballAutomorphism u z‖ := by
    nlinarith [norm_nonneg (ballAutomorphism u w), norm_nonneg (ballAutomorphism u z)]
  have hle_sum :
      (‖ballAutomorphism u w‖ + ‖ballAutomorphism u z‖) /
          (1 + ‖ballAutomorphism u w‖ * ‖ballAutomorphism u z‖) ≤
        ‖ballAutomorphism u w‖ + ‖ballAutomorphism u z‖ :=
    div_le_self (add_nonneg (norm_nonneg _) (norm_nonneg _)) hden
  calc ‖ballAutomorphism w z‖
      = ‖ballAutomorphism (ballAutomorphism u w) (ballAutomorphism u z)‖ := hinv.symm
    _ ≤ (‖ballAutomorphism u w‖ + ‖ballAutomorphism u z‖) /
          (1 + ‖ballAutomorphism u w‖ * ‖ballAutomorphism u z‖) := hbd
    _ ≤ ‖ballAutomorphism u w‖ + ‖ballAutomorphism u z‖ := hle_sum
    _ = ‖ballAutomorphism w u‖ + ‖ballAutomorphism u z‖ := by
        rw [norm_ballAutomorphism_comm hu hw]

end PseudohyperbolicMetric

/-! ### 2. Pseudohyperbolic balls, boundary comparability, and volume estimates -/

section PseudoHyperbolicBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The **pseudohyperbolic ball** of center `z` and radius `r` in the unit ball `ball (0 : E) 1`:
`{w ∈ Metric.ball (0 : E) 1 | ‖ballAutomorphism z w‖ < r}`. -/
def pseudoHyperbolicBall (z : E) (r : ℝ) : Set E :=
  {w ∈ Metric.ball (0 : E) 1 | ‖ballAutomorphism z w‖ < r}

/-- Defining set expression for `Complex.pseudoHyperbolicBall`. -/
theorem pseudoHyperbolicBall_def (z : E) (r : ℝ) :
    pseudoHyperbolicBall z r = {w ∈ Metric.ball (0 : E) 1 | ‖ballAutomorphism z w‖ < r} := by
  rfl

/-- Membership characterization for `Complex.pseudoHyperbolicBall`. -/
@[simp]
theorem mem_pseudoHyperbolicBall_iff {z w : E} {r : ℝ} :
    w ∈ pseudoHyperbolicBall z r ↔ w ∈ Metric.ball (0 : E) 1 ∧ ‖ballAutomorphism z w‖ < r := by
  exact Iff.rfl

/-- Every pseudohyperbolic ball is contained in the open unit ball `Metric.ball (0 : E) 1`. -/
theorem pseudoHyperbolicBall_subset_ball (z : E) (r : ℝ) :
    pseudoHyperbolicBall z r ⊆ Metric.ball (0 : E) 1 := by
  exact fun _ hw ↦ hw.1

/-- For `z ∈ ball (0 : E) 1` and `r > 0`, the center `z` belongs to `pseudoHyperbolicBall z r`. -/
theorem self_mem_pseudoHyperbolicBall {z : E} (hz : z ∈ Metric.ball (0 : E) 1)
    {r : ℝ} (hr : 0 < r) :
    z ∈ pseudoHyperbolicBall z r := by
  simp [hz, ballAutomorphism_self, hr]

/-- Monotonicity of `Complex.pseudoHyperbolicBall` in the radius parameter `r`. -/
theorem pseudoHyperbolicBall_mono {z : E} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    pseudoHyperbolicBall z r₁ ⊆ pseudoHyperbolicBall z r₂ := by
  exact fun _ hw ↦ ⟨hw.1, hw.2.trans_le h⟩

/-- Symmetry of membership in `Complex.pseudoHyperbolicBall` for points in `ball (0 : E) 1`. -/
theorem mem_pseudoHyperbolicBall_comm {a z : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.ball (0 : E) 1) (r : ℝ) :
    z ∈ pseudoHyperbolicBall a r ↔ a ∈ pseudoHyperbolicBall z r := by
  simp only [mem_pseudoHyperbolicBall_iff, ha, hz, true_and]
  rw [norm_ballAutomorphism_comm ha hz]

/-- Automorphism-image representation: for `z ∈ ball (0 : E) 1` and `r ≤ 1`,
`pseudoHyperbolicBall z r = ballAutomorphism z '' Metric.ball (0 : E) r`. -/
theorem pseudoHyperbolicBall_eq_image {z : E} (hz : z ∈ Metric.ball (0 : E) 1)
    {r : ℝ} (hr : r ≤ 1) :
    pseudoHyperbolicBall z r = ballAutomorphism z '' Metric.ball (0 : E) r := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  ext w
  simp only [mem_pseudoHyperbolicBall_iff, mem_image, mem_ball_zero_iff]
  constructor
  · rintro ⟨hw, hnorm⟩
    refine ⟨ballAutomorphism z w, hnorm, ?_⟩
    exact ballAutomorphism_invol hz_lt hw.le
  · rintro ⟨u, hu, rfl⟩
    have hu_mem : u ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr (hu.trans_le hr)
    refine ⟨mem_ball_zero_iff.mp (mapsTo_ballAutomorphism hz hu_mem), ?_⟩
    rwa [ballAutomorphism_invol hz_lt (hu.trans_le hr).le]

/-- Every pseudohyperbolic ball centered in `ball (0 : E) 1` is open. -/
theorem isOpen_pseudoHyperbolicBall {z : E} (hz : z ∈ Metric.ball (0 : E) 1) (r : ℝ) :
    IsOpen (pseudoHyperbolicBall z r) := by
  have hcont : ContinuousOn (ballAutomorphism z) (Metric.ball (0 : E) 1) :=
    (differentiableOn_ballAutomorphism hz).continuousOn
  have heq : pseudoHyperbolicBall z r =
      Metric.ball (0 : E) 1 ∩ ballAutomorphism z ⁻¹' Metric.ball (0 : E) r := by
    ext w
    simp
  rw [heq]
  exact hcont.isOpen_inter_preimage isOpen_ball isOpen_ball

/-- **Boundary-distance comparability** on `pseudoHyperbolicBall z r` for `r ≤ 1 / 2`:
`(1 / 3) * (1 - ‖z‖ ^ 2) ≤ 1 - ‖w‖ ^ 2 ≤ 3 * (1 - ‖z‖ ^ 2)`. -/
theorem one_sub_norm_sq_comparable_on_pseudoHyperbolicBall {z w : E}
    (hz : z ∈ Metric.ball (0 : E) 1) {r : ℝ} (hr : r ≤ 1 / 2)
    (hw : w ∈ pseudoHyperbolicBall z r) :
    (1 / 3 : ℝ) * (1 - ‖z‖ ^ 2) ≤ 1 - ‖w‖ ^ 2 ∧ 1 - ‖w‖ ^ 2 ≤ 3 * (1 - ‖z‖ ^ 2) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let u : E := ballAutomorphism z w
  have hu_lt : ‖u‖ < 1 / 2 := hw.2.trans_le hr
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hinv : ballAutomorphism z u = w := ballAutomorphism_invol hz_lt hw_lt.le
  have h1w : 1 - ‖w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 := by
    rw [← hinv]
    exact one_sub_norm_sq_ballAutomorphism hz_lt (by linarith)
  have hcs : ‖⟪z, u⟫_ℂ‖ ≤ ‖z‖ * ‖u‖ := norm_inner_le_norm z u
  have hzu_le : ‖z‖ * ‖u‖ ≤ ‖u‖ := mul_le_of_le_one_left hu0 hz_lt.le
  have hden_lb : 1 - ‖u‖ ≤ ‖1 - ⟪z, u⟫_ℂ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ⟪z, u⟫_ℂ
    rw [norm_one] at htri
    linarith
  have hden_ub : ‖1 - ⟪z, u⟫_ℂ‖ ≤ 1 + ‖u‖ := by
    calc ‖1 - ⟪z, u⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪z, u⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ 1 + ‖u‖ := by rw [norm_one]; linarith
  have h1u_pos : 0 < 1 - ‖u‖ := by linarith
  have hden_pos : 0 < ‖1 - ⟪z, u⟫_ℂ‖ := lt_of_lt_of_le h1u_pos hden_lb
  have h1u_ub_pos : 0 < 1 + ‖u‖ := by linarith
  have hlow_u : (1 / 3 : ℝ) ≤ (1 - ‖u‖ ^ 2) / (1 + ‖u‖) ^ 2 := by
    have heq : (1 - ‖u‖ ^ 2) / (1 + ‖u‖) ^ 2 = (1 - ‖u‖) / (1 + ‖u‖) := by
      field_simp [h1u_ub_pos.ne']
      ring
    rw [heq, le_div_iff₀ h1u_ub_pos]
    linarith
  have hhigh_u : (1 - ‖u‖ ^ 2) / (1 - ‖u‖) ^ 2 ≤ 3 := by
    have heq : (1 - ‖u‖ ^ 2) / (1 - ‖u‖) ^ 2 = (1 + ‖u‖) / (1 - ‖u‖) := by
      field_simp [h1u_pos.ne']
      ring
    rw [heq, div_le_iff₀ h1u_pos]
    linarith
  have hdiv_lb : (1 - ‖u‖ ^ 2) / (1 + ‖u‖) ^ 2 ≤ (1 - ‖u‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 :=
    div_le_div_of_nonneg_left (by nlinarith) (pow_pos hden_pos 2)
      (pow_le_pow_left₀ hden_pos.le hden_ub 2)
  have hdiv_ub : (1 - ‖u‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 ≤ (1 - ‖u‖ ^ 2) / (1 - ‖u‖) ^ 2 :=
    div_le_div_of_nonneg_left (by nlinarith) (pow_pos h1u_pos 2)
      (pow_le_pow_left₀ h1u_pos.le hden_lb 2)
  rw [h1w, mul_div_assoc]
  refine ⟨?_, ?_⟩
  · rw [mul_comm (1 / 3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hlow_u.trans hdiv_lb) h1z_pos.le
  · rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left (hdiv_ub.trans hhigh_u) h1z_pos.le

/-- **Exact normalized volume of concentric Euclidean balls** inside `B_n`:
for `n ≥ 1` and `0 ≤ r ≤ 1`, `(unitBallVolume n).real (Metric.ball 0 r) = r ^ (2 * n)`. -/
theorem unitBallVolume_real_ball {n : ℕ} [NeZero n] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (unitBallVolume n).real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) = r ^ (2 * n) := by
  let F : ℝ → ℝ := fun t ↦ 2 * (n : ℝ) * t ^ (2 * n - 1)
  have hF_cont : Continuous F := by fun_prop
  have hF_Ioo : IntegrableOn F (Ioo 0 1) volume :=
    (hF_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hInd_int : IntegrableOn ((Iio r).indicator F) (Ioo 0 1) volume :=
    hF_Ioo.integrable.indicator measurableSet_Iio
  have hrad_eq :
      (fun t : ℝ ↦ 2 * (n : ℝ) * t ^ (2 * n - 1) * (if t < r then (1 : ℝ) else 0)) =
        (Iio r).indicator F := by
    ext t
    by_cases ht : t < r
    · simp [F, ht]
    · simp [F, ht]
  have hrad := integral_unitBallVolume_radial (n := n)
    (g := fun t ↦ if t < r then (1 : ℝ) else 0) (hrad_eq ▸ hInd_int)
  have hball_eq :
      (fun u : EuclideanSpace ℂ (Fin n) ↦ if ‖u‖ < r then (1 : ℝ) else 0) =
        (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r).indicator 1 := by
    ext u
    by_cases hu : ‖u‖ < r
    · simp [hu]
    · simp [hu]
  rw [hball_eq, integral_indicator_one measurableSet_ball, hrad_eq] at hrad
  rw [hrad, setIntegral_indicator measurableSet_Iio]
  have hinter : Ioo (0 : ℝ) 1 ∩ Iio r = Ioo 0 r := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun ⟨⟨ht0, _⟩, htr⟩ ↦ ⟨ht0, htr⟩, fun ⟨ht0, htr⟩ ↦ ⟨⟨ht0, htr.trans_le hr1⟩, htr⟩⟩
  rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun t : ℝ ↦ t ^ (2 * n)) (F x) x := fun x _ ↦ by
    simpa [F, Nat.cast_mul, Nat.cast_ofNat] using hasDerivAt_pow (2 * n) x
  have hInt_F : IntervalIntegrable F volume 0 r :=
    (hF_cont.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt_F]
  have hn2 : 2 * n ≠ 0 := mul_ne_zero (by norm_num) (NeZero.ne n)
  simp [zero_pow hn2]

/-- **Two-sided volume bounds for pseudohyperbolic balls** in `B_n` (`n ≥ 1`, `0 < r ≤ 1 / 2`):
`(4 / 9) ^ (n + 1) * r ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) ≤ (unitBallVolume n).real (E z r)` and
`(unitBallVolume n).real (E z r) ≤ 4 ^ (n + 1) * r ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1)`. -/
theorem unitBallVolume_pseudoHyperbolicBall_bounds {n : ℕ} [NeZero n]
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    (4 / 9 : ℝ) ^ (n + 1) * r ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) ≤
        (unitBallVolume n).real (pseudoHyperbolicBall z r) ∧
      (unitBallVolume n).real (pseudoHyperbolicBall z r) ≤
        (4 : ℝ) ^ (n + 1) * r ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr_le1 : r ≤ 1 := hr1.trans (by norm_num)
  let f : EuclideanSpace ℂ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r).indicator 1
  have hf_comp :
      (fun w ↦ f (ballAutomorphism z w)) =ᵐ[unitBallVolume n]
        (pseudoHyperbolicBall z r).indicator 1 := by
    filter_upwards [ae_mem_ball_unitBallVolume n] with w hw
    by_cases hmem : ‖ballAutomorphism z w‖ < r
    · have hwE : w ∈ pseudoHyperbolicBall z r := ⟨hw, hmem⟩
      simp [f, hwE, hmem]
    · have hwE : w ∉ pseudoHyperbolicBall z r := fun h ↦ hmem h.2
      simp [f, hwE, hmem]
  have hreal_eq :
      (unitBallVolume n).real (pseudoHyperbolicBall z r) =
        ∫ u, (((1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2) ^ (n + 1)) • f u ∂(unitBallVolume n) := by
    rw [← integral_indicator_one (isOpen_pseudoHyperbolicBall hz r).measurableSet,
      ← integral_congr_ae hf_comp, integral_unitBallVolume_comp_ballAutomorphism hz f]
  let g : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun u ↦ ((1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2) ^ (n + 1)
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r) := by
    refine ContinuousOn.pow (continuousOn_const.div ?_ fun u hu ↦ ?_) (n + 1)
    · exact ((continuous_const.sub
        (continuous_const.inner continuous_id)).norm.pow 2).continuousOn
    · have hu_le : ‖u‖ ≤ 1 / 2 := (mem_closedBall_zero_iff.mp hu).trans hr1
      have hcs : ‖⟪z, u⟫_ℂ‖ ≤ ‖z‖ * ‖u‖ := norm_inner_le_norm z u
      have hlb : 1 / 2 ≤ ‖1 - ⟪z, u⟫_ℂ‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ⟪z, u⟫_ℂ
        rw [norm_one] at htri
        nlinarith [norm_nonneg z, norm_nonneg u]
      exact pow_ne_zero 2 (by linarith)
  have hf_int : Integrable (fun u ↦ g u • f u) (unitBallVolume n) := by
    have heq : (fun u ↦ g u • f u) =
        (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r).indicator g := by
      ext u
      by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r
      · simp [f, hu]
      · simp [f, hu]
    rw [heq, integrable_indicator_iff measurableSet_ball]
    exact (hg_cont.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hball_vol :
      (unitBallVolume n).real (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r) = r ^ (2 * n) :=
    unitBallVolume_real_ball hr0.le hr_le1
  have hpt_bounds : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r,
      (4 / 9 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1) ≤ g u ∧
        g u ≤ (4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by
    intro u hu
    have hu_lt : ‖u‖ < 1 / 2 := (mem_ball_zero_iff.mp hu).trans_le hr1
    have hcs : ‖⟪z, u⟫_ℂ‖ ≤ ‖z‖ * ‖u‖ := norm_inner_le_norm z u
    have hzu_lt : ‖z‖ * ‖u‖ ≤ 1 / 2 := by nlinarith [norm_nonneg z, norm_nonneg u]
    have hden_lb : (1 / 2 : ℝ) ≤ ‖1 - ⟪z, u⟫_ℂ‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ⟪z, u⟫_ℂ
      rw [norm_one] at htri
      linarith
    have hden_ub : ‖1 - ⟪z, u⟫_ℂ‖ ≤ 3 / 2 := by
      calc ‖1 - ⟪z, u⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪z, u⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ 3 / 2 := by rw [norm_one]; linarith
    have hsq_lb : (1 / 4 : ℝ) ≤ ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 := by nlinarith
    have hsq_ub : ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 ≤ 9 / 4 := by nlinarith
    have hq_lb : (4 / 9 : ℝ) * (1 - ‖z‖ ^ 2) ≤ (1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hq_ub : (1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 ≤ 4 * (1 - ‖z‖ ^ 2) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine ⟨?_, ?_⟩
    · calc (4 / 9 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)
          = ((4 / 9 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (n + 1) := by rw [mul_pow]
        _ ≤ g u := pow_le_pow_left₀ (by positivity) hq_lb (n + 1)
    · calc g u ≤ (4 * (1 - ‖z‖ ^ 2)) ^ (n + 1) :=
          pow_le_pow_left₀ (div_nonneg h1z_pos.le (sq_nonneg _)) hq_ub (n + 1)
        _ = (4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by rw [mul_pow]
  have hf_int1 : Integrable f (unitBallVolume n) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_ball
  have hlow_int : Integrable (fun u ↦
      ((4 / 9 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) • f u) (unitBallVolume n) :=
    Integrable.smul ((4 / 9 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) hf_int1
  have hhigh_int : Integrable (fun u ↦
      ((4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) • f u) (unitBallVolume n) :=
    Integrable.smul ((4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) hf_int1
  rw [hreal_eq]
  refine ⟨?_, ?_⟩
  · have hmono :
        ∫ u, ((4 / 9 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) • f u ∂(unitBallVolume n) ≤
          ∫ u, g u • f u ∂(unitBallVolume n) := by
      refine integral_mono hlow_int hf_int fun u ↦ ?_
      by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r
      · simpa [f, hu] using (hpt_bounds u hu).1
      · simp [f, hu]
    have hlow_eq :
        ∫ u, ((4 / 9 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) • f u ∂(unitBallVolume n) =
          (4 / 9 : ℝ) ^ (n + 1) * r ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by
      rw [integral_smul]
      simp only [f, integral_indicator_one measurableSet_ball, hball_vol, smul_eq_mul]
      ring
    exact hlow_eq ▸ hmono
  · have hmono :
        ∫ u, g u • f u ∂(unitBallVolume n) ≤
          ∫ u, ((4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) • f u ∂(unitBallVolume n) := by
      refine integral_mono hf_int hhigh_int fun u ↦ ?_
      by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r
      · simpa [f, hu] using (hpt_bounds u hu).2
      · simp [f, hu]
    have hhigh_eq :
        ∫ u, ((4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (n + 1)) • f u ∂(unitBallVolume n) =
          (4 : ℝ) ^ (n + 1) * r ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by
      rw [integral_smul]
      simp only [f, integral_indicator_one measurableSet_ball, hball_vol, smul_eq_mul]
      ring
    exact hmono.trans_eq hhigh_eq

end PseudoHyperbolicBall

/-! ### 3. Subharmonic volume mean-value inequality on `B_n` -/

section VolumeMeanValue

private lemma measurable_indicator_of_continuousOn {n : ℕ} {β : Type*}
    [TopologicalSpace β] [Zero β] [MeasurableSpace β] [BorelSpace β]
    {s : Set (EuclideanSpace ℂ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℂ (Fin n) → β} (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  classical
  have hpw : s.indicator f = s.piecewise f 0 := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hpw]
  exact ContinuousOn.measurable_piecewise hf continuousOn_const hs

private lemma integrableOn_norm_rpow_pseudoHyperbolicBall {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {r p : ℝ} (hr1 : r ≤ 1 / 2) (hp : 0 < p) :
    IntegrableOn (fun u ↦ ‖h u‖ ^ p) (pseudoHyperbolicBall z r) (unitBallVolume n) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let K : Set (EuclideanSpace ℂ (Fin n)) :=
    ballAutomorphism z '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr1 (by norm_num)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall 0 r).image_of_continuousOn
      ((continuousOn_ballAutomorphism_closedBall hz_lt).mono
        (closedBall_subset_closedBall hr_lt1.le))
  have hK_sub : K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact mapsTo_ballAutomorphism hz (closedBall_subset_ball hr_lt1 hu)
  have hE_sub : pseudoHyperbolicBall z r ⊆ K := by
    rw [pseudoHyperbolicBall_eq_image hz hr_lt1.le]
    exact image_mono ball_subset_closedBall
  have hcont : ContinuousOn (fun u ↦ ‖h u‖ ^ p) K :=
    ((hh.continuousOn.mono hK_sub).norm.rpow_const fun _ _ ↦ Or.inr hp.le)
  exact (hcont.integrableOn_compact hK_compact).mono_set hE_sub

private lemma integrableOn_weighted_norm_rpow_pseudoHyperbolicBall {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {r α p : ℝ} (hr1 : r ≤ 1 / 2) (hp : 0 ≤ p) :
    IntegrableOn (fun u ↦ weightedBallNormConst n α * (1 - ‖u‖ ^ 2) ^ α * ‖h u‖ ^ p)
      (pseudoHyperbolicBall z r) (unitBallVolume n) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let K : Set (EuclideanSpace ℂ (Fin n)) :=
    ballAutomorphism z '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) r
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr1 (by norm_num)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall 0 r).image_of_continuousOn
      ((continuousOn_ballAutomorphism_closedBall hz_lt).mono
        (closedBall_subset_closedBall hr_lt1.le))
  have hK_sub : K ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact mapsTo_ballAutomorphism hz (closedBall_subset_ball hr_lt1 hu)
  have hE_sub : pseudoHyperbolicBall z r ⊆ K := by
    rw [pseudoHyperbolicBall_eq_image hz hr_lt1.le]
    exact image_mono ball_subset_closedBall
  have hcont_wt : ContinuousOn (fun u : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖u‖ ^ 2) ^ α) K := by
    refine ContinuousOn.rpow_const
      (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)) fun u hu ↦ Or.inl ?_
    have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp (hK_sub hu)
    nlinarith [norm_nonneg u]
  have hcont_h : ContinuousOn (fun u ↦ ‖h u‖ ^ p) K :=
    ((hh.continuousOn.mono hK_sub).norm.rpow_const fun _ _ ↦ Or.inr hp)
  have hcont : ContinuousOn
      (fun u ↦ weightedBallNormConst n α * (1 - ‖u‖ ^ 2) ^ α * ‖h u‖ ^ p) K :=
    (continuousOn_const.mul hcont_wt).mul hcont_h
  exact (hcont.integrableOn_compact hK_compact).mono_set hE_sub

/-- **Subharmonic volume mean-value inequality** on `B_n` (`n ≥ 1`, `p > 0`, `0 < r ≤ 1 / 2`):
there exists `C > 0` depending only on `n` and `r` such that every holomorphic function `h` on
`ball 0 1` satisfies
`‖h z‖ ^ p ≤ C * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) * ∫ u in E(z, r), ‖h u‖ ^ p ∂dv(u)`. -/
theorem norm_rpow_le_integral_pseudoHyperbolicBall {n : ℕ} [NeZero n]
    {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∃ C > 0, ∀ {h : EuclideanSpace ℂ (Fin n) → ℂ},
      DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) →
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖h z‖ ^ p ≤
          C * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) *
            ∫ u in pseudoHyperbolicBall z r, ‖h u‖ ^ p ∂(unitBallVolume n) := by
  refine ⟨(9 / 4 : ℝ) ^ (n + 1) * (r ^ (2 * n))⁻¹, by positivity, fun {h} hh z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr1 (by norm_num)
  let H : EuclideanSpace ℂ (Fin n) → ℂ := fun u ↦ h (ballAutomorphism z u)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    hh.comp (differentiableOn_ballAutomorphism hz) (mapsTo_ballAutomorphism hz)
  have hH0 : H 0 = h z := by simp [H, ballAutomorphism_zero]
  let fH : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r).indicator
      (fun u ↦ ENNReal.ofReal (‖H u‖ ^ p))
  have hfH_meas : Measurable fH := by
    refine measurable_indicator_of_continuousOn measurableSet_ball ?_
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((hH_diff.continuousOn.mono (ball_subset_ball hr_lt1.le)).norm.rpow_const
        fun _ _ ↦ Or.inr hp.le)
  have hradial_le :
      ENNReal.ofReal (r ^ (2 * n) * ‖h z‖ ^ p) ≤ ∫⁻ u, fH u ∂(unitBallVolume n) := by
    rw [lintegral_unitBallVolume_eq_polar hfH_meas]
    have hsphere_le : ∀ t ∈ Ioo (0 : ℝ) r,
        ENNReal.ofReal (2 * (n : ℝ) * t ^ (2 * n - 1) * ‖h z‖ ^ p) ≤
          ENNReal.ofReal (2 * (n : ℝ) * t ^ (2 * n - 1)) *
            ∫⁻ ξ, fH (t • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) := by
      intro t ht
      have ht_lt1 : t < 1 := ht.2.trans hr_lt1
      have hmono := unitSphereMeasure_norm_rpow_mono hH_diff hp le_rfl ht.1.le ht_lt1
      have h0_eq :
          ∫ ξ, ‖H ((0 : ℝ) • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p ∂(unitSphereMeasure n) =
            ‖h z‖ ^ p := by
        simp [hH0, Measure.real_def]
      rw [h0_eq] at hmono
      have hcont_sph : Continuous
          (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
            ‖H (t • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) := by
        have hcont_t : ContinuousOn (fun u ↦ ‖H u‖ ^ p)
            (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) t) :=
          (hH_diff.continuousOn.mono (closedBall_subset_ball ht_lt1)).norm.rpow_const
            fun _ _ ↦ Or.inr hp.le
        refine hcont_t.comp_continuous
          ((continuous_const :
            Continuous fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ t).smul
              continuous_subtypeVal) fun ξ ↦ ?_
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg ht.1.le]
      have hint_sph : Integrable
          (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
            ‖H (t • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) (unitSphereMeasure n) :=
        hcont_sph.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have heq_fH : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          fH (t • (ξ : EuclideanSpace ℂ (Fin n))) =
            ENNReal.ofReal (‖H (t • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p) := fun ξ ↦ by
        have hmem : t • (ξ : EuclideanSpace ℂ (Fin n)) ∈
            Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r := by
          rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2
        simp [fH, hmem]
      simp_rw [heq_fH]
      have ht0 : 0 ≤ t := ht.1.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sph
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmono (by positivity))
    have hIoo_sub : Ioo (0 : ℝ) r ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hr_lt1.le
    have hlhs_int : IntegrableOn (fun t : ℝ ↦ 2 * (n : ℝ) * t ^ (2 * n - 1) * ‖h z‖ ^ p)
        (Ioo 0 r) volume := by
      have hcont : Continuous (fun t : ℝ ↦ 2 * (n : ℝ) * t ^ (2 * n - 1) * ‖h z‖ ^ p) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hlhs_eval :
        ∫ t in Ioo (0 : ℝ) r, 2 * (n : ℝ) * t ^ (2 * n - 1) * ‖h z‖ ^ p =
          r ^ (2 * n) * ‖h z‖ ^ p := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0.le]
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun t : ℝ ↦ t ^ (2 * n) * ‖h z‖ ^ p)
            (2 * (n : ℝ) * x ^ (2 * n - 1) * ‖h z‖ ^ p) x := fun x _ ↦ by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using
          (hasDerivAt_pow (2 * n) x).mul_const (‖h z‖ ^ p)
      have hInt : IntervalIntegrable
          (fun t : ℝ ↦ 2 * (n : ℝ) * t ^ (2 * n - 1) * ‖h z‖ ^ p) volume 0 r :=
        (by fun_prop : Continuous _).intervalIntegrable 0 r
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
      have hn2 : 2 * n ≠ 0 := mul_ne_zero (by norm_num) (NeZero.ne n)
      simp [zero_pow hn2]
    calc ENNReal.ofReal (r ^ (2 * n) * ‖h z‖ ^ p)
        = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) r, 2 * (n : ℝ) * t ^ (2 * n - 1) * ‖h z‖ ^ p) := by
          rw [hlhs_eval]
      _ = ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (2 * (n : ℝ) * t ^ (2 * n - 1) * ‖h z‖ ^ p) :=
          ofReal_integral_eq_lintegral_ofReal hlhs_int
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
              have ht0 : 0 ≤ t := ht.1.le
              exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (2 * (n : ℝ) * t ^ (2 * n - 1)) *
            ∫⁻ ξ, fH (t • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hsphere_le)
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (n : ℝ) * t ^ (2 * n - 1)) *
            ∫⁻ ξ, fH (t • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) :=
          lintegral_mono_set hIoo_sub
  let g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    (pseudoHyperbolicBall z r).indicator (fun w ↦ ENNReal.ofReal (‖h w‖ ^ p))
  have hg_meas : Measurable g :=
    measurable_indicator_of_continuousOn (isOpen_pseudoHyperbolicBall hz r).measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((hh.continuousOn.mono (pseudoHyperbolicBall_subset_ball z r)).norm.rpow_const
          fun _ _ ↦ Or.inr hp.le))
  have hfH_ae : fH =ᵐ[unitBallVolume n] (fun w ↦ g (ballAutomorphism z w)) := by
    filter_upwards [ae_mem_ball_unitBallVolume n] with w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hinvol : ballAutomorphism z (ballAutomorphism z w) = w :=
      ballAutomorphism_invol hz_lt hw_lt.le
    by_cases hw_r : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r
    · have hmemE : ballAutomorphism z w ∈ pseudoHyperbolicBall z r := by
        refine ⟨mapsTo_ballAutomorphism hz hw, ?_⟩
        simpa [hinvol] using mem_ball_zero_iff.mp hw_r
      simp [fH, g, hw_r, hmemE, H]
    · have hmemE : ballAutomorphism z w ∉ pseudoHyperbolicBall z r := fun hc ↦ by
        have hlt : ‖w‖ < r := by simpa [hinvol] using hc.2
        exact hw_r (mem_ball_zero_iff.mpr hlt)
      simp [fH, g, hw_r, hmemE]
  have hcov := lintegral_unitBallVolume_comp_ballAutomorphism hz hg_meas
  have hden_ub : ∀ u ∈ pseudoHyperbolicBall z r,
      ENNReal.ofReal (((1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2) ^ (n + 1)) ≤
        ENNReal.ofReal ((9 / 4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1))) := by
    intro u hu
    have hinv_mem : ballAutomorphism z u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) r :=
      mem_ball_zero_iff.mpr hu.2
    have hu_lt1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu.1
    let w := ballAutomorphism z u
    have hw_lt : ‖w‖ < 1 / 2 := (mem_ball_zero_iff.mp hinv_mem).trans_le hr1
    have h1zw : 1 - ⟪z, u⟫_ℂ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - ⟪z, w⟫_ℂ) := by
      have hw_le : ‖w‖ ≤ 1 := hw_lt.le.trans (by norm_num)
      have heq := one_sub_inner_ballAutomorphism_self hz_lt hw_le
      simpa [w, ballAutomorphism_invol hz_lt hu_lt1.le] using heq
    have hcs2 : ‖⟪z, w⟫_ℂ‖ ≤ ‖z‖ * ‖w‖ := norm_inner_le_norm z w
    have h1zw_ub : ‖1 - ⟪z, w⟫_ℂ‖ ≤ 3 / 2 := by
      calc ‖1 - ⟪z, w⟫_ℂ‖ ≤ ‖(1 : ℂ)‖ + ‖⟪z, w⟫_ℂ‖ := norm_sub_le _ _
        _ ≤ 1 + ‖z‖ * ‖w‖ := by rw [norm_one]; linarith
        _ ≤ 3 / 2 := by nlinarith [norm_nonneg z, norm_nonneg w]
    have h1zw_pos : 0 < ‖1 - ⟪z, w⟫_ℂ‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ⟪z, w⟫_ℂ
      rw [norm_one] at htri
      nlinarith [norm_nonneg z, norm_nonneg w]
    have hnorm_eq : ‖1 - ⟪z, u⟫_ℂ‖ = (1 - ‖z‖ ^ 2) / ‖1 - ⟪z, w⟫_ℂ‖ := by
      rw [h1zw, norm_div, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le]
    have hnorm_lb : (2 / 3 : ℝ) * (1 - ‖z‖ ^ 2) ≤ ‖1 - ⟪z, u⟫_ℂ‖ := by
      rw [hnorm_eq, le_div_iff₀ h1zw_pos]
      nlinarith
    have hq_ub : (1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 ≤ (9 / 4 : ℝ) * (1 - ‖z‖ ^ 2)⁻¹ := by
      have hpos : 0 < ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 := pow_pos (lt_of_lt_of_le (by positivity) hnorm_lb) 2
      rw [div_le_iff₀ hpos]
      have hsq : (4 / 9 : ℝ) * (1 - ‖z‖ ^ 2) ^ 2 ≤ ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (by positivity) hnorm_lb 2]
      calc 1 - ‖z‖ ^ 2
          = ((9 / 4 : ℝ) * (1 - ‖z‖ ^ 2)⁻¹) * ((4 / 9 : ℝ) * (1 - ‖z‖ ^ 2) ^ 2) := by
            field_simp [h1z_pos.ne']
        _ ≤ ((9 / 4 : ℝ) * (1 - ‖z‖ ^ 2)⁻¹) * ‖1 - ⟪z, u⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    have hrpow_eq : (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) = ((1 - ‖z‖ ^ 2)⁻¹) ^ (n + 1) := by
      rw [← Real.rpow_natCast ((1 - ‖z‖ ^ 2)⁻¹) (n + 1), Real.inv_rpow h1z_pos.le,
        ← Real.rpow_neg h1z_pos.le]
      congr 1
      push_cast
      ring
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hrpow_eq, ← mul_pow]
    exact pow_le_pow_left₀ (div_nonneg h1z_pos.le (sq_nonneg _)) hq_ub (n + 1)
  have hint_E := integrableOn_norm_rpow_pseudoHyperbolicBall hh hz hr1 hp
  have hrhs_eq :
      ∫⁻ u in pseudoHyperbolicBall z r, ENNReal.ofReal (‖h u‖ ^ p) ∂(unitBallVolume n) =
        ENNReal.ofReal (∫ u in pseudoHyperbolicBall z r, ‖h u‖ ^ p ∂(unitBallVolume n)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_E
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hmain_enn :
      ENNReal.ofReal (r ^ (2 * n) * ‖h z‖ ^ p) ≤
        ENNReal.ofReal ((9 / 4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1))) *
          ENNReal.ofReal (∫ u in pseudoHyperbolicBall z r, ‖h u‖ ^ p ∂(unitBallVolume n)) := by
    calc ENNReal.ofReal (r ^ (2 * n) * ‖h z‖ ^ p)
        ≤ ∫⁻ w, fH w ∂(unitBallVolume n) := hradial_le
      _ = ∫⁻ w, g (ballAutomorphism z w) ∂(unitBallVolume n) := lintegral_congr_ae hfH_ae
      _ = ∫⁻ u, g u * ENNReal.ofReal (((1 - ‖z‖ ^ 2) / ‖1 - ⟪z, u⟫_ℂ‖ ^ 2) ^ (n + 1))
            ∂(unitBallVolume n) := hcov
      _ ≤ ∫⁻ u, g u *
            ENNReal.ofReal ((9 / 4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)))
            ∂(unitBallVolume n) := by
          refine lintegral_mono fun u ↦ ?_
          by_cases hu : u ∈ pseudoHyperbolicBall z r
          · exact mul_le_mul_of_nonneg_left (hden_ub u hu) zero_le
          · simp [g, hu]
      _ = ENNReal.ofReal ((9 / 4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1))) *
            ∫⁻ u, g u ∂(unitBallVolume n) := by
          rw [lintegral_mul_const _ hg_meas, mul_comm]
      _ = ENNReal.ofReal ((9 / 4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1))) *
            ENNReal.ofReal (∫ u in pseudoHyperbolicBall z r, ‖h u‖ ^ p ∂(unitBallVolume n)) := by
          rw [← hrhs_eq]
          congr 1
          exact lintegral_indicator (isOpen_pseudoHyperbolicBall hz r).measurableSet _
  have hr2n_pos : 0 < r ^ (2 * n) := pow_pos hr0 (2 * n)
  have hint_nonneg :
      0 ≤ ∫ u in pseudoHyperbolicBall z r, ‖h u‖ ^ p ∂(unitBallVolume n) :=
    setIntegral_nonneg (isOpen_pseudoHyperbolicBall hz r).measurableSet fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  rw [← ENNReal.ofReal_mul (by positivity)] at hmain_enn
  have hreal_le := ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hmain_enn
  rw [← le_div_iff₀' hr2n_pos] at hreal_le
  calc ‖h z‖ ^ p
      ≤ ((9 / 4 : ℝ) ^ (n + 1) * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) *
          ∫ u in pseudoHyperbolicBall z r, ‖h u‖ ^ p ∂(unitBallVolume n)) / r ^ (2 * n) :=
        hreal_le
    _ = (9 / 4 : ℝ) ^ (n + 1) * (r ^ (2 * n))⁻¹ * (1 - ‖z‖ ^ 2) ^ (-((n : ℝ) + 1)) *
          ∫ u in pseudoHyperbolicBall z r, ‖h u‖ ^ p ∂(unitBallVolume n) := by
        ring

end VolumeMeanValue

/-! ### 4. Zorn maximal separated lattice covering with uniform bounded overlap -/

section LatticeCovering

/-- **Maximal separated lattice covering of `B_n` with uniform bounded overlap**:
for `n ≥ 1` and `0 < r ≤ 1 / 5`, there exist a countable `r`-separated subset `A ⊆ ball 0 1` and
a uniform multiplicity bound `N : ℕ` such that `{pseudoHyperbolicBall a r}_{a ∈ A}` covers
`ball 0 1` while at every `z ∈ ball 0 1` at most `N` enlarged balls
`pseudoHyperbolicBall a (2 * r)` overlap. -/
theorem exists_maximal_separated_unitBall_covering {n : ℕ} [NeZero n]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 5) :
    ∃ (A : Set (EuclideanSpace ℂ (Fin n))) (N : ℕ),
      A ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 ∧
      A.Countable ∧
      A.Pairwise (fun a b ↦ r ≤ ‖ballAutomorphism a b‖) ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∃ a ∈ A, z ∈ pseudoHyperbolicBall a r) ∧
      ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∑' a : A, (pseudoHyperbolicBall a.val (2 * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ≤ N := by
  classical
  let S : Set (Set (EuclideanSpace ℂ (Fin n))) :=
    {T | T ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 ∧
      T.Pairwise (fun a b ↦ r ≤ ‖ballAutomorphism a b‖)}
  have hzorn : ∃ A, Maximal (· ∈ S) A := by
    refine zorn_subset S fun c hcS hchain ↦ ?_
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs ↦ (hcS hs).1
    · rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩ hab
      rcases hchain.total hs ht with hst | hts
      · exact (hcS ht).2 (hst ha) hb hab
      · exact (hcS hs).2 ha (hts hb) hab
  rcases hzorn with ⟨A, hA_max⟩
  have hA_sub : A ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := hA_max.prop.1
  have hA_sep : A.Pairwise (fun a b ↦ r ≤ ‖ballAutomorphism a b‖) := hA_max.prop.2
  have hA_cov : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∃ a ∈ A, z ∈ pseudoHyperbolicBall a r := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact ⟨z, hzA, self_mem_pseudoHyperbolicBall hz hr0⟩
    · have hnot : insert z A ∉ S := fun hmem ↦
        hzA (hA_max.mem_of_prop_insert hmem)
      rw [Set.mem_ofPred_eq, not_and] at hnot
      have hsub_ins : insert z A ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
        insert_subset hz hA_sub
      have hnp := hnot hsub_ins
      simp only [Set.Pairwise, mem_insert_iff, not_forall, not_le] at hnp
      rcases hnp with ⟨x, hx, y, hy, hxy, hlt⟩
      rcases hx with rfl | hxA
      · rcases hy with rfl | hyA
        · exact (hxy rfl).elim
        · exact ⟨y, hyA, ⟨hz, by rwa [norm_ballAutomorphism_comm (hA_sub hyA) hz]⟩⟩
      · rcases hy with rfl | hyA
        · exact ⟨x, hxA, ⟨hz, hlt⟩⟩
        · exact (not_le_of_gt hlt (hA_sep hxA hyA hxy)).elim
  have hdisj : A.PairwiseDisjoint (fun a ↦ pseudoHyperbolicBall a (r / 2)) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_iff]
    intro w ⟨hwa, hwb⟩
    have htri := norm_ballAutomorphism_le_add (hA_sub ha) hwa.1 (hA_sub hb)
    rw [← norm_ballAutomorphism_comm (hA_sub hb) hwa.1] at htri
    have hsep := hA_sep ha hb hab
    linarith [hwa.2, hwb.2]
  have hA_count : A.Countable :=
    hdisj.countable_of_isOpen (fun a ha ↦ isOpen_pseudoHyperbolicBall (hA_sub ha) (r / 2))
      fun a ha ↦ ⟨a, self_mem_pseudoHyperbolicBall (hA_sub ha) (half_pos hr0)⟩
  let N : ℕ := Nat.ceil ((27 : ℝ) ^ (n + 1) * (r ^ (2 * n))⁻¹)
  refine ⟨A, N, hA_sub, hA_count, hA_sep, hA_cov, fun z hz ↦ ?_⟩
  have hfin_card : ∀ F : Finset A,
      (F.filter (fun a : A ↦ z ∈ pseudoHyperbolicBall a.val (2 * r))).card ≤ N := by
    intro F
    let Fz : Finset A := F.filter (fun a : A ↦ z ∈ pseudoHyperbolicBall a.val (2 * r))
    have hsub_ball :
        ∀ a ∈ Fz, pseudoHyperbolicBall a.val (r / 2) ⊆ pseudoHyperbolicBall z (1 / 2) := by
      intro a ha w hw
      have ha_mem : z ∈ pseudoHyperbolicBall a.val (2 * r) := (Finset.mem_filter.mp ha).2
      have htri := norm_ballAutomorphism_le_add hz (hA_sub a.property) hw.1
      rw [norm_ballAutomorphism_comm hz (hA_sub a.property)] at htri
      refine ⟨hw.1, ?_⟩
      linarith [ha_mem.2, hw.2]
    have hFz_disj : (Fz : Set A).PairwiseDisjoint (fun a ↦ pseudoHyperbolicBall a.val (r / 2)) :=
      fun a _ b _ hab ↦ hdisj a.property b.property (Subtype.coe_ne_coe.mpr hab)
    have hsum_le :
        (∑ a ∈ Fz, (unitBallVolume n) (pseudoHyperbolicBall a.val (r / 2))) ≤
          (unitBallVolume n) (pseudoHyperbolicBall z (1 / 2)) := by
      rw [← measure_biUnion_finset hFz_disj
        (fun a _ ↦ (isOpen_pseudoHyperbolicBall (hA_sub a.property) (r / 2)).measurableSet)]
      exact measure_mono (iUnion₂_subset hsub_ball)
    have hsum_real :
        (∑ a ∈ Fz, (unitBallVolume n).real (pseudoHyperbolicBall a.val (r / 2))) ≤
          (unitBallVolume n).real (pseudoHyperbolicBall z (1 / 2)) := by
      simp only [Measure.real_def]
      rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hsum_le
    have hr_half1 : r / 2 ≤ 1 / 2 := by linarith
    have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hlow_each : ∀ a ∈ Fz,
        (4 / 27 : ℝ) ^ (n + 1) * (r / 2) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) ≤
          (unitBallVolume n).real (pseudoHyperbolicBall a.val (r / 2)) := by
      intro a ha
      have ha_mem : z ∈ pseudoHyperbolicBall a.val (2 * r) := (Finset.mem_filter.mp ha).2
      have ha_in_z : a.val ∈ pseudoHyperbolicBall z (1 / 2) := by
        refine ⟨hA_sub a.property, ?_⟩
        rw [norm_ballAutomorphism_comm hz (hA_sub a.property)]
        linarith [ha_mem.2]
      have hcomp := (one_sub_norm_sq_comparable_on_pseudoHyperbolicBall hz le_rfl ha_in_z).1
      have hvol_a := (unitBallVolume_pseudoHyperbolicBall_bounds (hA_sub a.property)
        (half_pos hr0) hr_half1).1
      have hpow_comp : ((1 / 3 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (n + 1) ≤ (1 - ‖a.val‖ ^ 2) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) hcomp (n + 1)
      have heq_const : (4 / 27 : ℝ) ^ (n + 1) * (r / 2) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) =
          (4 / 9 : ℝ) ^ (n + 1) * (r / 2) ^ (2 * n) *
            ((1 / 3 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (n + 1) := by
        rw [mul_pow, show (4 / 27 : ℝ) = (4 / 9) * (1 / 3) by norm_num, mul_pow]
        ring
      rw [heq_const]
      exact (mul_le_mul_of_nonneg_left hpow_comp (by positivity)).trans hvol_a
    have hvol_z := (unitBallVolume_pseudoHyperbolicBall_bounds hz (by norm_num) le_rfl).2
    have hcard_bound :
        (Fz.card : ℝ) * ((4 / 27 : ℝ) ^ (n + 1) * (r / 2) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1)) ≤
          (4 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by
      calc (Fz.card : ℝ) *
            ((4 / 27 : ℝ) ^ (n + 1) * (r / 2) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1))
          = ∑ _a ∈ Fz, (4 / 27 : ℝ) ^ (n + 1) * (r / 2) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Fz, (unitBallVolume n).real (pseudoHyperbolicBall a.val (r / 2)) :=
            Finset.sum_le_sum hlow_each
        _ ≤ (unitBallVolume n).real (pseudoHyperbolicBall z (1 / 2)) := hsum_real
        _ ≤ (4 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) := hvol_z
    have hden_pos :
        0 < (4 / 27 : ℝ) ^ (n + 1) * (r / 2) ^ (2 * n) * (1 - ‖z‖ ^ 2) ^ (n + 1) := by
      positivity
    have hcard_le_real : (Fz.card : ℝ) ≤ (27 : ℝ) ^ (n + 1) * (r ^ (2 * n))⁻¹ := by
      rw [← le_div_iff₀ hden_pos] at hcard_bound
      refine hcard_bound.trans_eq ?_
      have hr2n : (r / 2) ^ (2 * n) = r ^ (2 * n) * (1 / 2 : ℝ) ^ (2 * n) := by
        rw [div_eq_mul_inv, mul_pow, one_div]
      have h4_eq : (4 / 27 : ℝ) ^ (n + 1) = (4 : ℝ) ^ (n + 1) * ((27 : ℝ) ^ (n + 1))⁻¹ := by
        rw [div_eq_mul_inv, mul_pow, inv_pow]
      rw [hr2n, h4_eq]
      field_simp [hz_pos.ne', (pow_pos hr0 (2 * n)).ne']
    have hle_N : (Fz.card : ℝ) ≤ (N : ℝ) :=
      hcard_le_real.trans (Nat.le_ceil ((27 : ℝ) ^ (n + 1) * (r ^ (2 * n))⁻¹))
    exact Nat.cast_le.mp hle_N
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hsum_eq :
      (∑ a ∈ F, (pseudoHyperbolicBall a.val (2 * r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) =
        ((F.filter (fun a : A ↦ z ∈ pseudoHyperbolicBall a.val (2 * r))).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hmem : z ∈ pseudoHyperbolicBall a.val (2 * r) <;> simp [hmem]
  rw [hsum_eq]
  exact Nat.cast_le.mpr (hfin_card F)

end LatticeCovering

/-! ### 5. Zhu's weighted Bergman `L^p → L^1` embedding (`0 < p ≤ 1`) -/

section ZhuEmbedding

private lemma rpow_tsum_le_tsum_rpow {ι : Type*} {f : ι → ℝ≥0∞} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' i, f i) ^ p ≤ ∑' i, (f i) ^ p := by
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)
  have hle : ∑' i, f i ≤ (∑' i, (f i) ^ p) ^ (1 / p) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hs : (∑ i ∈ s, f i) ^ p ≤ ∑' i, (f i) ^ p :=
      (hfin s).trans (sum_le_tsum s)
    have hpow := ENNReal.rpow_le_rpow hs (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hpow
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

private lemma rpow_sub_norm_sq_le_on_pseudoHyperbolicBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {z w : E} (hz : z ∈ Metric.ball (0 : E) 1) {r : ℝ} (hr : r ≤ 1 / 2)
    (hw : w ∈ pseudoHyperbolicBall z r) (α : ℝ) :
    (1 - ‖w‖ ^ 2) ^ α ≤ (3 : ℝ) ^ |α| * (1 - ‖z‖ ^ 2) ^ α ∧
      (1 - ‖z‖ ^ 2) ^ α ≤ (3 : ℝ) ^ |α| * (1 - ‖w‖ ^ 2) ^ α := by
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw.1]
  have hcomp := one_sub_norm_sq_comparable_on_pseudoHyperbolicBall hz hr hw
  by_cases hα : 0 ≤ α
  · rw [abs_of_nonneg hα]
    have h1 : (1 - ‖w‖ ^ 2) ^ α ≤ (3 * (1 - ‖z‖ ^ 2)) ^ α :=
      Real.rpow_le_rpow h1w_pos.le hcomp.2 hα
    have h2 : ((1 / 3 : ℝ) * (1 - ‖z‖ ^ 2)) ^ α ≤ (1 - ‖w‖ ^ 2) ^ α :=
      Real.rpow_le_rpow (by positivity) hcomp.1 hα
    rw [Real.mul_rpow (by norm_num) h1z_pos.le] at h1 h2
    have h3inv : (1 / 3 : ℝ) ^ α = ((3 : ℝ) ^ α)⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num)]
    rw [h3inv] at h2
    refine ⟨h1, ?_⟩
    rw [← div_le_iff₀' (Real.rpow_pos_of_pos (by norm_num) α), div_eq_inv_mul]
    exact h2
  · have hα_lt : α < 0 := lt_of_not_ge hα
    rw [abs_of_neg hα_lt]
    have h1 : (1 - ‖w‖ ^ 2) ^ α ≤ ((1 / 3 : ℝ) * (1 - ‖z‖ ^ 2)) ^ α :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hcomp.1 hα_lt.le
    have h2 : (3 * (1 - ‖z‖ ^ 2)) ^ α ≤ (1 - ‖w‖ ^ 2) ^ α :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hcomp.2 hα_lt.le
    rw [Real.mul_rpow (by norm_num) h1z_pos.le] at h1 h2
    have h3neg : (1 / 3 : ℝ) ^ α = (3 : ℝ) ^ (-α) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    have h3pos : (3 : ℝ) ^ α = ((3 : ℝ) ^ (-α))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num), neg_neg]
    rw [h3neg] at h1
    rw [h3pos] at h2
    refine ⟨h1, ?_⟩
    rw [← div_le_iff₀' (Real.rpow_pos_of_pos (by norm_num) (-α)), div_eq_inv_mul]
    exact h2

/-- **Zhu's weighted Bergman `L^p → L^1` embedding theorem (`0 < p ≤ 1`)**:
if `n ≥ 1`, `0 < p ≤ 1`, and `α' := (α + n + 1) * p - (n + 1) > -1`, then there exists `C > 0`
(depending only on `n, p, α`) such that every holomorphic function `h` on `B_n` belonging to the
weighted Bergman space `A^p_{α'}` is integrable with respect to `dv_α` and satisfies
`(∫ u, ‖h u‖ ∂dv_α(u)) ^ p ≤ C * ∫ u, ‖h u‖ ^ p ∂dv_{α'}(u)`. -/
theorem integrable_and_integral_weightedBallVolume_rpow_le_of_le_one {n : ℕ} [NeZero n]
    {p α : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hα : -1 < (α + (n : ℝ) + 1) * p - ((n : ℝ) + 1)) :
    ∃ C > 0, ∀ {h : EuclideanSpace ℂ (Fin n) → ℂ},
      DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) →
      Integrable (fun u ↦ ‖h u‖ ^ p)
        (weightedBallVolume n ((α + (n : ℝ) + 1) * p - ((n : ℝ) + 1))) →
      Integrable h (weightedBallVolume n α) ∧
        (∫ u, ‖h u‖ ∂(weightedBallVolume n α)) ^ p ≤
          C * ∫ u, ‖h u‖ ^ p ∂(weightedBallVolume n ((α + (n : ℝ) + 1) * p - ((n : ℝ) + 1))) := by
  classical
  let α' : ℝ := (α + (n : ℝ) + 1) * p - ((n : ℝ) + 1)
  have hα'_gt : -1 < α' := hα
  have hα_gt : -1 < α := by
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
    have hmul_gt : (n : ℝ) < (α + (n : ℝ) + 1) * p := by linarith
    have hsum_pos : 0 < α + (n : ℝ) + 1 := by
      by_contra hle
      have hnonpos : (α + (n : ℝ) + 1) * p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hp0.le
      linarith
    have hle_sum : (α + (n : ℝ) + 1) * p ≤ α + (n : ℝ) + 1 :=
      mul_le_of_le_one_right hsum_pos.le hp1
    linarith
  have hc_pos : 0 < weightedBallNormConst n α := weightedBallNormConst_pos n hα_gt
  have hc'_pos : 0 < weightedBallNormConst n α' := weightedBallNormConst_pos n hα'_gt
  obtain ⟨Cmv, hCmv_pos, hmv⟩ :=
    norm_rpow_le_integral_pseudoHyperbolicBall (n := n) (p := p) (r := (1 / 6 : ℝ))
      hp0 (by norm_num) (by norm_num)
  obtain ⟨A, N, hA_sub, hA_count, _, hA_cov, hA_mult⟩ :=
    exists_maximal_separated_unitBall_covering (n := n) (r := (1 / 6 : ℝ))
      (by norm_num) (by norm_num)
  have _ : Countable A := hA_count.to_subtype
  let C1 : ℝ := (Cmv * (3 : ℝ) ^ (n + 1)) ^ (1 / p)
  let C2 : ℝ := weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
    ((4 : ℝ) ^ (n + 1) * (1 / 6 : ℝ) ^ (2 * n))
  let C3 : ℝ := C2 ^ p * ((3 : ℝ) ^ |α'| * (weightedBallNormConst n α')⁻¹)
  let C : ℝ := C3 * ((N : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {h} hh hint' ↦ ?_⟩
  let μα := weightedBallVolume n α
  let μα' := weightedBallVolume n α'
  have h_aesm_v : AEStronglyMeasurable h (unitBallVolume n) := by
    have hmeas : Measurable ((Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator h) :=
      measurable_indicator_of_continuousOn measurableSet_ball hh.continuousOn
    refine hmeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
    simp [hu]
  have h_aesm_α : AEStronglyMeasurable h μα := by
    refine h_aesm_v.mono_ac ?_
    dsimp only [μα]
    rw [weightedBallVolume_def]
    exact withDensity_absolutelyContinuous _ _
  let G : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator
      (fun w ↦ ENNReal.ofReal (weightedBallNormConst n α * (1 - ‖w‖ ^ 2) ^ α * ‖h w‖))
  let H : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ :=
    (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator
      (fun u ↦ ENNReal.ofReal (weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖h u‖ ^ p))
  have hG_meas : Measurable G := by
    refine measurable_indicator_of_continuousOn measurableSet_ball ?_
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).mul hh.continuousOn.norm
    refine ContinuousOn.rpow_const
      (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)) fun w hw ↦ Or.inl ?_
    nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
  have hH_meas : Measurable H := by
    refine measurable_indicator_of_continuousOn measurableSet_ball ?_
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).mul
      (hh.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    refine ContinuousOn.rpow_const
      (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)) fun u hu ↦ Or.inl ?_
    nlinarith [norm_nonneg u, mem_ball_zero_iff.mp hu]
  have hG_eq_lhs : ∫⁻ w, ENNReal.ofReal ‖h w‖ ∂μα = ∫⁻ w, G w ∂(unitBallVolume n) := by
    rw [lintegral_weightedBallVolume_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_ball_unitBallVolume n] with w hw
    have h1w : 0 ≤ weightedBallNormConst n α * (1 - ‖w‖ ^ 2) ^ α :=
      mul_nonneg hc_pos.le
        (Real.rpow_nonneg (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _)
    dsimp only [G]
    rw [indicator_of_mem hw, ENNReal.ofReal_mul h1w]
  have hH_eq_rhs :
      ∫⁻ u, H u ∂(unitBallVolume n) =
        ENNReal.ofReal (∫ u, ‖h u‖ ^ p ∂μα') := by
    rw [ofReal_integral_eq_lintegral_ofReal hint'
      (ae_of_all _ fun u ↦ Real.rpow_nonneg (norm_nonneg _) _), lintegral_weightedBallVolume_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
    have h1u : 0 ≤ weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' :=
      mul_nonneg hc'_pos.le
        (Real.rpow_nonneg (by nlinarith [norm_nonneg u, mem_ball_zero_iff.mp hu]) _)
    dsimp only [H]
    rw [indicator_of_mem hu, ENNReal.ofReal_mul h1u]
  have hcover_le :
      ∫⁻ w, G w ∂(unitBallVolume n) ≤
        ∑' a : A, ∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n) := by
    have hpt : ∀ᵐ w ∂(unitBallVolume n),
        G w ≤ ∑' a : A, (pseudoHyperbolicBall a.val (1 / 6)).indicator G w := by
      filter_upwards [ae_mem_ball_unitBallVolume n] with w hw
      obtain ⟨a₀, ha₀, hw₀⟩ := hA_cov w hw
      have h_eq : G w = (pseudoHyperbolicBall a₀ (1 / 6)).indicator G w :=
        (indicator_of_mem hw₀ G).symm
      rw [h_eq]
      exact le_tsum (fun a : A ↦ (pseudoHyperbolicBall a.val (1 / 6)).indicator G w) ⟨a₀, ha₀⟩
    calc ∫⁻ w, G w ∂(unitBallVolume n)
        ≤ ∫⁻ w, ∑' a : A, (pseudoHyperbolicBall a.val (1 / 6)).indicator G w ∂(unitBallVolume n) :=
          lintegral_mono_ae hpt
      _ = ∑' a : A, ∫⁻ w, (pseudoHyperbolicBall a.val (1 / 6)).indicator G w ∂(unitBallVolume n) :=
          lintegral_tsum fun a ↦
            (hG_meas.indicator
              (isOpen_pseudoHyperbolicBall (hA_sub a.property) (1 / 6)).measurableSet).aemeasurable
      _ = ∑' a : A, ∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n) := by
          refine tsum_congr fun a ↦ ?_
          exact lintegral_indicator
            (isOpen_pseudoHyperbolicBall (hA_sub a.property) (1 / 6)).measurableSet G
  have hterm_le : ∀ a : A,
      (∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n)) ^ p ≤
        ENNReal.ofReal C3 *
          ∫⁻ u in pseudoHyperbolicBall a.val (1 / 3), H u ∂(unitBallVolume n) := by
    intro a
    have ha : a.val ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := hA_sub a.property
    have h1a_pos : 0 < 1 - ‖a.val‖ ^ 2 := by nlinarith [norm_nonneg a.val, mem_ball_zero_iff.mp ha]
    let Ia : ℝ := ∫ u in pseudoHyperbolicBall a.val (1 / 3), ‖h u‖ ^ p ∂(unitBallVolume n)
    have hIa_nonneg : 0 ≤ Ia :=
      setIntegral_nonneg (isOpen_pseudoHyperbolicBall ha (1 / 3)).measurableSet fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    have hIa_int : IntegrableOn (fun u ↦ ‖h u‖ ^ p) (pseudoHyperbolicBall a.val (1 / 3))
        (unitBallVolume n) :=
      integrableOn_norm_rpow_pseudoHyperbolicBall hh ha (by norm_num) hp0
    have hpt_G : ∀ w ∈ pseudoHyperbolicBall a.val (1 / 6),
        G w ≤ ENNReal.ofReal (weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
          (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * Ia ^ (1 / p)) := by
      intro w hw
      have h1w_wt : (1 - ‖w‖ ^ 2) ^ α ≤ (3 : ℝ) ^ |α| * (1 - ‖a.val‖ ^ 2) ^ α :=
        (rpow_sub_norm_sq_le_on_pseudoHyperbolicBall ha (by norm_num) hw α).1
      have hsub_w : pseudoHyperbolicBall w (1 / 6) ⊆ pseudoHyperbolicBall a.val (1 / 3) := by
        intro u hu
        have htri := norm_ballAutomorphism_le_add ha hw.1 hu.1
        refine ⟨hu.1, ?_⟩
        linarith [hw.2, hu.2]
      have hint_sub :
          ∫ u in pseudoHyperbolicBall w (1 / 6), ‖h u‖ ^ p ∂(unitBallVolume n) ≤ Ia :=
        setIntegral_mono_set hIa_int
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall hsub_w)
      have h1w_neg : (1 - ‖w‖ ^ 2) ^ (-((n : ℝ) + 1)) ≤
          (3 : ℝ) ^ (n + 1) * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1)) := by
        have hle := (rpow_sub_norm_sq_le_on_pseudoHyperbolicBall ha (by norm_num) hw
          (-((n : ℝ) + 1))).1
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hneg : -((n : ℝ) + 1) < 0 := by linarith
        have h3 : (3 : ℝ) ^ ((n : ℝ) + 1) = (3 : ℝ) ^ (n + 1) := by
          rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
        rw [abs_of_neg hneg, neg_neg, h3] at hle
        exact hle
      have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw.1]
      have h1w_rpow_nonneg : 0 ≤ (1 - ‖w‖ ^ 2) ^ (-((n : ℝ) + 1)) :=
        Real.rpow_nonneg h1w_pos.le _
      have hmv_w := hmv hh w hw.1
      have hhw_p : ‖h w‖ ^ p ≤
          Cmv * (3 : ℝ) ^ (n + 1) * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1)) * Ia := by
        have h1 : Cmv * (1 - ‖w‖ ^ 2) ^ (-((n : ℝ) + 1)) *
              ∫ u in pseudoHyperbolicBall w (1 / 6), ‖h u‖ ^ p ∂(unitBallVolume n) ≤
            Cmv * (1 - ‖w‖ ^ 2) ^ (-((n : ℝ) + 1)) * Ia :=
          mul_le_mul_of_nonneg_left hint_sub (mul_nonneg hCmv_pos.le h1w_rpow_nonneg)
        have h2 : Cmv * (1 - ‖w‖ ^ 2) ^ (-((n : ℝ) + 1)) * Ia ≤
            Cmv * ((3 : ℝ) ^ (n + 1) * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1))) * Ia :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1w_neg hCmv_pos.le) hIa_nonneg
        nlinarith [hmv_w, h1, h2]
      have hhw_le : ‖h w‖ ≤ C1 * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1) / p) * Ia ^ (1 / p) := by
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hhw_p
          (by positivity : (0 : ℝ) ≤ 1 / p)
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
        refine hrpow.trans_eq ?_
        have hc3_nonneg : 0 ≤ Cmv * (3 : ℝ) ^ (n + 1) := by positivity
        have hpow_nonneg : 0 ≤ (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1)) := Real.rpow_nonneg h1a_pos.le _
        rw [mul_assoc (Cmv * (3 : ℝ) ^ (n + 1)),
          Real.mul_rpow hc3_nonneg (mul_nonneg hpow_nonneg hIa_nonneg),
          Real.mul_rpow hpow_nonneg hIa_nonneg,
          ← Real.rpow_mul h1a_pos.le,
          show (-((n : ℝ) + 1)) * (1 / p) = -((n : ℝ) + 1) / p by ring,
          ← mul_assoc]
      have hG_real :
          weightedBallNormConst n α * (1 - ‖w‖ ^ 2) ^ α * ‖h w‖ ≤
            weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
              (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * Ia ^ (1 / p) := by
        have hmul1 : weightedBallNormConst n α * (1 - ‖w‖ ^ 2) ^ α * ‖h w‖ ≤
            weightedBallNormConst n α * ((3 : ℝ) ^ |α| * (1 - ‖a.val‖ ^ 2) ^ α) *
              (C1 * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1) / p) * Ia ^ (1 / p)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left h1w_wt hc_pos.le)
            hhw_le (norm_nonneg _) (by positivity)
        refine hmul1.trans_eq ?_
        have hexp : (1 - ‖a.val‖ ^ 2) ^ α * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1) / p) =
            (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) := by
          rw [← Real.rpow_add h1a_pos]
          congr 1
          ring
        calc weightedBallNormConst n α * ((3 : ℝ) ^ |α| * (1 - ‖a.val‖ ^ 2) ^ α) *
              (C1 * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1) / p) * Ia ^ (1 / p))
            = weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
                ((1 - ‖a.val‖ ^ 2) ^ α * (1 - ‖a.val‖ ^ 2) ^ (-((n : ℝ) + 1) / p)) *
                Ia ^ (1 / p) := by
              ring
          _ = weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
                (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * Ia ^ (1 / p) := by
              rw [hexp]
      dsimp only [G]
      rw [indicator_of_mem hw.1]
      exact ENNReal.ofReal_le_ofReal hG_real
    have hvol_a := (unitBallVolume_pseudoHyperbolicBall_bounds ha
      (r := (1 / 6 : ℝ)) (by norm_num) (by norm_num)).2
    have hlint_a :
        ∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n) ≤
          ENNReal.ofReal (C2 * (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p + ((n : ℝ) + 1)) *
            Ia ^ (1 / p)) := by
      have h1 :
          ∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n) ≤
            ENNReal.ofReal (weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
              (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * Ia ^ (1 / p)) *
              (unitBallVolume n) (pseudoHyperbolicBall a.val (1 / 6)) := by
        calc ∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n)
            ≤ ∫⁻ _w in pseudoHyperbolicBall a.val (1 / 6),
                ENNReal.ofReal (weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
                  (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * Ia ^ (1 / p))
                ∂(unitBallVolume n) :=
              setLIntegral_mono_ae' (isOpen_pseudoHyperbolicBall ha (1 / 6)).measurableSet
                (ae_of_all _ hpt_G)
          _ = ENNReal.ofReal (weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
                (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * Ia ^ (1 / p)) *
                (unitBallVolume n) (pseudoHyperbolicBall a.val (1 / 6)) := by
              rw [setLIntegral_const]
      have hvol_enn :
          (unitBallVolume n) (pseudoHyperbolicBall a.val (1 / 6)) ≤
            ENNReal.ofReal
              ((4 : ℝ) ^ (n + 1) * (1 / 6 : ℝ) ^ (2 * n) * (1 - ‖a.val‖ ^ 2) ^ (n + 1)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (unitBallVolume n) _)]
        exact ENNReal.ofReal_le_ofReal hvol_a
      refine h1.trans ((by gcongr : _ * _ ≤ _ * ENNReal.ofReal _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hexp : (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * (1 - ‖a.val‖ ^ 2) ^ (n + 1) =
          (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p + ((n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast (1 - ‖a.val‖ ^ 2) (n + 1), ← Real.rpow_add h1a_pos]
        push_cast
        rfl
      calc weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
            (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * Ia ^ (1 / p) *
            ((4 : ℝ) ^ (n + 1) * (1 / 6 : ℝ) ^ (2 * n) * (1 - ‖a.val‖ ^ 2) ^ (n + 1))
          = weightedBallNormConst n α * (3 : ℝ) ^ |α| * C1 *
              ((4 : ℝ) ^ (n + 1) * (1 / 6 : ℝ) ^ (2 * n)) *
              ((1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p) * (1 - ‖a.val‖ ^ 2) ^ (n + 1)) *
              Ia ^ (1 / p) := by ring
        _ = C2 * (1 - ‖a.val‖ ^ 2) ^ (α - ((n : ℝ) + 1) / p + ((n : ℝ) + 1)) * Ia ^ (1 / p) := by
            rw [hexp]
    have hpow_a :
        (∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n)) ^ p ≤
          ENNReal.ofReal (C2 ^ p * (1 - ‖a.val‖ ^ 2) ^ α' * Ia) := by
      have h1 := ENNReal.rpow_le_rpow hlint_a hp0.le
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hIa_nonneg _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg h1a_pos.le _),
        ← Real.rpow_mul h1a_pos.le, ← Real.rpow_mul hIa_nonneg,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
      congr 2
      have hα'_eq : (α - ((n : ℝ) + 1) / p + ((n : ℝ) + 1)) * p = α' := by
        simp only [α']
        field_simp [hp0.ne']
        ring
      rw [hα'_eq]
    have hint_H :
        ∫⁻ u in pseudoHyperbolicBall a.val (1 / 3), H u ∂(unitBallVolume n) =
          ENNReal.ofReal (∫ u in pseudoHyperbolicBall a.val (1 / 3),
            weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖h u‖ ^ p ∂(unitBallVolume n)) := by
      have hInt_wt := integrableOn_weighted_norm_rpow_pseudoHyperbolicBall hh ha
        (r := (1 / 3 : ℝ)) (α := α') (by norm_num) hp0.le
      rw [ofReal_integral_eq_lintegral_ofReal hInt_wt (ae_restrict_of_forall_mem
        (isOpen_pseudoHyperbolicBall ha (1 / 3)).measurableSet fun u hu ↦ by
          have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, mem_ball_zero_iff.mp hu.1]
          exact mul_nonneg (mul_nonneg hc'_pos.le (Real.rpow_nonneg h1u _))
            (Real.rpow_nonneg (norm_nonneg _) _))]
      refine setLIntegral_congr_fun (isOpen_pseudoHyperbolicBall ha (1 / 3)).measurableSet
        fun u hu ↦ ?_
      simp [H, hu.1]
    have hIa_le :
        (1 - ‖a.val‖ ^ 2) ^ α' * Ia ≤
          ((3 : ℝ) ^ |α'| * (weightedBallNormConst n α')⁻¹) *
            ∫ u in pseudoHyperbolicBall a.val (1 / 3),
              weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖h u‖ ^ p
              ∂(unitBallVolume n) := by
      have hInt_wt := integrableOn_weighted_norm_rpow_pseudoHyperbolicBall hh ha
        (r := (1 / 3 : ℝ)) (α := α') (by norm_num) hp0.le
      have h1a_Ia : (1 - ‖a.val‖ ^ 2) ^ α' * Ia =
          ∫ u in pseudoHyperbolicBall a.val (1 / 3),
            (1 - ‖a.val‖ ^ 2) ^ α' * ‖h u‖ ^ p ∂(unitBallVolume n) :=
        (integral_const_mul _ _).symm
      have hmono :
          ∫ u in pseudoHyperbolicBall a.val (1 / 3),
              (1 - ‖a.val‖ ^ 2) ^ α' * ‖h u‖ ^ p ∂(unitBallVolume n) ≤
            ∫ u in pseudoHyperbolicBall a.val (1 / 3),
              ((3 : ℝ) ^ |α'| * (weightedBallNormConst n α')⁻¹) *
                (weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖h u‖ ^ p)
              ∂(unitBallVolume n) := by
        refine setIntegral_mono_on (hIa_int.const_mul _) (hInt_wt.const_mul _)
          (isOpen_pseudoHyperbolicBall ha (1 / 3)).measurableSet fun u hu ↦ ?_
        have hcomp := (rpow_sub_norm_sq_le_on_pseudoHyperbolicBall ha (by norm_num) hu α').2
        have heq_rhs :
            ((3 : ℝ) ^ |α'| * (weightedBallNormConst n α')⁻¹) *
                (weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖h u‖ ^ p) =
              ((3 : ℝ) ^ |α'| * (1 - ‖u‖ ^ 2) ^ α') * ‖h u‖ ^ p := by
          field_simp [hc'_pos.ne']
        rw [heq_rhs]
        exact mul_le_mul_of_nonneg_right hcomp (Real.rpow_nonneg (norm_nonneg _) _)
      rw [h1a_Ia]
      exact hmono.trans_eq (integral_const_mul _ _)
    refine hpow_a.trans ?_
    rw [hint_H, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C2 ^ p * (1 - ‖a.val‖ ^ 2) ^ α' * Ia
        = C2 ^ p * ((1 - ‖a.val‖ ^ 2) ^ α' * Ia) := by ring
      _ ≤ C2 ^ p * (((3 : ℝ) ^ |α'| * (weightedBallNormConst n α')⁻¹) *
            ∫ u in pseudoHyperbolicBall a.val (1 / 3),
              weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖h u‖ ^ p
              ∂(unitBallVolume n)) :=
          mul_le_mul_of_nonneg_left hIa_le (by positivity)
      _ = C3 * ∫ u in pseudoHyperbolicBall a.val (1 / 3),
            weightedBallNormConst n α' * (1 - ‖u‖ ^ 2) ^ α' * ‖h u‖ ^ p
            ∂(unitBallVolume n) := by
          simp only [C3]; ring
  have hmain_enn :
      (∫⁻ w, ENNReal.ofReal ‖h w‖ ∂μα) ^ p ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ u, ‖h u‖ ^ p ∂μα') := by
    calc (∫⁻ w, ENNReal.ofReal ‖h w‖ ∂μα) ^ p
        = (∫⁻ w, G w ∂(unitBallVolume n)) ^ p := by rw [hG_eq_lhs]
      _ ≤ (∑' a : A, ∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n)) ^ p :=
          ENNReal.rpow_le_rpow hcover_le hp0.le
      _ ≤ ∑' a : A, (∫⁻ w in pseudoHyperbolicBall a.val (1 / 6), G w ∂(unitBallVolume n)) ^ p :=
          rpow_tsum_le_tsum_rpow hp0 hp1
      _ ≤ ∑' a : A, ENNReal.ofReal C3 *
            ∫⁻ u in pseudoHyperbolicBall a.val (1 / 3), H u ∂(unitBallVolume n) :=
          tsum_le_tsum hterm_le
      _ = ENNReal.ofReal C3 *
            ∑' a : A, ∫⁻ u in pseudoHyperbolicBall a.val (1 / 3), H u ∂(unitBallVolume n) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C3 * ∫⁻ u,
            (∑' a : A, (pseudoHyperbolicBall a.val (1 / 3)).indicator H u) ∂(unitBallVolume n) := by
          congr 1
          have h_ind_eq : ∀ a : A,
              ∫⁻ u in pseudoHyperbolicBall a.val (1 / 3), H u ∂(unitBallVolume n) =
                ∫⁻ u, (pseudoHyperbolicBall a.val (1 / 3)).indicator H u ∂(unitBallVolume n) :=
            fun a ↦ (lintegral_indicator
              (isOpen_pseudoHyperbolicBall (hA_sub a.property) (1 / 3)).measurableSet H).symm
          simp_rw [h_ind_eq]
          rw [lintegral_tsum]
          intro a
          exact (hH_meas.indicator
            (isOpen_pseudoHyperbolicBall (hA_sub a.property) (1 / 3)).measurableSet).aemeasurable
      _ ≤ ENNReal.ofReal C3 * ((N : ℝ≥0∞) * ∫⁻ u, H u ∂(unitBallVolume n)) := by
          gcongr
          rw [← lintegral_const_mul _ hH_meas]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
          have hpt :
              (∑' a : A, (pseudoHyperbolicBall a.val (1 / 3)).indicator H u) =
                (∑' a : A, (pseudoHyperbolicBall a.val (1 / 3)).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) *
                  H u := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun a ↦ ?_
            by_cases hmem : u ∈ pseudoHyperbolicBall a.val (1 / 3)
            · rw [indicator_of_mem hmem, indicator_of_mem hmem, one_mul]
            · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, zero_mul]
          rw [hpt]
          have h2r : (2 * (1 / 6 : ℝ)) = 1 / 3 := by norm_num
          have hmult := hA_mult u hu
          rw [h2r] at hmult
          gcongr
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (∫ u, ‖h u‖ ^ p ∂μα') := by
          rw [hH_eq_rhs, ← mul_assoc]
          gcongr
          have hN_eq : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
          rw [hN_eq, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by simp only [C]; nlinarith)
  have hfin_lhs : ∫⁻ w, ENNReal.ofReal ‖h w‖ ∂μα < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hpow_top : (∫⁻ w, ENNReal.ofReal ‖h w‖ ∂μα) ^ p = ⊤ := by
      rw [htop, ENNReal.top_rpow_of_pos hp0]
    have hrhs_lt : ENNReal.ofReal C * ENNReal.ofReal (∫ u, ‖h u‖ ^ p ∂μα') < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [hpow_top] at hmain_enn
    exact absurd (lt_of_le_of_lt hmain_enn hrhs_lt) (lt_irrefl ⊤)
  have hint_α : Integrable h μα := by
    refine ⟨h_aesm_α, ?_⟩
    simpa [hasFiniteIntegral_iff_eNorm, ofReal_norm] using hfin_lhs
  refine ⟨hint_α, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_α.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    at hmain_enn
  have hint_nonneg : 0 ≤ ∫ u, ‖h u‖ ∂μα := integral_nonneg fun _ ↦ norm_nonneg _
  have hint'_nonneg : 0 ≤ ∫ u, ‖h u‖ ^ p ∂μα' :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h_lhs_rpow : (ENNReal.ofReal (∫ u, ‖h u‖ ∂μα)) ^ p =
      ENNReal.ofReal ((∫ u, ‖h u‖ ∂μα) ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg hint_nonneg hp0.le
  change (ENNReal.ofReal (∫ u, ‖h u‖ ∂μα)) ^ p ≤ _ at hmain_enn
  rw [h_lhs_rpow, ← ENNReal.ofReal_mul hC_pos.le] at hmain_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le hint'_nonneg)).mp hmain_enn

/-- **Dual-exponent form of Zhu's weighted Bergman `L^p → L^1` embedding (`0 < p ≤ 1`)**:
for any `α' > -1`, setting `α := (α' + n + 1) / p - (n + 1)` yields `A^p_{α'} ↪ A^1_α`. -/
theorem integrable_and_integral_weightedBallVolume_rpow_le_of_le_one' {n : ℕ} [NeZero n]
    {p α' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hα' : -1 < α') :
    ∃ C > 0, ∀ {h : EuclideanSpace ℂ (Fin n) → ℂ},
      DifferentiableOn ℂ h (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) →
      Integrable (fun u ↦ ‖h u‖ ^ p) (weightedBallVolume n α') →
      Integrable h (weightedBallVolume n ((α' + (n : ℝ) + 1) / p - ((n : ℝ) + 1))) ∧
        (∫ u, ‖h u‖
            ∂(weightedBallVolume n ((α' + (n : ℝ) + 1) / p - ((n : ℝ) + 1)))) ^ p ≤
          C * ∫ u, ‖h u‖ ^ p ∂(weightedBallVolume n α') := by
  have h_eq : (((α' + (n : ℝ) + 1) / p - ((n : ℝ) + 1)) + (n : ℝ) + 1) * p - ((n : ℝ) + 1) =
      α' := by
    field_simp [hp0.ne']
    ring
  simpa [h_eq] using
    integrable_and_integral_weightedBallVolume_rpow_le_of_le_one (n := n) hp0 hp1
      (α := (α' + (n : ℝ) + 1) / p - ((n : ℝ) + 1)) (by simpa [h_eq] using hα')

end ZhuEmbedding

end Complex
