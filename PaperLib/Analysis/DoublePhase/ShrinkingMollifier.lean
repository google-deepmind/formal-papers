/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convolution.Jensen
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Shrinking Mollifiers on Star-Shaped and Lipschitz Domains

Star-shaped sets with respect to an open ball, finite star-shaped smooth partitions of unity for
bounded Lipschitz domains, and the shrinking-convolution regularization operator $S_\delta$
preserving compact support inside a star-shaped domain.

## Main declarations

* `DoublePhase.IsStarShapedBall`: star-shapedness of a set $U$ with respect to an open ball
  $B(x_0, R)$, with `DoublePhase.IsStarShapedBall.shrink_add_closedBall_subset`.
* `DoublePhase.isStarShapedBall_inter_normalCylinder_of_isLipschitzChartWith` and
  `DoublePhase.exists_starShaped_partitionOfUnity_of_isLipschitzDomainWith`: star-shaped chart
  intersections and finite star-shaped smooth partitions of unity on bounded Lipschitz domains.
* `DoublePhase.stdMollifier` and `DoublePhase.mollifierScale`: standard smooth radial probability
  kernel $\rho$ supported in $\overline{B}(0, 3/4)$ and its $L^1$-normalized rescaling
  $\rho_\delta(x) = \delta^{-n}\rho(x/\delta)$.
* `DoublePhase.shrinkParam`, `DoublePhase.shrinkMap`, `DoublePhase.shrinkingMollify`, and
  `DoublePhase.shrinkingMollifyTestFunc`: shrinking mollifier $S_\delta$ and test-function lift.
* `DoublePhase.norm_shrinkingMollify_le_of_ae_le`: $L^\infty$ contraction property of $S_\delta$.
* `DoublePhase.gradient_shrinkingMollify_w1p0`: gradient commutation
  $\nabla(S_\delta u) = \kappa_\delta^{-1} S_\delta(\nabla u)$ for $u \in W_0^{1,p}(U)$.
* `DoublePhase.tendsto_shrinkingMollify_L1` and `DoublePhase.tendstoInMeasure_shrinkingMollify`:
  $L^1(U)$ and in-measure convergence $S_\delta v \to v$ as $\delta \to 0^+$.
* `DoublePhase.norm_gradient_shrinkingMollify_le_of_bdd` and
  `DoublePhase.norm_gradient_shrinkingMollify_le_of_holder`: $L^\infty$ gradient bounds.
* `DoublePhase.holder_indicator_of_frontier_eq_zero` and
  `DoublePhase.continuousOn_closure_eq_zero_frontier_of_mem_w1p0`: Hölder zero extension and
  frontier vanishing of continuous $W_0^{1,p}$ representatives on bounded Lipschitz domains.
* `DoublePhase.convex_comp_norm_shrinkingMollify_le` and `DoublePhase.norm_shrinkMap_sub_le`:
  pointwise Jensen inequality and spatial proximity estimate for $S_\delta$.

## Source correspondence

Corresponds to the shrinking-convolution regularization and star-shaped Lipschitz covering
(Chlebicka--De Filippis--Koch--Świerczewska-Gwiazda):
* — `DoublePhase.shrinkingMollify`, `DoublePhase.shrinkingMollify_eq_integral_sub`.
* — `DoublePhase.gradient_shrinkingMollify_w1p0`.
* — `DoublePhase.tendsto_shrinkingMollify_L1`,
  `DoublePhase.tendstoInMeasure_shrinkingMollify`.
* —
  `DoublePhase.norm_gradient_shrinkingMollify_le_of_bdd`,
  `DoublePhase.norm_gradient_shrinkingMollify_le_of_holder`.

## References

* Michał Borowski, Iwona Chlebicka, Filomena De Filippis, Błażej Miasojedow, *Absence and
  presence of Lavrentiev's phenomenon for double phase functionals upon every choice of
  exponents*, arXiv:2303.05877 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace DoublePhase

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Manifold NNReal Pointwise
  RealInnerProductSpace Topology

/-! ### Star-shaped sets with respect to a ball -/

section StarShaped

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A set `U` is **star-shaped with respect to the open ball** `B(x₀, R)` if `0 < R`,
`B(x₀, R) ⊆ U`, and every closed line segment joining a point of `U` to a point of `B(x₀, R)`
remains in `U`. -/
def IsStarShapedBall (U : Set E) (x₀ : E) (R : ℝ) : Prop :=
  0 < R ∧ Metric.ball x₀ R ⊆ U ∧
    ∀ x ∈ U, ∀ y ∈ Metric.ball x₀ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ U

@[simp, grind =]
theorem isStarShapedBall_iff {U : Set E} {x₀ : E} {R : ℝ} :
    IsStarShapedBall U x₀ R ↔
      0 < R ∧ Metric.ball x₀ R ⊆ U ∧
        ∀ x ∈ U, ∀ y ∈ Metric.ball x₀ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ U :=
  Iff.rfl

/-- An open ball of positive radius is star-shaped with respect to itself. -/
theorem isStarShapedBall_ball {x₀ : E} {R : ℝ} (hR : 0 < R) :
    IsStarShapedBall (Metric.ball x₀ R) x₀ R :=
  ⟨hR, subset_rfl, fun _ hx _ hy _ ht ↦
    (convex_ball x₀ R) hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 _)⟩

/-- Affine isometry equivalences preserve star-shapedness with respect to a ball. -/
theorem IsStarShapedBall.affineIsometryEquiv_image {U : Set E} {x₀ : E} {R : ℝ}
    (h : IsStarShapedBall U x₀ R) (e : E ≃ᵃⁱ[ℝ] F) :
    IsStarShapedBall (e '' U) (e x₀) R := by
  refine ⟨h.1, ?_, ?_⟩
  · intro y hy
    refine ⟨e.symm y, h.2.1 ?_, e.apply_symm_apply y⟩
    simpa only [mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply] using hy
  · rintro _ ⟨x, hx, rfl⟩ y hy t ht
    have hy' : e.symm y ∈ Metric.ball x₀ R := by
      simpa only [mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply] using hy
    refine ⟨(1 - t) • x + t • e.symm y, h.2.2 x hx (e.symm y) hy' t ht, ?_⟩
    have hcomb := e.toAffineMap.apply_lineMap x (e.symm y) t
    change e (AffineMap.lineMap x (e.symm y) t) = AffineMap.lineMap (e x) (e (e.symm y)) t at hcomb
    simpa only [AffineMap.lineMap_apply_module, e.apply_symm_apply, add_comm] using hcomb

/-- Shrinking any point of `closure U` toward `x₀` by factor `κ = 1 - δ / R` (`0 < δ < R`) leaves
a closed ball of radius `r * δ` (`r < 1`) strictly inside `U`. -/
theorem IsStarShapedBall.shrink_add_closedBall_subset {U : Set E} {x₀ : E} {R δ r : ℝ}
    (h : IsStarShapedBall U x₀ R) (hδ : 0 < δ) (hδR : δ < R) (hr1 : r < 1)
    {z w : E} (hz : z ∈ closure U) (hw : w ∈ Metric.closedBall 0 (r * δ)) :
    x₀ + (1 - δ / R) • (z - x₀) + w ∈ U := by
  have hR : 0 < R := h.1
  set κ : ℝ := 1 - δ / R
  have hκ_pos : 0 < κ := sub_pos.2 ((div_lt_one hR).2 hδR)
  have h1mκ_eq : 1 - κ = δ / R := by simp [κ]
  have h1mκ_pos : 0 < 1 - κ := by rw [h1mκ_eq]; exact div_pos hδ hR
  obtain ⟨x, hxU, hxz⟩ := Metric.mem_closure_iff.1 hz ((1 - r) * δ / κ)
    (div_pos (mul_pos (sub_pos.2 hr1) hδ) hκ_pos)
  rw [dist_eq_norm] at hxz
  set y : E := x₀ + (1 - κ)⁻¹ • (w + κ • (z - x))
  have hy_ball : y ∈ Metric.ball x₀ R := by
    rw [mem_ball, dist_eq_norm, show y - x₀ = (1 - κ)⁻¹ • (w + κ • (z - x)) by simp [y],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1mκ_pos)]
    have hw_norm : ‖w‖ ≤ r * δ := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hκxz : κ * ‖z - x‖ < (1 - r) * δ := (lt_div_iff₀' hκ_pos).1 hxz
    have htri : ‖w + κ • (z - x)‖ < δ := calc
      ‖w + κ • (z - x)‖ ≤ ‖w‖ + ‖κ • (z - x)‖ := norm_add_le _ _
      _ = ‖w‖ + κ * ‖z - x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ_pos]
      _ < r * δ + (1 - r) * δ := add_lt_add_of_le_of_lt hw_norm hκxz
      _ = δ := by ring
    calc (1 - κ)⁻¹ * ‖w + κ • (z - x)‖ < (1 - κ)⁻¹ * δ :=
          mul_lt_mul_of_pos_left htri (inv_pos.2 h1mκ_pos)
      _ = R := by rw [h1mκ_eq, inv_div]; field_simp [hδ.ne']
  have hmem := h.2.2 x hxU y hy_ball (1 - κ) ⟨h1mκ_pos.le, by linarith⟩
  have heq : x₀ + κ • (z - x₀) + w = (1 - (1 - κ)) • x + (1 - κ) • y := calc
    x₀ + κ • (z - x₀) + w = κ • x + (1 - κ) • x₀ + (w + κ • (z - x)) := by module
    _ = (1 - (1 - κ)) • x + (1 - κ) • y := by
        simp only [y, sub_sub_cancel, smul_add, smul_smul, ← mul_assoc,
          mul_inv_cancel₀ h1mκ_pos.ne', one_smul, one_mul]
        abel
  exact heq ▸ hmem

/-- Positive non-vacuity witness for `IsStarShapedBall` on the nontrivial carrier `ℝ`. -/
theorem isStarShapedBall_unitBall_real : IsStarShapedBall (Metric.ball (0 : ℝ) 1) 0 1 :=
  isStarShapedBall_ball zero_lt_one

/-- Negative non-tautology witness for `IsStarShapedBall`: `(-3, -1) ∪ (1, 3)` in `ℝ` is not
star-shaped with respect to any ball. -/
theorem not_isStarShapedBall_union_balls_real (x₀ R : ℝ) :
    ¬ IsStarShapedBall (Metric.ball (-2 : ℝ) 1 ∪ Metric.ball 2 1) x₀ R := by
  intro h
  have h0not : (0 : ℝ) ∉ Metric.ball (-2 : ℝ) 1 ∪ Metric.ball 2 1 := by
    simp [Metric.mem_ball, Real.dist_eq]
  rcases h.2.1 (Metric.mem_ball_self h.1) with hxL | hxR
  · have hxL' : x₀ < -1 := by
      have := Metric.mem_ball.1 hxL; rw [Real.dist_eq, abs_lt] at this; linarith
    have hden : 0 < 2 - x₀ := by linarith
    have hmem := h.2.2 2 (Or.inr (Metric.mem_ball_self zero_lt_one)) x₀
      (Metric.mem_ball_self h.1) (2 / (2 - x₀)) ⟨by positivity, (div_le_one hden).2 (by linarith)⟩
    exact h0not ((by simp only [smul_eq_mul]; field_simp [hden.ne']; ring :
      (1 - 2 / (2 - x₀)) • (2 : ℝ) + (2 / (2 - x₀)) • x₀ = 0) ▸ hmem)
  · have hxR' : 1 < x₀ := by
      have := Metric.mem_ball.1 hxR; rw [Real.dist_eq, abs_lt] at this; linarith
    have hden : 0 < x₀ + 2 := by linarith
    have hmem := h.2.2 (-2) (Or.inl (Metric.mem_ball_self zero_lt_one)) x₀
      (Metric.mem_ball_self h.1) (2 / (x₀ + 2)) ⟨by positivity, (div_le_one hden).2 (by linarith)⟩
    exact h0not ((by simp only [smul_eq_mul]; field_simp [hden.ne']; ring :
      (1 - 2 / (x₀ + 2)) • (-2 : ℝ) + (2 / (x₀ + 2)) • x₀ = 0) ▸ hmem)

end StarShaped

/-! ### Star-shaped coverings of bounded Lipschitz domains -/

section LipschitzCovering

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a Lipschitz boundary chart with `2 * L * b < a`, the intersection of `Ω` with the chart
cylinder is star-shaped with respect to an explicit interior ball. -/
theorem isStarShapedBall_inter_normalCylinder_of_isLipschitzChartWith
    {Ω : Set F} {L : ℝ≥0} {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b) (h2Lb : 2 * (L : ℝ) * b < a) :
    IsStarShapedBall (Ω ∩ e ⁻¹' TauCeti.normalCylinder a b)
      (e.symm (WithLp.toLp 2 ((a + 2 * (L : ℝ) * b) / 2, (0 : E))))
      (min b ((a - 2 * (L : ℝ) * b) / (2 * ((L : ℝ) + 2)))) := by
  set p₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((a + 2 * (L : ℝ) * b) / 2, (0 : E))
  set R : ℝ := min b ((a - 2 * (L : ℝ) * b) / (2 * ((L : ℝ) + 2)))
  set V : Set (WithLp 2 (ℝ × E)) :=
    {z : WithLp 2 (ℝ × E) | φ z.snd < z.fst} ∩ TauCeti.normalCylinder a b
  have hV_eq : e.symm '' V = Ω ∩ e ⁻¹' TauCeti.normalCylinder a b := by
    ext x
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨(h.symm_mem_iff hz.2).2 hz.1, by simpa using hz.2⟩,
      fun ⟨hxΩ, hxC⟩ ↦ ⟨e x, ⟨(h.mem_iff hxC).1 hxΩ, hxC⟩, e.symm_apply_apply x⟩⟩
  rw [← hV_eq]
  refine IsStarShapedBall.affineIsometryEquiv_image ?_ e.symm
  have ha : 0 < a := h.toIsLipschitzChart.height_pos
  have hb : 0 < b := h.toIsLipschitzChart.radius_pos
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hden : 0 < 2 * ((L : ℝ) + 2) := by positivity
  have hR_pos : 0 < R := lt_min hb (div_pos (sub_pos.2 h2Lb) hden)
  have hRb : R ≤ b := min_le_left _ _
  have hR_bound : 2 * ((L : ℝ) + 2) * R ≤ a - 2 * (L : ℝ) * b :=
    (le_div_iff₀' hden).1 (min_le_right _ _)
  have hcoord : ∀ y ∈ Metric.ball p₀ R,
      |y.fst - (a + 2 * (L : ℝ) * b) / 2| < R ∧ ‖y.snd‖ < R := fun y hy ↦ by
    have hnorm : ‖y - p₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (y - p₀)
    have hfst : ‖(y - p₀).fst‖ ≤ ‖y - p₀‖ := by
      nlinarith [norm_nonneg (y - p₀), norm_nonneg (y - p₀).fst, norm_nonneg (y - p₀).snd]
    have hsnd : ‖(y - p₀).snd‖ ≤ ‖y - p₀‖ := by
      nlinarith [norm_nonneg (y - p₀), norm_nonneg (y - p₀).fst, norm_nonneg (y - p₀).snd]
    exact ⟨by simpa [p₀, Real.norm_eq_abs] using hfst.trans_lt hnorm,
      by simpa [p₀] using hsnd.trans_lt hnorm⟩
  have hφ_bound : ∀ u : E, φ u ≤ (L : ℝ) * ‖u‖ := fun u ↦ by
    have h1 := h.lipschitzWith.dist_le_mul u 0
    rw [h.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at h1
    exact (le_abs_self _).trans h1
  refine ⟨hR_pos, ?_, ?_⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hcoord y hy
    rw [abs_lt] at hy1
    have hy_snd_b : ‖y.snd‖ < b := hy2.trans_le hRb
    have hy_lo : 2 * (L : ℝ) * b < y.fst := by nlinarith
    exact ⟨(hφ_bound y.snd).trans_lt (by nlinarith),
      TauCeti.mem_normalCylinder.2 ⟨by nlinarith, by nlinarith, hy_snd_b⟩⟩
  · intro x hx y hy t ht
    obtain ⟨hxφ, hxC⟩ := hx
    rw [TauCeti.mem_normalCylinder] at hxC
    obtain ⟨hy1, hy2⟩ := hcoord y hy
    rw [abs_lt] at hy1
    have hy_snd_b : ‖y.snd‖ < b := hy2.trans_le hRb
    have hy_lo : 2 * (L : ℝ) * b < y.fst := by nlinarith
    have hy_hi : y.fst < a := by nlinarith
    set z : WithLp 2 (ℝ × E) := (1 - t) • x + t • y
    have hz_fst : z.fst = (1 - t) * x.fst + t * y.fst := by simp [z]
    have hz_snd : z.snd = (1 - t) • x.snd + t • y.snd := by simp [z]
    have hcomb_lt : ∀ {u v c : ℝ}, u < c → v < c → (1 - t) * u + t * v < c := fun hu hv ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hu
      · nlinarith [sub_nonneg.2 ht.2]
    have hz_snd_norm : ‖z.snd‖ < b := by
      rw [hz_snd]
      calc ‖(1 - t) • x.snd + t • y.snd‖
          ≤ (1 - t) * ‖x.snd‖ + t * ‖y.snd‖ := by
            simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2),
              abs_of_nonneg ht.1] using norm_add_le ((1 - t) • x.snd) (t • y.snd)
        _ < b := hcomb_lt hxC.2.2 hy_snd_b
    have hzC : z ∈ TauCeti.normalCylinder a b := by
      rw [TauCeti.mem_normalCylinder, hz_fst]
      refine ⟨?_, hcomb_lt hxC.2.1 hy_hi, hz_snd_norm⟩
      have := hcomb_lt (show -x.fst < a by linarith [hxC.1]) (show -y.fst < a by nlinarith)
      linarith
    refine ⟨?_, hzC⟩
    change φ z.snd < z.fst
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [z] using hxφ
    · by_cases hx_hi : (L : ℝ) * b < x.fst
      · have h1 := hcomb_lt (neg_lt_neg hx_hi) (show -y.fst < -((L : ℝ) * b) by nlinarith)
        calc φ z.snd ≤ (L : ℝ) * ‖z.snd‖ := hφ_bound z.snd
          _ ≤ (L : ℝ) * b := mul_le_mul_of_nonneg_left hz_snd_norm.le hL_nn
          _ < z.fst := by rw [hz_fst]; linarith
      · push Not at hx_hi
        have hlip : φ z.snd - φ x.snd ≤ (L : ℝ) * ‖z.snd - x.snd‖ := by
          have := h.lipschitzWith.dist_le_mul z.snd x.snd
          rw [Real.dist_eq, dist_eq_norm] at this; exact (le_abs_self _).trans this
        have hnorm_zx : ‖z.snd - x.snd‖ ≤ t * (R + b) := by
          rw [show z.snd - x.snd = t • (y.snd - x.snd) by rw [hz_snd]; module,
            norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add hy2.le hxC.2.2.le)) ht_pos.le
        have hL_le : (L : ℝ) * (R + b) ≤ y.fst - x.fst := by
          nlinarith [hy1.1, hx_hi, hR_bound, hR_pos]
        rw [hz_fst]
        nlinarith [mul_le_mul_of_nonneg_left hnorm_zx hL_nn,
          mul_le_mul_of_nonneg_left hL_le ht_pos.le, show φ x.snd < x.fst from hxφ]

/-- **Star-shaped covering and partition of unity for a bounded Lipschitz domain.** Every bounded
Lipschitz domain `Ω` admits a finite open cover `U i` of `closure Ω` together with a smooth
partition of unity `θ i` subordinate to `U i` such that each `Ω ∩ U i` is star-shaped with
respect to an open ball `B(x₀ i, R i)`. -/
theorem exists_starShaped_partitionOfUnity_of_isLipschitzDomainWith
    [FiniteDimensional ℝ E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ (K : ℕ) (U : Fin K → Opens (WithLp 2 (ℝ × E)))
      (x₀ : Fin K → WithLp 2 (ℝ × E)) (R : Fin K → ℝ)
      (θ : Fin K → WithLp 2 (ℝ × E) → ℝ),
      (∀ i, IsStarShapedBall ((Ω ⊓ U i : Opens (WithLp 2 (ℝ × E))) : Set _) (x₀ i) (R i)) ∧
      (∀ i, ContDiff ℝ ∞ (θ i) ∧ Set.range (θ i) ⊆ Set.Icc 0 1 ∧
        HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ U i) ∧
      ∀ y ∈ closure (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, θ i y = 1 := by
  classical
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, ⟨_, _, hψ₀_cpt, hψ₀_sub⟩, hψ, hsum⟩ :=
    hΩ.exists_contDiff_partitionOfUnity hb
  choose! rB hrB_pos hrB_sub using fun z (hz : z ∈ tsupport ψ₀) ↦
    Metric.isOpen_iff.1 Ω.isOpen z (hψ₀_sub hz)
  obtain ⟨s, hs_sub, hs_cover⟩ := hψ₀_cpt.elim_nhds_subcover
    (fun z ↦ Metric.ball z (rB z)) (fun z hz ↦ Metric.ball_mem_nhds z (hrB_pos z hz))
  let ι := { z // z ∈ s } ⊕ { x // x ∈ t }
  let W : ι → Opens (WithLp 2 (ℝ × E)) := Sum.elim
    (fun z ↦ ⟨Metric.ball z.val (rB z.val), isOpen_ball⟩)
    (fun x ↦ ⟨e x.val ⁻¹' TauCeti.normalCylinder (a x.val) (b x.val),
      (TauCeti.isOpen_normalCylinder _ _).preimage (e x.val).continuous⟩)
  let c : ι → WithLp 2 (ℝ × E) := Sum.elim (fun z ↦ z.val)
    (fun x ↦ (e x.val).symm (WithLp.toLp 2 ((a x.val + 2 * (L : ℝ) * b x.val) / 2, (0 : E))))
  let rad : ι → ℝ := Sum.elim (fun z ↦ rB z.val)
    (fun x ↦ min (b x.val) ((a x.val - 2 * (L : ℝ) * b x.val) / (2 * ((L : ℝ) + 2))))
  have hW_bdd : ∀ i : ι, Bornology.IsBounded (W i : Set (WithLp 2 (ℝ × E))) := by
    rintro (z | x)
    · exact isBounded_ball
    · exact (e x.val).antilipschitzWith.isBounded_preimage (TauCeti.isBounded_normalCylinder _ _)
  have hW_cover : closure (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      ⋃ i : ι, (W i : Set (WithLp 2 (ℝ × E))) := by
    intro y hy
    by_cases hcyl : ∃ x ∈ t, y ∈ e x ⁻¹' TauCeti.normalCylinder (a x) (b x)
    · obtain ⟨x, hxt, hyx⟩ := hcyl; exact mem_iUnion.2 ⟨Sum.inr ⟨x, hxt⟩, hyx⟩
    · push Not at hcyl
      have hψ_zero : ∀ x ∈ t, ψ x y = 0 := fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hcyl x hx <| by
          have hb_pos : 0 < b x := (hchart x hx).2.2.1.toIsLipschitzChart.radius_pos
          exact TauCeti.normalCylinder_mono (sub_le_self _ (by positivity)) le_rfl
            ((hψ x hx).2.2.2 hmem)
      have hψ₀_one : ψ₀ y = 1 := by
        have h1 := hsum y hy; rwa [Finset.sum_eq_zero hψ_zero, add_zero] at h1
      have hy_supp : y ∈ tsupport ψ₀ :=
        subset_tsupport ψ₀ (Function.mem_support.2 (by rw [hψ₀_one]; exact one_ne_zero))
      obtain ⟨z, hzs, hyz⟩ := mem_iUnion₂.1 (hs_cover hy_supp)
      exact mem_iUnion.2 ⟨Sum.inl ⟨z, hzs⟩, hyz⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, WithLp 2 (ℝ × E)) isClosed_closure (fun i : ι ↦ (W i : Set (WithLp 2 (ℝ × E))))
    (fun i ↦ (W i).isOpen) hW_cover
  have hstar : ∀ i : ι, IsStarShapedBall ((Ω ⊓ W i : Opens _) : Set _) (c i) (rad i) := by
    rintro (z | x)
    · rw [show ((Ω ⊓ W (Sum.inl z) : Opens _) : Set _) = Metric.ball z.val (rB z.val) from
        Set.inter_eq_right.2 (hrB_sub z.val (hs_sub z.val z.property))]
      exact isStarShapedBall_ball (hrB_pos z.val (hs_sub z.val z.property))
    · exact isStarShapedBall_inter_normalCylinder_of_isLipschitzChartWith
        (hchart x.val x.property).2.2.1 (hchart x.val x.property).2.2.2
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i ↦ W (eFin.symm i), fun i ↦ c (eFin.symm i),
    fun i ↦ rad (eFin.symm i), fun i ↦ ρ (eFin.symm i),
    fun i ↦ hstar (eFin.symm i), fun i ↦ ?_, fun y hy ↦ ?_⟩
  · refine ⟨(ρ (eFin.symm i)).contMDiff.contDiff, fun _ ⟨y, hy⟩ ↦ hy ▸ ⟨ρ.nonneg _ y, ρ.le_one _ y⟩,
      isCompact_of_isClosed_isBounded (isClosed_tsupport _)
        ((hW_bdd (eFin.symm i)).subset (hρ (eFin.symm i))), hρ (eFin.symm i)⟩
  · rw [← ρ.sum_eq_one hy, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv eFin.symm _ _ fun _ ↦ rfl

end LipschitzCovering

/-! ### Standard radial mollifier and scaling -/

section MollifierScaleBasic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- $L^1$-normalized rescaling of a kernel `ρ` by scale `δ > 0`:
`ρ_δ(x) = δ ^ (-dim F) * ρ(δ⁻¹ • x)`. -/
def mollifierScale (ρ : F → ℝ) (δ : ℝ) (x : F) : ℝ :=
  δ ^ (-(Module.finrank ℝ F : ℝ)) * ρ (δ⁻¹ • x)

theorem mollifierScale_def (ρ : F → ℝ) (δ : ℝ) (x : F) :
    mollifierScale ρ δ x = δ ^ (-(Module.finrank ℝ F : ℝ)) * ρ (δ⁻¹ • x) := by rw [mollifierScale]

theorem mollifierScale_nonneg {ρ : F → ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ : ∀ x, 0 ≤ ρ x) (x : F) :
    0 ≤ mollifierScale ρ δ x := by
  rw [mollifierScale_def]; exact mul_nonneg (Real.rpow_nonneg hδ.le _) (hρ _)

theorem contDiff_mollifierScale {ρ : F → ℝ} {n : WithTop ℕ∞} (hρ : ContDiff ℝ n ρ) (δ : ℝ) :
    ContDiff ℝ n (mollifierScale ρ δ) := by
  rw [show mollifierScale ρ δ = fun x ↦ δ ^ (-(Module.finrank ℝ F : ℝ)) * ρ (δ⁻¹ • x) from
    funext (mollifierScale_def ρ δ)]
  exact contDiff_const.mul (hρ.comp (contDiff_const.smul contDiff_id))

theorem hasCompactSupport_mollifierScale {ρ : F → ℝ} (hρ : HasCompactSupport ρ) {δ : ℝ}
    (hδ : δ ≠ 0) : HasCompactSupport (mollifierScale ρ δ) := by
  rw [show mollifierScale ρ δ = fun x ↦ δ ^ (-(Module.finrank ℝ F : ℝ)) * ρ (δ⁻¹ • x) from
    funext (mollifierScale_def ρ δ)]
  exact (hρ.comp_homeomorph (Homeomorph.smulOfNeZero δ⁻¹ (inv_ne_zero hδ))).mul_left

theorem tsupport_mollifierScale_subset {ρ : F → ℝ} {δ r : ℝ} (hδ : 0 < δ)
    (hρ : tsupport ρ ⊆ Metric.closedBall 0 r) :
    tsupport (mollifierScale ρ δ) ⊆ Metric.closedBall 0 (r * δ) := by
  intro x hx
  rw [show mollifierScale ρ δ = fun y ↦ δ ^ (-(Module.finrank ℝ F : ℝ)) * ρ (δ⁻¹ • y) from
    funext (mollifierScale_def ρ δ)] at hx
  have hmem : δ⁻¹ • x ∈ tsupport ρ := tsupport_comp_subset_preimage ρ (continuous_const_smul δ⁻¹)
    (tsupport_mul_subset_right (f := fun _ ↦ δ ^ (-(Module.finrank ℝ F : ℝ)))
      (g := fun y ↦ ρ (δ⁻¹ • y)) hx)
  have hle : ‖δ⁻¹ • x‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hρ hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)] at hle
  rw [mem_closedBall, dist_zero_right]
  exact ((inv_mul_le_iff₀ hδ).1 hle).trans_eq (mul_comm _ _)

end MollifierScaleBasic

section Mollifier

private def stdBump (F : Type*) [NormedAddCommGroup F] :
    ContDiffBump (0 : F) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- Standard smooth radial probability mollifier on a finite-dimensional real inner product space,
normalized to unit integral with support `closedBall 0 (3 / 4) ⊆ ball 0 1`. -/
def stdMollifier (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] : F → ℝ :=
  (stdBump F).normed volume

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem stdMollifier_nonneg (x : F) : 0 ≤ stdMollifier F x := (stdBump F).nonneg_normed x
theorem contDiff_stdMollifier : ContDiff ℝ ∞ (stdMollifier F) := (stdBump F).contDiff_normed
theorem hasCompactSupport_stdMollifier : HasCompactSupport (stdMollifier F) :=
  (stdBump F).hasCompactSupport_normed
theorem tsupport_stdMollifier : tsupport (stdMollifier F) = Metric.closedBall (0 : F) (3 / 4) :=
  (stdBump F).tsupport_normed_eq
theorem tsupport_stdMollifier_subset_ball : tsupport (stdMollifier F) ⊆ Metric.ball (0 : F) 1 :=
  tsupport_stdMollifier (F := F) ▸ Metric.closedBall_subset_ball (by norm_num)
theorem integral_stdMollifier : ∫ x, stdMollifier F x = 1 := (stdBump F).integral_normed
@[simp] theorem stdMollifier_neg (x : F) : stdMollifier F (-x) = stdMollifier F x :=
  (stdBump F).normed_neg x
theorem integrable_stdMollifier : Integrable (stdMollifier F) volume :=
  (stdBump F).integrable_normed
theorem integrable_gradient_stdMollifier : Integrable (gradient (stdMollifier F)) volume :=
  (contDiff_stdMollifier.continuous_gradient (by simp)).integrable_of_hasCompactSupport
    hasCompactSupport_stdMollifier.gradient

/-- The gradient of the even standard mollifier integrates to zero. -/
theorem integral_gradient_stdMollifier : ∫ x, gradient (stdMollifier F) x = 0 := by
  have hgrad_neg : ∀ x : F, gradient (stdMollifier F) (-x) = -gradient (stdMollifier F) x := by
    intro x
    have h1 := TauCeti.gradient_comp_linearIsometryEquiv_right
      (LinearIsometryEquiv.neg ℝ (E := F)) (stdMollifier F) x
    rw [show stdMollifier F ∘ LinearIsometryEquiv.neg ℝ (E := F) = stdMollifier F from
      funext stdMollifier_neg] at h1
    exact neg_eq_iff_eq_neg.1 (by simpa using h1.symm)
  have hint : ∫ x, gradient (stdMollifier F) x = -∫ x, gradient (stdMollifier F) x := calc
    ∫ x, gradient (stdMollifier F) x = ∫ x, gradient (stdMollifier F) (-x) :=
      (integral_neg_eq_self _ _).symm
    _ = ∫ x, -gradient (stdMollifier F) x := by simp_rw [hgrad_neg]
    _ = -∫ x, gradient (stdMollifier F) x := integral_neg _
  have hsum : (∫ x, gradient (stdMollifier F) x) + (∫ x, gradient (stdMollifier F) x) = 0 := by
    nth_rw 2 [hint]; exact add_neg_cancel _
  rw [← two_smul ℝ] at hsum; exact (smul_eq_zero.1 hsum).resolve_left two_ne_zero

theorem tsupport_mollifierScale_stdMollifier_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (mollifierScale (stdMollifier F) δ) ⊆ Metric.closedBall 0 (3 / 4 * δ) :=
  tsupport_mollifierScale_subset hδ (tsupport_stdMollifier (F := F)).subset

theorem integral_mollifierScale (ρ : F → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, mollifierScale ρ δ x = ∫ x, ρ x := by
  simp only [mollifierScale_def, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume) ρ hδ.le, smul_eq_mul]
  rw [Real.rpow_neg hδ.le, Real.rpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hδ _).ne', one_mul]

theorem integral_mollifierScale_stdMollifier {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, mollifierScale (stdMollifier F) δ x = 1 := by
  rw [integral_mollifierScale _ hδ, integral_stdMollifier]

theorem integrable_mollifierScale_stdMollifier {δ : ℝ} (hδ : 0 < δ) :
    Integrable (mollifierScale (stdMollifier F) δ) volume :=
  (contDiff_mollifierScale contDiff_stdMollifier δ).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierScale hasCompactSupport_stdMollifier hδ.ne')

omit [MeasurableSpace F] [BorelSpace F] in
theorem gradient_mollifierScale {ρ : F → ℝ} (hρ : ContDiff ℝ 1 ρ) (δ : ℝ) (x : F) :
    gradient (mollifierScale ρ δ) x =
      (δ ^ (-(Module.finrank ℝ F : ℝ)) * δ⁻¹) • gradient ρ (δ⁻¹ • x) := by
  have hd : DifferentiableAt ℝ ρ (δ⁻¹ • x) := (hρ.differentiable one_ne_zero) _
  have hcomp : HasFDerivAt (fun y : F ↦ ρ (δ⁻¹ • y)) (δ⁻¹ • fderiv ℝ ρ (δ⁻¹ • x)) x := by
    have h1 := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul δ⁻¹)
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h1; exact h1
  have hmul : HasFDerivAt (mollifierScale ρ δ)
      (δ ^ (-(Module.finrank ℝ F : ℝ)) • (δ⁻¹ • fderiv ℝ ρ (δ⁻¹ • x))) x :=
    hcomp.const_mul (δ ^ (-(Module.finrank ℝ F : ℝ)))
  rw [gradient, hmul.fderiv, smul_smul, map_smul, ← gradient]

theorem integral_norm_gradient_mollifierScale {ρ : F → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, ‖gradient (mollifierScale ρ δ) x‖ = δ⁻¹ * ∫ x, ‖gradient ρ x‖ := by
  have hpos : 0 ≤ δ ^ (-(Module.finrank ℝ F : ℝ)) * δ⁻¹ :=
    mul_nonneg (Real.rpow_nonneg hδ.le _) (inv_nonneg.2 hδ.le)
  simp_rw [gradient_mollifierScale hρ δ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (fun x ↦ ‖gradient ρ x‖) hδ.le,
    smul_eq_mul, Real.rpow_neg hδ.le, Real.rpow_natCast]
  field_simp [(pow_pos hδ (Module.finrank ℝ F)).ne']

theorem integral_gradient_mollifierScale {ρ : F → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (h0 : ∫ x, gradient ρ x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, gradient (mollifierScale ρ δ) x = 0 := by
  simp_rw [gradient_mollifierScale hρ δ]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (gradient ρ) hδ.le,
    h0, smul_zero, smul_zero]

theorem integral_gradient_mollifierScale_stdMollifier {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, gradient (mollifierScale (stdMollifier F) δ) x = 0 :=
  integral_gradient_mollifierScale (contDiff_stdMollifier.of_le (by simp))
    integral_gradient_stdMollifier hδ

end Mollifier

/-! ### Shrinking parameters and affine expansion map -/

section ShrinkMap

/-- The shrinking factor `κ_δ = 1 - δ / R` associated with ball radius `R` and scale `δ`. -/
def shrinkParam (R δ : ℝ) : ℝ := 1 - δ / R
theorem shrinkParam_def (R δ : ℝ) : shrinkParam R δ = 1 - δ / R := by rw [shrinkParam]
theorem shrinkParam_pos {R δ : ℝ} (hR : 0 < R) (hδR : δ < R) : 0 < shrinkParam R δ := by
  rw [shrinkParam_def]; exact sub_pos.2 ((div_lt_one hR).2 hδR)
theorem shrinkParam_lt_one {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) : shrinkParam R δ < 1 := by
  rw [shrinkParam_def]; exact sub_lt_self 1 (div_pos hδ hR)
theorem one_half_le_shrinkParam {R δ : ℝ} (hR : 0 < R) (hδR : δ ≤ R / 2) :
    1 / 2 ≤ shrinkParam R δ := by
  rw [shrinkParam_def]; have : δ / R ≤ 1 / 2 := (div_le_iff₀ hR).2 (by linarith); linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse shrinking map `y ↦ x₀ + κ⁻¹ • (y - x₀)` expanding a domain around `x₀`. -/
def shrinkMap (x₀ : E) (κ : ℝ) (y : E) : E := x₀ + κ⁻¹ • (y - x₀)
theorem shrinkMap_def (x₀ : E) (κ : ℝ) (y : E) : shrinkMap x₀ κ y = x₀ + κ⁻¹ • (y - x₀) := by
  rw [shrinkMap]
@[simp] theorem shrinkMap_one (x₀ y : E) : shrinkMap x₀ 1 y = y := by simp [shrinkMap_def]

private theorem continuous_shrinkMap (x₀ : E) (κ : ℝ) : Continuous (shrinkMap x₀ κ) := by
  rw [show shrinkMap x₀ κ = fun y ↦ x₀ + κ⁻¹ • (y - x₀) from funext (shrinkMap_def x₀ κ)]; fun_prop

/-- **Spatial proximity under shrinking and perturbation.** If `‖x - x₀‖ ≤ D`, `‖y‖ ≤ δ`, and
`0 < δ ≤ R / 2`, then `‖shrinkMap x₀ (shrinkParam R δ) (x - y) - x‖ ≤ 2 * (1 + D / R) * δ`. -/
theorem norm_shrinkMap_sub_le {x₀ x y : E} {R D δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδR : δ ≤ R / 2) (hx : ‖x - x₀‖ ≤ D) (hy : ‖y‖ ≤ δ) :
    ‖shrinkMap x₀ (shrinkParam R δ) (x - y) - x‖ ≤ (2 * (1 + D / R)) * δ := by
  set κ : ℝ := shrinkParam R δ
  have hκ_half : 1 / 2 ≤ κ := one_half_le_shrinkParam hR hδR
  have hκ_pos : 0 < κ := by linarith
  have hκ_inv_le : κ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hκ_pos (by norm_num)]; linarith
  have hcoeff : κ⁻¹ - 1 = κ⁻¹ * (δ / R) := by
    have h1m : (1 - κ) * R = δ := by simp [κ, shrinkParam_def, div_mul_cancel₀ _ hR.ne']
    field_simp [hκ_pos.ne', hR.ne']; linarith
  have hcoeff_nn : 0 ≤ κ⁻¹ - 1 := hcoeff ▸ by positivity
  have hD_nn : 0 ≤ D := (norm_nonneg (x - x₀)).trans hx
  rw [show shrinkMap x₀ κ (x - y) - x = (κ⁻¹ - 1) • (x - x₀) - κ⁻¹ • y by
    rw [shrinkMap_def]; module]
  calc ‖(κ⁻¹ - 1) • (x - x₀) - κ⁻¹ • y‖
      ≤ (κ⁻¹ - 1) * ‖x - x₀‖ + κ⁻¹ * ‖y‖ := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn,
          abs_of_pos hκ_pos] using norm_sub_le ((κ⁻¹ - 1) • (x - x₀)) (κ⁻¹ • y)
    _ ≤ (κ⁻¹ - 1) * D + κ⁻¹ * δ := add_le_add (mul_le_mul_of_nonneg_left hx hcoeff_nn)
        (mul_le_mul_of_nonneg_left hy (inv_pos.2 hκ_pos).le)
    _ = κ⁻¹ * ((1 + D / R) * δ) := by rw [hcoeff]; ring
    _ ≤ 2 * ((1 + D / R) * δ) := mul_le_mul_of_nonneg_right hκ_inv_le (by positivity)
    _ = (2 * (1 + D / R)) * δ := by ring

end ShrinkMap

/-! ### Shrinking convolution operator `S_δ` and its properties -/

section ShrinkingMollify

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Shrinking convolution operator `S_δ`**: regularizes a function `v` supported on `U` by
expanding its argument via `shrinkMap x₀ (shrinkParam R δ)` and convolving with the rescaled
standard mollifier `mollifierScale (stdMollifier F) δ`. -/
def shrinkingMollify (U : Set F) (x₀ : F) (R δ : ℝ) (v : F → G) (x : F) : G :=
  ∫ y, mollifierScale (stdMollifier F) δ (x - y) •
    U.indicator v (shrinkMap x₀ (shrinkParam R δ) y)

theorem shrinkingMollify_def (U : Set F) (x₀ : F) (R δ : ℝ) (v : F → G) (x : F) :
    shrinkingMollify U x₀ R δ v x =
      ∫ y, mollifierScale (stdMollifier F) δ (x - y) •
        U.indicator v (shrinkMap x₀ (shrinkParam R δ) y) := by
  rw [shrinkingMollify]

/-- Equivalent form of `S_δ v(x)` obtained by the change of variable `y ↦ x - y`. -/
theorem shrinkingMollify_eq_integral_sub (U : Set F) (x₀ : F) (R δ : ℝ) (v : F → G) (x : F) :
    shrinkingMollify U x₀ R δ v x =
      ∫ y, mollifierScale (stdMollifier F) δ y •
        U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y)) := by
  rw [shrinkingMollify_def]
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun y ↦ mollifierScale (stdMollifier F) δ y •
      U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y))) volume x

private theorem shrinkingMollify_eq_convolution (U : Set F) (x₀ : F) (R δ : ℝ) (v : F → G) :
    shrinkingMollify U x₀ R δ v =
      (fun y ↦ U.indicator v (shrinkMap x₀ (shrinkParam R δ) y)) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).flip, volume]
        mollifierScale (stdMollifier F) δ := by
  ext x
  simp only [shrinkingMollify_def, convolution_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply]

private theorem integral_comp_shrinkMap {x₀ : F} {κ : ℝ} (hκ : 0 < κ) (g : F → G) :
    ∫ y, g (shrinkMap x₀ κ y) = κ ^ Module.finrank ℝ F • ∫ z, g z := by
  simp_rw [shrinkMap_def]
  calc ∫ y, g (x₀ + κ⁻¹ • (y - x₀))
      = ∫ y, g (x₀ + κ⁻¹ • y) := integral_sub_right_eq_self (fun u ↦ g (x₀ + κ⁻¹ • u)) x₀
    _ = κ ^ Module.finrank ℝ F • ∫ u, g (x₀ + u) :=
        Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (fun u ↦ g (x₀ + u)) hκ.le
    _ = κ ^ Module.finrank ℝ F • ∫ z, g z := by rw [integral_add_left_eq_self g x₀]

omit [NormedSpace ℝ G] in
private theorem integrable_comp_shrinkMap {x₀ : F} {κ : ℝ} (hκ : 0 < κ) {g : F → G}
    (hg : Integrable g volume) : Integrable (fun y ↦ g (shrinkMap x₀ κ y)) volume := by
  simp_rw [shrinkMap_def]
  exact ((hg.comp_add_left x₀).comp_smul (inv_ne_zero hκ.ne')).comp_sub_right x₀

omit [NormedSpace ℝ G] in
private theorem locallyIntegrable_comp_shrinkMap {x₀ : F} {κ : ℝ} (hκ : 0 < κ) {g : F → G}
    (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun y ↦ g (shrinkMap x₀ κ y)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hKc : IsCompact (shrinkMap x₀ κ '' K) := hK.image (continuous_shrinkMap x₀ κ)
  have hcomp := integrable_comp_shrinkMap (x₀ := x₀) hκ
    ((integrable_indicator_iff hKc.measurableSet).2 (hg.integrableOn_isCompact hKc))
  exact hcomp.integrableOn.congr_fun (fun _ hy ↦ Set.indicator_of_mem (mem_image_of_mem _ hy) _)
    hK.measurableSet

private theorem ae_comp_shrinkMap {x₀ : F} {κ : ℝ} (hκ : 0 < κ) {P : F → Prop}
    (hP : ∀ᵐ z ∂volume, P z) : ∀ᵐ y ∂volume, P (shrinkMap x₀ κ y) := by
  let s : Set F := {z | ¬ P z}
  have hs0 : volume s = 0 := ae_iff.1 hP
  rw [ae_iff]
  have hpre : {y | ¬ P (shrinkMap x₀ κ y)} =
      (fun y : F ↦ y + (-x₀)) ⁻¹' (κ • ((x₀ + ·) ⁻¹' s)) := by
    ext y
    simp [s, shrinkMap_def, Set.mem_smul_set_iff_inv_smul_mem₀ hκ.ne', sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right, Measure.addHaar_smul, measure_preimage_add, hs0, mul_zero]

/-- The shrinking mollification `S_δ v` is infinitely differentiable for `IntegrableOn v U`. -/
theorem contDiff_shrinkingMollify {U : Set F} {x₀ : F} {R δ : ℝ} {v : F → G}
    (hU : MeasurableSet U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R)
    (hv : IntegrableOn v U volume) :
    ContDiff ℝ ∞ (shrinkingMollify U x₀ R δ v) := by
  rw [shrinkingMollify_eq_convolution]
  have hint := integrable_comp_shrinkMap (x₀ := x₀) (shrinkParam_pos hR hδR)
    ((integrable_indicator_iff hU).2 hv)
  exact (hasCompactSupport_mollifierScale hasCompactSupport_stdMollifier
    hδ.ne').contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
    hint.locallyIntegrable (contDiff_mollifierScale contDiff_stdMollifier δ)

private theorem tsupport_shrinkingMollify_subset_compact {U : Set F} {x₀ : F} {R δ : ℝ}
    {v : F → G} (hb : Bornology.IsBounded U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R) :
    ∃ K : Set F, IsCompact K ∧
      tsupport (shrinkingMollify U x₀ R δ v) ⊆ K ∧
      K = (fun p : F × F ↦ x₀ + shrinkParam R δ • (p.1 - x₀) + p.2) ''
        (closure U ×ˢ Metric.closedBall 0 (3 / 4 * δ)) := by
  set κ : ℝ := shrinkParam R δ
  have hκ : 0 < κ := shrinkParam_pos hR hδR
  let K : Set F := (fun p : F × F ↦ x₀ + κ • (p.1 - x₀) + p.2) ''
    (closure U ×ˢ Metric.closedBall 0 (3 / 4 * δ))
  have hK_cpt : IsCompact K :=
    ((isCompact_of_isClosed_isBounded isClosed_closure hb.closure).prod
      (isCompact_closedBall _ _)).image (by fun_prop)
  refine ⟨K, hK_cpt, closure_minimal (fun x hx ↦ ?_) hK_cpt.isClosed, rfl⟩
  rw [Function.mem_support, shrinkingMollify_def] at hx
  have hne : ∃ y : F, mollifierScale (stdMollifier F) δ (x - y) •
      U.indicator v (shrinkMap x₀ κ y) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx ((integral_congr_ae (Eventually.of_forall hall)).trans (integral_zero _ _))
  obtain ⟨y, hy⟩ := hne
  have hzU : shrinkMap x₀ κ y ∈ U := by
    by_contra hnot; exact hy (by simp [Set.indicator_of_notMem hnot])
  have hwB : x - y ∈ Metric.closedBall 0 (3 / 4 * δ) :=
    tsupport_mollifierScale_stdMollifier_subset hδ (subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
  refine ⟨(shrinkMap x₀ κ y, x - y), ⟨subset_closure hzU, hwB⟩, ?_⟩
  simp only [shrinkMap_def, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  abel

/-- On a bounded set `U`, `S_δ v` has compact support for `0 < δ < R`. -/
theorem hasCompactSupport_shrinkingMollify {U : Set F} {x₀ : F} {R δ : ℝ} {v : F → G}
    (hb : Bornology.IsBounded U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R) :
    HasCompactSupport (shrinkingMollify U x₀ R δ v) := by
  obtain ⟨K, hK_cpt, hsub, -⟩ := tsupport_shrinkingMollify_subset_compact (v := v) hb hR hδ hδR
  exact hK_cpt.of_isClosed_subset (isClosed_tsupport _) hsub

/-- On a bounded set `U` star-shaped with respect to `B(x₀, R)`, `tsupport (S_δ v) ⊆ U` for
`0 < δ < R`. -/
theorem tsupport_shrinkingMollify_subset {U : Set F} {x₀ : F} {R δ : ℝ} {v : F → G}
    (hb : Bornology.IsBounded U) (hstar : IsStarShapedBall U x₀ R) (hδ : 0 < δ) (hδR : δ < R) :
    tsupport (shrinkingMollify U x₀ R δ v) ⊆ U := by
  obtain ⟨_, -, hsub, rfl⟩ := tsupport_shrinkingMollify_subset_compact (v := v) hb hstar.1 hδ hδR
  refine hsub.trans fun _ ⟨⟨_, _⟩, ⟨hz, hw⟩, hEq⟩ ↦
    hEq ▸ hstar.shrink_add_closedBall_subset hδ hδR (by norm_num) hz hw

/-- The shrinking mollification `S_δ v` packaged as a test function in `𝓓(U, ℝ)`. -/
def shrinkingMollifyTestFunc {U : Opens F} {x₀ : F} {R δ : ℝ}
    (hb : Bornology.IsBounded (U : Set F)) (hstar : IsStarShapedBall (U : Set F) x₀ R)
    (hδ : 0 < δ) (hδR : δ < R) {v : F → ℝ} (hv : IntegrableOn v (U : Set F) volume) :
    𝓓(U, ℝ) where
  toFun := shrinkingMollify (U : Set F) x₀ R δ v
  contDiff' := contDiff_shrinkingMollify U.isOpen.measurableSet hstar.1 hδ hδR hv
  hasCompactSupport' := hasCompactSupport_shrinkingMollify hb hstar.1 hδ hδR
  tsupport_subset' := tsupport_shrinkingMollify_subset hb hstar hδ hδR

@[simp]
theorem shrinkingMollifyTestFunc_apply {U : Opens F} {x₀ : F} {R δ : ℝ}
    (hb : Bornology.IsBounded (U : Set F)) (hstar : IsStarShapedBall (U : Set F) x₀ R)
    (hδ : 0 < δ) (hδR : δ < R) {v : F → ℝ} (hv : IntegrableOn v (U : Set F) volume) (x : F) :
    shrinkingMollifyTestFunc hb hstar hδ hδR hv x = shrinkingMollify (U : Set F) x₀ R δ v x := by
  rw [shrinkingMollifyTestFunc]; rfl

/-- **$L^\infty$ contraction of `S_δ`.** If `‖v z‖ ≤ M` almost everywhere on `U`, then
`‖S_δ v x‖ ≤ M` at every point `x`. -/
theorem norm_shrinkingMollify_le_of_ae_le {U : Set F} {x₀ : F} {R δ M : ℝ} {v : F → G}
    (hU : MeasurableSet U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R) (hM : 0 ≤ M)
    (hv : ∀ᵐ z ∂volume.restrict U, ‖v z‖ ≤ M) (x : F) :
    ‖shrinkingMollify U x₀ R δ v x‖ ≤ M := by
  rw [shrinkingMollify_def]
  set κ : ℝ := shrinkParam R δ
  have hκ : 0 < κ := shrinkParam_pos hR hδR
  by_cases hint : Integrable (fun y ↦ mollifierScale (stdMollifier F) δ (x - y) •
      U.indicator v (shrinkMap x₀ κ y)) volume
  · have hbound : ∀ᵐ z ∂volume, ‖U.indicator v z‖ ≤ M := by
      filter_upwards [(ae_restrict_iff' hU).1 hv] with z hz
      by_cases hzU : z ∈ U
      · rw [Set.indicator_of_mem hzU]; exact hz hzU
      · rw [Set.indicator_of_notMem hzU, norm_zero]; exact hM
    have hρ_int : Integrable (fun y ↦ mollifierScale (stdMollifier F) δ (x - y) * M) volume :=
      ((integrable_mollifierScale_stdMollifier hδ).comp_sub_left x).mul_const M
    calc ‖∫ y, mollifierScale (stdMollifier F) δ (x - y) • U.indicator v (shrinkMap x₀ κ y)‖
        ≤ ∫ y, ‖mollifierScale (stdMollifier F) δ (x - y) • U.indicator v (shrinkMap x₀ κ y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, mollifierScale (stdMollifier F) δ (x - y) * M := by
          refine integral_mono_ae hint.norm hρ_int ?_
          filter_upwards [ae_comp_shrinkMap (x₀ := x₀) hκ hbound] with y hy
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mollifierScale_nonneg hδ stdMollifier_nonneg _)]
          exact mul_le_mul_of_nonneg_left hy (mollifierScale_nonneg hδ stdMollifier_nonneg _)
      _ = (∫ y, mollifierScale (stdMollifier F) δ y) * M := by
          rw [integral_mul_const, integral_sub_left_eq_self (mollifierScale (stdMollifier F) δ)]
      _ = M := by rw [integral_mollifierScale_stdMollifier hδ, one_mul]
  · rw [integral_undef hint, norm_zero]; exact hM

/-! ### Gradient commutation for `W^{1,p}_0` functions -/

private theorem hasWeakFDerivOn_comp_shrinkMap {x₀ : F} {κ : ℝ} (hκ : 0 < κ)
    {v : F → ℝ} {V : F → F →L[ℝ] ℝ} (h : TauCeti.HasWeakFDerivOn volume ⊤ v V) :
    TauCeti.HasWeakFDerivOn volume ⊤ (fun y ↦ v (shrinkMap x₀ κ y))
      (fun y ↦ κ⁻¹ • V (shrinkMap x₀ κ y)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro w
  have hw0 := TauCeti.hasWeakFDerivOn_iff.1 h w
  have hv_loc : LocallyIntegrableOn (fun y ↦ v (shrinkMap x₀ κ y)) (⊤ : Opens F) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ]
    exact locallyIntegrable_comp_shrinkMap hκ (locallyIntegrableOn_univ.1 hw0.locallyIntegrableOn)
  have hV_loc : LocallyIntegrableOn (fun y ↦ (κ⁻¹ • V (shrinkMap x₀ κ y)) w)
      (⊤ : Opens F) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro K hK
    have hV0 : LocallyIntegrable (fun z ↦ V z w) volume :=
      locallyIntegrableOn_univ.1 hw0.locallyIntegrableOn_deriv
    exact ((locallyIntegrable_comp_shrinkMap (x₀ := x₀) hκ hV0).integrableOn_isCompact hK).smul κ⁻¹
  rw [TauCeti.hasWeakLineDerivOn_iff hv_loc hV_loc]
  intro φ hφ_cd hφ_cpt _
  let ψfun : F → ℝ := fun z ↦ φ (x₀ + κ • (z - x₀))
  have hψ_cd : ContDiff ℝ ∞ ψfun :=
    hφ_cd.comp (contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const)))
  have hψ_cpt : HasCompactSupport ψfun := hφ_cpt.comp_homeomorph
    (((Homeomorph.subRight x₀).trans (Homeomorph.smulOfNeZero κ hκ.ne')).trans
      (Homeomorph.addLeft x₀))
  let ψ : 𝓓((⊤ : Opens F), ℝ) := ⟨ψfun, hψ_cd, hψ_cpt, subset_univ _⟩
  have hline : ∀ z : F, lineDeriv ℝ ψfun z w = κ * lineDeriv ℝ φ (x₀ + κ • (z - x₀)) w := by
    intro z
    have hdφ := (hφ_cd.differentiable (by simp) (x₀ + κ • (z - x₀))).hasFDerivAt
    have hdaff : HasFDerivAt (fun u : F ↦ x₀ + κ • (u - x₀))
        (κ • ContinuousLinearMap.id ℝ F) z :=
      (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x₀).fun_const_smul κ).const_add x₀
    change lineDeriv ℝ (φ ∘ fun u : F ↦ x₀ + κ • (u - x₀)) z w = _
    rw [(hdφ.comp z hdaff |>.hasLineDerivAt w).lineDeriv, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
      (hdφ.hasLineDerivAt w).lineDeriv]
  have hweak := hw0.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hψ_coe : (ψ : F → ℝ) = ψfun := rfl
  rw [hψ_coe] at hweak; simp only [smul_eq_mul] at hweak
  have hinv : ∀ y : F, x₀ + κ • (shrinkMap x₀ κ y - x₀) = y := fun y ↦ by
    simp only [shrinkMap_def, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul,
      add_sub_cancel]
  have hLHS : ∫ y, lineDeriv ℝ φ y w • v (shrinkMap x₀ κ y) =
      κ ^ Module.finrank ℝ F * κ⁻¹ * ∫ z, lineDeriv ℝ ψfun z w * v z := by
    have hchg := integral_comp_shrinkMap (x₀ := x₀) hκ
      (fun z ↦ lineDeriv ℝ φ (x₀ + κ • (z - x₀)) w • v z)
    simp_rw [hinv] at hchg; rw [hchg, smul_eq_mul]
    have hrw : ∀ z, lineDeriv ℝ φ (x₀ + κ • (z - x₀)) w • v z =
        κ⁻¹ * (lineDeriv ℝ ψfun z w * v z) := fun z ↦ by
      rw [hline z, smul_eq_mul]; field_simp [hκ.ne']
    simp_rw [hrw, integral_const_mul]; ring
  have hRHS : ∫ y, φ y • (κ⁻¹ • V (shrinkMap x₀ κ y)) w =
      κ ^ Module.finrank ℝ F * κ⁻¹ * ∫ z, ψfun z * V z w := by
    have hchg := integral_comp_shrinkMap (x₀ := x₀) hκ (fun z ↦ ψfun z * V z w)
    have hsimp : (fun y ↦ ψfun (shrinkMap x₀ κ y) * V (shrinkMap x₀ κ y) w) =
        fun y ↦ φ y * V (shrinkMap x₀ κ y) w := funext fun y ↦ by simp only [ψfun, hinv]
    rw [hsimp] at hchg
    have hpull : (fun y ↦ φ y • (κ⁻¹ • V (shrinkMap x₀ κ y)) w) =
        fun y ↦ κ⁻¹ * (φ y * V (shrinkMap x₀ κ y) w) :=
      funext fun y ↦ by simp [smul_eq_mul, mul_left_comm]
    rw [hpull, integral_const_mul, hchg, smul_eq_mul]; ring
  rw [hLHS, hweak, hRHS]; ring

/-- **Gradient commutation for `S_δ` on `W^{1,p}_0(U)`**:
`∇(S_δ u) = κ_δ⁻¹ • S_δ(∇ u)` everywhere on `F`. -/
theorem gradient_shrinkingMollify_w1p0 {U : Opens F} {x₀ : F} {R δ : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R)
    (u : TauCeti.W1p0 volume U p) (x : F) :
    gradient (shrinkingMollify (U : Set F) x₀ R δ
      (TauCeti.W1p.value (u : TauCeti.W1p volume U p))) x =
      (shrinkParam R δ)⁻¹ • shrinkingMollify (U : Set F) x₀ R δ
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p)) x := by
  set κ : ℝ := shrinkParam R δ
  have hκ : 0 < κ := shrinkParam_pos hR hδR
  have hweak := hasWeakFDerivOn_comp_shrinkMap (x₀ := x₀) hκ
    (TauCeti.W1p0.hasWeakFDerivOn_indicator le_top u)
  have hv_loc : LocallyIntegrable (fun y ↦
      (U : Set F).indicator (TauCeti.W1p.value (u : TauCeti.W1p volume U p)) (shrinkMap x₀ κ y))
      volume := locallyIntegrable_comp_shrinkMap hκ
    (((memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp _)).locallyIntegrable Fact.out)
  have hg_loc : LocallyIntegrable (fun y ↦
      (U : Set F).indicator (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p)) (shrinkMap x₀ κ y))
      volume := locallyIntegrable_comp_shrinkMap hκ
    (((memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp _)).locallyIntegrable Fact.out)
  have hV_loc : LocallyIntegrable (fun y ↦
      κ⁻¹ • innerSL ℝ ((U : Set F).indicator (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p))
        (shrinkMap x₀ κ y))) volume := by
    rw [locallyIntegrable_iff]; intro K hK
    exact (κ⁻¹ • (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)).integrable_comp (hg_loc.integrableOn_isCompact hK)
  set ρδ := mollifierScale (stdMollifier F) δ
  have hρδ_cd : ContDiff ℝ ∞ ρδ := contDiff_mollifierScale contDiff_stdMollifier δ
  have hρδ_cpt : HasCompactSupport ρδ :=
    hasCompactSupport_mollifierScale hasCompactSupport_stdMollifier hδ.ne'
  have hfderiv :=
    hweak.fderiv_convolution_right hv_loc hV_loc ρδ hρδ_cd hρδ_cpt x (fun _ _ ↦ trivial)
  rw [← shrinkingMollify_eq_convolution] at hfderiv
  have hint_g : Integrable (fun y ↦ ρδ (x - y) •
      (U : Set F).indicator (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p))
        (shrinkMap x₀ κ y)) volume :=
    (hρδ_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hg_loc
      hρδ_cd.continuous x).integrable
  have hint_g' : Integrable (fun y ↦ κ⁻¹ • (ρδ (x - y) •
      (U : Set F).indicator (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p))
        (shrinkMap x₀ κ y))) volume := hint_g.smul κ⁻¹
  apply (InnerProductSpace.toDual ℝ F).injective
  rw [gradient, LinearIsometryEquiv.apply_symm_apply, hfderiv, convolution_def]
  have htoDual : ∀ y : F, ((ContinuousLinearMap.lsmul ℝ ℝ).flip
      (κ⁻¹ • innerSL ℝ ((U : Set F).indicator (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p))
        (shrinkMap x₀ κ y)))) (ρδ (x - y)) =
      InnerProductSpace.toDual ℝ F (κ⁻¹ • (ρδ (x - y) •
        (U : Set F).indicator (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p))
          (shrinkMap x₀ κ y))) := fun y ↦ by
    ext v
    change ρδ (x - y) * (κ⁻¹ * ⟪(U : Set F).indicator
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume U p)) (shrinkMap x₀ κ y), v⟫) = _
    simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]; ring
  simp_rw [htoDual]
  let Ldual : F →L[ℝ] StrongDual ℝ F :=
    (InnerProductSpace.toDual ℝ F).toContinuousLinearEquiv.toContinuousLinearMap
  have hL := Ldual.integral_comp_comm hint_g'
  simpa only [Ldual, LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    integral_smul, shrinkingMollify_def] using hL

/-! ### `L^1` and in-measure convergence -/

private theorem tendsto_integral_norm_comp_shrinkMap_sub
    {x₀ : F} {w : F → G} (hw : Integrable w volume) :
    Tendsto (fun κ : ℝ ↦ ∫ y, ‖w (shrinkMap x₀ κ y) - w y‖) (𝓝 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨g, hg_cpt, hgw, hg_cont, hg_int⟩ :=
    hw.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 4)
  obtain ⟨M, hM⟩ := hg_cpt.isBounded.subset_closedBall x₀
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := by positivity
  obtain ⟨C, hC⟩ := hg_cpt.exists_bound_of_continuous hg_cont
  have hg_lim : Tendsto (fun κ : ℝ ↦ ∫ y, ‖g (shrinkMap x₀ κ y) - g y‖) (𝓝 1) (𝓝 0) := by
    have hdom : Integrable ((Metric.closedBall x₀ (2 * M')).indicator fun _ : F ↦ 2 * C) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    have hlim0 : Tendsto (fun κ : ℝ ↦ ∫ y, ‖g (shrinkMap x₀ κ y) - g y‖) (𝓝 1)
        (𝓝 (∫ _ : F, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        ((Metric.closedBall x₀ (2 * M')).indicator fun _ : F ↦ 2 * C) ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun κ ↦
          ((hg_cont.comp (continuous_shrinkMap x₀ κ)).sub hg_cont).norm.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
          with κ hκ
        refine Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        by_cases hy : y ∈ Metric.closedBall x₀ (2 * M')
        · rw [Set.indicator_of_mem hy]
          linarith [norm_sub_le (g (shrinkMap x₀ κ y)) (g y), hC (shrinkMap x₀ κ y), hC y]
        · rw [Set.indicator_of_notMem hy]
          have hy_gt : 2 * M' < ‖y - x₀‖ := by simpa [mem_closedBall, dist_eq_norm] using hy
          have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
            have := hM hmem; rw [mem_closedBall, dist_eq_norm] at this; linarith [le_max_left M 1]
          have hgκy : g (shrinkMap x₀ κ y) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
            have h1 := hM hmem
            rw [mem_closedBall, dist_eq_norm, shrinkMap_def, add_sub_cancel_left,
              norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hκ.1]))] at h1
            have hM_nn : 0 ≤ M :=
              (mul_nonneg (inv_nonneg.2 (by linarith [hκ.1])) (norm_nonneg _)).trans h1
            have hle : ‖y - x₀‖ ≤ κ * M := (inv_mul_le_iff₀ (by linarith [hκ.1])).1 h1
            nlinarith [hκ.2, le_max_left M 1, hM_nn]
          simp [hgy, hgκy]
      · refine Eventually.of_forall fun y ↦ ?_
        have h1 : Tendsto (fun κ : ℝ ↦ shrinkMap x₀ κ y) (𝓝 1) (𝓝 y) := by
          have hcont : ContinuousAt (fun κ : ℝ ↦ x₀ + κ⁻¹ • (y - x₀)) 1 := by
            fun_prop (disch := norm_num)
          simpa [shrinkMap_def] using hcont.tendsto
        simpa using ((hg_cont.tendsto y).comp h1 |>.sub (tendsto_const_nhds (x := g y))).norm
    simpa only [integral_zero] using hlim0
  have hpow_lim : Tendsto (fun κ : ℝ ↦ κ ^ Module.finrank ℝ F) (𝓝 1) (𝓝 (1 : ℝ)) := by
    simpa using (continuous_pow (Module.finrank ℝ F)).tendsto (1 : ℝ)
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1),
    hpow_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    (Metric.tendsto_nhds.1 hg_lim) (ε / 4) (by positivity)] with κ hκ_pos hκ_pow hg_small
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hg_small ⊢
  have hwκ := integrable_comp_shrinkMap (x₀ := x₀) hκ_pos hw
  have hgκ := integrable_comp_shrinkMap (x₀ := x₀) hκ_pos hg_int
  have h1i : Integrable (fun y ↦ ‖w (shrinkMap x₀ κ y) - g (shrinkMap x₀ κ y)‖) volume :=
    (hwκ.sub hgκ).norm
  have h2i : Integrable (fun y ↦ ‖g (shrinkMap x₀ κ y) - g y‖) volume := (hgκ.sub hg_int).norm
  have h3i : Integrable (fun y ↦ ‖g y - w y‖) volume := (hg_int.sub hw).norm
  have h12 : Integrable (fun y ↦ ‖w (shrinkMap x₀ κ y) - g (shrinkMap x₀ κ y)‖ +
      ‖g (shrinkMap x₀ κ y) - g y‖) volume := h1i.add h2i
  have htri : ∫ y, ‖w (shrinkMap x₀ κ y) - w y‖ ≤
      (∫ y, ‖w (shrinkMap x₀ κ y) - g (shrinkMap x₀ κ y)‖) +
      (∫ y, ‖g (shrinkMap x₀ κ y) - g y‖) + (∫ y, ‖g y - w y‖) := by
    rw [← integral_add h1i h2i, ← integral_add h12 h3i]
    refine integral_mono (hwκ.sub hw).norm (h12.add h3i) fun y ↦ ?_
    linarith [norm_sub_le_norm_sub_add_norm_sub (w (shrinkMap x₀ κ y)) (g (shrinkMap x₀ κ y)) (w y),
      norm_sub_le_norm_sub_add_norm_sub (g (shrinkMap x₀ κ y)) (g y) (w y)]
  have hscale : ∫ y, ‖w (shrinkMap x₀ κ y) - g (shrinkMap x₀ κ y)‖ =
      κ ^ Module.finrank ℝ F * ∫ z, ‖w z - g z‖ := by
    simpa [smul_eq_mul] using integral_comp_shrinkMap (x₀ := x₀) hκ_pos (fun z ↦ ‖w z - g z‖)
  have hgw' : ∫ y, ‖g y - w y‖ ≤ ε / 4 := by simpa only [norm_sub_rev] using hgw
  have hmul : κ ^ Module.finrank ℝ F * ∫ z, ‖w z - g z‖ ≤ 2 * (ε / 4) :=
    mul_le_mul hκ_pow.le hgw (integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num)
  linarith

private theorem tendsto_integral_norm_conv_sub [CompleteSpace G] {w : F → G}
    (hw : Integrable w volume) :
    Tendsto (fun δ : ℝ ↦ ∫ x, ‖(∫ y, mollifierScale (stdMollifier F) δ y • w (x - y)) - w x‖)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have htrans : Tendsto (fun h : F ↦ ∫ x, ‖w (x - h) - w x‖) (𝓝 0) (𝓝 0) := by
    have h1 := (memLp_one_iff_integrable.2 hw).tendsto_eLpNorm_comp_add_sub
      (mu := volume) ENNReal.one_ne_top
    have hneg : Tendsto (fun h : F ↦ -h) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : F)
    have h2 : Tendsto (fun h : F ↦ (eLpNorm (fun x ↦ w (x + (-h)) - w x) 1 volume).toReal)
        (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp hneg)
    refine h2.congr fun h ↦ ?_
    have hint : Integrable (fun x ↦ w (x - h) - w x) volume := (hw.comp_sub_right h).sub hw
    rw [show (fun x ↦ w (x + (-h)) - w x) = fun x ↦ w (x - h) - w x from
      funext fun _ ↦ by simp [sub_eq_add_neg],
      eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.1 htrans (ε / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hη_pos] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hρ_int := integrable_mollifierScale_stdMollifier (F := F) hδ.1
  have hρ_one := integral_mollifierScale_stdMollifier (F := F) hδ.1
  set ρδ : F → ℝ := mollifierScale (stdMollifier F) δ
  have hρ_nn : ∀ y, 0 ≤ ρδ y := mollifierScale_nonneg hδ.1 stdMollifier_nonneg
  have hconv_int : Integrable (fun x ↦ ∫ y, ρδ y • w (x - y)) volume :=
    (hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hw).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hprod_int : Integrable (Function.uncurry fun x y : F ↦ ρδ y * ‖w (x - y) - w x‖)
      (volume.prod volume) := by
    have h1 : Integrable (Function.uncurry fun x y : F ↦ ρδ y * ‖w (x - y)‖)
        (volume.prod volume) := by
      have hmp : MeasurePreserving (fun p : F × F ↦ (p.2, p.1 - p.2))
          (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap.comp (measurePreserving_sub_prod volume volume)
      refine (hmp.integrable_comp_of_integrable (hρ_int.norm.mul_prod hw.norm)).congr
        (Eventually.of_forall fun p ↦ ?_)
      simp [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (hρ_nn _)]
    have h2 : Integrable (Function.uncurry fun x y : F ↦ ρδ y * ‖w x‖) (volume.prod volume) :=
      (hw.norm.mul_prod hρ_int).congr (Eventually.of_forall fun p ↦ by
        simp [Function.uncurry, mul_comm])
    refine (h1.add h2).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (hρ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((hw.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)).sub
          (hw.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).norm
    · dsimp only [Function.uncurry, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nn _) (norm_nonneg _)), ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hρ_nn _)
  have hpt_ae : ∀ᵐ x ∂volume, ‖(∫ y, ρδ y • w (x - y)) - w x‖ ≤
      ∫ y, ρδ y * ‖w (x - y) - w x‖ := by
    filter_upwards [hρ_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hw] with x hce
    have hce_int : Integrable (fun y ↦ ρδ y • w (x - y)) volume := hce.integrable
    have hsub : (∫ y, ρδ y • w (x - y)) - w x = ∫ y, ρδ y • (w (x - y) - w x) := by
      have hconst : w x = ∫ y, ρδ y • w x := by rw [integral_smul_const, hρ_one, one_smul]
      conv_lhs => rw [hconst]
      rw [← integral_sub hce_int (hρ_int.smul_const (w x))]; simp_rw [smul_sub]
    rw [hsub]
    exact (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <|
      Eventually.of_forall fun y ↦ by
        dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ_nn _)]
  have hbound : ∫ x, ‖(∫ y, ρδ y • w (x - y)) - w x‖ ≤ ε / 2 := calc
    ∫ x, ‖(∫ y, ρδ y • w (x - y)) - w x‖
        ≤ ∫ x, ∫ y, ρδ y * ‖w (x - y) - w x‖ :=
          integral_mono_ae (hconv_int.sub hw).norm hprod_int.integral_prod_left hpt_ae
    _ = ∫ y, ∫ x, ρδ y * ‖w (x - y) - w x‖ := integral_integral_swap hprod_int
    _ = ∫ y, ρδ y * ∫ x, ‖w (x - y) - w x‖ :=
          integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul _ _)
    _ ≤ ∫ y, ρδ y * (ε / 2) := by
          refine integral_mono (hprod_int.integral_prod_right.congr
            (Eventually.of_forall fun y ↦ by
              dsimp only [Function.uncurry]; exact integral_const_mul _ _))
            (hρ_int.mul_const (ε / 2)) fun y ↦ ?_
          by_cases hy : y ∈ tsupport ρδ
          · have hy_norm : ‖y‖ < η := by
              have hle := tsupport_mollifierScale_stdMollifier_subset hδ.1 hy
              rw [mem_closedBall, dist_zero_right] at hle; linarith [hδ.1, hδ.2]
            have hty := hη (by simpa [dist_zero_right] using hy_norm)
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hty
            exact mul_le_mul_of_nonneg_left hty.le (hρ_nn y)
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
    _ = ε / 2 := by rw [integral_mul_const, hρ_one, one_mul]
  linarith

/-- **$L^1$ convergence of shrinking mollifications (`lem:dec2`)**: for any `v ∈ L^1(U)`,
`∫ x in U, ‖S_δ v x - v x‖ → 0` as `δ → 0⁺`. -/
theorem tendsto_shrinkingMollify_L1 [CompleteSpace G] {U : Set F} {x₀ : F} {R : ℝ} {v : F → G}
    (hU : MeasurableSet U) (hR : 0 < R) (hv : IntegrableOn v U volume) :
    Tendsto (fun δ : ℝ ↦ ∫ x in U, ‖shrinkingMollify U x₀ R δ v x - v x‖) (𝓝[>] 0) (𝓝 0) := by
  set w : F → G := U.indicator v
  have hw : Integrable w volume := (integrable_indicator_iff hU).2 hv
  have hsp : Tendsto (fun δ : ℝ ↦ shrinkParam R δ) (𝓝[>] 0) (𝓝 1) := by
    simp_rw [shrinkParam_def]
    have : Continuous fun δ : ℝ ↦ 1 - δ / R := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun δ : ℝ ↦ ∫ y, ‖w (shrinkMap x₀ (shrinkParam R δ) y) - w y‖)
      (𝓝[>] 0) (𝓝 0) := (tendsto_integral_norm_comp_shrinkMap_sub (x₀ := x₀) hw).comp hsp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ setIntegral_nonneg hU fun _ _ ↦ norm_nonneg _)
    ?_ (by simpa using h1.add (tendsto_integral_norm_conv_sub hw))
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  set ρδ : F → ℝ := mollifierScale (stdMollifier F) δ
  have hwκ := integrable_comp_shrinkMap (x₀ := x₀) (shrinkParam_pos hR hδ.2) hw
  have hρ_int : Integrable ρδ volume := integrable_mollifierScale_stdMollifier (F := F) hδ.1
  have hS_int : Integrable (shrinkingMollify U x₀ R δ v) volume :=
    (hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hwκ).congr
      (Eventually.of_forall fun x ↦ by
        simp [shrinkingMollify_eq_integral_sub, convolution_def, w, ρδ])
  have hC_int : Integrable (fun x ↦ ∫ y, ρδ y • w (x - y)) volume :=
    (hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hw).congr
      (Eventually.of_forall fun _ ↦ rfl)
  set d : F → G := fun y ↦ w (shrinkMap x₀ (shrinkParam R δ) y) - w y
  have hd : Integrable d volume := hwκ.sub hw
  have hdiff_ae : (fun x ↦ shrinkingMollify U x₀ R δ v x - ∫ y, ρδ y • w (x - y)) =ᵐ[volume]
      (ρδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] d) := by
    filter_upwards [hρ_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hwκ,
      hρ_int.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hw] with x hx1 hx2
    have h1i : Integrable (fun y ↦ ρδ y • U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y)))
        volume := hx1.integrable
    have h2i : Integrable (fun y ↦ ρδ y • w (x - y)) volume := hx2.integrable
    rw [shrinkingMollify_eq_integral_sub, convolution_def, ← integral_sub h1i h2i]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [d, w, ρδ, smul_sub])
  have hbound_S : ∫ x, ‖shrinkingMollify U x₀ R δ v x - ∫ y, ρδ y • w (x - y)‖ ≤ ∫ x, ‖d x‖ := by
    have hj := (convexOn_id (convex_Ici (0 : ℝ))).lintegral_ofReal_map_norm_convolution_le
      (μ := volume) monotoneOn_id
      (Eventually.of_forall (mollifierScale_nonneg hδ.1 stdMollifier_nonneg))
      (integral_mollifierScale_stdMollifier hδ.1) hd.aestronglyMeasurable
    have hconv_d := hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hd
    simp only [id_eq] at hj
    rw [← ofReal_integral_eq_lintegral_ofReal hconv_d.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hd.norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)] at hj
    exact (integral_congr_ae (hdiff_ae.mono fun _ hx ↦ congrArg norm hx)).trans_le hj
  have hSC : Integrable (fun x ↦ ‖shrinkingMollify U x₀ R δ v x - ∫ y, ρδ y • w (x - y)‖) volume :=
    (hS_int.sub hC_int).norm
  have hCw : Integrable (fun x ↦ ‖(∫ y, ρδ y • w (x - y)) - w x‖) volume := (hC_int.sub hw).norm
  have hstep : ∫ x, ‖shrinkingMollify U x₀ R δ v x - w x‖ ≤
      (∫ x, ‖shrinkingMollify U x₀ R δ v x - ∫ y, ρδ y • w (x - y)‖) +
      ∫ x, ‖(∫ y, ρδ y • w (x - y)) - w x‖ := by
    rw [← integral_add hSC hCw]
    exact integral_mono (hS_int.sub hw).norm (hSC.add hCw)
      fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc ∫ x in U, ‖shrinkingMollify U x₀ R δ v x - v x‖
      = ∫ x in U, ‖shrinkingMollify U x₀ R δ v x - w x‖ :=
        setIntegral_congr_fun hU fun x hx ↦ by simp [w, Set.indicator_of_mem hx]
    _ ≤ ∫ x, ‖shrinkingMollify U x₀ R δ v x - w x‖ :=
        setIntegral_le_integral (hS_int.sub hw).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ _ := hstep.trans (by gcongr)

/-- **Convergence in measure of shrinking mollifications (`lem:dec2`)**: for any `v ∈ L^1(U)`,
`S_δ v → v` in measure on `U` as `δ → 0⁺`. -/
theorem tendstoInMeasure_shrinkingMollify [CompleteSpace G] {U : Set F} {x₀ : F} {R : ℝ} {v : F → G}
    (hU : MeasurableSet U) (hR : 0 < R) (hv : IntegrableOn v U volume) :
    TendstoInMeasure (volume.restrict U) (fun δ : ℝ ↦ shrinkingMollify U x₀ R δ v) (𝓝[>] 0) v := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := (1 : ℝ≥0∞)) one_ne_zero ?_
  have hofReal : Tendsto (fun δ : ℝ ↦
      ENNReal.ofReal (∫ x in U, ‖shrinkingMollify U x₀ R δ v x - v x‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_shrinkingMollify_L1 (x₀ := x₀) hU hR hv)
  refine hofReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with δ hδ
  have hS_int : IntegrableOn (shrinkingMollify U x₀ R δ v) U volume :=
    (((integrable_mollifierScale_stdMollifier (F := F) hδ.1).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_comp_shrinkMap (x₀ := x₀) (shrinkParam_pos hR hδ.2)
        ((integrable_indicator_iff hU).2 hv))).congr
      (Eventually.of_forall fun x ↦ by
        simp [shrinkingMollify_eq_integral_sub, convolution_def])).integrableOn
  have hsub : IntegrableOn (fun x ↦ shrinkingMollify U x₀ R δ v x - v x) U volume := hS_int.sub hv
  rw [show eLpNorm (shrinkingMollify U x₀ R δ v - v) 1 (volume.restrict U) =
      eLpNorm (fun x ↦ shrinkingMollify U x₀ R δ v x - v x) 1 (volume.restrict U) from rfl,
    eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_eNorm hsub]

/-! ### Gradient `L^∞` bounds (`lem:dec1`) -/

private theorem gradient_shrinkingMollify_eq_integral {U : Set F} {x₀ : F} {R δ : ℝ} {v : F → ℝ}
    (hδ : 0 < δ) (hloc : LocallyIntegrable
      (fun y ↦ U.indicator v (shrinkMap x₀ (shrinkParam R δ) y)) volume) (x : F) :
    gradient (shrinkingMollify U x₀ R δ v) x =
      ∫ y, U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y)) •
        gradient (mollifierScale (stdMollifier F) δ) y := by
  have hfderiv := (hasCompactSupport_mollifierScale hasCompactSupport_stdMollifier
    hδ.ne').hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hloc
    ((contDiff_mollifierScale contDiff_stdMollifier δ).of_le (by simp)) x
  rw [← shrinkingMollify_eq_convolution] at hfderiv
  have hgrad_cont : Continuous (gradient (mollifierScale (stdMollifier F) δ)) :=
    (contDiff_mollifierScale contDiff_stdMollifier δ).continuous_gradient (by simp)
  have hgrad_cpt : HasCompactSupport (gradient (mollifierScale (stdMollifier F) δ)) :=
    (hasCompactSupport_mollifierScale hasCompactSupport_stdMollifier hδ.ne').gradient
  have hint : Integrable (fun y ↦ U.indicator v (shrinkMap x₀ (shrinkParam R δ) y) •
      gradient (mollifierScale (stdMollifier F) δ) (x - y)) volume :=
    (hgrad_cpt.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc hgrad_cont x).integrable
  apply (InnerProductSpace.toDual ℝ F).injective
  rw [gradient, LinearIsometryEquiv.apply_symm_apply, hfderiv.fderiv, convolution_def]
  have hrew : ∀ y : F, (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip.precompR F)
      (U.indicator v (shrinkMap x₀ (shrinkParam R δ) y)))
      (fderiv ℝ (mollifierScale (stdMollifier F) δ) (x - y)) =
      InnerProductSpace.toDual ℝ F (U.indicator v (shrinkMap x₀ (shrinkParam R δ) y) •
        gradient (mollifierScale (stdMollifier F) δ) (x - y)) := fun y ↦ by
    ext w
    simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, RCLike.conj_to_real, gradient, InnerProductSpace.toDual_symm_apply, mul_comm]
  simp_rw [hrew]
  let Ldual : F →L[ℝ] StrongDual ℝ F :=
    (InnerProductSpace.toDual ℝ F).toContinuousLinearEquiv.toContinuousLinearMap
  have hL := Ldual.integral_comp_comm hint
  simp only [Ldual, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe] at hL
  rw [hL]
  congr 1
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun y ↦ U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y)) •
      gradient (mollifierScale (stdMollifier F) δ) y) volume x

/-- **Gradient `L^∞` bound for bounded functions (`lem:dec1`, eq. `eq:inqLinf`)**:
if `|v z| ≤ M` almost everywhere on `U`, then `‖∇(S_δ v) x‖ ≤ δ⁻¹ * M * ∫ ‖∇ ρ‖`. -/
theorem norm_gradient_shrinkingMollify_le_of_bdd {U : Set F} {x₀ : F} {R δ M : ℝ} {v : F → ℝ}
    (hU : MeasurableSet U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R) (hM : 0 ≤ M)
    (hvm : AEStronglyMeasurable v (volume.restrict U))
    (hv : ∀ᵐ z ∂volume.restrict U, |v z| ≤ M) (x : F) :
    ‖gradient (shrinkingMollify U x₀ R δ v) x‖ ≤
      δ⁻¹ * M * ∫ y, ‖gradient (stdMollifier F) y‖ := by
  have hκ : 0 < shrinkParam R δ := shrinkParam_pos hR hδR
  have hbound : ∀ᵐ z ∂volume, ‖U.indicator v z‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' hU).1 hv] with z hz
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU, Real.norm_eq_abs]; exact hz hzU
    · rw [Set.indicator_of_notMem hzU, norm_zero]; exact hM
  have hloc := locallyIntegrable_comp_shrinkMap (x₀ := x₀) hκ
    ((memLp_top_of_bound ((aestronglyMeasurable_indicator_iff hU).2 hvm) M hbound).locallyIntegrable
      le_top)
  rw [gradient_shrinkingMollify_eq_integral hδ hloc x]
  have hgrad_int : Integrable (gradient (mollifierScale (stdMollifier F) δ)) volume :=
    ((contDiff_mollifierScale contDiff_stdMollifier δ).continuous_gradient
      (by simp)).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScale hasCompactSupport_stdMollifier hδ.ne').gradient
  have hqmp := quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure F) x
  have hcomp_bound : ∀ᵐ y ∂volume,
      ‖U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y))‖ ≤ M :=
    hqmp.ae (ae_comp_shrinkMap (x₀ := x₀) hκ hbound)
  have hint_prod : Integrable (fun y ↦ U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y)) •
      gradient (mollifierScale (stdMollifier F) δ) y) volume :=
    (hgrad_int.norm.const_mul M).mono'
      ((hloc.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).smul
        hgrad_int.aestronglyMeasurable)
      (hcomp_bound.mono fun _ hy ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  calc ‖∫ y, U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y)) •
        gradient (mollifierScale (stdMollifier F) δ) y‖
      ≤ ∫ y, ‖U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y)) •
          gradient (mollifierScale (stdMollifier F) δ) y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, M * ‖gradient (mollifierScale (stdMollifier F) δ) y‖ :=
        integral_mono_ae hint_prod.norm (hgrad_int.norm.const_mul M)
          (hcomp_bound.mono fun _ hy ↦ by
            dsimp only; rw [norm_smul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    _ = M * ∫ y, ‖gradient (mollifierScale (stdMollifier F) δ) y‖ := integral_const_mul M _
    _ = δ⁻¹ * M * ∫ y, ‖gradient (stdMollifier F) y‖ := by
        rw [integral_norm_gradient_mollifierScale (contDiff_stdMollifier.of_le (by simp)) hδ]; ring

/-- **Gradient `L^∞` bound for Hölder zero-extended functions (`lem:dec1`, eq. `eq:inqH`)**:
if `U.indicator v` is globally `γ`-Hölder with constant `C`, then
`‖∇(S_δ v) x‖ ≤ (δ ^ (γ - 1) / κ_δ ^ γ) * C * ∫ ‖∇ ρ‖`. -/
theorem norm_gradient_shrinkingMollify_le_of_holder {U : Set F} {x₀ : F} {R δ γ C : ℝ}
    {v : F → ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hH : ∀ x y : F, |U.indicator v x - U.indicator v y| ≤ C * ‖x - y‖ ^ γ) (x : F) :
    ‖gradient (shrinkingMollify U x₀ R δ v) x‖ ≤
      (δ ^ (γ - 1) / (shrinkParam R δ) ^ γ) * C * ∫ y, ‖gradient (stdMollifier F) y‖ := by
  set κ : ℝ := shrinkParam R δ
  set w : F → ℝ := U.indicator v
  set g : F → F := gradient (mollifierScale (stdMollifier F) δ)
  have hκ : 0 < κ := shrinkParam_pos hR hδR
  have hw_cont : Continuous w := Metric.continuous_iff.2 fun a ε hε ↦ by
    by_cases hC0 : C = 0
    · exact ⟨1, zero_lt_one, fun b _ ↦ by
        have := hH b a; rw [hC0, zero_mul] at this; rw [Real.dist_eq]; linarith⟩
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      refine ⟨(ε / (2 * C)) ^ γ⁻¹, Real.rpow_pos_of_pos (by positivity) _, fun b hb ↦ ?_⟩
      rw [Real.dist_eq]; rw [dist_eq_norm] at hb
      calc |w b - w a| ≤ C * ‖b - a‖ ^ γ := hH b a
        _ ≤ C * ((ε / (2 * C)) ^ γ⁻¹) ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hb.le hγ.le) hC
        _ = ε / 2 := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one]
            field_simp [hC_pos.ne']
        _ < ε := by linarith
  rw [gradient_shrinkingMollify_eq_integral hδ
    (locallyIntegrable_comp_shrinkMap (x₀ := x₀) hκ hw_cont.locallyIntegrable) x]
  have hg_cont : Continuous g :=
    (contDiff_mollifierScale contDiff_stdMollifier δ).continuous_gradient (by simp)
  have hg_cpt : HasCompactSupport g :=
    (hasCompactSupport_mollifierScale hasCompactSupport_stdMollifier hδ.ne').gradient
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_cpt
  have hzero : ∫ y, w (shrinkMap x₀ κ x) • g y = 0 := by
    rw [integral_smul, integral_gradient_mollifierScale_stdMollifier hδ, smul_zero]
  have hint1 : Integrable (fun y ↦ w (shrinkMap x₀ κ (x - y)) • g y) volume :=
    ((hw_cont.comp ((continuous_shrinkMap x₀ κ).comp (continuous_const.sub continuous_id))).smul
      hg_cont).integrable_of_hasCompactSupport hg_cpt.smul_left
  have hint2 : Integrable (fun y ↦ w (shrinkMap x₀ κ x) • g y) volume := hg_int.smul _
  have hsub_eq : ∫ y, w (shrinkMap x₀ κ (x - y)) • g y =
      ∫ y, (w (shrinkMap x₀ κ (x - y)) - w (shrinkMap x₀ κ x)) • g y := by
    rw [← sub_zero (∫ y, w (shrinkMap x₀ κ (x - y)) • g y), ← hzero, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ (sub_smul _ _ _).symm)
  rw [hsub_eq]
  have hpt : ∀ y : F, ‖(w (shrinkMap x₀ κ (x - y)) - w (shrinkMap x₀ κ x)) • g y‖ ≤
      (C * (δ / κ) ^ γ) * ‖g y‖ := fun y ↦ by
    by_cases hy : y ∈ tsupport (mollifierScale (stdMollifier F) δ)
    · have hy_norm : ‖y‖ ≤ δ := by
        have h1 := tsupport_mollifierScale_stdMollifier_subset hδ hy
        rw [mem_closedBall, dist_zero_right] at h1; linarith
      have hdist : ‖shrinkMap x₀ κ (x - y) - shrinkMap x₀ κ x‖ ≤ δ / κ := by
        rw [show shrinkMap x₀ κ (x - y) - shrinkMap x₀ κ x = -(κ⁻¹ • y) by
          simp only [shrinkMap_def]; module,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hy_norm (inv_pos.2 hκ).le
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hH _ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hdist hγ.le) hC)) (norm_nonneg _)
    · simp [g, TauCeti.gradient_of_notMem_tsupport hy]
  calc ‖∫ y, (w (shrinkMap x₀ κ (x - y)) - w (shrinkMap x₀ κ x)) • g y‖
      ≤ ∫ y, ‖(w (shrinkMap x₀ κ (x - y)) - w (shrinkMap x₀ κ x)) • g y‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * (δ / κ) ^ γ) * ‖g y‖ :=
        integral_mono ((hint1.sub hint2).congr
          (Eventually.of_forall fun _ ↦ (sub_smul _ _ _).symm)).norm
          (hg_int.norm.const_mul _) hpt
    _ = (δ ^ (γ - 1) / κ ^ γ) * C * ∫ y, ‖gradient (stdMollifier F) y‖ := by
        rw [integral_const_mul,
          integral_norm_gradient_mollifierScale (contDiff_stdMollifier.of_le (by simp)) hδ,
          Real.div_rpow hδ.le hκ.le, Real.rpow_sub hδ, Real.rpow_one]; ring

/-! ### Pointwise Jensen inequality -/

/-- **Pointwise Jensen inequality for `S_δ`**: if `Φ` is convex and monotone on `[0, ∞)` with
`Φ 0 = 0`, then `Φ ‖S_δ v x‖ ≤ S_δ (Φ ∘ ‖v ·‖) x` at every point `x`. -/
theorem convex_comp_norm_shrinkingMollify_le {U : Set F} {x₀ : F} {R δ : ℝ} {v : F → G}
    {Φ : ℝ → ℝ} (hU : MeasurableSet U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R)
    (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) (hΦm : MonotoneOn Φ (Set.Ici 0)) (hΦ0 : Φ 0 = 0)
    (hv : IntegrableOn v U volume) (hΦv : IntegrableOn (fun z ↦ Φ ‖v z‖) U volume) (x : F) :
    Φ ‖shrinkingMollify U x₀ R δ v x‖ ≤ shrinkingMollify U x₀ R δ (fun z ↦ Φ ‖v z‖) x := by
  have hκ : 0 < shrinkParam R δ := shrinkParam_pos hR hδR
  set w : F → G := fun y ↦ U.indicator v (shrinkMap x₀ (shrinkParam R δ) y)
  have hw_int : Integrable w volume :=
    integrable_comp_shrinkMap hκ ((integrable_indicator_iff hU).2 hv)
  have hΦw_eq : ∀ y : F,
      Φ ‖w y‖ = U.indicator (fun z ↦ Φ ‖v z‖) (shrinkMap x₀ (shrinkParam R δ) y) := fun y ↦ by
    by_cases hy : shrinkMap x₀ (shrinkParam R δ) y ∈ U <;> simp [w, hy, hΦ0]
  have hΦw_int : Integrable (fun y ↦ Φ ‖w y‖) volume := by
    simp_rw [hΦw_eq]; exact integrable_comp_shrinkMap hκ ((integrable_indicator_iff hU).2 hΦv)
  have hρ_nn := mollifierScale_nonneg (ρ := stdMollifier F) hδ stdMollifier_nonneg
  have hΦ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Φ t := fun t ht ↦ hΦ0 ▸ hΦm (le_refl 0) ht ht
  have hjensen := hΦ.ofReal_map_norm_convolution_le_lintegral (μ := volume) hΦm
    (Eventually.of_forall hρ_nn) (integral_mollifierScale_stdMollifier hδ)
    hw_int.aestronglyMeasurable x
  rw [show (mollifierScale (stdMollifier F) δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x =
    shrinkingMollify U x₀ R δ v x by rw [convolution_def, shrinkingMollify_eq_integral_sub]; rfl]
    at hjensen
  have hρ_cont : Continuous (mollifierScale (stdMollifier F) δ) :=
    (contDiff_mollifierScale (contDiff_stdMollifier (F := F)) δ).continuous
  have hprod_int : Integrable (fun y ↦ mollifierScale (stdMollifier F) δ y * Φ ‖w (x - y)‖)
      volume := by
    obtain ⟨B, hB⟩ := (hasCompactSupport_mollifierScale (hasCompactSupport_stdMollifier (F := F))
      hδ.ne').exists_bound_of_continuous hρ_cont
    exact ((hΦw_int.comp_sub_left x).norm.const_mul B).mono'
      (hρ_cont.aestronglyMeasurable.mul (hΦw_int.comp_sub_left x).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))
  have hlhs_rhs : ∫⁻ y, ENNReal.ofReal (mollifierScale (stdMollifier F) δ y) *
        ENNReal.ofReal (Φ ‖w (x - y)‖) =
      ENNReal.ofReal (shrinkingMollify U x₀ R δ (fun z ↦ Φ ‖v z‖) x) := by
    rw [shrinkingMollify_eq_integral_sub]; simp_rw [smul_eq_mul, ← hΦw_eq]
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int
      (Eventually.of_forall fun y ↦ mul_nonneg (hρ_nn y) (hΦ_nn _ (norm_nonneg _)))]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hρ_nn y)).symm
  rw [hlhs_rhs] at hjensen
  exact (ENNReal.ofReal_le_ofReal_iff (by
    rw [shrinkingMollify_eq_integral_sub]
    exact integral_nonneg fun y ↦ mul_nonneg (hρ_nn y)
      (by rw [← hΦw_eq]; exact hΦ_nn _ (norm_nonneg _)))).1 hjensen

end ShrinkingMollify

/-! ### Zero-extension Hölder continuity and boundary vanishing -/

section ZeroExtensionAndTrace

/-- **Zero-extension preserves Hölder continuity when `g` vanishes on `frontier U`.** -/
theorem holder_indicator_of_frontier_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {γ C : ℝ} {g : E → ℝ} (hU : IsOpen U) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hg : ContinuousOn g (closure U))
    (hH : ∀ x ∈ U, ∀ y ∈ U, |g x - g y| ≤ C * ‖x - y‖ ^ γ)
    (hbd : ∀ x ∈ frontier U, g x = 0) (x y : E) :
    |U.indicator g x - U.indicator g y| ≤ C * ‖x - y‖ ^ γ := by
  have hH_cl : ∀ a ∈ closure U, ∀ b ∈ closure U, |g a - g b| ≤ C * ‖a - b‖ ^ γ := fun a ha b hb ↦ by
    obtain ⟨u, huU, hu⟩ := mem_closure_iff_seq_limit.1 ha
    obtain ⟨v, hvU, hv⟩ := mem_closure_iff_seq_limit.1 hb
    have hgu := (hg a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
      (Eventually.of_forall fun n ↦ subset_closure (huU n)))
    have hgv := (hg b hb).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv
      (Eventually.of_forall fun n ↦ subset_closure (hvU n)))
    exact le_of_tendsto_of_tendsto' (hgu.sub hgv).abs
      (tendsto_const_nhds.mul ((hu.sub hv).norm.rpow_const (Or.inr hγ.le)))
      fun n ↦ hH (u n) (huU n) (v n) (hvU n)
  have hcross : ∀ a ∈ U, ∀ b, b ∉ U → |g a| ≤ C * ‖a - b‖ ^ γ := fun a ha b hb ↦ by
    let seg : ℝ → E := fun t ↦ (1 - t) • a + t • b
    have hseg_cont : Continuous seg := by fun_prop
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∉ U}
    have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [seg] using hb⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t₀ : ℝ := sInf S
    have ht₀S : t₀ ∈ S :=
      (isClosed_Icc.inter (hU.isClosed_compl.preimage hseg_cont)).csInf_mem ⟨1, h1S⟩ hS_bdd
    have ht₀_pos : 0 < t₀ :=
      lt_of_le_of_ne ht₀S.1.1 fun h0 ↦ (h0 ▸ ht₀S).2 (by simpa [seg] using ha)
    have hcl : seg t₀ ∈ closure U := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ seg (t₀ * (1 - 1 / ((n : ℝ) + 2))), fun n ↦ ?_, ?_⟩
      · have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have hlt : t₀ * (1 - 1 / ((n : ℝ) + 2)) < t₀ := by nlinarith
        by_contra hnot
        exact absurd (csInf_le hS_bdd ⟨⟨by nlinarith, hlt.le.trans ht₀S.1.2⟩, hnot⟩) (not_le.2 hlt)
      · have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two] using
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        exact (hseg_cont.tendsto t₀).comp <| by
          simpa using (tendsto_const_nhds (x := t₀)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
    have hgz : g (seg t₀) = 0 := hbd (seg t₀) (hU.frontier_eq.symm ▸ ⟨hcl, ht₀S.2⟩)
    have hdist : ‖a - seg t₀‖ ≤ ‖a - b‖ := by
      rw [show a - seg t₀ = t₀ • (a - b) by simp only [seg]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₀S.1.2
    calc |g a| = |g a - g (seg t₀)| := by rw [hgz, sub_zero]
      _ ≤ C * ‖a - seg t₀‖ ^ γ := hH_cl a (subset_closure ha) (seg t₀) hcl
      _ ≤ C * ‖a - b‖ ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hγ.le) hC
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]; exact hH x hx y hy
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, sub_zero]; exact hcross x hx y hy
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, zero_sub, abs_neg, norm_sub_rev]
    exact hcross y hy x hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, sub_self, abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Boundary vanishing of continuous `W^{1,p}_0` representatives on a bounded Lipschitz domain.**
If `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞`) agrees almost everywhere on `Ω` with a function `g` continuous
on `closure Ω`, then `g` vanishes identically on `frontier Ω`. -/
theorem continuousOn_closure_eq_zero_frontier_of_mem_w1p0
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {u : TauCeti.W1p0 volume Ω p} {g : WithLp 2 (ℝ × E) → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : TauCeti.W1p.value (u : TauCeti.W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set _)] g) :
    ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), g x = 0 := by
  have hae_g : g =ᵐ[(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))] 0 := by
    filter_upwards [TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb hg hu,
      Lp.eq_zero_iff_ae_eq_zero.1
        (TauCeti.W1p.w1p0Submodule_le_ker_frontierTrace hp hΩ hb u.property)]
      with _ hx1 hx2
    exact hx1.symm.trans hx2
  intro x hx; by_contra hgx
  obtain ⟨e, φ, a, b, hex, hchart⟩ :=
    (Set.isLipschitzDomainAtWith_iff ..).1 (((Set.isLipschitzDomainWith_iff ..).1 hΩ).2 x hx)
  let param : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (TauCeti.normalGraphEmbedding φ y)
  let S : Set E := TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b
  have hge_cont := hchart.lipschitzWith.normalGraphEmbedding.continuous
  have hS_open : IsOpen S := (TauCeti.isOpen_normalCylinder a b).preimage hge_cont
  have h0 : TauCeti.normalGraphEmbedding φ 0 = 0 :=
    (WithLp.ext_iff 2).2 <| Prod.ext (by simp [hchart.apply_zero]) (by simp)
  have h0S : (0 : E) ∈ S := by
    change TauCeti.normalGraphEmbedding φ 0 ∈ TauCeti.normalCylinder a b
    rw [h0]
    exact TauCeti.zero_mem_normalCylinder hchart.toIsLipschitzChart.height_pos
      hchart.toIsLipschitzChart.radius_pos
  have hg_comp_cont : ContinuousOn (g ∘ param) S :=
    hg.comp (e.symm.continuous.comp hge_cont).continuousOn fun y hy ↦
      frontier_subset_closure (hchart.image_boundaryParametrization.subset ⟨y, hy, rfl⟩).1
  have hparam0 : param 0 = x := by
    rw [show param 0 = e.symm (TauCeti.normalGraphEmbedding φ 0) from rfl, h0, ← hex,
      e.symm_apply_apply]
  have hpos : 0 < volume {y ∈ S | g (param y) ≠ 0} :=
    (ContinuousOn.isOpen_inter_preimage hg_comp_cont hS_open isOpen_ne).measure_pos volume
      ⟨0, h0S, by simp [hparam0, hgx]⟩
  have hae_patch : ∀ᵐ z ∂(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' TauCeti.normalCylinder a b),
      g (param (e z).snd) = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_g,
      ae_restrict_mem (TauCeti.measurableSet_frontier_inter_preimage_normalCylinder _ e a b)]
      with z hz hzP
    have hgr : TauCeti.normalGraphEmbedding φ (e z).snd = e z :=
      (WithLp.ext_iff 2).2 <| Prod.ext
        (by simpa using (hchart.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hzP.1 hzP.2).symm)
        (by simp)
    simpa only [param, hgr, e.symm_apply_apply, Pi.zero_apply] using hz
  have hzero : volume {y ∈ S | g (param y) ≠ 0} = 0 := by
    have hae_S := (hchart.ae_restrict_frontier_inter_iff (P := fun y ↦ g (param y) = 0)).1 hae_patch
    rw [ae_restrict_iff' hS_open.measurableSet, ae_iff] at hae_S
    convert hae_S using 2; ext y; simp [not_imp]
  exact hpos.ne' hzero

end ZeroExtensionAndTrace

end DoublePhase
