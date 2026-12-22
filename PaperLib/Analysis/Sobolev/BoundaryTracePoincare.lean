/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace

import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary-Trace Poincaré Inequalities on Bounded Lipschitz Domains

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module establishes
Ziemer's boundary-trace Poincaré inequality in norm, squared-norm, and integral forms on
preconnected nonempty bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$),
together with constant-function rigidity and the unit-ball sharpness witness showing that the
boundary-trace term cannot be omitted.

## Main results

* `PaperLib.Sobolev.eq_zero_of_gradient_eq_zero_of_frontierTraceEuclidL_eq_zero`:
  rigidity of trace-free Sobolev functions with vanishing weak gradient on preconnected nonempty
  bounded Lipschitz domains.
* `PaperLib.Sobolev.exists_norm_w1p_le_trace_add_grad`:
  norm-form boundary-trace Poincaré inequality
  $\|u\|_{W^{1,2}(\Omega)} \le C (\|\gamma u\|_{L^2(\partial\Omega)} + \|\nabla u\|_{L^2(\Omega)})$.
* `PaperLib.Sobolev.exists_norm_sq_w1p_le_trace_sq_add_grad_sq`:
  squared-norm boundary-trace Poincaré inequality
  $\|u\|_{W^{1,2}(\Omega)}^2 \le C (\|\gamma u\|_{L^2(\partial\Omega)}^2 +
  \|\nabla u\|_{L^2(\Omega)}^2)$.
* `PaperLib.Sobolev.exists_integral_sq_le_trace_sq_add_grad_sq`:
  integral-form boundary-trace Poincaré inequality
  $\int_\Omega u^2 \le C (\int_{\partial\Omega} (\gamma u)^2\,d\sigma +
  \int_\Omega \|\nabla u\|^2)$.
* `PaperLib.Sobolev.not_exists_norm_w1p_le_grad_ball`:
  sharpness witness on the unit ball $B(0, 1) \subseteq \mathbb{R}^d$ showing that the
  boundary-trace term cannot be dropped.

## References

* W. P. Ziemer, *Weakly Differentiable Functions*, Springer, 1989, Theorem 4.4.6,
  `doi:10.1007/978-1-4612-1015-3`.
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations*, Springer, 2011,
  `doi:10.1007/978-3-642-10455-8`.
* G. Ehrling, *On a type of eigenvalue problems for certain elliptic differential operators*,
  Math. Scand. 2 (1954), 267–285, `doi:10.7146/math.scand.a-10414`.
* Eduard Feireisl, Piotr Gwiazda, Agnieszka Swierczewska-Gwiazda, *Time periodic motion of
  temperature driven compressible fluids*, arXiv:2204.05374 (2022) (source licensed under CC BY
  4.0).
-/

noncomputable section

namespace PaperLib.Sobolev

open Bornology MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

section BoundaryTracePoincare

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a preconnected nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), a Sobolev function
`u ∈ W^{1,2}(Ω)` with vanishing weak gradient and vanishing Euclidean boundary trace is zero. -/
public theorem eq_zero_of_gradient_eq_zero_of_frontierTraceEuclidL_eq_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {u : W1p volume Ω 2} (hgrad : W1p.gradient u = 0)
    (htr : frontierTraceEuclidL hd hΩ u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have htr_const := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ continuousOn_const hc
  have hc0_ae : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
    htr_const.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp htr)
  have hc0 : c = 0 := by
    by_contra hne_c
    have hnull : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) univ = 0 := by
      simpa [hne_c] using ae_iff.mp hc0_ae
    have hpos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      ← euclideanSurfaceMeasure_univ] at hpos
    exact hpos.ne' hnull
  refine W1p.ext_value ?_
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [hc, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    with x hx h0
  rw [hx, hc0, h0, Pi.zero_apply]

/-- **Rellich--Kondrachov compactness of `W^{1,2}(Ω) → L²(Ω)`**: on any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), the value embedding `W1p.value` is a compact linear operator. -/
private theorem isCompactOperator_w1pValue_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
  obtain ⟨L, hLD, hbdd'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  exact W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv (Ω := Ω')
    hLD hbdd' e (e.toEquiv.image_eq_preimage_symm _)

/-- **Boundary-trace Poincaré inequality (norm form, Ziemer Theorem 4.4.6)**: on any preconnected
nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), there exists `C > 0` such that every
`u ∈ W^{1,2}(Ω)` satisfies `‖u‖ ≤ C * (‖γ u‖_{L²(∂Ω)} + ‖∇u‖_{L²(Ω)})`. -/
public theorem exists_norm_w1p_le_trace_add_grad (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ C * (‖frontierTraceEuclidL hd hΩ u‖ + ‖W1p.gradient u‖) := by
  let T : W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (frontierTraceEuclidL hd hΩ).prod W1p.gradient
  have hK := isCompactOperator_w1pValue_of_isBoundedLipschitzDomain hd hΩ
  have hbound : ∀ u : W1p volume Ω 2, ‖u‖ ≤ (1 : ℝ) * ‖T u‖ + ‖W1p.value u‖ := fun u ↦ by
    have hgrad : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply] using
        norm_snd_le (frontierTraceEuclidL hd hΩ u, W1p.gradient u)
    rw [one_mul]
    linarith [W1p.norm_le_norm_value_add_norm_gradient u]
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume Ω 2)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have htr : frontierTraceEuclidL hd hΩ u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, Prod.fst_zero] using congrArg Prod.fst hu
    have hgrad : W1p.gradient u = 0 := by
      simpa only [T, ContinuousLinearMap.prod_apply, Prod.snd_zero] using
        congrArg Prod.snd hu
    exact eq_zero_of_gradient_eq_zero_of_frontierTraceEuclidL_eq_zero hd hΩ hconn hne hgrad htr
  obtain ⟨c, hc, hce⟩ := T.exists_pos_mul_norm_le_of_compact_estimate (C := 1) hK hbound
    isClosed_univ hdisj
  refine ⟨c⁻¹, inv_pos.mpr hc, fun u ↦ ?_⟩
  rw [le_inv_mul_iff₀ hc]
  have hTu : ‖T u‖ ≤ ‖frontierTraceEuclidL hd hΩ u‖ + ‖W1p.gradient u‖ := by
    rw [show T u = (frontierTraceEuclidL hd hΩ u, W1p.gradient u) by
      simp only [T, ContinuousLinearMap.prod_apply], Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact (hce u Submodule.mem_top).trans hTu

/-- **Boundary-trace Poincaré inequality (squared-norm form)**: on any preconnected nonempty
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), there exists `C > 0` such that every `u ∈ W^{1,2}(Ω)`
satisfies `‖u‖² ≤ C * (‖γ u‖²_{L²(∂Ω)} + ‖∇u‖²_{L²(Ω)})`. -/
public theorem exists_norm_sq_w1p_le_trace_sq_add_grad_sq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ^ 2 ≤ C * (‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_norm_w1p_le_trace_add_grad hd hΩ hconn hne
  refine ⟨2 * C₀ ^ 2, by positivity, fun u ↦ ?_⟩
  have h1 : ‖u‖ ^ 2 ≤ (C₀ * (‖frontierTraceEuclidL hd hΩ u‖ + ‖W1p.gradient u‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) (hle u) 2
  have h2 : (‖frontierTraceEuclidL hd hΩ u‖ + ‖W1p.gradient u‖) ^ 2 ≤
      2 * (‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
    nlinarith [sq_nonneg (‖frontierTraceEuclidL hd hΩ u‖ - ‖W1p.gradient u‖)]
  calc ‖u‖ ^ 2
      ≤ C₀ ^ 2 * (‖frontierTraceEuclidL hd hΩ u‖ + ‖W1p.gradient u‖) ^ 2 := by
        simpa only [mul_pow] using h1
    _ ≤ C₀ ^ 2 * (2 * (‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg C₀)
    _ = 2 * C₀ ^ 2 * (‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by ring

/-- **Boundary-trace Poincaré inequality (integral form)**: on any preconnected nonempty bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), there exists `C > 0` such that every `u ∈ W^{1,2}(Ω)`
satisfies `∫_Ω u² ≤ C * (∫_{∂Ω} (γ u)² dσ + ∫_Ω ‖∇u‖²)`. -/
public theorem exists_integral_sq_le_trace_sq_add_grad_sq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (W1p.value u x) ^ 2 ≤
        C * (∫ x, (frontierTraceEuclidL hd hΩ u x) ^ 2 ∂(
            euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient u x‖ ^ 2) := by
  obtain ⟨C, hC, hsq⟩ := exists_norm_sq_w1p_le_trace_sq_add_grad_sq hd hΩ hconn hne
  refine ⟨C, hC, fun u ↦ ?_⟩
  have htr : ∫ x, (frontierTraceEuclidL hd hΩ u x) ^ 2 ∂(
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ‖frontierTraceEuclidL hd hΩ u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (frontierTraceEuclidL hd hΩ u)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [Real.norm_eq_abs, sq_abs])
  have hval : ‖W1p.value u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖W1p.gradient u‖]
  rw [W1p.integral_value_sq_eq_norm_value_sq, htr,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  exact hval.trans (hsq u)

/-- **Sharpness witness on the unit ball**: dropping the boundary-trace term from the
boundary-trace Poincaré inequality fails on `B(0, 1) ⊆ ℝ^d`, because the constant function `1`
belongs to `W^{1,2}(B(0, 1))` with positive norm and vanishing weak gradient. -/
public theorem not_exists_norm_w1p_le_grad_ball :
    ¬ ∃ C : ℝ, ∀ u : W1p volume
        (⟨ball (0 : EuclideanSpace ℝ (Fin d)) 1, isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin d))) 2,
        ‖u‖ ≤ C * ‖W1p.gradient u‖ := by
  rintro ⟨C, hC⟩
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simp [U, measure_ball_lt_top]⟩
  let u : W1p volume U 2 := W1p.const 1
  have hle : ‖u‖ ≤ 0 := by
    have h := hC u; rwa [W1p.gradient_const, norm_zero, mul_zero] at h
  have hu0 : u = 0 := norm_le_zero_iff.mp hle
  have hne : W1p.value u ≠ 0 :=
    W1p.value_const_ne_zero (nonempty_ball.mpr zero_lt_one) one_ne_zero
  exact hne (by rw [hu0, map_zero])

end BoundaryTracePoincare

end PaperLib.Sobolev

end
