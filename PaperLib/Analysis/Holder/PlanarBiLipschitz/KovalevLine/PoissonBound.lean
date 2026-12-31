/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Complex.HalfPlaneSpace.Hardy
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Poisson kernel norm at i

The exact improper rational integral and the Cayley change of variables yield the sharp
norm.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set MeasureTheory Complex
open TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

private lemma integral_poisson_I_sq :
    (∫ t : ℝ, upperHalfPlanePoissonKernel I t ^ 2) = 1 / (2 * Real.pi) := by
  have h := Complex.integral_inv_add_sq_sq 0 (a := 1) zero_lt_one
  have h0 : (∫ t : ℝ, (1 + t ^ 2)⁻¹ ^ 2) = Real.pi / 2 := by
    simpa [add_comm] using h
  have heq : (fun t : ℝ ↦ upperHalfPlanePoissonKernel I t ^ 2) =
      fun t ↦ (Real.pi⁻¹ ^ 2) * ((1 + t ^ 2)⁻¹ ^ 2) := by
    funext t
    rw [upperHalfPlanePoissonKernel_I, mul_inv_rev, mul_pow]
    ring
  rw [heq, integral_const_mul, h0]
  field_simp [Real.pi_ne_zero]

lemma poisson_I_l2_bound {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) (hn : ∀ t, 0 ≤ h t)
    (h2 : Integrable (fun t ↦ h t ^ 2)) :
    (∫ t : ℝ, upperHalfPlanePoissonKernel I t * h t) ≤
      Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (∫ t : ℝ, h t ^ 2) := by
  let K := upperHalfPlanePoissonKernel I
  have hk : AEStronglyMeasurable K volume :=
    (measurable_upperHalfPlanePoissonKernel I).aestronglyMeasurable
  have hk2 : Integrable (fun t ↦ K t ^ 2) := by
    apply Integrable.of_integral_ne_zero
    change (∫ t : ℝ, upperHalfPlanePoissonKernel I t ^ 2) ≠ 0
    rw [integral_poisson_I_sq]
    positivity
  have Kmem : MemLp K 2 volume := (memLp_two_iff_integrable_sq hk).mpr hk2
  have hmem : MemLp h 2 volume := (memLp_two_iff_integrable_sq hm).mpr h2
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have heK : MemLp K (ENNReal.ofReal 2) volume := by simpa using Kmem
  have heH : MemLp h (ENNReal.ofReal 2) volume := by simpa using hmem
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := K) (g := h) hp
    (Filter.Eventually.of_forall fun t ↦ upperHalfPlanePoissonKernel_nonneg (by simp) t)
    (Filter.Eventually.of_forall hn) heK heH
  simpa only [K, Real.rpow_two, ← Real.sqrt_eq_rpow, integral_poisson_I_sq] using hH

end PaperLib.EuclideanSpace.KovalevLine
