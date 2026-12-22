/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity
import TauCeti.Analysis.Convex.Strong

/-!
# Semiconvex–Semiconcave $C^{1,1}$ Regularity and Simplex Entropy Geometry

Cannarsa–Sinestrari semiconvex–semiconcave $C^{1,1}$ regularity on real inner product spaces and
simplex tangent geometry with strong convexity of negative Shannon entropy on `EuclideanSpace ℝ ι`.

## Main declarations

* **Semiconcavity & $C^{1,1}$ regularity**: `Convex.convexOn_half_norm_sq_sub_of_symm_second_diff`,
  `Convex.abs_symm_second_diff_le_of_lipschitzOnWith_gradient`,
  `Convex.quad_bounds_of_hasGradientAt_of_semiconvex_of_semiconcave`,
  `Convex.existsUnique_hasGradientAt_of_semiconvex_of_semiconcave`,
  `Convex.norm_gradient_sub_le_of_semiconvex_of_semiconcave_of_closedBall`,
  `Convex.existsUnique_lipschitzExtension_and_taylor_of_semiconvex_of_semiconcave`,
  `Convex.exists_lipschitzOnWith_gradient_on_closedBall`.
* **Simplex geometry & entropy**: `Convex.probSimplex`, `Convex.probSimplexInt`,
  `Convex.simplexHyperplane`, `Convex.simplexTangent`, `Convex.simplexBarycenter`,
  `Convex.simplexTangentProj`, `Convex.mem_probSimplex_iff_mem_range_stdSimplex`,
  `Convex.isCompact_probSimplex`, `Convex.closure_probSimplexInt_eq_probSimplex`,
  `Convex.closedBall_subset_probSimplex_subspace`,
  `Convex.sum_sq_sub_eq_two_mul_card_mul_norm_sq_simplexTangentProj`, `Convex.negEntropy`,
  `Convex.strongConvexOn_negEntropy_probSimplex`,
  `Convex.hasFDerivAt_negEntropy_of_mem_probSimplexInt`.
* **Witnesses**: `Convex.semiconvex_semiconcave_lipschitz_norm_sq_fin_two`,
  `Convex.convex_not_semiconcave_not_differentiable_norm_fin_two`,
  `Convex.zero_notMem_probSimplex_fin_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Convex

/-! ### Second-difference semiconcavity and $C^{1,1}$ characterization -/

section SecondDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, a continuous function on a convex set `S` satisfying the
symmetric second-difference bound `f (x + h) + f (x - h) - 2 * f x ≤ C * ‖h‖ ^ 2` whenever
`x, x + h, x - h ∈ S` is `C`-semiconcave: `x ↦ (C / 2) * ‖x‖ ^ 2 - f x` is convex on `S`. -/
theorem convexOn_half_norm_sq_sub_of_symm_second_diff {S : Set E} {f : E → ℝ} {C : ℝ}
    (hS : Convex ℝ S) (hf : ContinuousOn f S)
    (hdiff : ∀ ⦃x h : E⦄, x ∈ S → x + h ∈ S → x - h ∈ S →
      f (x + h) + f (x - h) - 2 * f x ≤ C * ‖h‖ ^ 2) :
    ConvexOn ℝ S (fun x ↦ (C / 2) * ‖x‖ ^ 2 - f x) := by
  refine TauCeti.convexOn_of_midpoint hS
    (((continuous_const.mul (continuous_norm.pow 2)).continuousOn).sub hf).upperSemicontinuousOn
    fun y hy z hz ↦ ?_
  set x : E := midpoint ℝ y z; set h : E := (2⁻¹ : ℝ) • (y - z)
  have hxh : x + h = y := by
    simp only [x, h, midpoint_eq_smul_add, invOf_eq_inv]
    rw [← smul_add, show (y + z) + (y - z) = (2 : ℝ) • y by module, smul_smul]; norm_num
  have hxsub : x - h = z := by
    simp only [x, h, midpoint_eq_smul_add, invOf_eq_inv]
    rw [← smul_sub, show (y + z) - (y - z) = (2 : ℝ) • z by module, smul_smul]; norm_num
  have hd := hdiff (hS.midpoint_mem hy hz) (hxh.symm ▸ hy) (hxsub.symm ▸ hz)
  rw [hxh, hxsub] at hd
  have h1 := norm_add_sq_real x h; rw [hxh] at h1
  have h2 := norm_sub_sq_real x h; rw [hxsub] at h2
  have hpar : (C / 2) * ‖y‖ ^ 2 + (C / 2) * ‖z‖ ^ 2 = C * ‖x‖ ^ 2 + C * ‖h‖ ^ 2 := by
    rw [← mul_add, show ‖y‖ ^ 2 + ‖z‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖h‖ ^ 2 by linarith]; ring
  linarith

private lemma abs_sub_le_of_hasDerivAt_linear_bound {φ φ' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s) (hcont : ContinuousOn φ' (Icc 0 1))
    (hbd : ∀ s ∈ Ioc (0 : ℝ) 1, ‖φ' s‖ ≤ a * s) : |φ 1 - φ 0| ≤ a / 2 := by
  have hint : IntervalIntegrable φ' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le zero_le_one]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ hbd)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 1)
  have hrhs : ∫ s in (0 : ℝ)..1, a * s = a / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (a / 2) * t ^ 2)
      (fun s _ ↦ by convert (hasDerivAt_pow 2 s).const_mul (a / 2) using 1; ring)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 1)]; ring
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.norm_eq_abs, hrhs] at hnorm

private lemma hasFDerivWithinAt_of_abs_quad_bound {S : Set E} {f : E → ℝ} {v x : E} {M : ℝ}
    (hM : 0 ≤ M) (hbd : ∀ y ∈ S, |f y - f x - ⟪v, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2) :
    HasFDerivWithinAt f (innerSL ℝ v) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  set M' : ℝ := M + 1; have hM'_pos : 0 < M' := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x (div_pos hε hM'_pos))] with y hyS hyball
  have hmul : M' * ‖y - x‖ ≤ ε := (le_div_iff₀' hM'_pos).1
    (show ‖y - x‖ < ε / M' by simpa only [Metric.mem_ball, dist_eq_norm] using hyball).le
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  have hle : M * ‖y - x‖ ^ 2 ≤ M' * ‖y - x‖ ^ 2 := by nlinarith [sq_nonneg ‖y - x‖]
  exact (hbd y hyS).trans (hle.trans (by nlinarith [norm_nonneg (y - x)]))

variable [CompleteSpace E]

/-- On a complete real inner product space, if `f` has an `L`-Lipschitz gradient `g` on a convex
set `S`, then `|f (x + h) + f (x - h) - 2 * f x| ≤ L * ‖h‖ ^ 2` whenever `x, x + h, x - h ∈ S`. -/
theorem abs_symm_second_diff_le_of_lipschitzOnWith_gradient {S : Set E} {f : E → ℝ} {g : E → E}
    {L : NNReal} (hS : Convex ℝ S) (hgrad : ∀ x ∈ S, HasGradientAt f (g x) x)
    (hL : LipschitzOnWith L g S) {x h : E} (hx : x ∈ S) (hplus : x + h ∈ S)
    (hminus : x - h ∈ S) :
    |f (x + h) + f (x - h) - 2 * f x| ≤ (L : ℝ) * ‖h‖ ^ 2 := by
  have hmem_p : ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ S := fun s hs ↦
    (show (1 - s) • x + s • (x + h) = x + s • h by module) ▸
      hS hx hplus (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hmem_m : ∀ s ∈ Icc (0 : ℝ) 1, x - s • h ∈ S := fun s hs ↦
    (show (1 - s) • x + s • (x - h) = x - s • h by module) ▸
      hS hx hminus (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hres := abs_sub_le_of_hasDerivAt_linear_bound
    (φ := fun s ↦ f (x + s • h) + f (x - s • h))
    (φ' := fun s ↦ ⟪g (x + s • h) - g (x - s • h), h⟫_ℝ) (a := 2 * (L : ℝ) * ‖h‖ ^ 2)
    (fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • h) h s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const h).const_add x
      have h2 : HasDerivAt (fun t : ℝ ↦ x - t • h) (-h) s := by
        simpa only [one_smul, zero_sub] using
          (hasDerivAt_const s x).fun_sub ((hasDerivAt_id' s).smul_const h)
      exact (show InnerProductSpace.toDual ℝ E (g (x + s • h)) h +
          InnerProductSpace.toDual ℝ E (g (x - s • h)) (-h) =
          ⟪g (x + s • h) - g (x - s • h), h⟫_ℝ by
        simp only [InnerProductSpace.toDual_apply_apply, inner_sub_left, inner_neg_right]; ring) ▸
        ((hgrad _ (hmem_p s hs)).hasFDerivAt.comp_hasDerivAt s h1).add
          ((hgrad _ (hmem_m s hs)).hasFDerivAt.comp_hasDerivAt s h2))
    (((hL.continuousOn.comp (by fun_prop) hmem_p).sub
      (hL.continuousOn.comp (by fun_prop) hmem_m)).inner continuousOn_const)
    (fun s hs ↦ by
      have h1 : ‖⟪g (x + s • h) - g (x - s • h), h⟫_ℝ‖ ≤
          ‖g (x + s • h) - g (x - s • h)‖ * ‖h‖ := by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ h
      have hlip := hL.dist_le_mul _ (hmem_p s (Ioc_subset_Icc_self hs)) _
        (hmem_m s (Ioc_subset_Icc_self hs))
      rw [dist_eq_norm, dist_eq_norm, show (x + s • h) - (x - s • h) = (2 * s) • h by module,
        norm_smul, Real.norm_of_nonneg (by linarith [hs.1])] at hlip
      nlinarith [norm_nonneg h])
  simp only [one_smul, zero_smul, add_zero, sub_zero] at hres
  rw [show f (x + h) + f (x - h) - (f x + f x) = f (x + h) + f (x - h) - 2 * f x by ring] at hres
  linarith

/-- Two-sided global quadratic Taylor bounds from a Fréchet gradient of a function that is
simultaneously `K`-semiconvex and `C`-semiconcave on a convex set `S`. -/
theorem quad_bounds_of_hasGradientAt_of_semiconvex_of_semiconcave {S : Set E} {f : E → ℝ}
    {K C : ℝ} {x g : E} (hx : x ∈ S) (hg : HasGradientAt f g x)
    (hconv : ConvexOn ℝ S (fun y ↦ f y + (K / 2) * ‖y‖ ^ 2))
    (hconc : ConvexOn ℝ S (fun y ↦ (C / 2) * ‖y‖ ^ 2 - f y)) :
    ∀ y ∈ S, -(K / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g, y - x⟫_ℝ ∧
      f y - f x - ⟪g, y - x⟫_ℝ ≤ (C / 2) * ‖y - x‖ ^ 2 := by
  have hsc1 : StrongConvexOn S (-K) f := by
    rw [strongConvexOn_iff_convex]; convert hconv using 2 with y; ring
  have hsc2 : StrongConvexOn S (-C) (-f) := by
    rw [strongConvexOn_iff_convex]; convert hconc using 2 with y; simp only [Pi.neg_apply]; ring
  have hfderiv : HasFDerivWithinAt f (innerSL ℝ g) S x :=
    (show InnerProductSpace.toDual ℝ E g = innerSL ℝ g by
      ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]) ▸
      hg.hasFDerivAt.hasFDerivWithinAt (s := S)
  intro y hy
  have hlo := hsc1.add_add_le_of_hasFDerivWithinAt hx hy hfderiv
  have hhi := hsc2.add_add_le_of_hasFDerivWithinAt hx hy hfderiv.neg
  simp only [innerSL_apply_apply, FunLike.coe_neg, Pi.neg_apply] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- **Cannarsa–Sinestrari differentiability of semiconvex–semiconcave functions.** On a complete
real inner product space, a function that is simultaneously `K`-semiconvex and `C`-semiconcave on
`S` and continuous at `x ∈ interior S` admits a unique Fréchet gradient `g` at `x`, and `g`
satisfies global two-sided quadratic Taylor bounds on `S`. -/
theorem existsUnique_hasGradientAt_of_semiconvex_of_semiconcave
    {S : Set E} {f : E → ℝ} {K C : ℝ} {x : E}
    (hx : x ∈ interior S) (hcont : ContinuousAt f x)
    (hconv : ConvexOn ℝ S (fun y ↦ f y + (K / 2) * ‖y‖ ^ 2))
    (hconc : ConvexOn ℝ S (fun y ↦ (C / 2) * ‖y‖ ^ 2 - f y)) :
    ∃! g : E, HasGradientAt f g x ∧
      ∀ y ∈ S, -(K / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪g, y - x⟫_ℝ ∧
        f y - f x - ⟪g, y - x⟫_ℝ ≤ (C / 2) * ‖y - x‖ ^ 2 := by
  classical
  have hxS : x ∈ S := interior_subset hx
  obtain ⟨ℓ₁, hℓ₁⟩ := TauCeti.nonempty_subdifferential_ite hconv hx
    (hcont.add (continuous_const.mul (continuous_norm.pow 2)).continuousAt)
  obtain ⟨ℓ₂, hℓ₂⟩ := TauCeti.nonempty_subdifferential_ite hconc hx
    ((continuous_const.mul (continuous_norm.pow 2)).continuousAt.sub hcont)
  have hdual (ℓ : StrongDual ℝ E) (v : E) :
      ℓ v = ⟪(InnerProductSpace.toDual ℝ E).symm ℓ, v⟫_ℝ := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      DFunLike.congr_fun ((InnerProductSpace.toDual ℝ E).apply_symm_apply ℓ).symm v
  set u₁ : E := (InnerProductSpace.toDual ℝ E).symm ℓ₁
  set u₂ : E := (InnerProductSpace.toDual ℝ E).symm ℓ₂
  set v₁ : E := u₁ - K • x; set v₂ : E := C • x - u₂
  have hnorm_id (y : E) : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have := norm_add_sq_real x (y - x); rw [add_sub_cancel] at this; linarith
  have hlo : ∀ y ∈ S, -(K / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪v₁, y - x⟫_ℝ := fun y hy ↦ by
    have h1 := ((TauCeti.mem_subdifferential_ite_iff _ hxS).1 hℓ₁) y hy
    simp only [topDualPairing_apply, LinearMap.flip_apply, hdual, hnorm_id y] at h1
    simp only [v₁, inner_sub_left, real_inner_smul_left]; linarith
  have hhi : ∀ y ∈ S, f y - f x - ⟪v₂, y - x⟫_ℝ ≤ (C / 2) * ‖y - x‖ ^ 2 := fun y hy ↦ by
    have h2 := ((TauCeti.mem_subdifferential_ite_iff _ hxS).1 hℓ₂) y hy
    simp only [topDualPairing_apply, LinearMap.flip_apply, hdual, hnorm_id y] at h2
    simp only [v₂, inner_sub_left, real_inner_smul_left]; linarith
  have hv_eq : v₁ = v₂ := by
    obtain ⟨δ, hδ, hδint⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    set w : E := v₁ - v₂; by_contra hne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set M : ℝ := max ((K + C) / 2) 0; set t : ℝ := min (δ / (2 * ‖w‖)) (1 / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have htd : t * ‖w‖ < δ := by
      have h1 : t * ‖w‖ ≤ (δ / (2 * ‖w‖)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hw_pos.le
      rw [show (δ / (2 * ‖w‖)) * ‖w‖ = δ / 2 by field_simp [hw_pos.ne']] at h1; linarith
    have hyS : x + t • w ∈ S := interior_subset <| hδint <| by
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
    have h3 : ⟪v₁ - v₂, t • w⟫_ℝ ≤ ((K + C) / 2) * ‖t • w‖ ^ 2 := by
      have h1 := hlo (x + t • w) hyS; have h2 := hhi (x + t • w) hyS
      rw [add_sub_cancel_left] at h1 h2; rw [inner_sub_left]; linarith
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow] at h3
    have h4 : ‖w‖ ^ 2 ≤ ((K + C) / 2) * t * ‖w‖ ^ 2 := le_of_mul_le_mul_left (by linarith) ht_pos
    have hle_M : ((K + C) / 2) * t ≤ 1 / 2 := by
      have h1 : M * t ≤ M * (1 / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right (δ / (2 * ‖w‖)) (1 / (2 * (M + 1))))
          (le_max_right ((K + C) / 2) 0)
      have h2 : M * (1 / (2 * (M + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [le_max_right ((K + C) / 2) 0]
      exact (mul_le_mul_of_nonneg_right (le_max_left ((K + C) / 2) 0) ht_pos.le).trans (h1.trans h2)
    nlinarith [sq_pos_of_pos hw_pos]
  have hbounds : ∀ y ∈ S, -(K / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪v₁, y - x⟫_ℝ ∧
      f y - f x - ⟪v₁, y - x⟫_ℝ ≤ (C / 2) * ‖y - x‖ ^ 2 := fun y hy ↦ ⟨hlo y hy, hv_eq ▸ hhi y hy⟩
  have hgrad : HasGradientAt f v₁ x := by
    set M : ℝ := max (|K| / 2) (|C| / 2)
    have hfw := hasFDerivWithinAt_of_abs_quad_bound (S := S) (f := f) (v := v₁) (x := x) (M := M)
      (by positivity) fun y hy ↦ by
        have hK : K / 2 ≤ M := by linarith [le_abs_self K, le_max_left (|K| / 2) (|C| / 2)]
        have hC : C / 2 ≤ M := by linarith [le_abs_self C, le_max_right (|K| / 2) (|C| / 2)]
        exact abs_le.2 ⟨by nlinarith [(hbounds y hy).1, sq_nonneg ‖y - x‖],
          by nlinarith [(hbounds y hy).2, sq_nonneg ‖y - x‖]⟩
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (show InnerProductSpace.toDual ℝ E v₁ = innerSL ℝ v₁ by
      ext u; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]).symm ▸
      hfw.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx)
  exact ⟨v₁, ⟨hgrad, hbounds⟩, fun g' ⟨hg', _⟩ ↦ hg'.unique hgrad⟩

/-- **Inward-ball gradient Lipschitz estimate for semiconvex–semiconcave functions.** On a convex
set `S` containing `Metric.closedBall c r` (`0 < r`) and contained in `Metric.closedBall c R`
(`0 < R`), if `f` is `K`-semiconvex and `C`-semiconcave on `S` (`0 ≤ K`, `0 ≤ C`) and has gradient
`g x` at every `x ∈ interior S`, then `g` is `((2 * K + 4 * C) * R / r)`-Lipschitz on
`interior S`. -/
theorem norm_gradient_sub_le_of_semiconvex_of_semiconcave_of_closedBall {S : Set E} {f : E → ℝ}
    {g : E → E} {c : E} {r R K C : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hball : Metric.closedBall c r ⊆ S) (hbdd : ∀ x ∈ S, ‖x - c‖ ≤ R)
    (hconv : ConvexOn ℝ S (fun x ↦ f x + (K / 2) * ‖x‖ ^ 2))
    (hconc : ConvexOn ℝ S (fun x ↦ (C / 2) * ‖x‖ ^ 2 - f x))
    (hgrad : ∀ x ∈ interior S, HasGradientAt f (g x) x) :
    ∀ x ∈ interior S, ∀ y ∈ interior S,
      ‖g x - g y‖ ≤ ((2 * K + 4 * C) * R / r) * ‖x - y‖ := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hgxgy : g x = g y
  · rw [hgxgy, sub_self, norm_zero]; positivity
  have hxS : x ∈ S := interior_subset hx; have hyS : y ∈ S := interior_subset hy
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hgx_pos : 0 < ‖g x - g y‖ := norm_pos_iff.2 (sub_ne_zero.2 hgxgy)
  have hxy_le : ‖x - y‖ ≤ 2 * R := (show x - y = (x - c) - (y - c) by abel) ▸
    (norm_sub_le _ _).trans (by linarith [hbdd x hxS, hbdd y hyS])
  set t : ℝ := ‖x - y‖ / (2 * R)
  have ht_pos : 0 < t := div_pos hxy_pos (by positivity)
  have ht_le : t ≤ 1 := (div_le_one (by positivity)).2 hxy_le
  set w : E := (r / ‖g x - g y‖) • (g x - g y)
  have hw_norm : ‖w‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hgx_pos.ne']
  have hcw_p : c + w ∈ S := hball <| by simp [Metric.mem_closedBall, hw_norm]
  have hcw_m : c - w ∈ S := hball <| by simp [Metric.mem_closedBall, hw_norm]
  set z : E := (1 - t) • x + t • (c + w); set z' : E := (1 - t) • y + t • (c - w)
  have hzS : z ∈ S := hconv.1 hxS hcw_p (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hz'S : z' ∈ S := hconv.1 hyS hcw_m (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hstep {p q : E} (hp : p ∈ S) (hq : q ∈ S) : ‖((1 - t) • p + t • q) - p‖ ≤ ‖x - y‖ := by
    rw [show (1 - t) • p + t • q - p = t • ((q - c) - (p - c)) by module, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hnorm : ‖(q - c) - (p - c)‖ ≤ 2 * R :=
      (norm_sub_le _ _).trans (by linarith [hbdd q hq, hbdd p hp])
    calc t * ‖(q - c) - (p - c)‖ ≤ t * (2 * R) := mul_le_mul_of_nonneg_left hnorm ht_pos.le
      _ = ‖x - y‖ := by simp only [t]; field_simp [hR.ne']
  have hzx_le : ‖z - x‖ ≤ ‖x - y‖ := hstep hxS hcw_p
  have hz'y_le : ‖z' - y‖ ≤ ‖x - y‖ := hstep hyS hcw_m
  have hzy_le : ‖z - y‖ ≤ 2 * ‖x - y‖ :=
    (show z - y = (z - x) + (x - y) by abel) ▸ (norm_add_le _ _).trans (by linarith)
  have hz'x_le : ‖z' - x‖ ≤ 2 * ‖x - y‖ := by
    have := (show z' - x = (z' - y) + (y - x) by abel) ▸ norm_add_le (z' - y) (y - x)
    rw [norm_sub_rev y x] at this; linarith
  have hbx := quad_bounds_of_hasGradientAt_of_semiconvex_of_semiconcave hxS (hgrad x hx) hconv hconc
  have hby := quad_bounds_of_hasGradientAt_of_semiconvex_of_semiconcave hyS (hgrad y hy) hconv hconc
  have hA : f x - f y + ⟪g x, z - x⟫_ℝ - ⟪g y, z - y⟫_ℝ ≤
      (K / 2) * ‖z - x‖ ^ 2 + (C / 2) * ‖z - y‖ ^ 2 := by linarith [(hbx z hzS).1, (hby z hzS).2]
  have hB : f y - f x + ⟪g y, z' - y⟫_ℝ - ⟪g x, z' - x⟫_ℝ ≤
      (K / 2) * ‖z' - y‖ ^ 2 + (C / 2) * ‖z' - x‖ ^ 2 := by
    linarith [(hby z' hz'S).1, (hbx z' hz'S).2]
  have hsum_lhs : ⟪g x, z - x⟫_ℝ - ⟪g y, z - y⟫_ℝ + (⟪g y, z' - y⟫_ℝ - ⟪g x, z' - x⟫_ℝ) =
      (1 - t) * ⟪g x - g y, x - y⟫_ℝ + (2 * t) * ⟪g x - g y, w⟫_ℝ := by
    have hzz' : z - z' = (1 - t) • (x - y) + (2 * t) • w := by simp only [z, z']; module
    rw [show ⟪g x, z - x⟫_ℝ - ⟪g y, z - y⟫_ℝ + (⟪g y, z' - y⟫_ℝ - ⟪g x, z' - x⟫_ℝ) =
        ⟪g x, (z - x) - (z' - x)⟫_ℝ - ⟪g y, (z - y) - (z' - y)⟫_ℝ by
      simp only [inner_sub_right]; ring,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← inner_sub_left, hzz',
      inner_add_right, inner_smul_right, inner_smul_right]
  have hmono : -K * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
    have h1 := (hbx y hyS).1; have h2 := (hby x hxS).1; rw [norm_sub_rev] at h1
    rw [show y - x = -(x - y) by abel, inner_neg_right] at h1; rw [inner_sub_left]; linarith
  have hmono_t : -K * ‖x - y‖ ^ 2 ≤ (1 - t) * ⟪g x - g y, x - y⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 ht_le)
    have h2 : 0 ≤ t * (K * ‖x - y‖ ^ 2) := by positivity
    linarith
  have hw_inner : ⟪g x - g y, w⟫_ℝ = r * ‖g x - g y‖ := by
    simp only [w, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgx_pos.ne']
  have hmain : (‖x - y‖ / R) * (r * ‖g x - g y‖) ≤ (2 * K + 4 * C) * ‖x - y‖ ^ 2 := by
    rw [show ‖x - y‖ / R = 2 * t by simp only [t]; field_simp [hR.ne'], ← hw_inner]
    have hsq {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by nlinarith
    nlinarith [hsq (norm_nonneg _) hzx_le, hsq (norm_nonneg _) hzy_le,
      hsq (norm_nonneg _) hz'y_le, hsq (norm_nonneg _) hz'x_le]
  have hdiv : (‖g x - g y‖ * r) * ‖x - y‖ ≤ ((2 * K + 4 * C) * R * ‖x - y‖) * ‖x - y‖ := by
    have := mul_le_mul_of_nonneg_right hmain hR.le
    have hsimp : ‖x - y‖ / R * (r * ‖g x - g y‖) * R = (‖g x - g y‖ * r) * ‖x - y‖ := by
      field_simp [hR.ne']
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]; exact le_of_mul_le_mul_right hdiv hxy_pos

private lemma taylor_bound_of_lipschitzOnWith_gradient {S : Set E} {f : E → ℝ} {g : E → E}
    {L : NNReal} (hS : Convex ℝ S) (hgrad : ∀ x ∈ S, HasGradientAt f (g x) x)
    (hL : LipschitzOnWith L g S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ∈ S := fun s hs ↦
    (show (1 - s) • x + s • y = x + s • (y - x) by module) ▸
      hS hx hy (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hres := abs_sub_le_of_hasDerivAt_linear_bound
    (φ := fun s ↦ f (x + s • (y - x)) - s * ⟪g x, y - x⟫_ℝ)
    (φ' := fun s ↦ ⟪g (x + s • (y - x)) - g x, y - x⟫_ℝ) (a := (L : ℝ) * ‖y - x‖ ^ 2)
    (fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (y - x)).const_add x
      have hf2 : HasDerivAt (fun t : ℝ ↦ t * ⟪g x, y - x⟫_ℝ) ⟪g x, y - x⟫_ℝ s := by
        simpa only [one_mul] using (hasDerivAt_id' s).mul_const ⟪g x, y - x⟫_ℝ
      exact (show InnerProductSpace.toDual ℝ E (g (x + s • (y - x))) (y - x) - ⟪g x, y - x⟫_ℝ =
          ⟪g (x + s • (y - x)) - g x, y - x⟫_ℝ by
        simp only [InnerProductSpace.toDual_apply_apply, inner_sub_left]) ▸
        ((hgrad _ (hseg s hs)).hasFDerivAt.comp_hasDerivAt s hline).sub hf2)
    (((hL.continuousOn.comp (by fun_prop) hseg).sub continuousOn_const).inner continuousOn_const)
    (fun s hs ↦ by
      have h1 : ‖⟪g (x + s • (y - x)) - g x, y - x⟫_ℝ‖ ≤
          ‖g (x + s • (y - x)) - g x‖ * ‖y - x‖ := by
        simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ (y - x)
      have hlip := hL.dist_le_mul _ (hseg s (Ioc_subset_Icc_self hs)) _ hx
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs.1.le] at hlip
      nlinarith [norm_nonneg (y - x)])
  simp only [one_smul, zero_smul, add_sub_cancel, one_mul, zero_mul, add_zero, sub_zero] at hres
  rw [show f y - ⟪g x, y - x⟫_ℝ - f x = f y - f x - ⟪g x, y - x⟫_ℝ by ring] at hres; linarith

/-- **Boundary Lipschitz extension and global quadratic Taylor bound.** Under the inward-ball
semiconvex–semiconcave hypotheses on a complete real inner product space, together with
`ContinuousOn f S`, the interior gradient `g` admits a unique continuous (in fact `L`-Lipschitz)
extension `gExt` to `closure S`, satisfying the global quadratic Taylor estimate and relative
Fréchet differentiability on all of `S`. -/
theorem existsUnique_lipschitzExtension_and_taylor_of_semiconvex_of_semiconcave
    {S : Set E} {f : E → ℝ} {g : E → E} {c : E} {r R K C : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hball : Metric.closedBall c r ⊆ S) (hbdd : ∀ x ∈ S, ‖x - c‖ ≤ R)
    (hf : ContinuousOn f S)
    (hconv : ConvexOn ℝ S (fun x ↦ f x + (K / 2) * ‖x‖ ^ 2))
    (hconc : ConvexOn ℝ S (fun x ↦ (C / 2) * ‖x‖ ^ 2 - f x))
    (hgrad : ∀ x ∈ interior S, HasGradientAt f (g x) x) :
    let L : NNReal := ⟨(2 * K + 4 * C) * R / r, by positivity⟩
    ∃ gExt : E → E,
      LipschitzOnWith L gExt (closure S) ∧
      Set.EqOn gExt g (interior S) ∧
      (∀ g' : E → E, ContinuousOn g' (closure S) → Set.EqOn g' g (interior S) →
        Set.EqOn g' gExt (closure S)) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        |f y - f x - ⟪gExt x, y - x⟫_ℝ| ≤ ((L : ℝ) / 2) * ‖y - x‖ ^ 2) ∧
      (∀ x ∈ S, HasFDerivWithinAt f (innerSL ℝ (gExt x)) S x) := by
  intro L
  have hLipInt : LipschitzOnWith L g (interior S) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_gradient_sub_le_of_semiconvex_of_semiconcave_of_closedBall
        hr hR hK hC hball hbdd hconv hconc hgrad x hx y hy
  have hc_int : c ∈ interior S := interior_maximal (Metric.ball_subset_closedBall.trans hball)
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hclos : closure (interior S) = closure S :=
    hconv.1.closure_interior_eq_closure_of_nonempty_interior ⟨c, hc_int⟩
  set gExt : E → E := fun x ↦ limUnder (𝓝[interior S] x) g
  have htend : ∀ x ∈ closure S, Tendsto g (𝓝[interior S] x) (𝓝 (gExt x)) := fun x hx ↦
    tendsto_nhds_limUnder <| CompleteSpace.complete <|
      (cauchy_nhds.mono' (mem_closure_iff_nhdsWithin_neBot.1 (hclos.symm ▸ hx))
        nhdsWithin_le_nhds).map_of_le hLipInt.uniformContinuousOn inf_le_right
  have heqOn : Set.EqOn gExt g (interior S) := fun x hx ↦ by
    have := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
    exact tendsto_nhds_unique (htend x (interior_subset_closure hx))
      (hLipInt.continuousOn.continuousWithinAt hx)
  have hseq (x : E) (hx : x ∈ closure S) := mem_closure_iff_seq_limit.1 (hclos.symm ▸ hx)
  have hwithin {A : Set E} {u : ℕ → E} {x : E} (huA : ∀ n, u n ∈ A) (hu : Tendsto u atTop (𝓝 x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (Eventually.of_forall huA)
  have hLipClos : LipschitzOnWith L gExt (closure S) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      obtain ⟨u, huS, hu⟩ := hseq x hx; obtain ⟨v, hvS, hv⟩ := hseq y hy
      exact le_of_tendsto_of_tendsto (((htend x hx).comp (hwithin huS hu)).dist
        ((htend y hy).comp (hwithin hvS hv))) ((hu.dist hv).const_mul (L : ℝ))
        (Eventually.of_forall fun n ↦ hLipInt.dist_le_mul _ (huS n) _ (hvS n))
  have huniq : ∀ g' : E → E, ContinuousOn g' (closure S) → Set.EqOn g' g (interior S) →
      Set.EqOn g' gExt (closure S) := fun g' hg'cont hg'eq x hx ↦ by
    obtain ⟨u, huS, hu⟩ := hseq x hx
    have huC : ∀ n, u n ∈ closure S := fun n ↦ interior_subset_closure (huS n)
    have h1 := (hg'cont x hx).tendsto.comp (hwithin huC hu)
    rw [show g' ∘ u = gExt ∘ u from
      funext fun n ↦ (hg'eq (huS n)).trans (heqOn (huS n)).symm] at h1
    exact tendsto_nhds_unique h1 ((hLipClos.continuousOn x hx).tendsto.comp (hwithin huC hu))
  have htaylor : ∀ x ∈ S, ∀ y ∈ S,
      |f y - f x - ⟪gExt x, y - x⟫_ℝ| ≤ ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := fun x hx y hy ↦ by
    obtain ⟨u, huS, hu⟩ := hseq x (subset_closure hx)
    obtain ⟨v, hvS, hv⟩ := hseq y (subset_closure hy)
    exact le_of_tendsto_of_tendsto
      ((((hf y hy).tendsto.comp (hwithin (fun n ↦ interior_subset (hvS n)) hv)).sub
        ((hf x hx).tendsto.comp (hwithin (fun n ↦ interior_subset (huS n)) hu))).sub
        (((htend x (subset_closure hx)).comp (hwithin huS hu)).inner (hv.sub hu))).abs
      (((hv.sub hu).norm.pow 2).const_mul ((L : ℝ) / 2))
      (Eventually.of_forall fun n ↦
        taylor_bound_of_lipschitzOnWith_gradient hconv.1.interior hgrad hLipInt (huS n) (hvS n))
  exact ⟨gExt, hLipClos, heqOn, huniq, htaylor, fun x hx ↦
    hasFDerivWithinAt_of_abs_quad_bound (by positivity) (htaylor x hx)⟩

/-- **Local $C^{1,1}$ regularity on closed balls.** On a complete real inner product space, if `f`
is continuous, `K`-semiconvex, and `C`-semiconcave (`0 ≤ K`, `0 ≤ C`) on
`Metric.closedBall x₀ (2 * r)` (`0 < r`), then `f` has a `(2 * K + 4 * C)`-Lipschitz Fréchet
gradient on `Metric.closedBall x₀ r`. -/
theorem exists_lipschitzOnWith_gradient_on_closedBall
    {f : E → ℝ} {x₀ : E} {r K C : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Metric.closedBall x₀ (2 * r)))
    (hconv : ConvexOn ℝ (Metric.closedBall x₀ (2 * r)) (fun x ↦ f x + (K / 2) * ‖x‖ ^ 2))
    (hconc : ConvexOn ℝ (Metric.closedBall x₀ (2 * r)) (fun x ↦ (C / 2) * ‖x‖ ^ 2 - f x)) :
    ∃ g : E → E,
      (∀ x ∈ Metric.closedBall x₀ r, HasGradientAt f (g x) x) ∧
      LipschitzOnWith ⟨2 * K + 4 * C, by positivity⟩ g (Metric.closedBall x₀ r) := by
  set S : Set E := Metric.closedBall x₀ (2 * r)
  have hgrad_int : ∀ x ∈ interior S, HasGradientAt f (gradient f x) x := fun x hx ↦ by
    obtain ⟨v, ⟨hv, _⟩, _⟩ := existsUnique_hasGradientAt_of_semiconvex_of_semiconcave hx
      (hf.continuousAt (mem_interior_iff_mem_nhds.1 hx)) hconv hconc
    rwa [hv.gradient]
  have hsub : Metric.closedBall x₀ r ⊆ interior S :=
    (Metric.closedBall_subset_ball (by linarith)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  refine ⟨gradient f, fun x hx ↦ hgrad_int x (hsub hx),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h2r : 0 < 2 * r := by positivity
  rw [dist_eq_norm, dist_eq_norm]
  change ‖gradient f x - gradient f y‖ ≤ (2 * K + 4 * C) * ‖x - y‖
  simpa only [show (2 * K + 4 * C) * (2 * r) / (2 * r) = 2 * K + 4 * C by
      field_simp [h2r.ne']] using
    norm_gradient_sub_le_of_semiconvex_of_semiconcave_of_closedBall h2r h2r hK hC Subset.rfl
      (fun z hz ↦ by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)
      hconv hconc hgrad_int x (hsub hx) y (hsub hy)

end SecondDiff

/-! ### Simplex tangent geometry and entropy strong convexity -/

section SimplexDefs
variable (ι : Type*) [Fintype ι]

/-- Closed probability simplex `{η | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1}` in `EuclideanSpace ℝ ι`. -/
def probSimplex : Set (EuclideanSpace ℝ ι) := {η | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1}

/-- Definitional unfolding of `Convex.probSimplex`. -/
theorem probSimplex_def : probSimplex ι = {η | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1} := by rw [probSimplex]

/-- Relative interior of `Convex.probSimplex ι` (strictly positive coordinates). -/
def probSimplexInt : Set (EuclideanSpace ℝ ι) := {η ∈ probSimplex ι | ∀ i, 0 < η i}

/-- Definitional unfolding of `Convex.probSimplexInt`. -/
theorem probSimplexInt_def : probSimplexInt ι = {η ∈ probSimplex ι | ∀ i, 0 < η i} := by
  rw [probSimplexInt]

/-- Affine hyperplane `{η | ∑ i, η i = 1}` in `EuclideanSpace ℝ ι`. -/
def simplexHyperplane : Set (EuclideanSpace ℝ ι) := {η | ∑ i, η i = 1}

/-- Definitional unfolding of `Convex.simplexHyperplane`. -/
theorem simplexHyperplane_def : simplexHyperplane ι = {η | ∑ i, η i = 1} := by
  rw [simplexHyperplane]

/-- Tangent subspace `{h | ∑ i, h i = 0}` to `Convex.probSimplex ι`. -/
def simplexTangent : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {h | ∑ i, h i = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at ha hb ⊢; linarith
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

/-- Definitional carrier of `Convex.simplexTangent`. -/
theorem coe_simplexTangent : (simplexTangent ι : Set (EuclideanSpace ℝ ι)) = {h | ∑ i, h i = 0} :=
  by ext h; simp [simplexTangent]

/-- Barycenter `(1 / |ι|, …, 1 / |ι|)` of `Convex.probSimplex ι`. -/
def simplexBarycenter : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)

/-- Definitional unfolding of `Convex.simplexBarycenter`. -/
theorem simplexBarycenter_def :
    simplexBarycenter ι = WithLp.toLp 2 (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) := by
  rw [simplexBarycenter]

/-- Orthogonal projection `z ↦ z - ((∑ i, z i) / |ι|) • 1` onto `Convex.simplexTangent ι`. -/
def simplexTangentProj : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) -
    ((Fintype.card ι : ℝ)⁻¹ •
      (∑ i : ι, EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)).smulRight
      (WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)))

end SimplexDefs

section SimplexGeometry
variable {ι : Type*} [Fintype ι]

@[simp, grind =] theorem mem_probSimplex_iff {η : EuclideanSpace ℝ ι} :
    η ∈ probSimplex ι ↔ (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1 := by simp [probSimplex_def]

@[simp, grind =] theorem mem_probSimplexInt_iff {η : EuclideanSpace ℝ ι} :
    η ∈ probSimplexInt ι ↔ η ∈ probSimplex ι ∧ ∀ i, 0 < η i := by simp [probSimplexInt_def]

@[simp, grind =] theorem mem_simplexHyperplane_iff {η : EuclideanSpace ℝ ι} :
    η ∈ simplexHyperplane ι ↔ ∑ i, η i = 1 := by simp [simplexHyperplane_def]

@[simp, grind =] theorem mem_simplexTangent_iff {h : EuclideanSpace ℝ ι} :
    h ∈ simplexTangent ι ↔ ∑ i, h i = 0 := by simp [simplexTangent]

@[simp, grind =] theorem simplexBarycenter_apply (i : ι) :
    simplexBarycenter ι i = (Fintype.card ι : ℝ)⁻¹ := by simp [simplexBarycenter_def]

/-- Bridge between `Convex.probSimplex ι` and Mathlib's `Convexity.StdSimplex ℝ ι` weight range. -/
theorem mem_probSimplex_iff_mem_range_stdSimplex {η : EuclideanSpace ℝ ι} :
    η ∈ probSimplex ι ↔ (WithLp.equiv 2 (ι → ℝ) η) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights, mem_probSimplex_iff]
  simp [Set.mem_inter_iff, Set.mem_iInter]

/-- Every coordinate of a point in `Convex.probSimplex ι` is at most `1`. -/
theorem coord_le_one_of_mem_probSimplex {η : EuclideanSpace ℝ ι} (hη : η ∈ probSimplex ι) (i : ι) :
    η i ≤ 1 := by
  have hη' := mem_probSimplex_iff.1 hη
  linarith [Finset.single_le_sum (f := fun j ↦ η j) (fun j _ ↦ hη'.1 j) (Finset.mem_univ i), hη'.2]

/-- The difference of two points in `Convex.simplexHyperplane ι` lies in
`Convex.simplexTangent ι`. -/
theorem sub_mem_simplexTangent_of_mem_simplexHyperplane {η₁ η₂ : EuclideanSpace ℝ ι}
    (h₁ : η₁ ∈ simplexHyperplane ι) (h₂ : η₂ ∈ simplexHyperplane ι) :
    η₁ - η₂ ∈ simplexTangent ι := by
  simp only [mem_simplexTangent_iff, PiLp.sub_apply, Finset.sum_sub_distrib,
    mem_simplexHyperplane_iff.1 h₁, mem_simplexHyperplane_iff.1 h₂, sub_self]

end SimplexGeometry

section SimplexTopology
variable (ι : Type*) [Fintype ι]

/-- `Convex.probSimplexInt ι` is a subset of `Convex.probSimplex ι`. -/
theorem probSimplexInt_subset_probSimplex : probSimplexInt ι ⊆ probSimplex ι :=
  fun _ h ↦ (mem_probSimplexInt_iff.1 h).1

/-- `Convex.probSimplex ι` is contained in `Convex.simplexHyperplane ι`. -/
theorem probSimplex_subset_simplexHyperplane : probSimplex ι ⊆ simplexHyperplane ι :=
  fun _ h ↦ mem_simplexHyperplane_iff.2 (mem_probSimplex_iff.1 h).2

/-- `Convex.probSimplex ι` is convex. -/
theorem convex_probSimplex : Convex ℝ (probSimplex ι) := by
  intro η₁ h₁ η₂ h₂ a b ha hb hab; rw [mem_probSimplex_iff] at h₁ h₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₁.2, h₂.2, mul_one, hab]

/-- `Convex.probSimplexInt ι` is convex. -/
theorem convex_probSimplexInt : Convex ℝ (probSimplexInt ι) := by
  intro η₁ h₁ η₂ h₂ a b ha hb hab; rw [mem_probSimplexInt_iff] at h₁ h₂ ⊢
  refine ⟨convex_probSimplex ι h₁.1 h₂.1 ha hb hab, fun i ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · linarith [mul_pos (by linarith : 0 < b) (h₂.2 i)]
  · linarith [mul_pos ha' (h₁.2 i), mul_nonneg hb (h₂.2 i).le]

/-- `Convex.probSimplex ι` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_probSimplex : IsClosed (probSimplex ι) := by
  rw [show probSimplex ι = (⋂ i : ι, {η : EuclideanSpace ℝ ι | 0 ≤ η i}) ∩
      {η | ∑ i, η i = 1} by ext η; simp [mem_probSimplex_iff]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
    (EuclideanSpace.proj i).continuous).inter (isClosed_eq (by fun_prop) continuous_const)

/-- `Convex.probSimplex ι` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_probSimplex : IsCompact (probSimplex ι) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1).of_isClosed_subset
    (isClosed_probSimplex ι) fun η hη ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; have hη' := mem_probSimplex_iff.1 hη
  have hsq : ‖η‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← hη'.2]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hη'.1 i, coord_le_one_of_mem_probSimplex hη i]
  nlinarith [norm_nonneg η]

end SimplexTopology

section SimplexNonempty
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For nonempty `ι`, `Convex.simplexBarycenter ι` lies in `Convex.probSimplexInt ι`. -/
theorem simplexBarycenter_mem_probSimplexInt : simplexBarycenter ι ∈ probSimplexInt ι := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  exact mem_probSimplexInt_iff.2 ⟨mem_probSimplex_iff.2
    ⟨fun _ ↦ inv_nonneg.2 hpos.le, by simp [simplexBarycenter_apply, hpos.ne']⟩,
    fun _ ↦ inv_pos.2 hpos⟩

/-- For nonempty `ι`, `Convex.simplexBarycenter ι` lies in `Convex.probSimplex ι`. -/
theorem simplexBarycenter_mem_probSimplex : simplexBarycenter ι ∈ probSimplex ι :=
  probSimplexInt_subset_probSimplex ι simplexBarycenter_mem_probSimplexInt

/-- For nonempty `ι`, `Convex.probSimplexInt ι` is dense in `Convex.probSimplex ι`. -/
theorem closure_probSimplexInt_eq_probSimplex : closure (probSimplexInt ι) = probSimplex ι := by
  refine Subset.antisymm
    (closure_minimal (probSimplexInt_subset_probSimplex ι) (isClosed_probSimplex ι))
    fun η hη ↦ mem_closure_iff_seq_limit.2
      ⟨fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • η + ((n : ℝ) + 2)⁻¹ • simplexBarycenter ι, fun n ↦ ?_, ?_⟩
  · have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine mem_probSimplexInt_iff.2 ⟨convex_probSimplex ι hη simplexBarycenter_mem_probSimplex
      (sub_nonneg.2 hle) hpos.le (sub_add_cancel 1 _), fun i ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [mul_nonneg (sub_nonneg.2 hle) ((mem_probSimplex_iff.1 hη).1 i),
      mul_pos hpos ((mem_probSimplexInt_iff.1 simplexBarycenter_mem_probSimplexInt).2 i)]
  · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const η).add
        (hinv.smul_const (simplexBarycenter ι))

/-- Any tangent perturbation `h ∈ Convex.simplexTangent ι` of norm at most `|ι|⁻¹` shifted from
`Convex.simplexBarycenter ι` remains in `Convex.probSimplex ι`. -/
theorem add_mem_probSimplex_of_mem_simplexTangent_of_norm_le {h : EuclideanSpace ℝ ι}
    (hh : h ∈ simplexTangent ι) (hnorm : ‖h‖ ≤ (Fintype.card ι : ℝ)⁻¹) :
    simplexBarycenter ι + h ∈ probSimplex ι := by
  refine mem_probSimplex_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · have hcoord : |h i| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h i
    simp only [PiLp.add_apply, simplexBarycenter_apply]
    linarith [(neg_le_abs (h i)).trans (hcoord.trans hnorm)]
  · simp only [PiLp.add_apply, Finset.sum_add_distrib,
      (mem_probSimplex_iff.1 simplexBarycenter_mem_probSimplex).2,
      mem_simplexTangent_iff.1 hh, add_zero]

/-- The closed ball of radius `|ι|⁻¹` around `0` in `Convex.simplexTangent ι`, shifted by
`Convex.simplexBarycenter ι`, lies in `Convex.probSimplex ι`. -/
theorem closedBall_subset_probSimplex_subspace :
    (fun h : simplexTangent ι ↦ simplexBarycenter ι + (h : EuclideanSpace ℝ ι)) ''
      Metric.closedBall (0 : simplexTangent ι) (Fintype.card ι : ℝ)⁻¹ ⊆ probSimplex ι := by
  rintro _ ⟨h, hh, rfl⟩
  exact add_mem_probSimplex_of_mem_simplexTangent_of_norm_le h.property
    (by simpa [Metric.mem_closedBall] using hh)

end SimplexNonempty

section SimplexProjBasic
variable {ι : Type*} [Fintype ι]

/-- Definitional evaluation formula for `Convex.simplexTangentProj`. -/
theorem simplexTangentProj_def (z : EuclideanSpace ℝ ι) :
    simplexTangentProj ι z =
      z - ((∑ i, z i) / (Fintype.card ι : ℝ)) • WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)) := by
  ext i; simp [simplexTangentProj, div_eq_inv_mul]

@[simp, grind =] theorem simplexTangentProj_apply (z : EuclideanSpace ℝ ι) (i : ι) :
    simplexTangentProj ι z i = z i - (∑ j, z j) / (Fintype.card ι : ℝ) := by
  rw [simplexTangentProj_def]; simp

@[simp] theorem simplexTangentProj_eq_self {h : EuclideanSpace ℝ ι} (hh : h ∈ simplexTangent ι) :
    simplexTangentProj ι h = h := by
  ext i; rw [simplexTangentProj_apply, mem_simplexTangent_iff.1 hh, zero_div, sub_zero]

@[simp] theorem inner_simplexTangentProj_left (z : EuclideanSpace ℝ ι)
    {h : EuclideanSpace ℝ ι} (hh : h ∈ simplexTangent ι) :
    ⟪simplexTangentProj ι z, h⟫_ℝ = ⟪z, h⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, simplexTangentProj_apply,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mem_simplexTangent_iff.1 hh, zero_mul,
    sub_zero]

end SimplexProjBasic

section SimplexProjNonempty
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem simplexTangentProj_mem (z : EuclideanSpace ℝ ι) :
    simplexTangentProj ι z ∈ simplexTangent ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mem_simplexTangent_iff]; simp only [simplexTangentProj_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]; ring

@[simp] theorem simplexTangentProj_add_const (z : EuclideanSpace ℝ ι) (c : ℝ) :
    simplexTangentProj ι (z + WithLp.toLp 2 (fun _ : ι ↦ c)) = simplexTangentProj ι z := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i; simp only [simplexTangentProj_apply, PiLp.add_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]; ring

/-- **Complete-graph quadratic energy identity.** The sum of squared coordinate differences equals
`2 * |ι| * ‖simplexTangentProj ι z‖ ^ 2`. -/
theorem sum_sq_sub_eq_two_mul_card_mul_norm_sq_simplexTangentProj (z : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι, (z j - z i) ^ 2 =
      2 * (Fintype.card ι : ℝ) * ‖simplexTangentProj ι z‖ ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set N : ℝ := (Fintype.card ι : ℝ); set S1 : ℝ := ∑ i : ι, z i; set S2 : ℝ := ∑ i : ι, (z i) ^ 2
  have hlhs : ∑ i : ι, ∑ j : ι, (z j - z i) ^ 2 = 2 * N * S2 - 2 * S1 ^ 2 := by
    have hexp (i : ι) : ∑ j : ι, (z j - z i) ^ 2 = S2 - (2 * S1) * z i + N * (z i) ^ 2 := by
      simp_rw [show ∀ j : ι, (z j - z i) ^ 2 = (z j) ^ 2 - (2 * z i) * z j + (z i) ^ 2 from
        fun j ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [N, S1, S2]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [N, S1, S2]; ring
  have hrhs : ‖simplexTangentProj ι z‖ ^ 2 = S2 - S1 ^ 2 / N := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ i : ι, ‖simplexTangentProj ι z i‖ ^ 2 =
        (z i) ^ 2 - (2 * (S1 / N)) * z i + (S1 / N) ^ 2 from fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, simplexTangentProj_apply]; simp only [N, S1]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; simp only [N, S1, S2]; field_simp [hcard]; ring
  rw [hlhs, hrhs]; field_simp [hcard]

/-- Off-diagonal form of `Convex.sum_sq_sub_eq_two_mul_card_mul_norm_sq_simplexTangentProj`. -/
theorem sum_erase_sq_sub_eq_two_mul_card_mul_norm_sq_simplexTangentProj [DecidableEq ι]
    (z : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (z j - z i) ^ 2 =
      2 * (Fintype.card ι : ℝ) * ‖simplexTangentProj ι z‖ ^ 2 := by
  rw [← sum_sq_sub_eq_two_mul_card_mul_norm_sq_simplexTangentProj]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_self, zero_pow two_ne_zero, sub_zero]

end SimplexProjNonempty

section Entropy
variable {ι : Type*} [Fintype ι]

/-- Negative Shannon entropy `η ↦ ∑ i, η i * Real.log (η i)` on `EuclideanSpace ℝ ι`. -/
def negEntropy (η : EuclideanSpace ℝ ι) : ℝ := ∑ i, η i * Real.log (η i)

/-- Definitional unfolding of `Convex.negEntropy`. -/
theorem negEntropy_def (η : EuclideanSpace ℝ ι) : negEntropy η = ∑ i, η i * Real.log (η i) := by
  rw [negEntropy]

/-- Negative Shannon entropy is nonpositive on `Convex.probSimplex ι`. -/
theorem negEntropy_le_zero {η : EuclideanSpace ℝ ι} (hη : η ∈ probSimplex ι) : negEntropy η ≤ 0 :=
  negEntropy_def η ▸ Finset.sum_nonpos fun i _ ↦
    Real.mul_log_nonpos ((mem_probSimplex_iff.1 hη).1 i) (coord_le_one_of_mem_probSimplex hη i)

/-- For nonempty `ι`, negative Shannon entropy on `Convex.probSimplex ι` is at least
`-Real.log (Fintype.card ι : ℝ)`. -/
theorem neg_log_card_le_negEntropy [Nonempty ι] {η : EuclideanSpace ℝ ι} (hη : η ∈ probSimplex ι) :
    -Real.log (Fintype.card ι : ℝ) ≤ negEntropy η := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hη' := mem_probSimplex_iff.1 hη
  have hjensen := Real.convexOn_mul_log.map_sum_le (t := Finset.univ)
    (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (p := fun i ↦ η i)
    (fun _ _ ↦ inv_nonneg.2 hN.le) (by simp [hN.ne']) (fun i _ ↦ hη'.1 i)
  simp only [smul_eq_mul, ← Finset.mul_sum, hη'.2, mul_one, Real.log_inv] at hjensen
  rw [negEntropy_def]
  have hmul := mul_le_mul_of_nonneg_left hjensen hN.le
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, one_mul] at hmul

private lemma convexOn_mul_log_sub_half_sq :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x ↦ x * Real.log x - (1 / 2) * x ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun x ↦ Real.log x + 1 - x) (f'' := fun x ↦ x⁻¹ - 1)
    (Real.continuous_mul_log.continuousOn.sub (by fun_prop))
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact ((Real.hasDerivAt_mul_log hx.1.ne').sub
        (by convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (((Real.hasDerivAt_log hx.1.ne').add_const 1).sub (hasDerivAt_id' x)).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; linarith [(one_le_inv₀ hx.1).2 hx.2.le])

/-- Fréchet derivative of `Convex.negEntropy` at any point `η ∈ Convex.probSimplexInt ι`. -/
theorem hasFDerivAt_negEntropy_of_mem_probSimplexInt {η : EuclideanSpace ℝ ι}
    (hη : η ∈ probSimplexInt ι) :
    HasFDerivAt negEntropy (innerSL ℝ (WithLp.toLp 2 (fun i ↦ Real.log (η i) + 1))) η := by
  have hterm (i : ι) : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ x i * Real.log (x i))
      ((Real.log (η i) + 1) • (EuclideanSpace.proj (𝕜 := ℝ) i)) η :=
    ((Real.hasDerivAt_mul_log ((mem_probSimplexInt_iff.1 hη).2 i).ne').comp_hasFDerivAt η
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hlin : (∑ i : ι, (Real.log (η i) + 1) • (EuclideanSpace.proj (𝕜 := ℝ) i)) =
      innerSL ℝ (WithLp.toLp 2 (fun i ↦ Real.log (η i) + 1)) := by
    ext h; simp [PiLp.inner_apply, innerSL_apply_apply, mul_comm]
  rw [hlin] at hsum; exact hsum.congr_of_eventuallyEq (Eventually.of_forall negEntropy_def)

/-- Evaluation of `fderiv ℝ negEntropy η` on `h ∈ Convex.simplexTangent ι` at
`η ∈ Convex.probSimplexInt ι`. -/
theorem fderiv_negEntropy_apply_of_mem_simplexTangent {η : EuclideanSpace ℝ ι}
    (hη : η ∈ probSimplexInt ι) {h : EuclideanSpace ℝ ι} (hh : h ∈ simplexTangent ι) :
    fderiv ℝ negEntropy η h = ∑ i, Real.log (η i) * h i := by
  rw [(hasFDerivAt_negEntropy_of_mem_probSimplexInt hη).fderiv, innerSL_apply_apply,
    PiLp.inner_apply, show ∑ i : ι, ⟪(WithLp.toLp 2 (fun j ↦ Real.log (η j) + 1)) i, h i⟫_ℝ =
      (∑ i : ι, Real.log (η i) * h i) + ∑ i : ι, h i by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      change h i * (Real.log (η i) + 1) = Real.log (η i) * h i + h i; ring,
    mem_simplexTangent_iff.1 hh, add_zero]

end Entropy

section EntropyGlobal
variable (ι : Type*) [Fintype ι]

/-- `Convex.negEntropy` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_negEntropy : Continuous (negEntropy (ι := ι)) := by
  rw [show (negEntropy (ι := ι)) = fun η ↦ ∑ i ∈ Finset.univ, η i * Real.log (η i) from
    funext negEntropy_def]
  exact continuous_finsetSum _ fun i _ ↦
    Real.continuous_mul_log.comp (EuclideanSpace.proj i).continuous

/-- **Strong convexity of negative Shannon entropy on the Euclidean simplex.** `Convex.negEntropy`
is `1`-strongly convex on `Convex.probSimplex ι` with respect to the Euclidean $L^2$ norm. -/
theorem strongConvexOn_negEntropy_probSimplex :
    StrongConvexOn (probSimplex ι) 1 (negEntropy (ι := ι)) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_probSimplex ι, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have heq (η : EuclideanSpace ℝ ι) :
      negEntropy η - (1 / 2 : ℝ) * ‖η‖ ^ 2 =
        ∑ i : ι, (η i * Real.log (η i) - (1 / 2) * (η i) ^ 2) := by
    rw [negEntropy_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul, heq, PiLp.add_apply, PiLp.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [smul_eq_mul] using convexOn_mul_log_sub_half_sq.2
    ⟨(mem_probSimplex_iff.1 hx).1 i, coord_le_one_of_mem_probSimplex hx i⟩
    ⟨(mem_probSimplex_iff.1 hy).1 i, coord_le_one_of_mem_probSimplex hy i⟩ ha hb hab

end EntropyGlobal

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ ‖x‖ ^ 2` is `0`-semiconvex and
`2`-semiconcave on `Set.univ`, with `2`-Lipschitz Fréchet gradient `x ↦ (2 : ℝ) • x`. -/
theorem semiconvex_semiconcave_lipschitz_norm_sq_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    ConvexOn ℝ Set.univ (fun x ↦ f x + (0 / 2) * ‖x‖ ^ 2) ∧
    ConvexOn ℝ Set.univ (fun x ↦ (2 / 2) * ‖x‖ ^ 2 - f x) ∧
    (∀ x, HasGradientAt f (g x) x) ∧ LipschitzWith 2 g := by
  have hzero : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (0 : ℝ)) :=
    convexOn_const 0 convex_univ
  refine ⟨?_, ?_, fun x ↦ ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · have hsc : StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 2 (fun x ↦ ‖x‖ ^ 2) := by
      rw [strongConvexOn_iff_convex]; convert hzero using 2 with x; ring
    simpa only [zero_div, zero_mul, add_zero] using hsc.convexOn (fun r ↦ by positivity)
  · convert hzero using 2 with x; ring
  · rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  · rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    norm_num

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: `x ↦ ‖x‖` is continuous and `0`-semiconvex
on `Set.univ`, yet is neither `C`-semiconcave on any closed ball around `0` nor differentiable at
`0`. -/
theorem convex_not_semiconcave_not_differentiable_norm_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    Continuous f ∧ ConvexOn ℝ Set.univ (fun x ↦ f x + (0 / 2) * ‖x‖ ^ 2) ∧
    (∀ C : ℝ, ∀ r > 0,
      ¬ ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
        (fun x ↦ (C / 2) * ‖x‖ ^ 2 - f x)) ∧ ¬ DifferentiableAt ℝ f 0 := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine ⟨continuous_norm, by simpa only [zero_div, zero_mul, add_zero] using convexOn_univ_norm,
    fun C r hr hconv ↦ ?_, fun hdiff ↦ ?_⟩
  · set t : ℝ := min r (1 / (max C 0 + 1)); have ht_pos : 0 < t := lt_min hr (by positivity)
    have hCt : C * t < 2 := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right r (1 / (max C 0 + 1))) (le_max_right C 0)
      have h2 : max C 0 * (1 / (max C 0 + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) ht_pos.le]
    have hbm (s : ℝ) (hs : |s| ≤ r) : s • e ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r :=
      by simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, he_norm] using hs
    have hmid := hconv.2 (hbm t (by rw [abs_of_pos ht_pos]; exact min_le_left _ _))
      (hbm (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact min_le_left _ _))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (t • e) + (1 / 2 : ℝ) • ((-t) • e) = 0 by module] at hmid
    simp only [smul_eq_mul, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, he_norm, mul_one] at hmid; nlinarith
  · have hline : HasDerivAt (fun t : ℝ ↦ |t|)
        (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0 e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e
      have hL0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
          (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) 0) ((0 : ℝ) • e) := by
        simpa only [zero_smul] using hdiff.hasFDerivAt
      exact (show (fun t : ℝ ↦ ‖t • e‖) = fun t : ℝ ↦ |t| by
        ext t; rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]) ▸ hL0.comp_hasDerivAt 0 h1
    have hpos := ((hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ abs_of_pos ht)
      (by simp)).derivWithin (uniqueDiffWithinAt_Ioi 0)
    have hneg := ((hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ abs_of_neg ht)
      (by simp)).derivWithin (uniqueDiffWithinAt_Iio 0)
    have h1 := hline.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
    have h2 := hline.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)
    linarith

/-- Non-membership witness: the zero vector does not belong to `Convex.probSimplex (Fin 2)`. -/
theorem zero_notMem_probSimplex_fin_two :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ probSimplex (Fin 2) := by
  intro h; have hsum := (mem_probSimplex_iff.1 h).2; simp at hsum

end Witnesses

end Convex
