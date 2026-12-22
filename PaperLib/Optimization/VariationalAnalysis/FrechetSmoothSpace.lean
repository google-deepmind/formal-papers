/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Fréchet-Smooth Renormable Spaces, Reflexive Asplund Permanence, and $L^p(\mu)$ Smoothness

This module establishes the Banach-space Fréchet-smoothness and reflexivity infrastructure for
infinite-dimensional variational analysis:

1. **Fréchet-smooth renormable spaces (`IsFrechetSmoothSpace`)**: definition, subspace and
   continuous-linear-equivalence/universe-lift invariance, separable-dual Kadec–Asplund,
   finite-dimensional (`RCLike` and `ℝ`) and inner-product instances, Šmulian derivative
   continuity, and the Borwein–Preiss converse (`separableSpace_strongDual_of_isFrechetSmoothSpace`
   and `isAsplundSpace_of_isFrechetSmoothSpace`).
2. **Reflexive Asplund permanence and Mazur's $L^p(\mu)$ smoothness (`1 < p < ∞`)**:
   `isAsplundSpace_of_surjective_inclusionInDoubleDual`, `isAsplundSpace_lp_of_uniformConvexSpace`,
   `isAsplundSpace_lp`, and `isFrechetSmoothSpace_lp` (Fréchet differentiability of `‖·‖_p` away
   from `0` and of `‖·‖_p^2` everywhere).
3. **Gauge subgradient and continuity helpers**: `continuous_of_gauge_equiv`,
   `gauge_fderiv_subgradient`, and `norm_fderiv_sq_le_gauge`.

## Main declarations

- `VariationalAnalysis.IsFrechetSmoothSpace`,
  `VariationalAnalysis.isFrechetSmoothSpace_def`,
  `VariationalAnalysis.isFrechetSmoothSpace_iff`,
  `VariationalAnalysis.IsFrechetSmoothSpace.submodule`,
  `VariationalAnalysis.IsFrechetSmoothSpace.of_continuousLinearEquiv`,
  `VariationalAnalysis.isFrechetSmoothSpace_iff_of_continuousLinearEquiv`,
  `VariationalAnalysis.isFrechetSmoothSpace_ulift_iff`,
  `VariationalAnalysis.isFrechetSmoothSpace_of_separableSpace_strongDual`,
  `VariationalAnalysis.isFrechetSmoothSpace_of_finiteDimensional`,
  `VariationalAnalysis.isFrechetSmoothSpace_of_rclike`,
  `VariationalAnalysis.isFrechetSmoothSpace_of_hilbert`.
- `VariationalAnalysis.separableSpace_strongDual_of_isFrechetSmoothSpace`,
  `VariationalAnalysis.isFrechetSmoothSpace_iff_separableSpace_strongDual`,
  `VariationalAnalysis.isAsplundSpace_of_isFrechetSmoothSpace`.
- `VariationalAnalysis.isAsplundSpace_of_surjective_inclusionInDoubleDual`,
  `VariationalAnalysis.isAsplundSpace_lp_of_uniformConvexSpace`,
  `VariationalAnalysis.isAsplundSpace_lp`,
  `VariationalAnalysis.isFrechetSmoothSpace_lp`.
- `VariationalAnalysis.isFrechetSmoothSpace_real`,
  `VariationalAnalysis.exists_nontrivial_isFrechetSmoothSpace`,
  `VariationalAnalysis.not_isFrechetSmoothSpace_l1`,
  `VariationalAnalysis.exists_nontrivial_not_isFrechetSmoothSpace`.

## References

* Patrick Mehlitz, Gerd Wachsmuth, *Subdifferentiation of nonconvex sparsity-promoting
  functionals on Lebesgue spaces*, arXiv:2107.09340 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace VariationalAnalysis

/-! ### Fréchet-Smooth Renormable Spaces and Dual Separability -/

section FrechetSmoothSpace

/-- A real normed space `X` is *Fréchet-smooth renormable* (`IsFrechetSmoothSpace X`) if it admits
an equivalent norm `N : X → ℝ` that is Fréchet differentiable at every `x ≠ 0` and whose square
`z ↦ (N z) ^ 2` is Fréchet differentiable everywhere on `X`. -/
def IsFrechetSmoothSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (N : X → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
    (∀ x : X, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧ N 0 = 0 ∧
    (∀ c : ℝ, ∀ x : X, N (c • x) = |c| * N x) ∧ (∀ x₁ x₂ : X, N (x₁ + x₂) ≤ N x₁ + N x₂) ∧
    (∀ x : X, x ≠ 0 → DifferentiableAt ℝ N x) ∧
    (∀ x : X, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) x)

/-- Definitional unfolding of `VariationalAnalysis.IsFrechetSmoothSpace`. -/
theorem isFrechetSmoothSpace_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsFrechetSmoothSpace X ↔
      ∃ (N : X → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
        (∀ x : X, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧ N 0 = 0 ∧
        (∀ c : ℝ, ∀ x : X, N (c • x) = |c| * N x) ∧ (∀ x₁ x₂ : X, N (x₁ + x₂) ≤ N x₁ + N x₂) ∧
        (∀ x : X, x ≠ 0 → DifferentiableAt ℝ N x) ∧
        (∀ x : X, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) x) := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsFrechetSmoothSpace`. -/
@[simp, grind =] theorem isFrechetSmoothSpace_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsFrechetSmoothSpace X ↔
      ∃ (N : X → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
        (∀ x : X, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧ N 0 = 0 ∧
        (∀ c : ℝ, ∀ x : X, N (c • x) = |c| * N x) ∧ (∀ x₁ x₂ : X, N (x₁ + x₂) ≤ N x₁ + N x₂) ∧
        (∀ x : X, x ≠ 0 → DifferentiableAt ℝ N x) ∧
        (∀ x : X, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) x) := Iff.rfl

/-- Every linear subspace of a Fréchet-smooth renormable space is Fréchet-smooth renormable. -/
theorem IsFrechetSmoothSpace.submodule {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : IsFrechetSmoothSpace X) (Y : Submodule ℝ X) : IsFrechetSmoothSpace Y := by
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hEq, h0, hSmul, hAdd, hDiff, hDiffSq⟩ := hX
  exact ⟨fun y ↦ N y.val, c₁, c₂, hc₁, hc₂, fun y ↦ hEq y.val, h0, fun c y ↦ hSmul c y.val,
    fun y₁ y₂ ↦ hAdd y₁.val y₂.val,
    fun y hy ↦ (hDiff y.val (Submodule.coe_eq_zero.not.mpr hy)).comp y Y.subtypeL.differentiableAt,
    fun y ↦ (hDiffSq y.val).comp y Y.subtypeL.differentiableAt⟩

/-- Fréchet-smooth renormability transfers backwards along any continuous linear equivalence
(across arbitrary universes). -/
theorem IsFrechetSmoothSpace.of_continuousLinearEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (hY : IsFrechetSmoothSpace Y) : IsFrechetSmoothSpace X := by
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hEq, h0, hSmul, hAdd, hDiff, hDiffSq⟩ := hY
  let M₁ : ℝ := max ‖(e.symm : Y →L[ℝ] X)‖ 1
  let M₂ : ℝ := max ‖(e : X →L[ℝ] Y)‖ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨fun x ↦ N (e x), c₁ / M₁, c₂ * M₂, div_pos hc₁ hM₁_pos, mul_pos hc₂ hM₂_pos,
    fun x ↦ ⟨?_, ?_⟩, by simp [h0], fun c x ↦ by simp [hSmul],
    fun x₁ x₂ ↦ by simpa [map_add] using hAdd (e x₁) (e x₂),
    fun x hx ↦ (hDiff (e x) (by simpa using hx)).comp x e.differentiableAt,
    fun x ↦ (hDiffSq (e x)).comp x e.differentiableAt⟩
  · have hle : ‖x‖ ≤ M₁ * ‖e x‖ := by
      calc ‖x‖ = ‖e.symm (e x)‖ := by simp
        _ ≤ ‖(e.symm : Y →L[ℝ] X)‖ * ‖e x‖ := e.symm.toContinuousLinearMap.le_opNorm (e x)
        _ ≤ M₁ * ‖e x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hdiv : ‖x‖ / M₁ ≤ ‖e x‖ := (div_le_iff₀' hM₁_pos).2 hle
    calc (c₁ / M₁) * ‖x‖ = c₁ * (‖x‖ / M₁) := by ring
      _ ≤ c₁ * ‖e x‖ := mul_le_mul_of_nonneg_left hdiv hc₁.le
      _ ≤ N (e x) := (hEq (e x)).1
  · calc N (e x) ≤ c₂ * ‖e x‖ := (hEq (e x)).2
      _ ≤ c₂ * (‖(e : X →L[ℝ] Y)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm x) hc₂.le
      _ ≤ c₂ * (M₂ * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hc₂.le
      _ = (c₂ * M₂) * ‖x‖ := by ring

/-- Continuous linear equivalences preserve Fréchet-smooth renormability across universes. -/
theorem isFrechetSmoothSpace_iff_of_continuousLinearEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) : IsFrechetSmoothSpace X ↔ IsFrechetSmoothSpace Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e.symm, fun h ↦ h.of_continuousLinearEquiv e⟩

/-- Universe lifting preserves Fréchet-smooth renormability. -/
theorem isFrechetSmoothSpace_ulift_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsFrechetSmoothSpace (ULift X) ↔ IsFrechetSmoothSpace X :=
  isFrechetSmoothSpace_iff_of_continuousLinearEquiv ContinuousLinearEquiv.ulift

/-- Kadec–Asplund theorem: every real normed space with a separable strong dual is Fréchet-smooth
renormable. -/
theorem isFrechetSmoothSpace_of_separableSpace_strongDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ X)] : IsFrechetSmoothSpace X :=
  exists_frechetSmooth_equiv_norm_of_separableSpace_strongDual

/-- Every finite-dimensional real normed space is Fréchet-smooth renormable. -/
theorem isFrechetSmoothSpace_of_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] : IsFrechetSmoothSpace X :=
  isFrechetSmoothSpace_of_separableSpace_strongDual

/-- Every finite-dimensional normed space over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) is
Fréchet-smooth renormable as a real normed space. -/
theorem isFrechetSmoothSpace_of_rclike {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [FiniteDimensional 𝕜 X] : IsFrechetSmoothSpace X := by
  have : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ 𝕜 X
  exact isFrechetSmoothSpace_of_finiteDimensional

/-- Every real inner product space is Fréchet-smooth renormable via its canonical norm. -/
theorem isFrechetSmoothSpace_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsFrechetSmoothSpace H :=
  ⟨norm, 1, 1, zero_lt_one, zero_lt_one, fun x ↦ ⟨by simp, by simp⟩, norm_zero,
    fun c x ↦ by rw [norm_smul, Real.norm_eq_abs], norm_add_le,
    fun x hx ↦ (contDiffAt_norm ℝ hx).differentiableAt one_ne_zero,
    fun x ↦ (hasStrictFDerivAt_norm_sq x).differentiableAt⟩

private lemma opNorm_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : StrongDual ℝ E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

/-- Continuity of an equivalent sublinear positively homogeneous gauge `N`. -/
lemma continuous_of_gauge_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂) (hN_ub : ∀ x : E, N x ≤ c₂ * ‖x‖)
    (hN_smul : ∀ c : ℝ, ∀ x : E, N (c • x) = |c| * N x)
    (hN_add : ∀ x₁ x₂ : E, N (x₁ + x₂) ≤ N x₁ + N x₂) : Continuous N :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c₂, hc₂.le⟩) fun x y ↦ by
    change dist (N x) (N y) ≤ c₂ * dist x y
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h1 : N x ≤ N y + N (x - y) := by simpa [add_sub_cancel] using hN_add y (x - y)
    have h2 : N y ≤ N x + N (y - x) := by simpa [add_sub_cancel] using hN_add x (y - x)
    have hneg : N (y - x) = N (x - y) := by
      rw [show y - x = (-1 : ℝ) • (x - y) by simp, hN_smul]; simp
    exact ⟨by linarith [hN_ub (x - y)], by linarith [hN_ub (x - y)]⟩).continuous

/-- Convex subgradient and dual-norm bounds for the Fréchet derivative of an equivalent gauge `N`
away from `0`. -/
lemma gauge_fderiv_subgradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → ℝ} {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hN_equiv : ∀ x : E, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖)
    (hN_smul : ∀ c : ℝ, ∀ x : E, N (c • x) = |c| * N x)
    (hN_add : ∀ x₁ x₂ : E, N (x₁ + x₂) ≤ N x₁ + N x₂)
    {u : E} (hu : u ≠ 0) (hdiff : DifferentiableAt ℝ N u) :
    (∀ y : E, (fderiv ℝ N u) (y - u) ≤ N y - N u) ∧
      (fderiv ℝ N u) u = N u ∧ c₁ ≤ ‖fderiv ℝ N u‖ ∧ ‖fderiv ℝ N u‖ ≤ c₂ := by
  let L := fderiv ℝ N u
  have hsub : ∀ w : E, L w ≤ N (u + w) - N u := fun w ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
    have hcurve : HasDerivAt (fun t : ℝ ↦ N (u + t • w)) (L w) 0 := by
      have h0 : HasFDerivAt N L (u + (0 : ℝ) • w) := by simpa [L] using hdiff.hasFDerivAt
      exact h0.comp_hasDerivAt (0 : ℝ) hlin
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (N (u + t • w) - N u)) (𝓝[>] 0) (𝓝 (L w)) := by
      simpa [smul_eq_mul] using hcurve.tendsto_slope_zero_right
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hconv : N (u + t • w) ≤ (1 - t) * N u + t * N (u + w) := by
      have hsplit : u + t • w = (1 - t) • u + t • (u + w) := by
        rw [sub_smul, one_smul, smul_add]; abel
      rw [hsplit]
      exact (hN_add _ _).trans_eq
        (by rw [hN_smul, hN_smul, abs_of_pos (sub_pos.2 ht1), abs_of_pos ht0])
    have h1 : N (u + t • w) - N u ≤ t * (N (u + w) - N u) := by linarith
    simpa [inv_mul_cancel_left₀ ht0.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht0.le)
  have hy : ∀ y : E, L (y - u) ≤ N y - N u := fun y ↦ by simpa [add_sub_cancel] using hsub (y - u)
  have hLu : L u = N u := by
    have h1 := hy 0; rw [zero_sub, map_neg] at h1
    have h2 := hy ((2 : ℝ) • u)
    rw [show (2 : ℝ) • u - u = u by rw [two_smul, add_sub_cancel_left], hN_smul,
      abs_of_pos zero_lt_two] at h2
    have hN0 : N 0 = 0 := by simpa using hN_smul 0 0
    linarith
  have hub : ‖L‖ ≤ c₂ := opNorm_le_of_forall_le hc₂.le fun w ↦
    (hsub w).trans ((by have := hN_add u w; linarith : N (u + w) - N u ≤ N w).trans
      (hN_equiv w).2)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hlb : c₁ ≤ ‖L‖ := le_of_mul_le_mul_right
    ((hN_equiv u).1.trans (hLu ▸ (Real.le_norm_self _).trans (L.le_opNorm u))) hu_pos
  exact ⟨hy, hLu, hlb, hub⟩

/-- Dual-norm bound on `fderiv ℝ (fun z ↦ (N z) ^ 2) x` for an equivalent gauge `N`. -/
lemma norm_fderiv_sq_le_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ x : E, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖)
    (hN_smul : ∀ c : ℝ, ∀ x : E, N (c • x) = |c| * N x)
    (hN_add : ∀ x₁ x₂ : E, N (x₁ + x₂) ≤ N x₁ + N x₂)
    (hN_diff : ∀ x : E, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) x) (x : E) :
    ‖fderiv ℝ (fun z ↦ (N z) ^ 2) x‖ ≤ 2 * c₂ * N x := by
  have hN_nn : ∀ z, 0 ≤ N z := fun z ↦ (mul_nonneg hc₁.le (norm_nonneg z)).trans (hN_equiv z).1
  refine opNorm_le_of_forall_le (by nlinarith [hN_nn x]) fun v ↦ ?_
  let L := fderiv ℝ (fun z ↦ (N z) ^ 2) x
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt (fun z ↦ (N z) ^ 2) L (x + (0 : ℝ) • v) := by
    simpa [L] using (hN_diff x).hasFDerivAt
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((N (x + t • v)) ^ 2 - (N x) ^ 2)) (𝓝[>] 0)
      (𝓝 (L v)) := by
    simpa [smul_eq_mul] using (h2.comp_hasDerivAt (0 : ℝ) h1).tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * ((N (x + t • v)) ^ 2 - (N x) ^ 2) ≤ 2 * N x * N v + t * (N v) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htri := (hN_add x (t • v)).trans_eq (by rw [hN_smul, abs_of_pos ht])
    have hsq := pow_le_pow_left₀ (hN_nn _) htri 2
    have hsub : (N (x + t • v)) ^ 2 - (N x) ^ 2 ≤ t * (2 * N x * N v + t * (N v) ^ 2) := by
      nlinarith
    simpa [inv_mul_cancel_left₀ ht.ne'] using mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 ht.le)
  have hlim : Tendsto (fun t : ℝ ↦ 2 * N x * N v + t * (N v) ^ 2) (𝓝[>] 0)
      (𝓝 (2 * N x * N v)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * (N v) ^ 2) (𝓝[>] 0) (𝓝 (0 * (N v) ^ 2)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const ((N v) ^ 2)
    simpa using (tendsto_const_nhds (x := 2 * N x * N v)).add h0
  nlinarith [le_of_tendsto_of_tendsto hslope hlim hbound, hN_nn x, (hN_equiv v).2]

private lemma continuousAt_gauge_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → ℝ} {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hN_equiv : ∀ x : E, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖)
    (hN_smul : ∀ c : ℝ, ∀ x : E, N (c • x) = |c| * N x)
    (hN_add : ∀ x₁ x₂ : E, N (x₁ + x₂) ≤ N x₁ + N x₂)
    (hdiff : ∀ x : E, x ≠ 0 → DifferentiableAt ℝ N x) {u : E} (hu : u ≠ 0) :
    ContinuousAt (fderiv ℝ N) u := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
    ((hdiff u hu).hasFDerivAt.isLittleO.bound (show 0 < ε / 4 by positivity))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let δ : ℝ := min (δ₁ / 2) (‖u‖ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hu_pos)
  let ρ : ℝ := min δ ((ε * δ) / (8 * c₂))
  refine ⟨ρ, lt_min hδ (div_pos (mul_pos hε hδ) (by positivity)), fun {v} hv_dist ↦ ?_⟩
  have hv_norm : ‖v - u‖ < ρ := by simpa [dist_eq_norm] using hv_dist
  have hv_ne : v ≠ 0 := by
    intro hv0; subst hv0; rw [zero_sub, norm_neg] at hv_norm
    linarith [hv_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
  obtain ⟨hy_v, _, _, hub_v⟩ :=
    gauge_fderiv_subgradient hc₂ hN_equiv hN_smul hN_add hv_ne (hdiff v hv_ne)
  rw [dist_eq_norm]
  refine (opNorm_le_of_forall_le (half_pos hε).le fun w ↦ ?_).trans_lt (half_lt_self hε)
  by_cases hw : w = 0
  · simp [hw]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  let w₀ : E := (δ / ‖w‖) • w
  have hw₀_norm : ‖w₀‖ = δ := by
    dsimp [w₀]; rw [norm_smul, Real.norm_of_nonneg (div_pos hδ hw_pos).le,
      div_mul_cancel₀ _ hw_pos.ne']
  have hrem := hball (y := u + w₀) (by
    rw [dist_eq_norm, add_sub_cancel_left, hw₀_norm]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
  rw [add_sub_cancel_left, hw₀_norm, Real.norm_eq_abs] at hrem
  have hNu : N (u + w₀) - N u ≤ (fderiv ℝ N u) w₀ + (ε / 4) * δ := by
    linarith [(abs_le.mp hrem).2]
  have hNv : N u - N v ≤ c₂ * ‖v - u‖ := by
    have h1 := hN_add v (u - v); rw [add_sub_cancel] at h1
    have h2 := (hN_equiv (u - v)).2; rw [norm_sub_rev] at h2; linarith
  have hsub_v := hy_v (u + w₀)
  rw [show u + w₀ - v = w₀ + (u - v) by abel, map_add] at hsub_v
  have hLv_uv : -(fderiv ℝ N v (u - v)) ≤ c₂ * ‖v - u‖ := by
    have h1 := (Real.le_norm_self _).trans ((fderiv ℝ N v).le_opNorm (v - u))
    rw [show v - u = -(u - v) by abel, map_neg, norm_neg, norm_sub_rev] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hub_v (norm_nonneg _))
  have h2c : 2 * c₂ * ‖v - u‖ ≤ (ε / 4) * δ := by
    have h1 := mul_le_mul_of_nonneg_left (hv_norm.le.trans (min_le_right _ _))
      (show 0 ≤ 2 * c₂ by positivity)
    linarith [show 2 * c₂ * ((ε * δ) / (8 * c₂)) = (ε / 4) * δ by field_simp; ring]
  have hw₀_bd : (fderiv ℝ N v - fderiv ℝ N u) w₀ ≤ (ε / 2) * δ := by
    change fderiv ℝ N v w₀ - fderiv ℝ N u w₀ ≤ _; linarith
  have hw_eq : w = (‖w‖ / δ) • w₀ := by
    dsimp [w₀]; rw [smul_smul]; field_simp [hδ.ne', hw_pos.ne']; rw [one_smul]
  conv_lhs => rw [hw_eq]
  rw [map_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hw₀_bd (div_pos hw_pos hδ).le).trans_eq
    (by field_simp [hδ.ne'])

private lemma separableSpace_strongDual_of_surj_precomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ F)] (L : E →L[ℝ] F)
    (hsurj : Function.Surjective (fun f : StrongDual ℝ F ↦ f.comp L)) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
  hsurj.denseRange.separableSpace <|
    (LipschitzWith.of_dist_le_mul (K := ⟨‖L‖, norm_nonneg L⟩) fun f g ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le (f - g) L).continuous

/-- Every separable real Banach space admitting an equivalent Fréchet-smooth norm has a separable
strong dual. -/
theorem separableSpace_strongDual_of_isFrechetSmoothSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hX : IsFrechetSmoothSpace X) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ X) := by
  by_cases hsub : Subsingleton X
  · have : Subsingleton (StrongDual ℝ X) := ⟨fun f g ↦ ContinuousLinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    infer_instance
  obtain ⟨N, c₁, c₂, hc₁, hc₂, hEq, h0, hSmul, hAdd, hDiff, hDiffSq⟩ := hX
  have hNeg : ∀ x, N (-x) = N x := fun x ↦ by simpa [neg_one_smul] using hSmul (-1) x
  have hCont := continuous_of_gauge_equiv hc₂ (fun x ↦ (hEq x).2) hSmul hAdd
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_cnt.to_subtype
  let F : ℚ × D → StrongDual ℝ X := fun p ↦ (p.1 : ℝ) • fderiv ℝ N p.2.val
  refine TopologicalSpace.SeparableSpace.of_denseRange F (Metric.denseRange_iff.2 fun ξ τ hτ ↦ ?_)
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  by_cases hξ0 : ξ = 0
  · subst hξ0
    obtain ⟨d₀, hd₀⟩ := hD_dense.nonempty
    exact ⟨((0 : ℚ), ⟨d₀, hd₀⟩), by simp [F, hτ]⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : X, ξ x₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hξ0 (ContinuousLinearMap.ext hall)
  let x₂ : X := if 0 < ξ x₁ then x₁ else -x₁
  have hx₂_pos : 0 < ξ x₂ := by
    dsimp [x₂]; split_ifs with h
    · exact h
    · rw [map_neg]; linarith [lt_of_le_of_ne (not_lt.mp h) hx₁]
  have hx₂_ne : x₂ ≠ 0 := fun h ↦ by simp [h] at hx₂_pos
  have hNx₂_pos : 0 < N x₂ := lt_of_lt_of_le (mul_pos hc₁ (norm_pos_iff.2 hx₂_ne)) (hEq x₂).1
  let x₃ : X := (N x₂)⁻¹ • x₂
  have hNx₃ : N x₃ = 1 := by
    dsimp [x₃]; rw [hSmul, abs_of_pos (inv_pos.2 hNx₂_pos), inv_mul_cancel₀ hNx₂_pos.ne']
  have hx₃_pos : 0 < ξ x₃ := by
    dsimp [x₃]; rw [map_smul, smul_eq_mul]; exact mul_pos (inv_pos.2 hNx₂_pos) hx₂_pos
  let S : Set ℝ := (fun y : X ↦ ξ y) '' {y : X | N y ≤ 1}
  have hS_ne : S.Nonempty := ⟨ξ x₃, x₃, hNx₃.le, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖ξ‖ / c₁, by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖y‖ ≤ 1 / c₁ := (le_div_iff₀' hc₁).2 ((hEq y).1.trans hy)
    exact ((Real.le_norm_self _).trans (ξ.le_opNorm y)).trans
      ((mul_le_mul_of_nonneg_left h1 (norm_nonneg ξ)).trans_eq (by ring))⟩
  let Mξ : ℝ := sSup S
  have hMξ_pos : 0 < Mξ := hx₃_pos.trans_le (le_csSup hS_bdd ⟨x₃, hNx₃.le, rfl⟩)
  have hξ_le : ∀ y : X, ξ y ≤ Mξ * N y := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy, h0]
    have hNy : 0 < N y := lt_of_lt_of_le (mul_pos hc₁ (norm_pos_iff.2 hy)) (hEq y).1
    have hmem : N ((N y)⁻¹ • y) ≤ 1 := by
      rw [hSmul, abs_of_pos (inv_pos.2 hNy), inv_mul_cancel₀ hNy.ne']
    have hle := le_csSup hS_bdd ⟨(N y)⁻¹ • y, hmem, rfl⟩
    dsimp only at hle
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hNy, mul_comm] at hle; exact hle
  let η : ℝ := min (Mξ / 2) ((τ / 3) * (3 / 2) / (32 * c₂ + 1))
  have hη_pos : 0 < η := lt_min (half_pos hMξ_pos) (by positivity)
  obtain ⟨_, ⟨y₁, hy₁_N, rfl⟩, hy₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self Mξ hη_pos)
  have hy₁_ξ : 0 < ξ y₁ := by linarith [min_le_left (Mξ / 2) ((τ / 3) * (3 / 2) / (32 * c₂ + 1))]
  have hy₁_ne : y₁ ≠ 0 := fun h ↦ by simp [h] at hy₁_ξ
  have hNy₁_pos : 0 < N y₁ := lt_of_lt_of_le (mul_pos hc₁ (norm_pos_iff.2 hy₁_ne)) (hEq y₁).1
  let y₀ : X := (N y₁)⁻¹ • y₁
  have hNy₀ : N y₀ = 1 := by
    dsimp [y₀]; rw [hSmul, abs_of_pos (inv_pos.2 hNy₁_pos), inv_mul_cancel₀ hNy₁_pos.ne']
  have hy₀_gt : Mξ - η < ξ y₀ := by
    dsimp [y₀]; rw [map_smul, smul_eq_mul]
    exact hy₁_gt.trans_le (le_mul_of_one_le_left hy₁_ξ.le ((one_le_inv₀ hNy₁_pos).2 hy₁_N))
  let Φ : X → EReal := fun y ↦ ((Mξ * N y - ξ y : ℝ) : EReal)
  have hΦ_lsc : LowerSemicontinuous Φ :=
    (EReal.continuous_coe_iff.2 ((continuous_const.mul hCont).sub ξ.continuous)).lowerSemicontinuous
  have hΦ_bdd : ∀ y : X, ((0 : ℝ) : EReal) ≤ Φ y := fun y ↦
    EReal.coe_le_coe_iff.2 (sub_nonneg.2 (hξ_le y))
  have hΦ_min : ∀ y : X, Φ y₀ ≤ Φ y + (η : EReal) := fun y ↦ by
    refine le_trans ?_ (add_le_add (hΦ_bdd y) le_rfl)
    dsimp [Φ]; rw [hNy₀]
    change (((Mξ * 1 - ξ y₀ : ℝ) : EReal)) ≤ ((0 : ℝ) : EReal) + (η : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  obtain ⟨yBar, ψ, gBP, hN_dist, _, _, hmin, hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_min hc₁ hc₂ hEq h0 hNeg hAdd hDiffSq hΦ_lsc ⟨0, hΦ_bdd⟩ hη_pos
      (show (0 : ℝ) < 1 / 2 by norm_num) (EReal.coe_ne_top _) hΦ_min
  have hyBar_ne : yBar ≠ 0 := by
    intro h; subst h; rw [zero_sub, hNeg, hNy₀] at hN_dist; linarith
  have htot_deriv : HasFDerivAt (fun y ↦ Mξ * N y - ξ y + ψ y)
      (Mξ • fderiv ℝ N yBar - ξ + gBP) yBar :=
    (((hDiff yBar hyBar_ne).hasFDerivAt.const_mul Mξ).sub ξ.hasFDerivAt).add hψ_deriv
  have hloc_min : IsLocalMin (fun y ↦ Mξ * N y - ξ y + ψ y) yBar :=
    Filter.Eventually.of_forall fun y ↦ by
      have h1 := hmin y; dsimp [Φ] at h1
      exact EReal.coe_le_coe_iff.1 (by simpa [EReal.coe_add] using h1)
  have hzero : Mξ • fderiv ℝ N yBar - ξ + gBP = 0 :=
    hloc_min.hasFDerivAt_eq_zero htot_deriv
  have hgBP_lt : ‖gBP‖ < τ / 3 := by
    have h1 : η ≤ (τ / 3) * (3 / 2) / (32 * c₂ + 1) := min_le_right _ _
    have h2 : (32 * c₂ * η) / (3 * (1 / 2)) ≤ (32 * c₂ / (32 * c₂ + 1)) * (τ / 3) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 * (1 / 2))]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * c₂ by positivity)
      linarith [show 32 * c₂ * ((τ / 3) * (3 / 2) / (32 * c₂ + 1)) =
        (32 * c₂ / (32 * c₂ + 1)) * (τ / 3) * (3 * (1 / 2)) by field_simp]
    have h4 : (32 * c₂ / (32 * c₂ + 1)) * (τ / 3) < 1 * (τ / 3) :=
      mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (lt_add_one _)) (by positivity)
    linarith
  have h1_dist : ‖Mξ • fderiv ℝ N yBar - ξ‖ < τ / 3 := by
    rwa [show Mξ • fderiv ℝ N yBar - ξ = -gBP by
      have := eq_neg_of_add_eq_zero_left hzero; exact this, norm_neg]
  obtain ⟨_, _, _, hub_yBar⟩ :=
    gauge_fderiv_subgradient hc₂ hEq hSmul hAdd hyBar_ne (hDiff yBar hyBar_ne)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (sub_lt_self Mξ (show 0 < (τ / 3) / (c₂ + 1) by positivity))
  have hq_dist : ‖(q : ℝ) • fderiv ℝ N yBar - Mξ • fderiv ℝ N yBar‖ < τ / 3 := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hq_abs : |(q : ℝ) - Mξ| < (τ / 3) / (c₂ + 1) := abs_lt.2 ⟨by linarith, by linarith⟩
    calc |(q : ℝ) - Mξ| * ‖fderiv ℝ N yBar‖
        ≤ |(q : ℝ) - Mξ| * c₂ := mul_le_mul_of_nonneg_left hub_yBar (abs_nonneg _)
      _ ≤ ((τ / 3) / (c₂ + 1)) * c₂ := mul_le_mul_of_nonneg_right hq_abs.le hc₂.le
      _ < ((τ / 3) / (c₂ + 1)) * (c₂ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one c₂) (by positivity)
      _ = τ / 3 := div_mul_cancel₀ _ (by positivity)
  have hcont_at := continuousAt_gauge_fderiv hc₂ hEq hSmul hAdd hDiff hyBar_ne
  obtain ⟨δd, hδd, hd_ball⟩ := Metric.continuousAt_iff.1 hcont_at
    ((τ / 3) / (|(q : ℝ)| + 1)) (by positivity)
  obtain ⟨d, hd_mem, hd_dist⟩ := Metric.mem_closure_iff.1 (hD_dense yBar) δd hδd
  have hd_fderiv : ‖(q : ℝ) • fderiv ℝ N d - (q : ℝ) • fderiv ℝ N yBar‖ < τ / 3 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hfd : ‖fderiv ℝ N d - fderiv ℝ N yBar‖ < (τ / 3) / (|(q : ℝ)| + 1) := by
      simpa [dist_eq_norm] using hd_ball (by rwa [dist_comm])
    calc |(q : ℝ)| * ‖fderiv ℝ N d - fderiv ℝ N yBar‖
        ≤ |(q : ℝ)| * ((τ / 3) / (|(q : ℝ)| + 1)) :=
          mul_le_mul_of_nonneg_left hfd.le (abs_nonneg _)
      _ < (|(q : ℝ)| + 1) * ((τ / 3) / (|(q : ℝ)| + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = τ / 3 := mul_div_cancel₀ _ (by positivity)
  refine ⟨(q, ⟨d, hd_mem⟩), ?_⟩
  rw [dist_eq_norm]
  calc ‖ξ - F (q, ⟨d, hd_mem⟩)‖
      = ‖F (q, ⟨d, hd_mem⟩) - ξ‖ := norm_sub_rev _ _
    _ ≤ ‖(q : ℝ) • fderiv ℝ N d - (q : ℝ) • fderiv ℝ N yBar‖ +
          ‖(q : ℝ) • fderiv ℝ N yBar - Mξ • fderiv ℝ N yBar‖ +
          ‖Mξ • fderiv ℝ N yBar - ξ‖ := by
        dsimp [F]
        exact (norm_sub_le_norm_sub_add_norm_sub ((q : ℝ) • fderiv ℝ N d)
          (Mξ • fderiv ℝ N yBar) ξ).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub ((q : ℝ) • fderiv ℝ N d)
            ((q : ℝ) • fderiv ℝ N yBar) (Mξ • fderiv ℝ N yBar)) _)
    _ < τ / 3 + τ / 3 + τ / 3 := add_lt_add (add_lt_add hd_fderiv hq_dist) h1_dist
    _ = τ := by ring

/-- Kadec–Asplund–Leach–Whitfield equivalence: a separable real Banach space is Fréchet-smooth
renormable if and only if its strong dual is separable. -/
theorem isFrechetSmoothSpace_iff_separableSpace_strongDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] :
    IsFrechetSmoothSpace X ↔ TopologicalSpace.SeparableSpace (StrongDual ℝ X) :=
  ⟨separableSpace_strongDual_of_isFrechetSmoothSpace,
    fun _ ↦ isFrechetSmoothSpace_of_separableSpace_strongDual⟩

/-- Every complete Fréchet-smooth renormable real Banach space is an Asplund space. -/
theorem isAsplundSpace_of_isFrechetSmoothSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsFrechetSmoothSpace X) : IsAsplundSpace X := by
  intro Y hY
  let Ybar : Submodule ℝ X := Y.topologicalClosure
  have : CompleteSpace Ybar := (Submodule.isClosed_topologicalClosure Y).completeSpace_coe
  let emb : Y →ₗᵢ[ℝ] Ybar :=
    { toLinearMap :=
        ⟨⟨fun y ↦ ⟨y.val, Y.le_topologicalClosure y.property⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      norm_map' := fun _ ↦ rfl }
  have : TopologicalSpace.SeparableSpace Ybar :=
    (Metric.denseRange_iff.2 fun ⟨z, hz⟩ ε hε ↦ by
      obtain ⟨y, hyY, hdist⟩ := Metric.mem_closure_iff.1 hz ε hε
      exact ⟨⟨y, hyY⟩, hdist⟩
    ).separableSpace emb.continuous
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Ybar) :=
    separableSpace_strongDual_of_isFrechetSmoothSpace (hX.submodule Ybar)
  refine separableSpace_strongDual_of_surj_precomp emb.toContinuousLinearMap fun g ↦ ?_
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq Y g
  exact ⟨G.comp Ybar.subtypeL, ContinuousLinearMap.ext fun y ↦ hG y⟩

end FrechetSmoothSpace

/-! ### Reflexive Asplund Permanence and $L^p(\mu)$ Smoothness (`1 < p < ∞`) -/

section ReflexiveAndLp

/-- Every reflexive real normed space
(`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`) is an Asplund space. -/
theorem isAsplundSpace_of_surjective_inclusionInDoubleDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    IsAsplundSpace X := by
  intro Y hY
  let Ybar : Submodule ℝ X := Y.topologicalClosure
  let emb : Y →ₗᵢ[ℝ] Ybar :=
    { toLinearMap :=
        ⟨⟨fun y ↦ ⟨y.val, Y.le_topologicalClosure y.property⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      norm_map' := fun _ ↦ rfl }
  have : TopologicalSpace.SeparableSpace Ybar :=
    (Metric.denseRange_iff.2 fun ⟨z, hz⟩ ε hε ↦ by
      obtain ⟨y, hyY, hdist⟩ := Metric.mem_closure_iff.1 hz ε hε
      exact ⟨⟨y, hyY⟩, hdist⟩
    ).separableSpace emb.continuous
  let R : StrongDual ℝ X →L[ℝ] StrongDual ℝ Ybar := LinearMap.mkContinuous
    { toFun := fun ℓ ↦ ℓ.comp Ybar.subtypeL
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1
    fun ℓ ↦ by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le ℓ Ybar.subtypeL).trans
        (mul_le_of_le_one_right (norm_nonneg ℓ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          fun z ↦ by simp))
  have hYbar_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Ybar) := by
    intro Ψ
    obtain ⟨x, hx_eq⟩ := hX (Ψ.comp R)
    have hx_mem : x ∈ Ybar := (Y.mem_topologicalClosure_iff_forall_dual_eq_zero x).2 fun ℓ hℓ ↦ by
      have hR0 : R ℓ = 0 := ContinuousLinearMap.ext fun ⟨z, hz⟩ ↦
        (Y.mem_topologicalClosure_iff_forall_dual_eq_zero z).1 hz ℓ hℓ
      have hval := DFunLike.congr_fun hx_eq ℓ
      change ℓ x = Ψ (R ℓ) at hval
      rw [hR0, map_zero] at hval; exact hval
    refine ⟨⟨x, hx_mem⟩, ContinuousLinearMap.ext fun η ↦ ?_⟩
    obtain ⟨ℓ, hℓ, _⟩ := exists_extension_norm_eq Ybar η
    have hRℓ : R ℓ = η := ContinuousLinearMap.ext hℓ
    have hval := DFunLike.congr_fun hx_eq ℓ
    change ℓ x = Ψ (R ℓ) at hval
    change η ⟨x, hx_mem⟩ = Ψ η
    rw [← hℓ ⟨x, hx_mem⟩, hval, hRℓ]
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Ybar)) :=
    hYbar_refl.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual ℝ Ybar).continuous
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Ybar) :=
    separableSpace_of_separableSpace_strongDual
  refine separableSpace_strongDual_of_surj_precomp emb.toContinuousLinearMap fun g ↦ ?_
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq Y g
  exact ⟨G.comp Ybar.subtypeL, ContinuousLinearMap.ext fun y ↦ hG y⟩

/-- For `1 < p < ∞`, any measure space `(α, μ)`, and any uniformly convex real Banach space `E`,
the Bochner space `MeasureTheory.Lp E p μ` is an Asplund space. -/
theorem isAsplundSpace_lp_of_uniformConvexSpace {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsAsplundSpace (MeasureTheory.Lp E p μ) :=
  isAsplundSpace_of_surjective_inclusionInDoubleDual
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := E) hp hp_top)

/-- For `1 < p < ∞` on any measure space `(α, μ)`, `MeasureTheory.Lp ℝ p μ` is an Asplund space. -/
theorem isAsplundSpace_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsAsplundSpace (MeasureTheory.Lp ℝ p μ) :=
  isAsplundSpace_lp_of_uniformConvexSpace hp hp_top

private noncomputable def rpowDeriv (q t : ℝ) : ℝ := q * |t| ^ (q - 2) * t

private lemma abs_rpowDeriv {q : ℝ} (hq : 1 < q) (t : ℝ) :
    |rpowDeriv q t| = q * |t| ^ (q - 1) := by
  by_cases ht : t = 0
  · simp [rpowDeriv, ht, Real.zero_rpow (sub_pos.2 hq).ne']
  · have hpos : 0 < |t| := abs_pos.2 ht
    dsimp [rpowDeriv]
    rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hq),
      abs_of_nonneg (Real.rpow_nonneg hpos.le _), mul_assoc,
      ← Real.rpow_add_one hpos.ne', show q - 2 + 1 = q - 1 by ring]

private lemma continuous_rpowDeriv {q : ℝ} (hq : 1 < q) : Continuous (rpowDeriv q) := by
  have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (fun x : ℝ ↦ ‖x‖ ^ q) t) :=
    (contDiff_norm_rpow (E := ℝ) hq).continuous_fderiv one_ne_zero
  have heval : Continuous (fun t : ℝ ↦ (fderiv ℝ (fun x : ℝ ↦ ‖x‖ ^ q) t) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hcont
  refine heval.congr fun t ↦ ?_
  simpa [rpowDeriv, Real.norm_eq_abs, smul_eq_mul] using
    congrArg (· (1 : ℝ)) (fderiv_norm_rpow (E := ℝ) t hq)

private lemma young_rpow_prod_le {q θ A B U H : ℝ} (hθ : 0 < θ) (hθq : θ < q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 < U) (hH : 0 < H) :
    A ^ (q - θ) * B ^ θ ≤
      U ^ (q - θ) * H ^ θ *
        (((q - θ) / q) * (A ^ q / U ^ q) + (θ / q) * (B ^ q / H ^ q)) := by
  have hq : 0 < q := hθ.trans hθq
  have hw₁ : 0 ≤ (q - θ) / q := div_nonneg (sub_nonneg.2 hθq.le) hq.le
  have hw₂ : 0 ≤ θ / q := div_nonneg hθ.le hq.le
  have hw : (q - θ) / q + θ / q = 1 := by field_simp [hq.ne']; ring
  have hx : 0 ≤ A ^ q / U ^ q := div_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hU.le _)
  have hy : 0 ≤ B ^ q / H ^ q := div_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hH.le _)
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hx hy hw
  have hx_pow : (A ^ q / U ^ q) ^ ((q - θ) / q) = A ^ (q - θ) / U ^ (q - θ) := by
    rw [← Real.div_rpow hA hU.le, ← Real.rpow_mul (div_nonneg hA hU.le),
      mul_div_cancel₀ _ hq.ne', Real.div_rpow hA hU.le]
  have hy_pow : (B ^ q / H ^ q) ^ (θ / q) = B ^ θ / H ^ θ := by
    rw [← Real.div_rpow hB hH.le, ← Real.rpow_mul (div_nonneg hB hH.le),
      mul_div_cancel₀ _ hq.ne', Real.div_rpow hB hH.le]
  rw [hx_pow, hy_pow, div_mul_div_comm,
    div_le_iff₀' (mul_pos (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hH _))] at hgm
  exact hgm

private lemma abs_rpowDeriv_sub_le_of_le_two {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (x y : ℝ) :
    |rpowDeriv q x - rpowDeriv q y| ≤ 2 * q * |x - y| ^ (q - 1) := by
  let α : ℝ := q - 1
  have hα0 : 0 < α := sub_pos.2 hq1
  have hα1 : α ≤ 1 := by dsimp [α]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let g : ℝ → ℝ := fun t ↦ |t| ^ (q - 2) * t
  have hg_odd : ∀ t, g (-t) = -g t := fun t ↦ by dsimp [g]; rw [abs_neg, mul_neg]
  have hg_nn : ∀ {t}, 0 ≤ t → g t = t ^ α := fun {t} ht ↦ by
    by_cases ht0 : t = 0
    · simp [g, ht0, Real.zero_rpow hα0.ne']
    · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      dsimp [g, α]; rw [abs_of_pos hp, ← Real.rpow_add_one hp.ne', show q - 2 + 1 = q - 1 by ring]
  have hsame : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → |g u - g v| ≤ 2 * |u - v| ^ α := by
    intro u v hu hv
    have hdir : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ^ α - a ^ α ≤ (b - a) ^ α := fun {a b} ha hab ↦ by
      have hsub := Real.rpow_add_le_add_rpow ha (sub_nonneg.2 hab) hα0.le hα1
      rw [add_sub_cancel] at hsub; linarith
    rw [hg_nn hu, hg_nn hv]
    rcases le_total v u with hvu | huv
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hv hvu hα0.le)),
        abs_of_nonneg (sub_nonneg.2 hvu)]
      linarith [hdir hv hvu, Real.rpow_nonneg (sub_nonneg.2 hvu) α]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hu huv hα0.le)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
      linarith [hdir hu huv, Real.rpow_nonneg (sub_nonneg.2 huv) α]
  have hopp : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 0 → |g u - g v| ≤ 2 * |u - v| ^ α := by
    intro u v hu hv
    have hnv : 0 ≤ -v := neg_nonneg.2 hv
    have heq : g u - g v = u ^ α + (-v) ^ α := by
      have hgv : g v = -((-v) ^ α) := by
        have := hg_odd (-v); rw [neg_neg, hg_nn hnv] at this; linarith
      rw [hg_nn hu, hgv]; ring
    rw [heq, abs_of_nonneg (add_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hnv _)),
      abs_of_nonneg (by linarith : 0 ≤ u - v)]
    linarith [Real.rpow_le_rpow hu (by linarith : u ≤ u - v) hα0.le,
      Real.rpow_le_rpow hnv (by linarith : -v ≤ u - v) hα0.le]
  have hcore : |g x - g y| ≤ 2 * |x - y| ^ α := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact hsame hx hy
    · exact hopp hx hy
    · rw [abs_sub_comm, abs_sub_comm x y]; exact hopp hy hx
    · have h1 := hsame (neg_nonneg.2 hx) (neg_nonneg.2 hy)
      rwa [hg_odd, hg_odd, show -g x - -g y = -(g x - g y) by ring, abs_neg,
        show -x - -y = -(x - y) by ring, abs_neg] at h1
  have hrew : rpowDeriv q x - rpowDeriv q y = q * (g x - g y) := by dsimp [rpowDeriv, g]; ring
  rw [hrew, abs_mul, abs_of_pos hq0]
  exact (mul_le_mul_of_nonneg_left hcore hq0.le).trans_eq (by dsimp [α]; ring)

private lemma hasDerivAt_rpowDeriv_of_two_lt {q : ℝ} (hq : 2 < q) (t : ℝ) :
    HasDerivAt (rpowDeriv q) (q * (q - 1) * |t| ^ (q - 2)) t := by
  have hq2 : 0 < q - 2 := sub_pos.2 hq
  by_cases ht : t = 0
  · subst ht
    rw [abs_zero, Real.zero_rpow hq2.ne', mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun h : ℝ ↦ q * |h| ^ (q - 2)) 0 := by
      fun_prop (discharger := positivity)
    have h0 : q * |(0 : ℝ)| ^ (q - 2) = 0 := by simp [Real.zero_rpow hq2.ne']
    filter_upwards [(hcont.tendsto.eventually (Iio_mem_nhds (h0 ▸ hε)))] with h hh
    simp only [zero_add, rpowDeriv, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _)]
    exact mul_le_mul_of_nonneg_right (le_of_lt hh) (abs_nonneg h)
  · rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hloc : rpowDeriv q =ᶠ[𝓝 t] fun s ↦ -(q * (-s) ^ (q - 1)) := by
        filter_upwards [Iio_mem_nhds hneg] with s hs
        have hns : 0 < -s := neg_pos.2 hs
        dsimp [rpowDeriv]
        rw [show |s| = -s from abs_of_neg hs,
          show q * (-s) ^ (q - 2) * s = -(q * ((-s) ^ (q - 2) * (-s))) by ring,
          ← Real.rpow_add_one hns.ne', show q - 2 + 1 = q - 1 by ring]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ (q - 1))
          (-((q - 1) * (-t) ^ (q - 2))) t := by
        have h := HasDerivAt.rpow_const ((hasDerivAt_id t).neg) (p := q - 1)
          (Or.inl (neg_pos.2 hneg).ne')
        refine h.congr_deriv ?_
        dsimp; rw [show q - 1 - 1 = q - 2 by ring]; ring
      have hd2 := (hd1.const_mul q).neg
      rw [show -(q * -((q - 1) * (-t) ^ (q - 2))) = q * (q - 1) * |t| ^ (q - 2) by
        rw [abs_of_neg hneg]; ring] at hd2
      exact hd2.congr_of_eventuallyEq hloc
    · have hloc : rpowDeriv q =ᶠ[𝓝 t] fun s ↦ q * s ^ (q - 1) := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        dsimp [rpowDeriv]
        rw [abs_of_pos hs, mul_assoc, ← Real.rpow_add_one hs.ne', show q - 2 + 1 = q - 1 by ring]
      have hd1 : HasDerivAt (fun s : ℝ ↦ q * s ^ (q - 1)) (q * ((q - 1) * t ^ (q - 2))) t := by
        have h0 := (HasDerivAt.rpow_const (hasDerivAt_id t) (p := q - 1)
          (Or.inl hpos.ne')).const_mul q
        refine h0.congr_deriv ?_
        dsimp; rw [show q - 1 - 1 = q - 2 by ring]; ring
      rw [show q * ((q - 1) * t ^ (q - 2)) = q * (q - 1) * |t| ^ (q - 2) by
        rw [abs_of_pos hpos]; ring] at hd1
      exact hd1.congr_of_eventuallyEq hloc

private lemma abs_rpowDeriv_sub_le_of_two_lt {q : ℝ} (hq : 2 < q) (a b : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |rpowDeriv q (a + s * b) - rpowDeriv q a| ≤
      q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| + |b| ^ (q - 1)) := by
  have hq2 : 0 < q - 2 := sub_pos.2 hq
  let C : ℝ := q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) + |b| ^ (q - 2))
  have hbd : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖(q * (q - 1) * |a + τ * (s * b)| ^ (q - 2)) * (s * b)‖ ≤ C * |b| := by
    intro τ hτ
    have hsb : |τ * (s * b)| ≤ |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg hs.1]
      have h1 : τ * s ≤ 1 := (mul_le_mul_of_nonneg_right hτ.2 hs.1).trans (by simpa using hs.2)
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (abs_nonneg b) h1
    have hsum : |a + τ * (s * b)| ≤ 2 * max |a| |b| :=
      (abs_add_le _ _).trans (by linarith [hsb, le_max_left |a| |b|, le_max_right |a| |b|])
    have hmax : (max |a| |b|) ^ (q - 2) ≤ |a| ^ (q - 2) + |b| ^ (q - 2) := by
      rcases max_cases |a| |b| with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; linarith [Real.rpow_nonneg (abs_nonneg b) (q - 2)]
      · rw [h1]; linarith [Real.rpow_nonneg (abs_nonneg a) (q - 2)]
    have hrpow : |a + τ * (s * b)| ^ (q - 2) ≤
        (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) + |b| ^ (q - 2)) :=
      (Real.rpow_le_rpow (abs_nonneg _) hsum hq2.le).trans <|
        (Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg a))).trans_le <|
          mul_le_mul_of_nonneg_left hmax (by positivity)
    have hq_nn : 0 ≤ q * (q - 1) := by nlinarith
    have hrpow_nn : 0 ≤ (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) + |b| ^ (q - 2)) :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hq_nn
      (Real.rpow_nonneg (abs_nonneg _) _)), abs_mul, abs_of_nonneg hs.1]
    have hsb2 : s * |b| ≤ |b| := mul_le_of_le_one_left (abs_nonneg b) hs.2
    calc q * (q - 1) * |a + τ * (s * b)| ^ (q - 2) * (s * |b|)
        ≤ q * (q - 1) * ((2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) + |b| ^ (q - 2))) * |b| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow hq_nn) hsb2
            (mul_nonneg hs.1 (abs_nonneg _)) (mul_nonneg hq_nn hrpow_nn)
      _ = C * |b| := by dsimp [C]; ring
  let g : ℝ → ℝ := fun τ ↦ rpowDeriv q (a + τ * (s * b))
  have hg_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((q * (q - 1) * |a + τ * (s * b)| ^ (q - 2)) * (s * b))
        (Icc 0 1) τ := fun τ _ ↦ by
    have h1 := ((hasDerivAt_rpowDeriv_of_two_lt hq (a + τ * (s * b))).comp τ
      (((hasDerivAt_id τ).mul_const (s * b)).const_add a))
    have h2 : HasDerivAt g ((q * (q - 1) * |a + τ * (s * b)| ^ (q - 2)) * (s * b)) τ := by
      refine h1.congr_deriv ?_; simp [one_mul, mul_assoc]
    exact h2.hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hbd (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [g, one_mul, zero_mul, add_zero, sub_zero, norm_one, mul_one,
    Real.norm_eq_abs] at hmvt
  refine hmvt.trans_eq ?_
  dsimp [C]
  by_cases hb0 : b = 0
  · simp [hb0, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · have hb_pos : 0 < |b| := abs_pos.2 hb0
    have hbp : |b| ^ (q - 2) * |b| = |b| ^ (q - 1) := by
      rw [← Real.rpow_add_one hb_pos.ne', show q - 2 + 1 = q - 1 by ring]
    calc q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) + |b| ^ (q - 2)) * |b|
        = q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| + |b| ^ (q - 2) * |b|) := by ring
      _ = q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| + |b| ^ (q - 1)) := by rw [hbp]

private lemma rpow_taylor_rem_le {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    (|a + b| ^ q - |a| ^ q - rpowDeriv q a * b) ∈
      Icc (-(if q ≤ 2 then 2 * q * |b| ^ q
             else q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| ^ 2 + |b| ^ q)))
          (if q ≤ 2 then 2 * q * |b| ^ q
           else q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| ^ 2 + |b| ^ q)) := by
  rw [mem_Icc, ← abs_le]
  let M : ℝ := if q ≤ 2 then 2 * q * |b| ^ q
    else q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| ^ 2 + |b| ^ q)
  let G : ℝ → ℝ := fun s ↦ |a + s * b| ^ q - s * (rpowDeriv q a * b)
  have hG_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt G ((rpowDeriv q (a + s * b) - rpowDeriv q a) * b) (Icc 0 1) s := fun s _ ↦ by
    have h1 := (hasDerivAt_abs_rpow (a + s * b) hq).comp s
      (((hasDerivAt_id s).mul_const b).const_add a)
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * (rpowDeriv q a * b)) (rpowDeriv q a * b) s := by
      simpa using (hasDerivAt_id s).mul_const (rpowDeriv q a * b)
    have hsub : HasDerivWithinAt G
        (q * |a + s * b| ^ (q - 2) * (a + s * b) * (1 * b) - rpowDeriv q a * b)
        (Icc 0 1) s := (h1.sub h2).hasDerivWithinAt
    convert hsub using 1
    dsimp [rpowDeriv]; ring
  have hG_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖(rpowDeriv q (a + s * b) - rpowDeriv q a) * b‖ ≤ M := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hq2 : q ≤ 2
    · simp only [M, hq2, ↓reduceIte]
      have h1 := abs_rpowDeriv_sub_le_of_le_two hq hq2 (a + s * b) a
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1] at h1
      have hsb : (s * |b|) ^ (q - 1) ≤ |b| ^ (q - 1) :=
        Real.rpow_le_rpow (mul_nonneg hs.1 (abs_nonneg b))
          (mul_le_of_le_one_left (abs_nonneg b) hs.2) (sub_pos.2 hq).le
      have h2 := mul_le_mul_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left hsb (by positivity))) (abs_nonneg b)
      refine h2.trans_eq ?_
      by_cases hb0 : b = 0
      · simp [hb0, Real.zero_rpow (zero_lt_one.trans hq).ne']
      · rw [mul_assoc, ← Real.rpow_add_one (abs_pos.2 hb0).ne', show q - 1 + 1 = q by ring]
    · simp only [M, hq2, ↓reduceIte]
      have h1 := mul_le_mul_of_nonneg_right
        (abs_rpowDeriv_sub_le_of_two_lt (lt_of_not_ge hq2) a b hs) (abs_nonneg b)
      refine h1.trans_eq ?_
      by_cases hb0 : b = 0
      · simp [hb0, Real.zero_rpow (zero_lt_one.trans hq).ne']
      · have hbp : |b| ^ (q - 1) * |b| = |b| ^ q := by
          rw [← Real.rpow_add_one (abs_pos.2 hb0).ne', show q - 1 + 1 = q by ring]
        calc q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| + |b| ^ (q - 1)) * |b|
            = q * (q - 1) * (2 : ℝ) ^ (q - 2) *
                (|a| ^ (q - 2) * |b| ^ 2 + |b| ^ (q - 1) * |b|) := by ring
          _ = q * (q - 1) * (2 : ℝ) ^ (q - 2) * (|a| ^ (q - 2) * |b| ^ 2 + |b| ^ q) := by
              rw [hbp]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG_deriv hG_bd (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [G, one_mul, zero_mul, add_zero, sub_zero, norm_one, mul_one,
    Real.norm_eq_abs] at hmvt
  convert hmvt using 1; ring_nf

private lemma integral_rpow_prod_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (u h : MeasureTheory.Lp ℝ p μ) {θ : ℝ} (hθ : 0 < θ) (hθq : θ < p.toReal)
    (hint : Integrable (fun x ↦ |u x| ^ (p.toReal - θ) * |h x| ^ θ) μ) :
    ∫ x, |u x| ^ (p.toReal - θ) * |h x| ^ θ ∂μ ≤ ‖u‖ ^ (p.toReal - θ) * ‖h‖ ^ θ := by
  let q := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < q := by simpa [q] using ENNReal.toReal_strict_mono hp_top hp
  by_cases hu0 : ‖u‖ = 0
  · have huae : u =ᵐ[μ] 0 :=
      Lp.eq_zero_iff_ae_eq_zero.1 ((Lp.norm_eq_zero_iff (zero_lt_one.trans hp)).1 hu0)
    have hzero : (fun x ↦ |u x| ^ (q - θ) * |h x| ^ θ) =ᵐ[μ] 0 :=
      huae.mono fun x hx ↦ by
        change |u x| ^ (q - θ) * |h x| ^ θ = 0
        have hx0 : u x = 0 := hx
        rw [hx0, abs_zero, Real.zero_rpow (sub_pos.2 hθq).ne', zero_mul]
    rw [integral_congr_ae hzero]
    simp [hu0, Real.zero_rpow (sub_pos.2 hθq).ne']
  by_cases hh0 : ‖h‖ = 0
  · have hhae : h =ᵐ[μ] 0 :=
      Lp.eq_zero_iff_ae_eq_zero.1 ((Lp.norm_eq_zero_iff (zero_lt_one.trans hp)).1 hh0)
    have hzero : (fun x ↦ |u x| ^ (q - θ) * |h x| ^ θ) =ᵐ[μ] 0 :=
      hhae.mono fun x hx ↦ by
        change |u x| ^ (q - θ) * |h x| ^ θ = 0
        have hx0 : h x = 0 := hx
        rw [hx0, abs_zero, Real.zero_rpow hθ.ne', mul_zero]
    rw [integral_congr_ae hzero]
    simp [hh0, Real.zero_rpow hθ.ne']
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (Lp.norm_def u ▸ ENNReal.toReal_nonneg) (Ne.symm hu0)
  have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (Lp.norm_def h ▸ ENNReal.toReal_nonneg) (Ne.symm hh0)
  have hint_u : Integrable (fun x ↦ |u x| ^ q) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp u).integrable_norm_rpow hp0 hp_top
  have hint_h : Integrable (fun x ↦ |h x| ^ q) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp h).integrable_norm_rpow hp0 hp_top
  let rhs : α → ℝ := fun x ↦ ‖u‖ ^ (q - θ) * ‖h‖ ^ θ *
    (((q - θ) / q) * (|u x| ^ q / ‖u‖ ^ q) + (θ / q) * (|h x| ^ q / ‖h‖ ^ q))
  have hint_rhs : Integrable rhs μ :=
    (((hint_u.div_const _).const_mul _).add ((hint_h.div_const _).const_mul _)).const_mul _
  have hle := integral_mono hint hint_rhs fun x ↦
    young_rpow_prod_le hθ hθq (abs_nonneg _) (abs_nonneg _) hu_pos hh_pos
  refine hle.trans_eq ?_
  have hInt_u : ∫ x, |u x| ^ q ∂μ = ‖u‖ ^ q := by
    simpa [q, Real.norm_eq_abs] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top u
  have hInt_h : ∫ x, |h x| ^ q ∂μ = ‖h‖ ^ q := by
    simpa [q, Real.norm_eq_abs] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top h
  dsimp [rhs]
  rw [integral_const_mul,
    integral_add ((hint_u.div_const _).const_mul _) ((hint_h.div_const _).const_mul _),
    integral_const_mul, integral_const_mul, integral_div, integral_div, hInt_u, hInt_h,
    div_self (Real.rpow_pos_of_pos hu_pos q).ne', div_self (Real.rpow_pos_of_pos hh_pos q).ne']
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  field_simp [hq0]; ring

/-- Mazur's smoothness theorem: for `1 < p < ∞` on any measure space `(α, μ)`, the Banach space
`MeasureTheory.Lp ℝ p μ` is Fréchet-smooth renormable (in fact its canonical `L^p` norm is
Fréchet differentiable away from `0` and has everywhere Fréchet differentiable square). -/
theorem isFrechetSmoothSpace_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsFrechetSmoothSpace (MeasureTheory.Lp ℝ p μ) := by
  let X := MeasureTheory.Lp ℝ p μ
  let q : ℝ := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 1 < q := by simpa [q] using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hint_q : ∀ f : X, Integrable (fun x ↦ |f x| ^ q) μ := fun f ↦ by
    simpa [q, Real.norm_eq_abs] using (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  have hInt_q : ∀ f : X, ∫ x, |f x| ^ q ∂μ = ‖f‖ ^ q := fun f ↦ by
    simpa [q, Real.norm_eq_abs] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f
  have hint_pair : ∀ u h : X, Integrable (fun x ↦ rpowDeriv q (u x) * h x) μ := fun u h ↦ by
    have hmeas : AEStronglyMeasurable (fun x ↦ rpowDeriv q (u x) * h x) μ :=
      ((continuous_rpowDeriv hq).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
        (Lp.aestronglyMeasurable h)
    refine Integrable.mono' (((hint_q u).const_mul (q - 1)).add (hint_q h)) hmeas
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_rpowDeriv hq]
    have hy := young_rpow_prod_le (q := q) (θ := 1) zero_lt_one hq
      (abs_nonneg (u x)) (abs_nonneg (h x)) zero_lt_one zero_lt_one
    simp only [Real.one_rpow, div_one, one_mul] at hy
    calc q * |u x| ^ (q - 1) * |h x|
        = q * (|u x| ^ (q - 1) * |h x| ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
      _ ≤ q * (((q - 1) / q) * |u x| ^ q + (1 / q) * |h x| ^ q) :=
          mul_le_mul_of_nonneg_left hy hq0.le
      _ = (q - 1) * |u x| ^ q + |h x| ^ q := by field_simp [hq0.ne']
  have hhasFDeriv_q : ∀ u : X, ∃ L : StrongDual ℝ X,
      HasFDerivAt (fun z : X ↦ ‖z‖ ^ q) L u := fun u ↦ by
    have hbd : ∀ h : X, ‖∫ x, rpowDeriv q (u x) * h x ∂μ‖ ≤ (q * ‖u‖ ^ (q - 1)) * ‖h‖ := fun h ↦
      calc ‖∫ x, rpowDeriv q (u x) * h x ∂μ‖
          ≤ ∫ x, ‖rpowDeriv q (u x) * h x‖ ∂μ := norm_integral_le_integral_norm _
        _ = q * ∫ x, |u x| ^ (q - 1) * |h x| ^ (1 : ℝ) ∂μ := by
            rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_rpowDeriv hq, Real.rpow_one, mul_assoc]
        _ ≤ q * (‖u‖ ^ (q - 1) * ‖h‖ ^ (1 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (integral_rpow_prod_le hp hp_top u h zero_lt_one hq ?_) hq0.le
            exact (((hint_pair u h).norm).const_mul q⁻¹).congr (ae_of_all _ fun x ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_rpowDeriv hq, Real.rpow_one]
              rw [show q⁻¹ * (q * |u x| ^ (q - 1) * |h x|) = |u x| ^ (q - 1) * |h x| by
                field_simp [hq0.ne']])
        _ = (q * ‖u‖ ^ (q - 1)) * ‖h‖ := by rw [Real.rpow_one, mul_assoc]
    let L : StrongDual ℝ X := LinearMap.mkContinuous
      { toFun := fun h ↦ ∫ x, rpowDeriv q (u x) * h x ∂μ
        map_add' := fun h₁ h₂ ↦ by
          rw [← integral_add (hint_pair u h₁) (hint_pair u h₂)]
          exact integral_congr_ae ((Lp.coeFn_add h₁ h₂).mono fun x hx ↦ by
            change rpowDeriv q (u x) * (h₁ + h₂) x = _; rw [hx, Pi.add_apply, mul_add])
        map_smul' := fun c h ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          exact integral_congr_ae ((Lp.coeFn_smul c h).mono fun x hx ↦ by
            change rpowDeriv q (u x) * (c • h) x = _; rw [hx, Pi.smul_apply, smul_eq_mul]; ring)
      } (q * ‖u‖ ^ (q - 1)) hbd
    refine ⟨L, hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)⟩
    have hrem_bd : ∀ h : X, ‖‖u + h‖ ^ q - ‖u‖ ^ q - L h‖ ≤
        (if q ≤ 2 then 2 * q * ‖h‖ ^ q
         else q * (q - 1) * (2 : ℝ) ^ (q - 2) * (‖u‖ ^ (q - 2) * ‖h‖ ^ 2 + ‖h‖ ^ q)) := fun h ↦ by
      have heq : ‖u + h‖ ^ q - ‖u‖ ^ q - L h =
          ∫ x, (|u x + h x| ^ q - |u x| ^ q - rpowDeriv q (u x) * h x) ∂μ := by
        have hadd_ae : (fun x ↦ |(u + h) x| ^ q) =ᵐ[μ] fun x ↦ |u x + h x| ^ q :=
          (Lp.coeFn_add u h).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply]
        have hint_uh : Integrable (fun x ↦ |u x + h x| ^ q) μ := (hint_q (u + h)).congr hadd_ae
        rw [← hInt_q (u + h), integral_congr_ae hadd_ae, ← hInt_q u]
        change (∫ x, |u x + h x| ^ q ∂μ) - (∫ x, |u x| ^ q ∂μ) -
          (∫ x, rpowDeriv q (u x) * h x ∂μ) = _
        have hsub1 : (∫ x, |u x + h x| ^ q ∂μ) - (∫ x, |u x| ^ q ∂μ) =
            ∫ x, (|u x + h x| ^ q - |u x| ^ q) ∂μ := (integral_sub hint_uh (hint_q u)).symm
        have hsub2 : (∫ x, (|u x + h x| ^ q - |u x| ^ q) ∂μ) - (∫ x, rpowDeriv q (u x) * h x ∂μ) =
            ∫ x, (|u x + h x| ^ q - |u x| ^ q - rpowDeriv q (u x) * h x) ∂μ :=
          (integral_sub (hint_uh.sub (hint_q u)) (hint_pair u h)).symm
        rw [hsub1, hsub2]
      rw [heq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_rem : Integrable (fun x ↦
          ‖|u x + h x| ^ q - |u x| ^ q - rpowDeriv q (u x) * h x‖) μ := by
        have hadd_ae : (fun x ↦ |(u + h) x| ^ q) =ᵐ[μ] fun x ↦ |u x + h x| ^ q :=
          (Lp.coeFn_add u h).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply]
        exact (((hint_q (u + h)).congr hadd_ae).sub (hint_q u) |>.sub (hint_pair u h)).norm
      by_cases hq2 : q ≤ 2
      · simp only [hq2, ↓reduceIte]
        refine (integral_mono hint_rem ((hint_q h).const_mul (2 * q)) fun x ↦ ?_).trans_eq
          (by rw [integral_const_mul, hInt_q h])
        have ht := rpow_taylor_rem_le hq (u x) (h x)
        simp only [hq2, ↓reduceIte] at ht
        simpa [Real.norm_eq_abs] using abs_le.2 ht
      · simp only [hq2, ↓reduceIte]
        have hq_gt2 : 2 < q := lt_of_not_ge hq2
        let Cq : ℝ := q * (q - 1) * (2 : ℝ) ^ (q - 2)
        have hint_u2 : Integrable (fun x ↦ |u x| ^ (q - 2) * |h x| ^ (2 : ℝ)) μ := by
          have hmeas : AEStronglyMeasurable (fun x ↦ |u x| ^ (q - 2) * |h x| ^ (2 : ℝ)) μ :=
            (((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.2 hq_gt2).le
                ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
              ((continuous_abs.rpow_const fun _ ↦ Or.inr zero_le_two
                ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)))
          refine Integrable.mono' (((hint_q u).const_mul ((q - 2) / q)).add
            ((hint_q h).const_mul (2 / q))) hmeas (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          simpa using young_rpow_prod_le zero_lt_two hq_gt2 (abs_nonneg (u x))
            (abs_nonneg (h x)) zero_lt_one zero_lt_one
        have hint_rhs : Integrable
            (fun x ↦ Cq * (|u x| ^ (q - 2) * |h x| ^ (2 : ℝ) + |h x| ^ q)) μ :=
          (hint_u2.add (hint_q h)).const_mul Cq
        refine (integral_mono hint_rem hint_rhs fun x ↦ ?_).trans ?_
        · have ht := rpow_taylor_rem_le hq (u x) (h x)
          simp only [hq2, ↓reduceIte] at ht
          rw [Real.rpow_two]; exact abs_le.2 ht
        · rw [integral_const_mul, integral_add hint_u2 (hint_q h), hInt_q h]
          have hle := integral_rpow_prod_le hp hp_top u h zero_lt_two hq_gt2 hint_u2
          have hle' : ∫ x, |u x| ^ (q - 2) * |h x| ^ (2 : ℝ) ∂μ ≤
              ‖u‖ ^ (q - 2) * ‖h‖ ^ (2 : ℝ) := hle
          rw [Real.rpow_two] at hle'
          exact mul_le_mul_of_nonneg_left (add_le_add_left hle' (‖h‖ ^ q))
            (by dsimp [Cq]; positivity)
    by_cases hq2 : q ≤ 2
    · have hcont : ContinuousAt (fun t : ℝ ↦ 2 * q * |t| ^ (q - 1)) 0 := by
        fun_prop (discharger := exact (sub_pos.2 hq).le)
      have h0 : 2 * q * |(0 : ℝ)| ^ (q - 1) = 0 := by simp [Real.zero_rpow (sub_pos.2 hq).ne']
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : X) hδ] with h hh
      have hlt : 2 * q * ‖h‖ ^ (q - 1) ≤ ε := by
        have := hball (x := ‖h‖) (by simpa [Real.dist_eq, dist_eq_norm] using hh)
        rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        simpa using this.le
      refine (hrem_bd h).trans ?_
      simp only [hq2, ↓reduceIte]
      by_cases hh0 : h = 0
      · simp [hh0, Real.zero_rpow hq0.ne']
      · rw [show ‖h‖ ^ q = ‖h‖ ^ (q - 1) * ‖h‖ by
          rw [← Real.rpow_add_one (norm_pos_iff.2 hh0).ne', show q - 1 + 1 = q by ring],
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hlt (norm_nonneg h)
    · let Cq : ℝ := q * (q - 1) * (2 : ℝ) ^ (q - 2)
      have hcont : ContinuousAt (fun t : ℝ ↦ Cq * (‖u‖ ^ (q - 2) * |t| + |t| ^ (q - 1))) 0 := by
        fun_prop (discharger := exact (sub_pos.2 hq).le)
      have h0 : Cq * (‖u‖ ^ (q - 2) * |(0 : ℝ)| + |(0 : ℝ)| ^ (q - 1)) = 0 := by
        simp [Real.zero_rpow (sub_pos.2 hq).ne']
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : X) hδ] with h hh
      have hlt : Cq * (‖u‖ ^ (q - 2) * ‖h‖ + ‖h‖ ^ (q - 1)) ≤ ε := by
        have := hball (x := ‖h‖) (by simpa [Real.dist_eq, dist_eq_norm] using hh)
        rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [Cq]; positivity)] at this
        simpa using this.le
      refine (hrem_bd h).trans ?_
      simp only [hq2, ↓reduceIte]
      by_cases hh0 : h = 0
      · simp [hh0, Real.zero_rpow hq0.ne']
      · have hrew : Cq * (‖u‖ ^ (q - 2) * ‖h‖ ^ 2 + ‖h‖ ^ q) =
            (Cq * (‖u‖ ^ (q - 2) * ‖h‖ + ‖h‖ ^ (q - 1))) * ‖h‖ := by
          rw [show ‖h‖ ^ q = ‖h‖ ^ (q - 1) * ‖h‖ by
            rw [← Real.rpow_add_one (norm_pos_iff.2 hh0).ne', show q - 1 + 1 = q by ring]]
          ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hlt (norm_nonneg h)
  have hdiff_norm : ∀ u : X, u ≠ 0 → DifferentiableAt ℝ (fun z : X ↦ ‖z‖) u := fun u hu ↦ by
    obtain ⟨L, hL⟩ := hhasFDeriv_q u
    have hpos : ‖u‖ ^ q ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hu) q).ne'
    have hcomp := (HasFDerivAt.rpow_const hL (Or.inl hpos) (p := q⁻¹)).differentiableAt
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    exact (Real.rpow_rpow_inv (norm_nonneg z) hq0.ne').symm
  have hdiff_sq : ∀ u : X, DifferentiableAt ℝ (fun z : X ↦ ‖z‖ ^ 2) u := fun u ↦ by
    by_cases hu : u = 0
    · subst hu
      refine ⟨0, hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦
        Metric.eventually_nhds_iff.2 ⟨ε, hε, fun h hh ↦ ?_⟩)⟩
      have hhn : ‖h‖ < ε := by simpa [dist_zero_right] using hh
      simp only [zero_add, norm_zero, zero_apply, sq, sub_zero]
      rw [mul_zero, sub_zero, Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
      exact mul_le_mul_of_nonneg_right hhn.le (norm_nonneg h)
    · convert (hdiff_norm u hu).mul (hdiff_norm u hu) using 1; ext z; simp [sq]
  exact ⟨norm, 1, 1, zero_lt_one, zero_lt_one, fun x ↦ ⟨by simp, by simp⟩, norm_zero,
    fun c x ↦ by rw [norm_smul, Real.norm_eq_abs], norm_add_le, hdiff_norm, hdiff_sq⟩

end ReflexiveAndLp

/-! ### `[Nontrivial]` Banach-Space Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` is a Fréchet-smooth renormable Banach space. -/
theorem isFrechetSmoothSpace_real : IsFrechetSmoothSpace ℝ :=
  isFrechetSmoothSpace_of_finiteDimensional

/-- `[Nontrivial]` positive witness for `IsFrechetSmoothSpace` in every universe `u`. -/
theorem exists_nontrivial_isFrechetSmoothSpace.{u} :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X), IsFrechetSmoothSpace X :=
  ⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    isFrechetSmoothSpace_ulift_iff.2 isFrechetSmoothSpace_real⟩

/-- Negative witness: the separable Banach space `ℓ¹(ℕ)` fails `IsFrechetSmoothSpace`. -/
theorem not_isFrechetSmoothSpace_l1 : ¬ IsFrechetSmoothSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
  fun h ↦ not_isAsplundSpace_l1 (isAsplundSpace_of_isFrechetSmoothSpace h)

/-- `[Nontrivial]` negative witness for `IsFrechetSmoothSpace` (`ULift ℓ¹(ℕ)`) in every
universe `u`. -/
theorem exists_nontrivial_not_isFrechetSmoothSpace.{u} :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X), ¬ IsFrechetSmoothSpace X := by
  let X0 := lp (fun _ : ℕ ↦ ℝ) 1
  have hnt0 : Nontrivial X0 := ⟨⟨lp.single 1 0 (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun f : X0 ↦ f 0) h
    rw [lp.single_apply_self] at h0; norm_num at h0⟩⟩
  have hnt : Nontrivial (ULift.{u} X0) := Equiv.ulift.symm.injective.nontrivial
  exact ⟨ULift.{u} X0, inferInstance, inferInstance, inferInstance, hnt,
    fun h ↦ not_isFrechetSmoothSpace_l1 (isFrechetSmoothSpace_ulift_iff.1 h)⟩

end Witnesses

end VariationalAnalysis
