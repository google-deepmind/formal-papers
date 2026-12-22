/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SuccessiveConvex.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# KKT Subproblem Duality and Strong-Concavity Perturbation Stability

Constrained subproblem duality and strong-concavity perturbation stability for Successive
Convex/Concave Approximation (SCA / CSSCA) in real normed and Hilbert spaces:

1. **2D Hahn–Banach KKT multipliers and Slater bounds**:
   Existence, complementary slackness, Lagrangian global optimality, variational inequality, and
   explicit Slater multiplier upper bound `λ ≤ (f₀ xHat - f₀ x_s) / f₁ x_s` for concave
   constrained subproblems (`Optimization.exists_lagrange_multiplier_concave_subproblem`,
   `Optimization.exists_kkt_multiplier_concave_subproblem`).
2. **Strong-concavity quadratic growth, perturbation stability, and radial-projection Lipschitz
   continuity**:
   Quadratic growth for `StrongConcaveOn` maximizers
   (`Optimization.strongConcaveOn_quadratic_growth_of_isMaxOn`), $O(\sqrt{\Delta})$ maximizer
   stability under unconstrained and Slater-constrained uniform perturbations
   (`Optimization.norm_sub_le_of_strongConcaveOn_perturbation`,
   `Optimization.norm_sub_le_of_strongConcaveOn_slater_perturbation`), and explicit Lipschitz
   continuity of the closed-ball radial-projection maximizer `Optimization.qQuadBallMax`
   (`Optimization.norm_qQuadBallMax_sub_le`).
3. **Concrete `EuclideanSpace ℝ (Fin 2)` witness**:
   An explicit `Fin 2` Slater-constrained quadratic subproblem KKT multiplier and radial-projection
   witness (`Optimization.exists_kkt_multiplier_finTwo_witness`).

## Main declarations

- **Subproblem KKT multipliers**:
  `Optimization.exists_lagrange_multiplier_concave_subproblem`,
  `Optimization.eq_zero_of_forall_inner_sub_nonpos`,
  `Optimization.exists_kkt_multiplier_concave_subproblem`.
- **Strong-concavity perturbation stability and ball-projection Lipschitzness**:
  `Optimization.strongConcaveOn_quadratic_growth_of_isMaxOn`,
  `Optimization.strongConcaveOn_add_concaveOn`,
  `Optimization.norm_sub_sq_le_of_strongConcaveOn_perturbation`,
  `Optimization.norm_sub_le_of_strongConcaveOn_perturbation`,
  `Optimization.norm_sub_sq_le_of_strongConcaveOn_slater_perturbation`,
  `Optimization.norm_sub_le_of_strongConcaveOn_slater_perturbation`,
  `Optimization.norm_qQuadBallMax_sub_le`.
- **Concrete `Fin 2` witness**:
  `Optimization.exists_kkt_multiplier_finTwo_witness`.

## References

* Minjie Tang, Photios A. Stavrou, Marios Kountouris, *CSI-Free Low-Complexity Remote State
  Estimation over Wireless MIMO Fading Channels using Semantic Analog Aggregation*,
  arXiv:2501.14358 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Optimization

/-! ### 1. 2D Hahn–Banach KKT Multipliers for Concave Constrained Subproblems -/

section ConcaveSubproblemKKT

private lemma strongDual_prod_real_apply (L : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    L p = L (1, 0) * p.1 + L (0, 1) * p.2 := by
  have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • ((0 : ℝ), 1) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma strict_convex_comb_lt {a b u₁ u₂ v₁ v₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h1 : u₁ < v₁) (h2 : u₂ < v₂) :
    a * u₁ + b * u₂ < a * v₁ + b * v₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using h2
  · have hlt : a * u₁ < a * v₁ := mul_lt_mul_of_pos_left h1 ha_pos
    have hle : b * u₂ ≤ b * v₂ := mul_le_mul_of_nonneg_left h2.le hb
    linarith

/-- **2D Hahn–Banach KKT multiplier theorem for concave constrained maximization**:
if `f₀, f₁ : E → ℝ` are concave on a convex set `S`, `xHat ∈ S` maximizes `f₀` over
`{y ∈ S | 0 ≤ f₁ y}`, and Slater's condition holds (`∃ x_s ∈ S, 0 < f₁ x_s`), then there exists a
Lagrange multiplier `lam ≥ 0` satisfying complementary slackness `lam * f₁ xHat = 0`, global
Lagrangian optimality `∀ y ∈ S, f₀ y + lam * f₁ y ≤ f₀ xHat + lam * f₁ xHat`, and the explicit
Slater multiplier bound `lam ≤ (f₀ xHat - f₀ x_s) / f₁ x_s`. -/
theorem exists_lagrange_multiplier_concave_subproblem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S)
    {f₀ f₁ : E → ℝ} (hf₀ : ConcaveOn ℝ S f₀) (hf₁ : ConcaveOn ℝ S f₁)
    {xHat x_s : E} (hxHat_mem : xHat ∈ S) (hxHat_feas : 0 ≤ f₁ xHat)
    (hxHat_max : ∀ y ∈ S, 0 ≤ f₁ y → f₀ y ≤ f₀ xHat)
    (hx_s_mem : x_s ∈ S) (hx_s_pos : 0 < f₁ x_s) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * f₁ xHat = 0 ∧
      (∀ y ∈ S, f₀ y + lam * f₁ y ≤ f₀ xHat + lam * f₁ xHat) ∧
      lam ≤ (f₀ xHat - f₀ x_s) / f₁ x_s := by
  let A : Set (ℝ × ℝ) := {p | ∃ y ∈ S, p.1 < f₀ y - f₀ xHat ∧ p.2 < f₁ y}
  let B : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
  have hA_conv : Convex ℝ A := by
    rintro p ⟨y₁, hy₁, hp1, hp2⟩ q ⟨y₂, hy₂, hq1, hq2⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hS hy₁ hy₂ ha hb hab, ?_, ?_⟩
    · have hconc := hf₀.2 hy₁ hy₂ ha hb hab
      simp only [smul_eq_mul] at hconc
      have hlt := strict_convex_comb_lt ha hb hab hp1 hq1
      have hconst : a * f₀ xHat + b * f₀ xHat = f₀ xHat := by
        calc a * f₀ xHat + b * f₀ xHat = (a + b) * f₀ xHat := by ring
          _ = f₀ xHat := by rw [hab, one_mul]
      change a * p.1 + b * q.1 < f₀ (a • y₁ + b • y₂) - f₀ xHat
      linarith
    · have hconc := hf₁.2 hy₁ hy₂ ha hb hab
      simp only [smul_eq_mul] at hconc
      have hlt := strict_convex_comb_lt ha hb hab hp2 hq2
      change a * p.2 + b * q.2 < f₁ (a • y₁ + b • y₂)
      linarith
  have hA_open : IsOpen A := by
    have hEq : A = ⋃ y ∈ S, (Set.Iio (f₀ y - f₀ xHat) ×ˢ Set.Iio (f₁ y)) := by
      ext ⟨u, v⟩
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, Set.mem_Iio, A]
      exact ⟨fun ⟨y, hy, hu, hv⟩ ↦ ⟨y, hy, hu, hv⟩, fun ⟨y, hy, hu, hv⟩ ↦ ⟨y, hy, hu, hv⟩⟩
    rw [hEq]
    exact isOpen_biUnion fun y _ ↦ isOpen_Iio.prod isOpen_Iio
  have hB_conv : Convex ℝ B := (convex_Ici 0).prod (convex_Ici 0)
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨y, hy, hu, hv⟩ ⟨hu0, hv0⟩
    simp only [Set.mem_Ici] at hu0 hv0
    have hfy : f₀ y ≤ f₀ xHat := hxHat_max y hy (hv0.trans hv.le)
    linarith
  obtain ⟨L, u, hLA, hLB⟩ := geometric_hahn_banach_open hA_conv hA_open hB_conv hDisj
  let α : ℝ := L (1, 0)
  let β : ℝ := L (0, 1)
  have hu_le : u ≤ 0 := by
    have h0 := hLB (0, 0) ⟨le_rfl, le_rfl⟩
    rw [strongDual_prod_real_apply] at h0
    linarith
  have hα_nonneg : 0 ≤ α := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := max 0 ((u - 1) / α)
    have ht_nonneg : 0 ≤ t := le_max_left 0 _
    have hB_mem : (t, (0 : ℝ)) ∈ B := ⟨ht_nonneg, le_rfl⟩
    have h1 := hLB (t, 0) hB_mem
    rw [strongDual_prod_real_apply] at h1
    change u ≤ α * t + β * 0 at h1
    have ht_ge : (u - 1) / α ≤ t := le_max_right 0 _
    have hmul : α * t ≤ u - 1 := by
      have := mul_le_mul_of_nonpos_left ht_ge hlt.le
      rwa [mul_div_cancel₀ _ hlt.ne] at this
    linarith
  have hβ_nonneg : 0 ≤ β := by
    by_contra hlt
    push Not at hlt
    let t : ℝ := max 0 ((u - 1) / β)
    have ht_nonneg : 0 ≤ t := le_max_left 0 _
    have hB_mem : ((0 : ℝ), t) ∈ B := ⟨le_rfl, ht_nonneg⟩
    have h1 := hLB (0, t) hB_mem
    rw [strongDual_prod_real_apply] at h1
    change u ≤ α * 0 + β * t at h1
    have ht_ge : (u - 1) / β ≤ t := le_max_right 0 _
    have hmul : β * t ≤ u - 1 := by
      have := mul_le_mul_of_nonpos_left ht_ge hlt.le
      rwa [mul_div_cancel₀ _ hlt.ne] at this
    linarith
  have h_ineq : ∀ y ∈ S, α * (f₀ y - f₀ xHat) + β * f₁ y ≤ u := by
    intro y hy
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let δ' : ℝ := δ / (α + β + 1)
    have hδ'_pos : 0 < δ' := by positivity
    have hp : (f₀ y - f₀ xHat - δ', f₁ y - δ') ∈ A :=
      ⟨y, hy, by linarith, by linarith⟩
    have hLp := hLA _ hp
    rw [strongDual_prod_real_apply] at hLp
    change α * (f₀ y - f₀ xHat - δ') + β * (f₁ y - δ') < u at hLp
    have hmul_le : (α + β) * δ' ≤ δ := by
      dsimp only [δ']
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have h_at_xHat := h_ineq xHat hxHat_mem
  simp only [sub_self, mul_zero, zero_add] at h_at_xHat
  have hβf_nonneg : 0 ≤ β * f₁ xHat := mul_nonneg hβ_nonneg hxHat_feas
  have hu_zero : u = 0 := by linarith
  have hcomp : β * f₁ xHat = 0 := by linarith
  have hα_pos : 0 < α := by
    rcases hα_nonneg.eq_or_lt with hα0 | hα_pos
    · exfalso
      have h_at_xs := h_ineq x_s hx_s_mem
      rw [← hα0, hu_zero, zero_mul, zero_add] at h_at_xs
      have hβ0 : β = 0 := by
        rcases hβ_nonneg.eq_or_lt with h0 | hpos
        · exact h0.symm
        · linarith [mul_pos hpos hx_s_pos]
      have hneg1 : ((-1 : ℝ), (-1 : ℝ)) ∈ A :=
        ⟨xHat, hxHat_mem, by linarith, by linarith⟩
      have hL1 := hLA _ hneg1
      rw [strongDual_prod_real_apply] at hL1
      change α * (-1) + β * (-1) < u at hL1
      rw [← hα0, hβ0, hu_zero] at hL1
      linarith
    · exact hα_pos
  refine ⟨β / α, div_nonneg hβ_nonneg hα_pos.le, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, hcomp, zero_div]
  · intro y hy
    have hy_in := h_ineq y hy
    rw [hu_zero] at hy_in
    have hdiv : (β * f₁ y) / α ≤ f₀ xHat - f₀ y := (div_le_iff₀ hα_pos).mpr (by linarith)
    rw [← div_mul_eq_mul_div] at hdiv
    have hcomp_div : (β / α) * f₁ xHat = 0 := by rw [div_mul_eq_mul_div, hcomp, zero_div]
    linarith
  · have hxs_in := h_ineq x_s hx_s_mem
    rw [hu_zero] at hxs_in
    have h1 : (β / α) * f₁ x_s ≤ f₀ xHat - f₀ x_s := by
      have hdiv : (β * f₁ x_s) / α ≤ f₀ xHat - f₀ x_s := (div_le_iff₀ hα_pos).mpr (by linarith)
      rwa [← div_mul_eq_mul_div] at hdiv
    exact (le_div_iff₀ hx_s_pos).mpr h1

/-- If `⟪g, y - x⟫_ℝ ≤ 0` for every `y` in an inner product space, then `g = 0`. -/
theorem eq_zero_of_forall_inner_sub_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g x : E} (h : ∀ y : E, ⟪g, y - x⟫_ℝ ≤ 0) : g = 0 := by
  have h1 := h (x + g)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  have hnorm : ‖g‖ ≤ 0 := by nlinarith [norm_nonneg g]
  exact norm_le_zero_iff.mp hnorm

private lemma hasGradientAt_add_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₀ f₁ : E → ℝ} {g₀ g₁ x : E} (lam : ℝ)
    (hg₀ : HasGradientAt f₀ g₀ x) (hg₁ : HasGradientAt f₁ g₁ x) :
    HasGradientAt (fun y ↦ f₀ y + lam * f₁ y) (g₀ + lam • g₁) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt f₀ (InnerProductSpace.toDual ℝ E g₀) x := hg₀.hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ lam * f₁ y) (lam • InnerProductSpace.toDual ℝ E g₁) x :=
    HasFDerivAt.const_smul hg₁.hasFDerivAt lam
  convert HasFDerivAt.add h0 h1 using 1
  ext v
  simp

/-- **First-order KKT variational inequality for concave constrained subproblems**:
under the assumptions of `Optimization.exists_lagrange_multiplier_concave_subproblem`, if `f₀` and
`f₁` have gradients `g₀` and `g₁` at `xHat`, then the multiplier `lam ≥ 0` additionally satisfies
`∀ y ∈ S, ⟪g₀ + lam • g₁, y - xHat⟫_ℝ ≤ 0`. -/
theorem exists_kkt_multiplier_concave_subproblem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hS : Convex ℝ S)
    {f₀ f₁ : E → ℝ} (hf₀ : ConcaveOn ℝ S f₀) (hf₁ : ConcaveOn ℝ S f₁)
    {xHat x_s g₀ g₁ : E} (hxHat_mem : xHat ∈ S) (hxHat_feas : 0 ≤ f₁ xHat)
    (hxHat_max : ∀ y ∈ S, 0 ≤ f₁ y → f₀ y ≤ f₀ xHat)
    (hx_s_mem : x_s ∈ S) (hx_s_pos : 0 < f₁ x_s)
    (hg₀ : HasGradientAt f₀ g₀ xHat) (hg₁ : HasGradientAt f₁ g₁ xHat) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * f₁ xHat = 0 ∧
      (∀ y ∈ S, f₀ y + lam * f₁ y ≤ f₀ xHat + lam * f₁ xHat) ∧
      (∀ y ∈ S, ⟪g₀ + lam • g₁, y - xHat⟫_ℝ ≤ 0) ∧
      lam ≤ (f₀ xHat - f₀ x_s) / f₁ x_s := by
  obtain ⟨lam, hlam_nonneg, hcomp, hlag, hbound⟩ :=
    exists_lagrange_multiplier_concave_subproblem hS hf₀ hf₁ hxHat_mem hxHat_feas hxHat_max
      hx_s_mem hx_s_pos
  have hL_grad : HasGradientAt (fun y ↦ f₀ y + lam * f₁ y) (g₀ + lam • g₁) xHat :=
    hasGradientAt_add_const_mul lam hg₀ hg₁
  refine ⟨lam, hlam_nonneg, hcomp, hlag, fun y hy ↦ ?_, hbound⟩
  have hvi := inner_gradient_nonpos_of_isMaxOn_convex hS hxHat_mem
    (fun z hz ↦ hlag z hz) hL_grad.differentiableAt hy
  rwa [hL_grad.gradient] at hvi

end ConcaveSubproblemKKT

/-! ### 2. Strong-Concavity Perturbation Stability and Ball-Projection Lipschitzness -/

section StrongConcavePerturbation

/-- **Quadratic growth for strongly concave maximizers**: if `f` is `m`-strongly concave on `S`
and `xHat ∈ S` maximizes `f` on `S`, then `f y + (m / 4) * ‖y - xHat‖ ^ 2 ≤ f xHat` for all
`y ∈ S`. -/
theorem strongConcaveOn_quadratic_growth_of_isMaxOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {m : ℝ} {f : E → ℝ} (hf : StrongConcaveOn S m f)
    {xHat : E} (hxHat : xHat ∈ S) (hmax : IsMaxOn f S xHat) :
    ∀ y ∈ S, f y + (m / 4) * ‖y - xHat‖ ^ 2 ≤ f xHat := by
  intro y hy
  have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_mem : (1 / 2 : ℝ) • xHat + (1 / 2 : ℝ) • y ∈ S :=
    hf.1 hxHat hy hhalf_nn hhalf_nn hhalf_sum
  have hconc := hf.2 hxHat hy hhalf_nn hhalf_nn hhalf_sum
  have hle : f ((1 / 2 : ℝ) • xHat + (1 / 2 : ℝ) • y) ≤ f xHat := hmax hmid_mem
  simp only [smul_eq_mul] at hconc
  rw [norm_sub_rev] at hconc
  linarith

/-- Adding a nonnegative multiple of a concave function preserves `StrongConcaveOn`. -/
theorem strongConcaveOn_add_concaveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {m c : ℝ} {f g : E → ℝ}
    (hf : StrongConcaveOn S m f) (hg : ConcaveOn ℝ S g) (hc : 0 ≤ c) :
    StrongConcaveOn S m (fun y ↦ f y + c * g y) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  have h2 := mul_le_mul_of_nonneg_left (hg.2 hx hy ha hb hab) hc
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

/-- **Unconstrained strong-concavity perturbation bound (squared form)**: if `f` is `m`-strongly
concave on `S` (`m > 0`), `x ∈ S` maximizes `f` on `S`, `y ∈ S` maximizes `g` on `S`, and
`|f z - g z| ≤ Δ` on `S`, then `‖y - x‖ ^ 2 ≤ 8 * Δ / m`. -/
theorem norm_sub_sq_le_of_strongConcaveOn_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {m Δ : ℝ} {f g : E → ℝ}
    (hf : StrongConcaveOn S m f) (hm : 0 < m)
    {x y : E} (hx : x ∈ S) (hx_max : IsMaxOn f S x)
    (hy : y ∈ S) (hy_max : IsMaxOn g S y)
    (hpert : ∀ z ∈ S, |f z - g z| ≤ Δ) :
    ‖y - x‖ ^ 2 ≤ 8 * Δ / m := by
  have hgrowth := strongConcaveOn_quadratic_growth_of_isMaxOn hf hx hx_max y hy
  have hgy : g x ≤ g y := hy_max hx
  have hfx := (abs_le.mp (hpert x hx)).2
  have hfy := (abs_le.mp (hpert y hy)).1
  have hquad : (m / 4) * ‖y - x‖ ^ 2 ≤ 2 * Δ := by linarith
  exact (le_div_iff₀ hm).mpr (by linarith)

/-- **Unconstrained strong-concavity perturbation bound**: under the hypotheses of
`Optimization.norm_sub_sq_le_of_strongConcaveOn_perturbation`, `‖y - x‖ ≤ Real.sqrt (8 * Δ / m)`. -/
theorem norm_sub_le_of_strongConcaveOn_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {m Δ : ℝ} {f g : E → ℝ}
    (hf : StrongConcaveOn S m f) (hm : 0 < m)
    {x y : E} (hx : x ∈ S) (hx_max : IsMaxOn f S x)
    (hy : y ∈ S) (hy_max : IsMaxOn g S y)
    (hpert : ∀ z ∈ S, |f z - g z| ≤ Δ) :
    ‖y - x‖ ≤ Real.sqrt (8 * Δ / m) :=
  Real.le_sqrt_of_sq_le
    (norm_sub_sq_le_of_strongConcaveOn_perturbation hf hm hx hx_max hy hy_max hpert)

/-- **Slater-constrained strong-concavity perturbation bound (squared form)**: for two concave
constrained subproblems on convex `S` with `m`-strongly concave objectives `f₀, g₀` (`m > 0`),
concave constraints `f₁, g₁`, uniform Slater point `x_s ∈ S` (`f₁ x_s ≥ δ > 0`, `g₁ x_s ≥ δ`),
uniform objective bound `B ≥ 0` on `S`, and uniform functional perturbations `Δ₀, Δ₁`, their
constrained maximizers `xHat, yHat` satisfy
`‖yHat - xHat‖ ^ 2 ≤ (4 * Δ₀ + (8 * B / δ) * Δ₁) / m`. -/
theorem norm_sub_sq_le_of_strongConcaveOn_slater_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S)
    {m δ Δ₀ Δ₁ B : ℝ} {f₀ f₁ g₀ g₁ : E → ℝ}
    (hf₀ : StrongConcaveOn S m f₀) (hg₀ : StrongConcaveOn S m g₀) (hm : 0 < m)
    (hf₁ : ConcaveOn ℝ S f₁) (hg₁ : ConcaveOn ℝ S g₁)
    {xHat yHat x_s : E}
    (hxHat_mem : xHat ∈ S) (hxHat_feas : 0 ≤ f₁ xHat)
    (hxHat_max : ∀ y ∈ S, 0 ≤ f₁ y → f₀ y ≤ f₀ xHat)
    (hyHat_mem : yHat ∈ S) (hyHat_feas : 0 ≤ g₁ yHat)
    (hyHat_max : ∀ y ∈ S, 0 ≤ g₁ y → g₀ y ≤ g₀ yHat)
    (hx_s_mem : x_s ∈ S) (hδ : 0 < δ) (hδ_f : δ ≤ f₁ x_s) (hδ_g : δ ≤ g₁ x_s)
    (hΔ₁ : 0 ≤ Δ₁) (hB : 0 ≤ B)
    (hpert₀ : ∀ z ∈ S, |f₀ z - g₀ z| ≤ Δ₀)
    (hpert₁ : ∀ z ∈ S, |f₁ z - g₁ z| ≤ Δ₁)
    (hbdd_f₀ : ∀ z ∈ S, |f₀ z| ≤ B) (hbdd_g₀ : ∀ z ∈ S, |g₀ z| ≤ B) :
    ‖yHat - xHat‖ ^ 2 ≤ (4 * Δ₀ + (8 * B / δ) * Δ₁) / m := by
  have hf₀_conc : ConcaveOn ℝ S f₀ := strongConcaveOn_zero.mp (hf₀.mono hm.le)
  have hg₀_conc : ConcaveOn ℝ S g₀ := strongConcaveOn_zero.mp (hg₀.mono hm.le)
  obtain ⟨lam_f, hlam_f0, hcomp_f, hlag_f, hbound_f⟩ :=
    exists_lagrange_multiplier_concave_subproblem hS hf₀_conc hf₁ hxHat_mem hxHat_feas hxHat_max
      hx_s_mem (hδ.trans_le hδ_f)
  obtain ⟨lam_g, hlam_g0, hcomp_g, hlag_g, hbound_g⟩ :=
    exists_lagrange_multiplier_concave_subproblem hS hg₀_conc hg₁ hyHat_mem hyHat_feas hyHat_max
      hx_s_mem (hδ.trans_le hδ_g)
  have hLf_sc := strongConcaveOn_add_concaveOn hf₀ hf₁ hlam_f0
  have hLg_sc := strongConcaveOn_add_concaveOn hg₀ hg₁ hlam_g0
  have hg1 := strongConcaveOn_quadratic_growth_of_isMaxOn hLf_sc hxHat_mem
    (fun y hy ↦ hlag_f y hy) yHat hyHat_mem
  have hg2 := strongConcaveOn_quadratic_growth_of_isMaxOn hLg_sc hyHat_mem
    (fun y hy ↦ hlag_g y hy) xHat hxHat_mem
  rw [hcomp_f, add_zero] at hg1
  rw [hcomp_g, add_zero, norm_sub_rev] at hg2
  have h0_x := (abs_le.mp (hpert₀ xHat hxHat_mem)).2
  have h0_y := (abs_le.mp (hpert₀ yHat hyHat_mem)).1
  have h1_x := (abs_le.mp (hpert₁ xHat hxHat_mem)).2
  have h1_y := (abs_le.mp (hpert₁ yHat hyHat_mem)).1
  have hneg_f1 : -f₁ yHat ≤ Δ₁ := by linarith
  have hneg_g1 : -g₁ xHat ≤ Δ₁ := by linarith
  have hmul_f : lam_f * (-f₁ yHat) ≤ lam_f * Δ₁ := mul_le_mul_of_nonneg_left hneg_f1 hlam_f0
  have hmul_g : lam_g * (-g₁ xHat) ≤ lam_g * Δ₁ := mul_le_mul_of_nonneg_left hneg_g1 hlam_g0
  have hfx_B := abs_le.mp (hbdd_f₀ xHat hxHat_mem)
  have hfs_B := abs_le.mp (hbdd_f₀ x_s hx_s_mem)
  have hgy_B := abs_le.mp (hbdd_g₀ yHat hyHat_mem)
  have hgs_B := abs_le.mp (hbdd_g₀ x_s hx_s_mem)
  have hlam_f_le : lam_f ≤ 2 * B / δ := by
    refine hbound_f.trans ?_
    exact div_le_div₀ (by linarith) (by linarith) hδ hδ_f
  have hlam_g_le : lam_g ≤ 2 * B / δ := by
    refine hbound_g.trans ?_
    exact div_le_div₀ (by linarith) (by linarith) hδ hδ_g
  have hlam_sum : (lam_f + lam_g) * Δ₁ ≤ (4 * B / δ) * Δ₁ := by
    have hsum_eq : 2 * B / δ + 2 * B / δ = 4 * B / δ := by ring
    have : lam_f + lam_g ≤ 4 * B / δ := by linarith
    exact mul_le_mul_of_nonneg_right this hΔ₁
  have hquad : ‖yHat - xHat‖ ^ 2 * m ≤ 4 * Δ₀ + (8 * B / δ) * Δ₁ := by
    have hquad' : (m / 2) * ‖yHat - xHat‖ ^ 2 ≤ 2 * Δ₀ + (4 * B / δ) * Δ₁ := by linarith
    have hmul2 : m * ‖yHat - xHat‖ ^ 2 ≤ 4 * Δ₀ + 2 * ((4 * B / δ) * Δ₁) := by linarith
    have hring : 2 * ((4 * B / δ) * Δ₁) = (8 * B / δ) * Δ₁ := by ring
    linarith
  exact (le_div_iff₀ hm).mpr hquad

/-- **Slater-constrained strong-concavity perturbation bound**: under the hypotheses of
`Optimization.norm_sub_sq_le_of_strongConcaveOn_slater_perturbation`,
`‖yHat - xHat‖ ≤ Real.sqrt ((4 * Δ₀ + (8 * B / δ) * Δ₁) / m)`. -/
theorem norm_sub_le_of_strongConcaveOn_slater_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S)
    {m δ Δ₀ Δ₁ B : ℝ} {f₀ f₁ g₀ g₁ : E → ℝ}
    (hf₀ : StrongConcaveOn S m f₀) (hg₀ : StrongConcaveOn S m g₀) (hm : 0 < m)
    (hf₁ : ConcaveOn ℝ S f₁) (hg₁ : ConcaveOn ℝ S g₁)
    {xHat yHat x_s : E}
    (hxHat_mem : xHat ∈ S) (hxHat_feas : 0 ≤ f₁ xHat)
    (hxHat_max : ∀ y ∈ S, 0 ≤ f₁ y → f₀ y ≤ f₀ xHat)
    (hyHat_mem : yHat ∈ S) (hyHat_feas : 0 ≤ g₁ yHat)
    (hyHat_max : ∀ y ∈ S, 0 ≤ g₁ y → g₀ y ≤ g₀ yHat)
    (hx_s_mem : x_s ∈ S) (hδ : 0 < δ) (hδ_f : δ ≤ f₁ x_s) (hδ_g : δ ≤ g₁ x_s)
    (hΔ₁ : 0 ≤ Δ₁) (hB : 0 ≤ B)
    (hpert₀ : ∀ z ∈ S, |f₀ z - g₀ z| ≤ Δ₀)
    (hpert₁ : ∀ z ∈ S, |f₁ z - g₁ z| ≤ Δ₁)
    (hbdd_f₀ : ∀ z ∈ S, |f₀ z| ≤ B) (hbdd_g₀ : ∀ z ∈ S, |g₀ z| ≤ B) :
    ‖yHat - xHat‖ ≤ Real.sqrt ((4 * Δ₀ + (8 * B / δ) * Δ₁) / m) :=
  Real.le_sqrt_of_sq_le (norm_sub_sq_le_of_strongConcaveOn_slater_perturbation hS hf₀ hg₀ hm
    hf₁ hg₁ hxHat_mem hxHat_feas hxHat_max hyHat_mem hyHat_feas hyHat_max hx_s_mem hδ hδ_f hδ_g
    hΔ₁ hB hpert₀ hpert₁ hbdd_f₀ hbdd_g₀)

private noncomputable def radialProjOrigin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma norm_radialProjOrigin_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialProjOrigin R x‖ ≤ R := by
  dsimp only [radialProjOrigin]
  split_ifs with h
  · exact h
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ _ hx_pos.ne']

private lemma radialProjOrigin_nonexpansive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) (x₁ x₂ : E) :
    ‖radialProjOrigin R x₁ - radialProjOrigin R x₂‖ ≤ ‖x₁ - x₂‖ := by
  have hsq : ‖radialProjOrigin R x₁ - radialProjOrigin R x₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
    dsimp only [radialProjOrigin]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hx2 : 0 < ‖x₂‖ := lt_of_le_of_lt hR (not_le.mp h2)
      set α : ℝ := R / ‖x₂‖
      have hα_pos : 0 ≤ α := div_nonneg hR hx2.le
      have hα_lt : α < 1 := (div_lt_one hx2).mpr (not_le.mp h2)
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα_pos,
        real_inner_smul_right, mul_pow]
      have hcs : ⟪x₁, x₂⟫_ℝ ≤ ‖x₁‖ * ‖x₂‖ := real_inner_le_norm x₁ x₂
      have hR_eq : R = α * ‖x₂‖ := (div_mul_cancel₀ R hx2.ne').symm
      have h12 : 2 * ⟪x₁, x₂⟫_ℝ ≤ (1 + α) * ‖x₂‖ ^ 2 := by
        nlinarith [norm_nonneg x₁, norm_nonneg x₂]
      have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
      nlinarith [sq_nonneg ‖x₂‖]
    · have hx1 : 0 < ‖x₁‖ := lt_of_le_of_lt hR (not_le.mp h1)
      set α : ℝ := R / ‖x₁‖
      have hα_pos : 0 ≤ α := div_nonneg hR hx1.le
      have hα_lt : α < 1 := (div_lt_one hx1).mpr (not_le.mp h1)
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα_pos,
        real_inner_smul_left, mul_pow]
      have hcs : ⟪x₁, x₂⟫_ℝ ≤ ‖x₁‖ * ‖x₂‖ := real_inner_le_norm x₁ x₂
      have hR_eq : R = α * ‖x₁‖ := (div_mul_cancel₀ R hx1.ne').symm
      have h12 : 2 * ⟪x₁, x₂⟫_ℝ ≤ (1 + α) * ‖x₁‖ ^ 2 := by
        nlinarith [norm_nonneg x₁, norm_nonneg x₂]
      have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
      nlinarith [sq_nonneg ‖x₁‖]
    · have hx1 : 0 < ‖x₁‖ := lt_of_le_of_lt hR (not_le.mp h1)
      have hx2 : 0 < ‖x₂‖ := lt_of_le_of_lt hR (not_le.mp h2)
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR hx1.le), Real.norm_of_nonneg (div_nonneg hR hx2.le),
        real_inner_smul_left, real_inner_smul_right,
        div_mul_cancel₀ _ hx1.ne', div_mul_cancel₀ _ hx2.ne']
      have hcs : ⟪x₁, x₂⟫_ℝ ≤ ‖x₁‖ * ‖x₂‖ := real_inner_le_norm x₁ x₂
      have hprod : R ^ 2 ≤ ‖x₁‖ * ‖x₂‖ := by nlinarith [not_le.mp h1, not_le.mp h2]
      have hdiv : R ^ 2 / (‖x₁‖ * ‖x₂‖) ≤ 1 := (div_le_one (mul_pos hx1 hx2)).mpr hprod
      have hrel : (R / ‖x₁‖) * ((R / ‖x₂‖) * ⟪x₁, x₂⟫_ℝ) =
          (R ^ 2 / (‖x₁‖ * ‖x₂‖)) * ⟪x₁, x₂⟫_ℝ := by ring
      rw [hrel]
      have hdiff : (‖x₁‖ ^ 2 - 2 * ⟪x₁, x₂⟫_ℝ + ‖x₂‖ ^ 2) -
          (R ^ 2 - 2 * ((R ^ 2 / (‖x₁‖ * ‖x₂‖)) * ⟪x₁, x₂⟫_ℝ) + R ^ 2) =
          (‖x₁‖ - ‖x₂‖) ^ 2 + 2 * (1 - R ^ 2 / (‖x₁‖ * ‖x₂‖)) * (‖x₁‖ * ‖x₂‖ - ⟪x₁, x₂⟫_ℝ) := by
        field_simp [hx1.ne', hx2.ne']
        ring
      nlinarith [sq_nonneg (‖x₁‖ - ‖x₂‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Lipschitz continuity of the closed-ball radial-projection maximizer**: for `ε < 0` and
radii `R₁, R₂ ≥ R_min > 0`, `Optimization.qQuadBallMax ε p c R` is jointly Lipschitz in `(p, c, R)`
with explicit constants. -/
theorem norm_qQuadBallMax_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε R_min R₁ R₂ : ℝ} (hε : ε < 0) (hR_min : 0 < R_min)
    (hR₁ : R_min ≤ R₁) (hR₂ : R_min ≤ R₂)
    (p₁ p₂ c₁ c₂ : E) :
    ‖qQuadBallMax ε p₁ c₁ R₁ - qQuadBallMax ε p₂ c₂ R₂‖ ≤
      2 * ‖c₁ - c₂‖ +
        (1 + ‖-(1 / (2 * ε)) • p₂ - c₂‖ / R_min) * |R₁ - R₂| +
        (1 / (2 * (-ε))) * ‖p₁ - p₂‖ := by
  have hR₁_pos : 0 < R₁ := hR_min.trans_le hR₁
  have hR₂_pos : 0 < R₂ := hR_min.trans_le hR₂
  let u₁ : E := -(1 / (2 * ε)) • p₁
  let u₂ : E := -(1 / (2 * ε)) • p₂
  have hq1 : qQuadBallMax ε p₁ c₁ R₁ = c₁ + radialProjOrigin R₁ (u₁ - c₁) := by
    rw [qQuadBallMax_def]; dsimp only [radialProjOrigin, u₁]; split_ifs <;> simp
  have hq2 : qQuadBallMax ε p₂ c₂ R₂ = c₂ + radialProjOrigin R₂ (u₂ - c₂) := by
    rw [qQuadBallMax_def]; dsimp only [radialProjOrigin, u₂]; split_ifs <;> simp
  let z : E := (R₁ / R₂) • (u₂ - c₂)
  have hscale : radialProjOrigin R₂ (u₂ - c₂) = (R₂ / R₁) • radialProjOrigin R₁ z := by
    dsimp only [radialProjOrigin]
    have hz_norm : ‖z‖ = (R₁ / R₂) * ‖u₂ - c₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR₁_pos.le hR₂_pos.le)]
    have hiff : ‖z‖ ≤ R₁ ↔ ‖u₂ - c₂‖ ≤ R₂ := by
      rw [hz_norm, div_mul_eq_mul_div, div_le_iff₀ hR₂_pos, mul_le_mul_iff_of_pos_left hR₁_pos]
    split_ifs with h1 h2 h2
    · rw [smul_smul, div_mul_div_cancel₀ hR₁_pos.ne', div_self hR₂_pos.ne', one_smul]
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · rw [hz_norm, smul_smul, smul_smul]
      congr 1
      field_simp [hR₁_pos.ne', hR₂_pos.ne']
  let w : E := radialProjOrigin R₁ z
  have hw_norm : ‖w‖ ≤ R₁ := norm_radialProjOrigin_le hR₁_pos.le z
  have hdecomp : qQuadBallMax ε p₁ c₁ R₁ - qQuadBallMax ε p₂ c₂ R₂ =
      (c₁ - c₂) + ((R₁ - R₂) / R₁) • w +
        (radialProjOrigin R₁ (u₁ - c₁) - radialProjOrigin R₁ z) := by
    rw [hq1, hq2, hscale]
    have h1 : (1 : ℝ) - R₂ / R₁ = (R₁ - R₂) / R₁ := by field_simp [hR₁_pos.ne']
    calc (c₁ + radialProjOrigin R₁ (u₁ - c₁)) - (c₂ + (R₂ / R₁) • w)
        = (c₁ - c₂) + (w - (R₂ / R₁) • w) + (radialProjOrigin R₁ (u₁ - c₁) - w) := by abel
      _ = (c₁ - c₂) + ((1 : ℝ) - R₂ / R₁) • w + (radialProjOrigin R₁ (u₁ - c₁) - w) := by
          rw [sub_smul, one_smul]
      _ = (c₁ - c₂) + ((R₁ - R₂) / R₁) • w +
            (radialProjOrigin R₁ (u₁ - c₁) - radialProjOrigin R₁ z) := by
          rw [h1]
  have h1 : ‖((R₁ - R₂) / R₁) • w‖ ≤ |R₁ - R₂| := by
    rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hR₁_pos.le]
    calc (|R₁ - R₂| / R₁) * ‖w‖ ≤ (|R₁ - R₂| / R₁) * R₁ :=
          mul_le_mul_of_nonneg_left hw_norm (div_nonneg (abs_nonneg _) hR₁_pos.le)
      _ = |R₁ - R₂| := div_mul_cancel₀ _ hR₁_pos.ne'
  have hz_diff : (u₁ - c₁) - z =
      (u₁ - u₂) + (c₂ - c₁) + ((R₂ - R₁) / R₂) • (u₂ - c₂) := by
    have hcoeff : (1 : ℝ) - R₁ / R₂ = (R₂ - R₁) / R₂ := by field_simp [hR₂_pos.ne']
    calc (u₁ - c₁) - (R₁ / R₂) • (u₂ - c₂)
        = (u₁ - u₂) + (c₂ - c₁) + ((u₂ - c₂) - (R₁ / R₂) • (u₂ - c₂)) := by abel
      _ = (u₁ - u₂) + (c₂ - c₁) + ((1 : ℝ) - R₁ / R₂) • (u₂ - c₂) := by rw [sub_smul, one_smul]
      _ = (u₁ - u₂) + (c₂ - c₁) + ((R₂ - R₁) / R₂) • (u₂ - c₂) := by rw [hcoeff]
  have hu_diff : ‖u₁ - u₂‖ = (1 / (2 * (-ε))) * ‖p₁ - p₂‖ := by
    have heq : u₁ - u₂ = (1 / (2 * (-ε))) • (p₁ - p₂) := by
      dsimp only [u₁, u₂]
      rw [← smul_sub]
      congr 1
      have : -ε ≠ 0 := by linarith
      field_simp [hε.ne, this]
    have hcoeff_nn : 0 ≤ 1 / (2 * (-ε)) := by
      have : 0 < -ε := by linarith
      positivity
    rw [heq, norm_smul, Real.norm_of_nonneg hcoeff_nn]
  have hR_term : ‖((R₂ - R₁) / R₂) • (u₂ - c₂)‖ ≤ (‖u₂ - c₂‖ / R_min) * |R₁ - R₂| := by
    rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hR₂_pos.le, abs_sub_comm]
    calc (|R₁ - R₂| / R₂) * ‖u₂ - c₂‖
        ≤ (|R₁ - R₂| / R_min) * ‖u₂ - c₂‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (abs_nonneg _) hR_min hR₂) (norm_nonneg _)
      _ = (‖u₂ - c₂‖ / R_min) * |R₁ - R₂| := by ring
  have h2 : ‖radialProjOrigin R₁ (u₁ - c₁) - radialProjOrigin R₁ z‖ ≤
      (1 / (2 * (-ε))) * ‖p₁ - p₂‖ + ‖c₁ - c₂‖ + (‖u₂ - c₂‖ / R_min) * |R₁ - R₂| := by
    refine (radialProjOrigin_nonexpansive hR₁_pos.le (u₁ - c₁) z).trans ?_
    rw [hz_diff]
    have ht1 := norm_add_le ((u₁ - u₂) + (c₂ - c₁)) (((R₂ - R₁) / R₂) • (u₂ - c₂))
    have ht2 := norm_add_le (u₁ - u₂) (c₂ - c₁)
    rw [norm_sub_rev c₂ c₁, hu_diff] at ht2
    linarith
  have htri1 := norm_add_le ((c₁ - c₂) + ((R₁ - R₂) / R₁) • w)
    (radialProjOrigin R₁ (u₁ - c₁) - radialProjOrigin R₁ z)
  have htri2 := norm_add_le (c₁ - c₂) (((R₁ - R₂) / R₁) • w)
  rw [hdecomp]
  dsimp only [u₂] at h2
  linarith

end StrongConcavePerturbation

/-! ### 3. Concrete `EuclideanSpace ℝ (Fin 2)` Witness -/

section DualityWitness

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` KKT duality witness**: for `f₀(y) = -‖y‖² + 2 y₀` and
`f₁(y) = 1/4 - ‖y‖²` on `ℝ²` with Slater point `0` (`f₁ 0 = 1/4 > 0`), the constrained maximizer
`xHat = (1/2, 0)` admits the unique Lagrange multiplier `λ = 1 ≥ 0` satisfying complementary
slackness, global Lagrangian optimality, and the Slater bound `λ ≤ (f₀ xHat - f₀ 0) / f₁ 0`. -/
theorem exists_kkt_multiplier_finTwo_witness :
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := qQuad (-1) (WithLp.toLp 2 ![2, 0]) 0
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := qQuad (-1) 0 (1 / 4)
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * f₁ xHat = 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), f₀ y + lam * f₁ y ≤ f₀ xHat + lam * f₁ xHat) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ⟪gradient f₀ xHat + lam • gradient f₁ xHat, y - xHat⟫_ℝ ≤ 0) ∧
      lam = 1 := by
  intro f₀ f₁ xHat
  have hε : (-1 : ℝ) < 0 := by norm_num
  have hball_eq : {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ f₁ y} = Metric.closedBall 0 (1 / 2) := by
    ext y
    simp only [mem_ofPred_eq, f₁, qQuad_apply, inner_zero_left, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · intro h
      have hsq : ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
      nlinarith [norm_nonneg y]
    · intro h
      have hsq : ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) h 2
      linarith
  have hxHat_eq : xHat = qQuadBallMax (-1) (WithLp.toLp 2 ![2, 0]) 0 (1 / 2) := by
    rw [qQuadBallMax_def]
    have hcenter : -(1 / (2 * (-1 : ℝ))) • (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp
    have hnorm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ = 1 := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    dsimp only
    rw [hcenter, hnorm]
    split_ifs with h
    · norm_num at h
    · ext i; fin_cases i <;> simp [xHat]
  have hxHat_mem_ball : xHat ∈ Metric.closedBall 0 (1 / 2) := by
    rw [hxHat_eq]; exact qQuadBallMax_mem_closedBall (-1) _ 0 (by norm_num)
  have hxHat_feas : 0 ≤ f₁ xHat := by
    change xHat ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ f₁ y}
    rw [hball_eq]; exact hxHat_mem_ball
  have hxHat_max : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ f₁ y → f₀ y ≤ f₀ xHat := by
    intro y _ hy
    have hy_ball : y ∈ Metric.closedBall 0 (1 / 2) := by
      rw [← hball_eq]; exact hy
    rw [hxHat_eq]
    exact isMaxOn_qQuadBallMax_closedBall hε _ 0 0 (by norm_num) hy_ball
  have hxs_pos : 0 < f₁ 0 := by simp [f₁, qQuad_apply]
  have hf₀_conc : ConcaveOn ℝ Set.univ f₀ :=
    strongConcaveOn_zero.mp ((strongConcaveOn_qQuad (-1) _ 0).mono (by norm_num))
  have hf₁_conc : ConcaveOn ℝ Set.univ f₁ :=
    strongConcaveOn_zero.mp ((strongConcaveOn_qQuad (-1) 0 (1 / 4)).mono (by norm_num))
  obtain ⟨lam, hlam0, hcomp, hlag, hvi, _⟩ :=
    exists_kkt_multiplier_concave_subproblem convex_univ hf₀_conc hf₁_conc
      (mem_univ xHat) hxHat_feas hxHat_max (mem_univ 0) hxs_pos
      (hasGradientAt_qQuad (-1) _ 0 xHat) (hasGradientAt_qQuad (-1) 0 (1 / 4) xHat)
  have hgrad₀_eq : gradient f₀ xHat = (2 * (-1 : ℝ)) • xHat + WithLp.toLp 2 ![2, 0] :=
    gradient_qQuad (-1) _ 0 xHat
  have hgrad₁_eq : gradient f₁ xHat = (2 * (-1 : ℝ)) • xHat + 0 :=
    gradient_qQuad (-1) 0 (1 / 4) xHat
  have hgrad₀ : gradient f₀ xHat = WithLp.toLp 2 ![1, 0] := by
    rw [hgrad₀_eq]
    ext i; fin_cases i <;> simp [xHat]; norm_num
  have hgrad₁ : gradient f₁ xHat = WithLp.toLp 2 ![-1, 0] := by
    rw [hgrad₁_eq]
    ext i; fin_cases i <;> simp [xHat]
  have hvi' : ∀ y : EuclideanSpace ℝ (Fin 2),
      ⟪gradient f₀ xHat + lam • gradient f₁ xHat, y - xHat⟫_ℝ ≤ 0 := by
    intro y
    rw [hgrad₀_eq, hgrad₁_eq]
    exact hvi y (mem_univ y)
  have hgrad_zero : gradient f₀ xHat + lam • gradient f₁ xHat = 0 :=
    eq_zero_of_forall_inner_sub_nonpos hvi'
  have hlam1 : lam = 1 := by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgrad_zero
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      hgrad₀, hgrad₁] at h0
    change 1 + lam * (-1) = 0 at h0
    linarith
  exact ⟨lam, hlam0, hcomp, fun y ↦ hlag y (mem_univ y), hvi', hlam1⟩

end DualityWitness

end Optimization

end
