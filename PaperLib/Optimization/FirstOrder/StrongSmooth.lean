/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strong Convexity, Smoothness Coercivity, and Gradient-Step Contraction

Coordinate-free coercivity, interpolation, and gradient-descent contraction inequalities for
differentiable strongly convex and `L`-smooth potentials on arbitrary real inner product spaces
(without completeness or finite-dimensionality assumptions).

## Main declarations

* `TauCeti.strongConvexOn_sub_half_norm_sq_convexOn`,
  `TauCeti.hasFDerivAt_sub_half_mul_norm_sq`: convexity and Fréchet derivative of the shifted
  potential `x ↦ f x - m / 2 * ‖x‖ ^ 2`.
* `TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman`,
  `TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound`: Bregman lower bound and
  Baillon–Haddad gradient cocoercivity derived directly from convexity and the quadratic upper
  bound.
* `TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad`: Nesterov's
  strong-convexity–smoothness interpolation inequality
  `m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`.
* `TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn`,
  `TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn`,
  `TauCeti.norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad`,
  `TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad`,
  `TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial`,
  `TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad`: strong gradient
  monotonicity and exact `(1 - m * α)` gradient-step contraction for `0 ≤ α ≤ 2 / (m + M)`.
* `TauCeti.strongConvexOn_half_mul_norm_sq`,
  `TauCeti.nesterov_coercivity_eq_half_mul_norm_sq`,
  `TauCeti.exists_nontrivial_nesterov_and_gradStep_eq`,
  `TauCeti.gradStep_half_sq_real_not_contraction_at_three`: non-vacuity equality witnesses on
  nontrivial inner product spaces and step-size sharpness witness at `α = 3 > 2 / (m + M)` on `ℝ`.

## References

* Radu Ioan Bot, Ernö Robert Csetnek, Dang-Khoa Nguyen, *Fast Augmented Lagrangian Method in the
  convex regime with convergence guarantees for the iterates*, arXiv:2111.09370 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace TauCeti

section StrongSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Quadratic shift of strongly convex functions and strong gradient monotonicity -/

/-- Subtracting `(m / 2) * ‖x‖ ^ 2` from an `m`-strongly convex function on `Set.univ` produces a
convex function on `Set.univ`. -/
theorem strongConvexOn_sub_half_norm_sq_convexOn {m : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ m f) :
    ConvexOn ℝ univ (fun x ↦ f x - m / 2 * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex.1 hf

/-- Fréchet derivative of the quadratically shifted potential `z ↦ f z - m / 2 * ‖z‖ ^ 2` on a
real inner product space. -/
theorem hasFDerivAt_sub_half_mul_norm_sq {m : ℝ} {f : E → ℝ} {g : E → E} {x : E}
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    HasFDerivAt (fun z ↦ f z - m / 2 * ‖z‖ ^ 2) (innerSL ℝ (g x - m • x)) x := by
  have hq : HasFDerivAt (fun z : E ↦ m / 2 * ‖z‖ ^ 2) ((m / 2) • (2 • innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (m / 2) using 1
  refine (hd.sub hq).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
    nsmul_eq_mul, smul_eq_mul]
  ring

/-- Strong monotonicity of the gradient field of an `m`-strongly convex differentiable potential:
`m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ` for any `m : ℝ`. -/
theorem mul_norm_sq_le_inner_grad_sub_of_strongConvexOn {m : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ m f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (x y : E) :
    m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  have h1 := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) y
  have h2 := hf.add_inner_add_half_le_of_hasFDerivAt (hd y) x
  rw [norm_sub_rev y x] at h1
  have hin : ⟪g x - g y, x - y⟫_ℝ = -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- Lower Lipschitz (coercivity) bound `m * ‖x - y‖ ≤ ‖g x - g y‖` for the gradient of an
`m`-strongly convex function (valid for every `m : ℝ`, including `m ≤ 0`). -/
theorem mul_norm_le_norm_grad_sub_of_strongConvexOn {m : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ m f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) :
    m * ‖x - y‖ ≤ ‖g x - g y‖ := by
  by_cases hxy : ‖x - y‖ = 0
  · rw [hxy, mul_zero]
    exact norm_nonneg _
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hcs : m * ‖x - y‖ ^ 2 ≤ ‖g x - g y‖ * ‖x - y‖ :=
      (mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hd x y).trans
        (real_inner_le_norm (g x - g y) (x - y))
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos

/-! ### Baillon–Haddad cocoercivity from quadratic upper bounds -/

/-- Bregman cocoercivity lower bound: if `f` is convex on `Set.univ`, Fréchet differentiable with
gradient `g`, and satisfies the `L`-quadratic upper bound (`0 < L`), then
`1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ`. -/
theorem div_two_mul_norm_grad_sub_sq_le_bregman {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2) (x y : E) :
    1 / (2 * L) * ‖g y - g x‖ ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
  set z : E := y - (1 / L) • (g y - g x)
  have hconv : f x + ⟪g x, z - x⟫_ℝ ≤ f z := hf.add_inner_le_of_hasFDerivAt (hd x) z
  have hdesc : f z ≤ f y + ⟪g y, z - y⟫_ℝ + L / 2 * ‖z - y‖ ^ 2 := hub y z
  have hzy : z - y = -((1 / L) • (g y - g x)) := by
    dsimp only [z]
    abel
  have hsplit : ⟪g x, z - x⟫_ℝ = ⟪g x, y - x⟫_ℝ + ⟪g x, z - y⟫_ℝ := by
    rw [← inner_add_right, show (y - x) + (z - y) = z - x by abel]
  have hdiff_in : ⟪g y, z - y⟫_ℝ - ⟪g x, z - y⟫_ℝ = -(1 / L) * ‖g y - g x‖ ^ 2 := by
    rw [← inner_sub_left, hzy, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hznorm : ‖z - y‖ ^ 2 = (1 / L) ^ 2 * ‖g y - g x‖ ^ 2 := by
    rw [hzy, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow]
  rw [hznorm] at hdesc
  have hL0 : L ≠ 0 := hL.ne'
  have halg : -(1 / L) * ‖g y - g x‖ ^ 2 + L / 2 * ((1 / L) ^ 2 * ‖g y - g x‖ ^ 2) =
      -(1 / (2 * L) * ‖g y - g x‖ ^ 2) := by
    field_simp
    ring
  linarith

/-- **Baillon–Haddad cocoercivity from quadratic upper bound:** if `0 < L`, `f` is convex with
gradient `g`, and `f` satisfies the `L`-quadratic upper bound, then
`‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ` for all `x, y : E`. -/
theorem baillon_haddad_of_convexOn_of_quad_upper_bound {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2) (x y : E) :
    ‖g x - g y‖ ^ 2 ≤ L * ⟪g x - g y, x - y⟫_ℝ := by
  have h1 := div_two_mul_norm_grad_sub_sq_le_bregman hL hf hd hub x y
  have h2 := div_two_mul_norm_grad_sub_sq_le_bregman hL hf hd hub y x
  rw [norm_sub_rev (g y) (g x)] at h1
  have hin : -⟪g x, y - x⟫_ℝ - ⟪g y, x - y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  have hsum : 1 / L * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
    have htwo : 1 / (2 * L) * ‖g x - g y‖ ^ 2 + 1 / (2 * L) * ‖g x - g y‖ ^ 2 =
        1 / L * ‖g x - g y‖ ^ 2 := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hL.le
  rwa [← mul_assoc, mul_one_div_cancel hL.ne', one_mul] at hmul

/-! ### Nesterov's strong-convexity–smoothness interpolation inequality -/

/-- **Nesterov's strong-convexity–smoothness interpolation inequality:** if `0 < m`, `0 < M`,
`f : E → ℝ` is `m`-strongly convex on `Set.univ`, and `f` has `M`-Lipschitz gradient `g`, then
`m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`
for all `x, y : E`. -/
theorem nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad {m M : ℝ} {f : E → ℝ}
    {g : E → E} (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad M f g) (x y : E) :
    m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim x y]
    simp
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hmM : m ≤ M := hf.le_of_hasLipschitzGrad hsmooth
    have hsum_pos : 0 < m + M := add_pos hm hM
    rcases hmM.eq_or_lt with rfl | hlt
    · have hmono := mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hsmooth.hasFDerivAt x y
      have hlip : ‖g x - g y‖ ^ 2 ≤ m ^ 2 * ‖x - y‖ ^ 2 := by
        have hl := hsmooth.lipschitz x y
        have hnn : 0 ≤ m * ‖x - y‖ := mul_nonneg hm.le (norm_nonneg _)
        nlinarith [norm_nonneg (g x - g y)]
      have hdiv : 1 / (m + m) * ‖g x - g y‖ ^ 2 ≤ 1 / (m + m) * (m ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
      have hident : m * m / (m + m) * ‖x - y‖ ^ 2 + 1 / (m + m) * (m ^ 2 * ‖x - y‖ ^ 2) =
          m * ‖x - y‖ ^ 2 := by
        have h2m : m + m ≠ 0 := hsum_pos.ne'
        field_simp
      linarith
    · set φ : E → ℝ := fun z ↦ f z - m / 2 * ‖z‖ ^ 2
      set h : E → E := fun z ↦ g z - m • z
      have hφ_conv : ConvexOn ℝ univ φ := strongConvexOn_sub_half_norm_sq_convexOn hf
      have hφ_deriv : ∀ z : E, HasFDerivAt φ (innerSL ℝ (h z)) z := fun z ↦
        hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt z)
      have hφ_ub : ∀ u v : E, φ v ≤ φ u + ⟪h u, v - u⟫_ℝ + (M - m) / 2 * ‖v - u‖ ^ 2 := by
        intro u v
        have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
        have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖v - u‖ ^ 2 := by
          simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
        have hhu : ⟪h u, v - u⟫_ℝ = ⟪g u, v - u⟫_ℝ - m * ⟪u, v - u⟫_ℝ := by
          dsimp only [h]
          rw [inner_sub_left, real_inner_smul_left]
        dsimp only [φ]
        rw [hnsq, hhu]
        linarith
      have hbh := baillon_haddad_of_convexOn_of_quad_upper_bound (sub_pos.2 hlt) hφ_conv
        hφ_deriv hφ_ub x y
      have hh_sub : h x - h y = (g x - g y) - m • (x - y) := by
        dsimp only [h]
        rw [smul_sub]
        abel
      have hh_norm : ‖h x - h y‖ ^ 2 =
          ‖g x - g y‖ ^ 2 - 2 * m * ⟪g x - g y, x - y⟫_ℝ + m ^ 2 * ‖x - y‖ ^ 2 := by
        rw [hh_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm.le, real_inner_smul_right,
          mul_pow]
        ring
      have hh_in : ⟪h x - h y, x - y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ - m * ‖x - y‖ ^ 2 := by
        rw [hh_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hh_norm, hh_in] at hbh
      have hlin : m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤
          ⟪g x - g y, x - y⟫_ℝ * (m + M) := by
        nlinarith
      have hdiv : (m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) / (m + M) ≤ ⟪g x - g y, x - y⟫_ℝ :=
        (div_le_iff₀ hsum_pos).2 hlin
      have hlhs : (m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) / (m + M) =
          m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2 := by
        have hne : m + M ≠ 0 := hsum_pos.ne'
        field_simp
      rwa [hlhs] at hdiv

/-! ### Gradient-step contraction -/

/-- **Squared gradient-step contraction:** for `0 < m`, `0 < M`, an `m`-strongly convex potential
`f` with `M`-Lipschitz gradient `g`, and step size `0 ≤ α ≤ 2 / (m + M)`,
`‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤ (1 - m * α) ^ 2 * ‖x - y‖ ^ 2` for all `x, y : E`. -/
theorem norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad {m M α : ℝ} {f : E → ℝ}
    {g : E → E} (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad M f g) (hα0 : 0 ≤ α) (hα : α ≤ 2 / (m + M)) (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ^ 2 ≤ (1 - m * α) ^ 2 * ‖x - y‖ ^ 2 := by
  have hsum_pos : 0 < m + M := add_pos hm hM
  have hnest := nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hm hM hf hsmooth x y
  have hnest_mul : m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 ≤
      (m + M) * ⟪g x - g y, x - y⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
    have hlhs : (m + M) * (m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2) =
        m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2 := by
      have hne : m + M ≠ 0 := hsum_pos.ne'
      field_simp
    rwa [hlhs] at hmul
  have hα_mul : α * (m + M) ≤ 2 := (le_div_iff₀ hsum_pos).1 hα
  have hstep_eq : (x - α • g x) - (y - α • g y) = (x - y) - α • (g x - g y) := by
    rw [smul_sub]
    abel
  have hexp : ‖(x - α • g x) - (y - α • g y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * α * ⟪g x - g y, x - y⟫_ℝ + α ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0, real_inner_smul_right,
      real_inner_comm, mul_pow]
    ring
  rw [hexp]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hmono := mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hsmooth.hasFDerivAt x y
    have hmM : m ≤ M := by
      have hnt : Nontrivial E := ⟨⟨x, y, hxy⟩⟩
      exact hf.le_of_hasLipschitzGrad hsmooth
    have hcoeff_nonneg : 0 ≤ 2 - α * (m + M) := by linarith
    have h1 : α * (2 - α * (m + M)) * (m * ‖x - y‖ ^ 2) ≤
        α * (2 - α * (m + M)) * ⟪g x - g y, x - y⟫_ℝ :=
      mul_le_mul_of_nonneg_left hmono (mul_nonneg hα0 hcoeff_nonneg)
    have h2 : α ^ 2 * (m * M * ‖x - y‖ ^ 2 + ‖g x - g y‖ ^ 2) ≤
        α ^ 2 * ((m + M) * ⟪g x - g y, x - y⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hnest_mul (sq_nonneg α)
    have h3 : 0 ≤ α ^ 2 * (M - m) * m * ‖x - y‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) (sub_nonneg.2 hmM)) hm.le) (sq_nonneg _)
    nlinarith

/-- **Gradient-step contraction:** under `0 < m`, `0 < M`, `StrongConvexOn univ m f`,
`HasLipschitzGrad M f g`, `0 ≤ α ≤ 2 / (m + M)`, and `m * α ≤ 1`,
`‖(x - α • g x) - (y - α • g y)‖ ≤ (1 - m * α) * ‖x - y‖` for all `x, y : E`. -/
theorem norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad {m M α : ℝ} {f : E → ℝ}
    {g : E → E} (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad M f g) (hα0 : 0 ≤ α) (hα : α ≤ 2 / (m + M)) (hmα : m * α ≤ 1)
    (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ≤ (1 - m * α) * ‖x - y‖ := by
  have hsq :=
    norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad hm hM hf hsmooth hα0 hα x y
  have hrhs_nonneg : 0 ≤ (1 - m * α) * ‖x - y‖ :=
    mul_nonneg (sub_nonneg.2 hmα) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).1 (by simpa [mul_pow] using hsq)

/-- On any nontrivial real inner product space, `m ≤ M` holds automatically, so `α ≤ 2 / (m + M)`
implies `m * α ≤ 1` and the gradient step is `(1 - m * α)`-contractive without an extra `m * α ≤ 1`
hypothesis. -/
theorem norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial [Nontrivial E]
    {m M α : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad M f g) (hα0 : 0 ≤ α) (hα : α ≤ 2 / (m + M)) (x y : E) :
    ‖(x - α • g x) - (y - α • g y)‖ ≤ (1 - m * α) * ‖x - y‖ := by
  have hmM : m ≤ M := hf.le_of_hasLipschitzGrad hsmooth
  have hsum_pos : 0 < m + M := add_pos hm hM
  have hα_mul : α * (m + M) ≤ 2 := (le_div_iff₀ hsum_pos).1 hα
  have hmα : m * α ≤ 1 := by nlinarith
  exact norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad hm hM hf hsmooth hα0 hα hmα x y

/-- `LipschitzWith` formulation of gradient-step contraction: for `0 < m`, `0 < M`,
`0 ≤ α ≤ 2 / (m + M)`, and `m * α ≤ 1`, `x ↦ x - α • g x` is `(1 - m * α)`-Lipschitz. -/
theorem lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad {m M α : ℝ} {f : E → ℝ}
    {g : E → E} (hm : 0 < m) (hM : 0 < M) (hf : StrongConvexOn univ m f)
    (hsmooth : HasLipschitzGrad M f g) (hα0 : 0 ≤ α) (hα : α ≤ 2 / (m + M)) (hmα : m * α ≤ 1) :
    LipschitzWith (Real.toNNReal (1 - m * α)) (fun x ↦ x - α • g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 - m * α) (sub_nonneg.2 hmα)]
  exact norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad hm hM hf hsmooth hα0 hα hmα x y

/-! ### Non-vacuity and sharpness witnesses -/

/-- The quadratic potential `x ↦ (m / 2) * ‖x‖ ^ 2` is `m`-strongly convex on `Set.univ` for every
`m : ℝ`. -/
theorem strongConvexOn_half_mul_norm_sq (m : ℝ) :
    StrongConvexOn univ m (fun x : E ↦ m / 2 * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  simpa only [sub_self] using convexOn_const (0 : ℝ) convex_univ

/-- Exact equality in Nesterov's interpolation inequality at `M = m` (`0 < m`) for the quadratic
potential `x ↦ (m / 2) * ‖x‖ ^ 2` with gradient `x ↦ m • x`. -/
theorem nesterov_coercivity_eq_half_mul_norm_sq {m : ℝ} (hm : 0 < m) (x y : E) :
    m * m / (m + m) * ‖x - y‖ ^ 2 + 1 / (m + m) * ‖m • x - m • y‖ ^ 2 =
      ⟪m • x - m • y, x - y⟫_ℝ := by
  have h2m : m + m ≠ 0 := (add_pos hm hm).ne'
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm.le, mul_pow, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp

/-- Non-vacuity and tightness witness on any nontrivial real inner product space: for `0 < m` and
`f x = (m / 2) * ‖x‖ ^ 2`, there exist distinct points `x ≠ y` attaining simultaneous nonzero
equality in both Nesterov's interpolation inequality (at `M = m`) and gradient-step contraction
for all `0 ≤ α ≤ 1 / m`. -/
theorem exists_nontrivial_nesterov_and_gradStep_eq [Nontrivial E] {m : ℝ} (hm : 0 < m) :
    StrongConvexOn univ m (fun x : E ↦ m / 2 * ‖x‖ ^ 2) ∧
      HasLipschitzGrad m (fun x : E ↦ m / 2 * ‖x‖ ^ 2) (fun x : E ↦ m • x) ∧
      ∃ x y : E, x ≠ y ∧
        m * m / (m + m) * ‖x - y‖ ^ 2 + 1 / (m + m) * ‖m • x - m • y‖ ^ 2 =
          ⟪m • x - m • y, x - y⟫_ℝ ∧
        ∀ α : ℝ, 0 ≤ α → α ≤ 1 / m →
          ‖(x - α • (m • x)) - (y - α • (m • y))‖ = (1 - m * α) * ‖x - y‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨strongConvexOn_half_mul_norm_sq m, hasLipschitzGrad_half_mul_norm_sq hm.le,
    v, 0, hv, nesterov_coercivity_eq_half_mul_norm_sq hm v 0, fun α _ hα ↦ ?_⟩
  have hmα : m * α ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hα hm.le
    rwa [mul_one_div_cancel hm.ne'] at hmul
  have hstep : (v - α • (m • v)) - (0 - α • (m • (0 : E))) = (1 - m * α) • (v - 0) := by
    simp only [smul_zero, sub_zero, smul_smul, mul_comm α m]
    rw [sub_smul, one_smul]
  rw [hstep, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hmα)]

/-- **Step-size sharpness witness on `ℝ`:** for `f(x) = (1 / 2) * x ^ 2` (`m = M = 1`, gradient
`g(x) = x`) and step size `α = 3 > 2 / (1 + 1) = 1`, the gradient step `x ↦ x - 3 * x` expands
distances (`‖(1 - 3 * 1) - (0 - 3 * 0)‖ = 2 > 1 = ‖1 - 0‖`), refuting contraction above the
threshold `2 / (m + M)`. -/
theorem gradStep_half_sq_real_not_contraction_at_three :
    StrongConvexOn univ (1 : ℝ) (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) ∧
      HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) id ∧
      (2 : ℝ) / (1 + 1) < 3 ∧
      ‖((1 : ℝ) - 3 * 1) - ((0 : ℝ) - 3 * 0)‖ = 2 ∧
      ‖(1 : ℝ) - 0‖ < ‖((1 : ℝ) - 3 * 1) - ((0 : ℝ) - 3 * 0)‖ := by
  have heq : (fun x : ℝ ↦ (1 : ℝ) / 2 * x ^ 2) = fun x : ℝ ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 := by
    ext x
    simp
  have hid : (id : ℝ → ℝ) = fun x : ℝ ↦ (1 : ℝ) • x := by
    ext x
    simp
  refine ⟨heq ▸ strongConvexOn_half_mul_norm_sq 1,
    heq ▸ hid ▸ hasLipschitzGrad_half_mul_norm_sq zero_le_one,
    by norm_num, by norm_num, by norm_num⟩

end StrongSmooth

end TauCeti
