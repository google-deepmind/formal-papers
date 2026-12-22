/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered Fourth-Order Finite-Difference Operators (1D and 2D Periodic Grids)

This module develops staggered fourth-order finite-difference operators in continuous,
one-dimensional periodic, and two-dimensional periodic Kronecker-product settings, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`):

1. **Continuous staggered fourth-order stencil (`PaperLib.Matrix.staggered4Stencil`)**:
   the canonical four-point staggered weights `1/24`, `-9/8`, `9/8`, `-1/24` at half-integer
   offsets `x - 3h/2`, `x - h/2`, `x + h/2`, `x + 3h/2`; linearity, polynomial exactness on affine
   and cubic functions, fifth-order Taylor remainder error bound
   `|staggered4Stencil f h x - deriv f x| ≤ (3 / 512) * M₅ * h^4`, and leading-order sharpness on
   `t ↦ t^5`.
2. **One-dimensional periodic staggered fourth-order differentiation matrices** on `ZMod N`:
   `PaperLib.Matrix.staggered4DiffPlus N h` (forward half-cell shift `i + 1/2`) and
   `PaperLib.Matrix.staggered4DiffMinus N h` (backward half-cell shift `i - 1/2`), defined
   uniformly for all `N : ℕ`; exact matrix-vector stencil actions, skew-adjointness
   `staggered4DiffMinus N h = -(staggered4DiffPlus N h)ᵀ` uniformly for all `N` and `h`,
   commutativity, constant-vector annihilation, and $\ell^2$ operator-norm bounds
   `∑ i, (D *ᵥ u) i ^ 2 ≤ (7 / 3 * |h⁻¹|) ^ 2 * ∑ i, u i ^ 2`.
3. **Two-dimensional periodic rectangular staggered operators** on `ZMod Nx × ZMod Ny`:
   `PaperLib.Matrix.staggered4DiffPlusX`, `PaperLib.Matrix.staggered4DiffPlusY`,
   `PaperLib.Matrix.staggered4DiffMinusX`, and `PaperLib.Matrix.staggered4DiffMinusY` via
   Kronecker products with `1`, directional stencil actions, negative-transpose relations, full
   pairwise commutativity, constant-vector annihilation, and $\ell^2$ energy bounds.

## Main definitions

* `PaperLib.Matrix.staggered4Stencil`: continuous four-point staggered fourth-order difference
  stencil.
* `PaperLib.Matrix.staggered4DiffPlus`, `PaperLib.Matrix.staggered4DiffMinus`: 1D periodic forward
  and backward staggered fourth-order differentiation matrices on `ZMod N`.
* `PaperLib.Matrix.staggered4DiffPlusX`, `PaperLib.Matrix.staggered4DiffPlusY`,
  `PaperLib.Matrix.staggered4DiffMinusX`, `PaperLib.Matrix.staggered4DiffMinusY`: 2D periodic
  directional staggered fourth-order differentiation matrices on `ZMod Nx × ZMod Ny`.

## Main results

* `PaperLib.Matrix.staggered4Stencil_add`, `PaperLib.Matrix.staggered4Stencil_smul`,
  `PaperLib.Matrix.staggered4Stencil_const`, `PaperLib.Matrix.staggered4Stencil_affine`,
  `PaperLib.Matrix.staggered4Stencil_cubic`: linearity and cubic polynomial exactness of the
  continuous stencil.
* `PaperLib.Matrix.abs_staggered4Stencil_sub_deriv_le`: fourth-order Taylor truncation error bound
  for $C^5$ functions.
* `PaperLib.Matrix.staggered4DiffMinus_eq_neg_transpose`,
  `PaperLib.Matrix.staggered4DiffPlus_mulVec`,
  `PaperLib.Matrix.staggered4DiffMinus_mulVec`,
  `PaperLib.Matrix.staggered4DiffPlus_mul_staggered4DiffMinus_comm`,
  `PaperLib.Matrix.sum_sq_staggered4DiffPlus_mulVec_le`,
  `PaperLib.Matrix.sum_sq_staggered4DiffMinus_mulVec_le`: 1D periodic skew-adjointness, stencil
  actions, commutativity, and sharp $\ell^2$ bounds.
* `PaperLib.Matrix.staggered4DiffMinusX_eq_neg_transpose`,
  `PaperLib.Matrix.staggered4DiffMinusY_eq_neg_transpose`,
  `PaperLib.Matrix.staggered4DiffPlusX_mulVec`, `PaperLib.Matrix.staggered4DiffPlusY_mulVec`,
  `PaperLib.Matrix.staggered4DiffMinusX_mulVec`, `PaperLib.Matrix.staggered4DiffMinusY_mulVec`,
  `PaperLib.Matrix.staggered4DiffPlusX_mul_staggered4DiffPlusY_comm`,
  `PaperLib.Matrix.sum_sq_staggered4DiffPlusX_mulVec_le`,
  `PaperLib.Matrix.sum_sq_staggered4DiffPlusY_mulVec_le`,
  `PaperLib.Matrix.sum_sq_staggered4DiffMinusX_mulVec_le`,
  `PaperLib.Matrix.sum_sq_staggered4DiffMinusY_mulVec_le`: 2D periodic Kronecker identities,
  skew-adjointness, full pairwise commutativity, and $\ell^2$ energy bounds.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems* (2007), SIAM, Philadelphia, PA, Ch. 1 (§§1.1–1.4),
  ISBN 978-0-89871-629-0.
* B. Fornberg, *Generation of finite difference formulas on arbitrarily spaced grids*,
  Mathematics of Computation 51 (1988), no. 184, 699–706.
* Longfei Gao, Kevin Harms, *Half precision wave simulation*, arXiv:2310.00236 (2023) (source
  licensed under CC BY 4.0).

## Tags

finite differences, staggered grid, fourth-order stencil, periodic lattice, skew-adjointness,
Kronecker product
-/

public section

open Matrix
open scoped BigOperators Kronecker

namespace PaperLib.Matrix

/-! ### 1. Continuous Staggered Fourth-Order Stencil and Taylor Error Bound -/

section ContinuousStencil

/-- Fourth-order staggered finite-difference stencil applied to `f : ℝ → ℝ` with spacing `h` at
point `x`:
`h⁻¹ * ((1/24) f(x - 3h/2) - (9/8) f(x - h/2) + (9/8) f(x + h/2) - (1/24) f(x + 3h/2))`. -/
@[expose] noncomputable def staggered4Stencil (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  h⁻¹ * ((1 / 24 : ℝ) * f (x - 3 * h / 2) - (9 / 8 : ℝ) * f (x - h / 2) +
    (9 / 8 : ℝ) * f (x + h / 2) - (1 / 24 : ℝ) * f (x + 3 * h / 2))

/-- Definitional expansion of `PaperLib.Matrix.staggered4Stencil`. -/
theorem staggered4Stencil_def (f : ℝ → ℝ) (h x : ℝ) :
    staggered4Stencil f h x =
      h⁻¹ * ((1 / 24 : ℝ) * f (x - 3 * h / 2) - (9 / 8 : ℝ) * f (x - h / 2) +
        (9 / 8 : ℝ) * f (x + h / 2) - (1 / 24 : ℝ) * f (x + 3 * h / 2)) := rfl

/-- Additivity of `PaperLib.Matrix.staggered4Stencil` in the function argument. -/
theorem staggered4Stencil_add (f g : ℝ → ℝ) (h x : ℝ) :
    staggered4Stencil (fun t ↦ f t + g t) h x =
      staggered4Stencil f h x + staggered4Stencil g h x := by
  simp only [staggered4Stencil_def]
  ring

/-- Scalar homogeneity of `PaperLib.Matrix.staggered4Stencil` in the function argument. -/
theorem staggered4Stencil_smul (c : ℝ) (f : ℝ → ℝ) (h x : ℝ) :
    staggered4Stencil (fun t ↦ c * f t) h x = c * staggered4Stencil f h x := by
  simp only [staggered4Stencil_def]
  ring

/-- Negation linearity of `PaperLib.Matrix.staggered4Stencil`. -/
theorem staggered4Stencil_neg (f : ℝ → ℝ) (h x : ℝ) :
    staggered4Stencil (fun t ↦ -f t) h x = -staggered4Stencil f h x := by
  simp only [staggered4Stencil_def]
  ring

/-- Subtractivity of `PaperLib.Matrix.staggered4Stencil` in the function argument. -/
theorem staggered4Stencil_sub (f g : ℝ → ℝ) (h x : ℝ) :
    staggered4Stencil (fun t ↦ f t - g t) h x =
      staggered4Stencil f h x - staggered4Stencil g h x := by
  simp only [staggered4Stencil_def]
  ring

/-- `PaperLib.Matrix.staggered4Stencil` annihilates every constant function. -/
@[simp]
theorem staggered4Stencil_const (c h x : ℝ) :
    staggered4Stencil (fun _ ↦ c) h x = 0 := by
  simp only [staggered4Stencil_def]
  ring

/-- `PaperLib.Matrix.staggered4Stencil` is exact on affine functions `t ↦ a * t + b`
for `h ≠ 0`. -/
theorem staggered4Stencil_affine {a b h x : ℝ} (hh : h ≠ 0) :
    staggered4Stencil (fun t ↦ a * t + b) h x = a := by
  simp only [staggered4Stencil_def]
  have hcomb :
      (1 / 24 : ℝ) * (a * (x - 3 * h / 2) + b) - (9 / 8 : ℝ) * (a * (x - h / 2) + b) +
        (9 / 8 : ℝ) * (a * (x + h / 2) + b) - (1 / 24 : ℝ) * (a * (x + 3 * h / 2) + b) =
        a * h := by
    ring
  rw [hcomb, mul_left_comm, inv_mul_cancel₀ hh, mul_one]

/-- `PaperLib.Matrix.staggered4Stencil` is exact on arbitrary cubic polynomials
`t ↦ a * t^3 + b * t^2 + c * t + d` whenever `h ≠ 0`. -/
theorem staggered4Stencil_cubic {a b c d h x : ℝ} (hh : h ≠ 0) :
    staggered4Stencil (fun t ↦ a * t ^ 3 + b * t ^ 2 + c * t + d) h x =
      3 * a * x ^ 2 + 2 * b * x + c := by
  simp only [staggered4Stencil_def]
  have hcomb :
      (1 / 24 : ℝ) * (a * (x - 3 * h / 2) ^ 3 + b * (x - 3 * h / 2) ^ 2 +
          c * (x - 3 * h / 2) + d) -
        (9 / 8 : ℝ) * (a * (x - h / 2) ^ 3 + b * (x - h / 2) ^ 2 +
          c * (x - h / 2) + d) +
        (9 / 8 : ℝ) * (a * (x + h / 2) ^ 3 + b * (x + h / 2) ^ 2 +
          c * (x + h / 2) + d) -
        (1 / 24 : ℝ) * (a * (x + 3 * h / 2) ^ 3 + b * (x + 3 * h / 2) ^ 2 +
          c * (x + 3 * h / 2) + d) =
        (3 * a * x ^ 2 + 2 * b * x + c) * h := by
    ring
  rw [hcomb, mul_left_comm, inv_mul_cancel₀ hh, mul_one]

private lemma taylorWithinEval_four_eq_sum {f : ℝ → ℝ} {a y : ℝ} (hy : a ≠ y)
    (hf : ContDiffAt ℝ 5 f a) :
    taylorWithinEval f 4 (Set.uIcc a y) a y =
      f a + iteratedDeriv 1 f a * (y - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 f a * (y - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (y - a) ^ 3 +
        (1 / 24 : ℝ) * iteratedDeriv 4 f a * (y - a) ^ 4 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a y) := uniqueDiffOn_uIcc hy
  have hmem : a ∈ Set.uIcc a y := Set.left_mem_uIcc
  have hid : ∀ k ≤ 4, iteratedDerivWithin k f (Set.uIcc a y) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk))
        hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega),
    hid 4 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]
  ring

/-- Fourth-order Taylor truncation error bound for `PaperLib.Matrix.staggered4Stencil`:
if `0 < h`, `f` is `C⁵` on `[x - 3h/2, x + 3h/2]`, and `|iteratedDeriv 5 f t| ≤ M₅` on
`[x - 3h/2, x + 3h/2]`, then
`|staggered4Stencil f h x - deriv f x| ≤ (3 / 512) * M₅ * h ^ 4`. -/
theorem abs_staggered4Stencil_sub_deriv_le {f : ℝ → ℝ} {h x M₅ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 5 f (Set.Icc (x - 3 * h / 2) (x + 3 * h / 2)))
    (hM : ∀ t ∈ Set.Icc (x - 3 * h / 2) (x + 3 * h / 2), |iteratedDeriv 5 f t| ≤ M₅) :
    |staggered4Stencil f h x - deriv f x| ≤ (3 / 512 : ℝ) * M₅ * h ^ 4 := by
  -- Step 1: Apply order-4 Taylor theorem with Lagrange remainder at each of the four stencil nodes.
  have hfx : ContDiffAt ℝ 5 f x :=
    hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_m3 : Set.uIcc x (x - 3 * h / 2) ⊆ Set.Icc (x - 3 * h / 2) (x + 3 * h / 2) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hsub_m1 : Set.uIcc x (x - h / 2) ⊆ Set.Icc (x - 3 * h / 2) (x + 3 * h / 2) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsub_p1 : Set.uIcc x (x + h / 2) ⊆ Set.Icc (x - 3 * h / 2) (x + 3 * h / 2) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsub_p3 : Set.uIcc x (x + 3 * h / 2) ⊆ Set.Icc (x - 3 * h / 2) (x + 3 * h / 2) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hne_m3 : x ≠ x - 3 * h / 2 := by linarith
  have hne_m1 : x ≠ x - h / 2 := by linarith
  have hne_p1 : x ≠ x + h / 2 := by linarith
  have hne_p3 : x ≠ x + 3 * h / 2 := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hne_m3
    (hf.mono hsub_m3)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hne_m1
    (hf.mono hsub_m1)
  obtain ⟨ξ₃, hξ₃_mem, hξ₃⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hne_p1
    (hf.mono hsub_p1)
  obtain ⟨ξ₄, hξ₄_mem, hξ₄⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hne_p3
    (hf.mono hsub_p3)
  rw [taylorWithinEval_four_eq_sum hne_m3 hfx] at hξ₁
  rw [taylorWithinEval_four_eq_sum hne_m1 hfx] at hξ₂
  rw [taylorWithinEval_four_eq_sum hne_p1 hfx] at hξ₃
  rw [taylorWithinEval_four_eq_sum hne_p3 hfx] at hξ₄
  have hb₁ : |iteratedDeriv 5 f ξ₁| ≤ M₅ :=
    hM ξ₁ (hsub_m3 (Set.Ioo_subset_Icc_self hξ₁_mem))
  have hb₂ : |iteratedDeriv 5 f ξ₂| ≤ M₅ :=
    hM ξ₂ (hsub_m1 (Set.Ioo_subset_Icc_self hξ₂_mem))
  have hb₃ : |iteratedDeriv 5 f ξ₃| ≤ M₅ :=
    hM ξ₃ (hsub_p1 (Set.Ioo_subset_Icc_self hξ₃_mem))
  have hb₄ : |iteratedDeriv 5 f ξ₄| ≤ M₅ :=
    hM ξ₄ (hsub_p3 (Set.Ioo_subset_Icc_self hξ₄_mem))
  -- Step 2: Cancel Taylor terms of degree 0 through 4 and isolate the O(h^4) remainder.
  have hfac5 : ((4 + 1 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [show (x - 3 * h / 2) - x = -(3 * h / 2) by ring, hfac5] at hξ₁
  rw [show (x - h / 2) - x = -(h / 2) by ring, hfac5] at hξ₂
  rw [show (x + h / 2) - x = h / 2 by ring, hfac5] at hξ₃
  rw [show (x + 3 * h / 2) - x = 3 * h / 2 by ring, hfac5] at hξ₄
  have hd1 : iteratedDeriv 1 f x = deriv f x := congrFun (iteratedDeriv_one (f := f)) x
  rw [hd1] at hξ₁ hξ₂ hξ₃ hξ₄
  set r₁ := iteratedDeriv 5 f ξ₁
  set r₂ := iteratedDeriv 5 f ξ₂
  set r₃ := iteratedDeriv 5 f ξ₃
  set r₄ := iteratedDeriv 5 f ξ₄
  have hlin :
      (1 / 24 : ℝ) * f (x - 3 * h / 2) - (9 / 8 : ℝ) * f (x - h / 2) +
        (9 / 8 : ℝ) * f (x + h / 2) - (1 / 24 : ℝ) * f (x + 3 * h / 2) -
        deriv f x * h =
        (1 / 24 : ℝ) * (r₁ * (-(3 * h / 2)) ^ 5 / 120) -
        (9 / 8 : ℝ) * (r₂ * (-(h / 2)) ^ 5 / 120) +
        (9 / 8 : ℝ) * (r₃ * (h / 2) ^ 5 / 120) -
        (1 / 24 : ℝ) * (r₄ * (3 * h / 2) ^ 5 / 120) := by
    linarith [hξ₁, hξ₂, hξ₃, hξ₄]
  have hh_ne : h ≠ 0 := hh.ne'
  have hdiff :
      staggered4Stencil f h x - deriv f x =
        (-(27 / 10240 : ℝ) * r₁ + (3 / 10240 : ℝ) * r₂ +
          (3 / 10240 : ℝ) * r₃ - (27 / 10240 : ℝ) * r₄) * h ^ 4 := by
    rw [staggered4Stencil_def]
    have hmul :
        h⁻¹ * ((1 / 24 : ℝ) * f (x - 3 * h / 2) - (9 / 8 : ℝ) * f (x - h / 2) +
          (9 / 8 : ℝ) * f (x + h / 2) - (1 / 24 : ℝ) * f (x + 3 * h / 2)) -
          deriv f x =
        h⁻¹ * ((1 / 24 : ℝ) * f (x - 3 * h / 2) - (9 / 8 : ℝ) * f (x - h / 2) +
          (9 / 8 : ℝ) * f (x + h / 2) - (1 / 24 : ℝ) * f (x + 3 * h / 2) -
          deriv f x * h) := by
      field_simp
    rw [hmul, hlin]
    field_simp
    ring
  -- Step 3: Bound the weighted remainder sum via the triangle inequality and |rᵢ| ≤ M₅.
  rw [hdiff, abs_mul, abs_pow, abs_of_pos hh]
  have htri :
      |-(27 / 10240 : ℝ) * r₁ + (3 / 10240 : ℝ) * r₂ +
          (3 / 10240 : ℝ) * r₃ - (27 / 10240 : ℝ) * r₄| ≤
        (27 / 10240 : ℝ) * |r₁| + (3 / 10240 : ℝ) * |r₂| +
          (3 / 10240 : ℝ) * |r₃| + (27 / 10240 : ℝ) * |r₄| := by
    calc |-(27 / 10240 : ℝ) * r₁ + (3 / 10240 : ℝ) * r₂ +
            (3 / 10240 : ℝ) * r₃ - (27 / 10240 : ℝ) * r₄|
        ≤ |-(27 / 10240 : ℝ) * r₁ + (3 / 10240 : ℝ) * r₂ + (3 / 10240 : ℝ) * r₃| +
            |(27 / 10240 : ℝ) * r₄| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (-(27 / 10240 : ℝ) * r₁ + (3 / 10240 : ℝ) * r₂ + (3 / 10240 : ℝ) * r₃) 0
              ((27 / 10240 : ℝ) * r₄)
      _ ≤ |-(27 / 10240 : ℝ) * r₁ + (3 / 10240 : ℝ) * r₂| + |(3 / 10240 : ℝ) * r₃| +
            |(27 / 10240 : ℝ) * r₄| := by gcongr; exact abs_add_le _ _
      _ ≤ (|-(27 / 10240 : ℝ) * r₁| + |(3 / 10240 : ℝ) * r₂|) + |(3 / 10240 : ℝ) * r₃| +
            |(27 / 10240 : ℝ) * r₄| := by gcongr; exact abs_add_le _ _
      _ = (27 / 10240 : ℝ) * |r₁| + (3 / 10240 : ℝ) * |r₂| +
            (3 / 10240 : ℝ) * |r₃| + (27 / 10240 : ℝ) * |r₄| := by
          simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 10240),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10240)]
  have hsum_le :
      (27 / 10240 : ℝ) * |r₁| + (3 / 10240 : ℝ) * |r₂| +
        (3 / 10240 : ℝ) * |r₃| + (27 / 10240 : ℝ) * |r₄| ≤ (3 / 512 : ℝ) * M₅ := by
    have hcoeff : (27 / 10240 : ℝ) * M₅ + (3 / 10240 : ℝ) * M₅ +
        (3 / 10240 : ℝ) * M₅ + (27 / 10240 : ℝ) * M₅ = (3 / 512 : ℝ) * M₅ := by ring
    linarith [hcoeff,
      mul_le_mul_of_nonneg_left hb₁ (by norm_num : (0 : ℝ) ≤ 27 / 10240),
      mul_le_mul_of_nonneg_left hb₂ (by norm_num : (0 : ℝ) ≤ 3 / 10240),
      mul_le_mul_of_nonneg_left hb₃ (by norm_num : (0 : ℝ) ≤ 3 / 10240),
      mul_le_mul_of_nonneg_left hb₄ (by norm_num : (0 : ℝ) ≤ 27 / 10240)]
  exact mul_le_mul_of_nonneg_right (htri.trans hsum_le) (by positivity)

private theorem staggered4Stencil_pow_five_witness {h : ℝ} (hh : h ≠ 0) :
    staggered4Stencil (fun t ↦ t ^ 5) h 0 - deriv (fun t ↦ t ^ 5) 0 =
      -(9 / 16 : ℝ) * h ^ 4 ∧
      staggered4Stencil (fun t ↦ t ^ 5) h 0 - deriv (fun t ↦ t ^ 5) 0 ≠ 0 := by
  have hd0 : deriv (fun t : ℝ ↦ t ^ 5) 0 = 0 := by
    have hdrv := hasDerivAt_pow 5 (0 : ℝ)
    simp [hdrv.deriv]
  have hst : staggered4Stencil (fun t ↦ t ^ 5) h 0 = -(9 / 16 : ℝ) * h ^ 4 := by
    rw [staggered4Stencil_def]
    have hnum :
        (1 / 24 : ℝ) * (0 - 3 * h / 2) ^ 5 - (9 / 8 : ℝ) * (0 - h / 2) ^ 5 +
          (9 / 8 : ℝ) * (0 + h / 2) ^ 5 - (1 / 24 : ℝ) * (0 + 3 * h / 2) ^ 5 =
          (-(9 / 16 : ℝ) * h ^ 4) * h := by ring
    rw [hnum, mul_left_comm, inv_mul_cancel₀ hh, mul_one]
  rw [hd0, sub_zero, hst]
  refine ⟨rfl, ?_⟩
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hh)

end ContinuousStencil

/-! ### 2. 1D Periodic Staggered Fourth-Order Differentiation Matrices on `ZMod N` -/

section Periodic1D

/-- Forward staggered fourth-order finite-difference matrix on `ZMod N` with spacing `h`:
`(D⁺ u)_i = h⁻¹ * ((1/24) u_{i-1} - (9/8) u_i + (9/8) u_{i+1} - (1/24) u_{i+2})`.
Defined uniformly for all `N : ℕ` by summing the four weighted indicator matrices. -/
@[expose] noncomputable def staggered4DiffPlus (N : ℕ) (h : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦
    h⁻¹ * ((if j = i - 1 then (1 / 24 : ℝ) else 0) -
      (if j = i then (9 / 8 : ℝ) else 0) +
      (if j = i + 1 then (9 / 8 : ℝ) else 0) -
      (if j = i + 2 then (1 / 24 : ℝ) else 0))

/-- Definitional expansion of `PaperLib.Matrix.staggered4DiffPlus`. -/
theorem staggered4DiffPlus_def (N : ℕ) (h : ℝ) :
    staggered4DiffPlus N h =
      Matrix.of fun i j ↦
        h⁻¹ * ((if j = i - 1 then (1 / 24 : ℝ) else 0) -
          (if j = i then (9 / 8 : ℝ) else 0) +
          (if j = i + 1 then (9 / 8 : ℝ) else 0) -
          (if j = i + 2 then (1 / 24 : ℝ) else 0)) := rfl

/-- Entrywise formula for `PaperLib.Matrix.staggered4DiffPlus`. -/
@[grind =]
theorem staggered4DiffPlus_apply (N : ℕ) (h : ℝ) (i j : ZMod N) :
    staggered4DiffPlus N h i j =
      h⁻¹ * ((if j = i - 1 then (1 / 24 : ℝ) else 0) -
        (if j = i then (9 / 8 : ℝ) else 0) +
        (if j = i + 1 then (9 / 8 : ℝ) else 0) -
        (if j = i + 2 then (1 / 24 : ℝ) else 0)) := rfl

/-- Backward staggered fourth-order finite-difference matrix on `ZMod N` with spacing `h`:
`(D⁻ u)_i = h⁻¹ * ((1/24) u_{i-2} - (9/8) u_{i-1} + (9/8) u_i - (1/24) u_{i+1})`.
Defined uniformly for all `N : ℕ` by summing the four weighted indicator matrices. -/
@[expose] noncomputable def staggered4DiffMinus (N : ℕ) (h : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦
    h⁻¹ * ((if j = i - 2 then (1 / 24 : ℝ) else 0) -
      (if j = i - 1 then (9 / 8 : ℝ) else 0) +
      (if j = i then (9 / 8 : ℝ) else 0) -
      (if j = i + 1 then (1 / 24 : ℝ) else 0))

/-- Definitional expansion of `PaperLib.Matrix.staggered4DiffMinus`. -/
theorem staggered4DiffMinus_def (N : ℕ) (h : ℝ) :
    staggered4DiffMinus N h =
      Matrix.of fun i j ↦
        h⁻¹ * ((if j = i - 2 then (1 / 24 : ℝ) else 0) -
          (if j = i - 1 then (9 / 8 : ℝ) else 0) +
          (if j = i then (9 / 8 : ℝ) else 0) -
          (if j = i + 1 then (1 / 24 : ℝ) else 0)) := rfl

/-- Entrywise formula for `PaperLib.Matrix.staggered4DiffMinus`. -/
@[grind =]
theorem staggered4DiffMinus_apply (N : ℕ) (h : ℝ) (i j : ZMod N) :
    staggered4DiffMinus N h i j =
      h⁻¹ * ((if j = i - 2 then (1 / 24 : ℝ) else 0) -
        (if j = i - 1 then (9 / 8 : ℝ) else 0) +
        (if j = i then (9 / 8 : ℝ) else 0) -
        (if j = i + 1 then (1 / 24 : ℝ) else 0)) := rfl

/-- Skew-adjoint relation between backward and forward staggered operators:
`staggered4DiffMinus N h = -(staggered4DiffPlus N h)ᵀ`, valid uniformly for all `N : ℕ` and
`h : ℝ`. -/
theorem staggered4DiffMinus_eq_neg_transpose (N : ℕ) (h : ℝ) :
    staggered4DiffMinus N h = -(staggered4DiffPlus N h)ᵀ := by
  ext i j
  rw [staggered4DiffMinus_apply, Matrix.neg_apply, Matrix.transpose_apply,
    staggered4DiffPlus_apply]
  have h1 : (i = j - 1) ↔ (j = i + 1) :=
    ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩
  have h2 : (i = j) ↔ (j = i) := eq_comm
  have h3 : (i = j + 1) ↔ (j = i - 1) :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  have h4 : (i = j + 2) ↔ (j = i - 2) :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp only [h1, h2, h3, h4]
  ring

/-- Matrix-vector action of `PaperLib.Matrix.staggered4DiffPlus`:
`(D⁺ *ᵥ u) i = h⁻¹ * ((1/24) u(i - 1) - (9/8) u i + (9/8) u(i + 1) - (1/24) u(i + 2))`. -/
theorem staggered4DiffPlus_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    (staggered4DiffPlus N h *ᵥ u) i =
      h⁻¹ * ((1 / 24 : ℝ) * u (i - 1) - (9 / 8 : ℝ) * u i +
        (9 / 8 : ℝ) * u (i + 1) - (1 / 24 : ℝ) * u (i + 2)) := by
  simp only [mulVec, dotProduct, staggered4DiffPlus_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Matrix-vector action of `PaperLib.Matrix.staggered4DiffMinus`:
`(D⁻ *ᵥ u) i = h⁻¹ * ((1/24) u(i - 2) - (9/8) u(i - 1) + (9/8) u i - (1/24) u(i + 1))`. -/
theorem staggered4DiffMinus_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    (staggered4DiffMinus N h *ᵥ u) i =
      h⁻¹ * ((1 / 24 : ℝ) * u (i - 2) - (9 / 8 : ℝ) * u (i - 1) +
        (9 / 8 : ℝ) * u i - (1 / 24 : ℝ) * u (i + 1)) := by
  simp only [mulVec, dotProduct, staggered4DiffMinus_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Constant vectors lie in the kernel of `PaperLib.Matrix.staggered4DiffPlus N h`. -/
@[simp]
theorem staggered4DiffPlus_mulVec_const (N : ℕ) [NeZero N] (h c : ℝ) :
    staggered4DiffPlus N h *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [staggered4DiffPlus_mulVec, Pi.zero_apply]
  ring

/-- Constant vectors lie in the kernel of `PaperLib.Matrix.staggered4DiffMinus N h`. -/
@[simp]
theorem staggered4DiffMinus_mulVec_const (N : ℕ) [NeZero N] (h c : ℝ) :
    staggered4DiffMinus N h *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [staggered4DiffMinus_mulVec, Pi.zero_apply]
  ring

/-- Commutativity of 1D periodic forward and backward staggered operators. -/
theorem staggered4DiffPlus_mul_staggered4DiffMinus_comm (N : ℕ) [NeZero N] (h₁ h₂ : ℝ) :
    staggered4DiffPlus N h₁ * staggered4DiffMinus N h₂ =
      staggered4DiffMinus N h₂ * staggered4DiffPlus N h₁ := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrFun (show
      (staggered4DiffPlus N h₁ * staggered4DiffMinus N h₂) *ᵥ Pi.single j (1 : ℝ) =
      (staggered4DiffMinus N h₂ * staggered4DiffPlus N h₁) *ᵥ Pi.single j (1 : ℝ) by
    ext k
    rw [← mulVec_mulVec, ← mulVec_mulVec, staggered4DiffPlus_mulVec,
      staggered4DiffMinus_mulVec, staggered4DiffMinus_mulVec, staggered4DiffMinus_mulVec,
      staggered4DiffMinus_mulVec, staggered4DiffMinus_mulVec,
      staggered4DiffPlus_mulVec, staggered4DiffPlus_mulVec,
      staggered4DiffPlus_mulVec, staggered4DiffPlus_mulVec]
    simp only [sub_eq_add_neg, add_assoc]
    have ha1 : (-1 : ZMod N) + -2 = -3 := by ring
    have ha2 : (-2 : ZMod N) + -1 = -3 := by ring
    have ha3 : (-1 : ZMod N) + -1 = -2 := by ring
    have ha4 : (-1 : ZMod N) + 1 = 0 := by ring
    have ha5 : (1 : ZMod N) + -1 = 0 := by ring
    have ha6 : (-1 : ZMod N) + 2 = 1 := by ring
    have ha7 : (2 : ZMod N) + -1 = 1 := by ring
    have ha8 : (1 : ZMod N) + -2 = -1 := by ring
    have ha9 : (-2 : ZMod N) + 1 = -1 := by ring
    have ha10 : (2 : ZMod N) + -2 = 0 := by ring
    have ha11 : (-2 : ZMod N) + 2 = 0 := by ring
    have ha12 : (1 : ZMod N) + 1 = 2 := by ring
    have ha13 : (2 : ZMod N) + 1 = 3 := by ring
    have ha14 : (1 : ZMod N) + 2 = 3 := by ring
    rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, add_zero]
    ring) i
  simpa only [mulVec_single_one, col_apply] using h

private lemma sum_sq_four_shift_le {α : Type*} [Fintype α]
    (e₁ e₂ e₃ e₄ : Equiv.Perm α) (s : ℝ) (u : α → ℝ) :
    ∑ i : α, (s * ((1 / 24 : ℝ) * u (e₁ i) - (9 / 8 : ℝ) * u (e₂ i) +
      (9 / 8 : ℝ) * u (e₃ i) - (1 / 24 : ℝ) * u (e₄ i))) ^ 2 ≤
      (7 / 3 * |s|) ^ 2 * ∑ i : α, u i ^ 2 := by
  have hpt : ∀ i : α,
      ((1 / 24 : ℝ) * u (e₁ i) - (9 / 8 : ℝ) * u (e₂ i) +
        (9 / 8 : ℝ) * u (e₃ i) - (1 / 24 : ℝ) * u (e₄ i)) ^ 2 ≤
        (7 / 3 : ℝ) * ((1 / 24 : ℝ) * u (e₁ i) ^ 2 + (9 / 8 : ℝ) * u (e₂ i) ^ 2 +
          (9 / 8 : ℝ) * u (e₃ i) ^ 2 + (1 / 24 : ℝ) * u (e₄ i) ^ 2) := by
    intro i
    have hsq :
        (7 / 3 : ℝ) * ((1 / 24 : ℝ) * u (e₁ i) ^ 2 + (9 / 8 : ℝ) * u (e₂ i) ^ 2 +
          (9 / 8 : ℝ) * u (e₃ i) ^ 2 + (1 / 24 : ℝ) * u (e₄ i) ^ 2) -
          ((1 / 24 : ℝ) * u (e₁ i) - (9 / 8 : ℝ) * u (e₂ i) +
            (9 / 8 : ℝ) * u (e₃ i) - (1 / 24 : ℝ) * u (e₄ i)) ^ 2 =
          (1 / 24 : ℝ) * (9 / 8 : ℝ) * (u (e₁ i) + u (e₂ i)) ^ 2 +
          (1 / 24 : ℝ) * (9 / 8 : ℝ) * (u (e₁ i) - u (e₃ i)) ^ 2 +
          (1 / 24 : ℝ) * (1 / 24 : ℝ) * (u (e₁ i) + u (e₄ i)) ^ 2 +
          (9 / 8 : ℝ) * (9 / 8 : ℝ) * (u (e₂ i) + u (e₃ i)) ^ 2 +
          (9 / 8 : ℝ) * (1 / 24 : ℝ) * (u (e₂ i) - u (e₄ i)) ^ 2 +
          (9 / 8 : ℝ) * (1 / 24 : ℝ) * (u (e₃ i) + u (e₄ i)) ^ 2 := by ring
    have hnn :
        0 ≤ (1 / 24 : ℝ) * (9 / 8 : ℝ) * (u (e₁ i) + u (e₂ i)) ^ 2 +
          (1 / 24 : ℝ) * (9 / 8 : ℝ) * (u (e₁ i) - u (e₃ i)) ^ 2 +
          (1 / 24 : ℝ) * (1 / 24 : ℝ) * (u (e₁ i) + u (e₄ i)) ^ 2 +
          (9 / 8 : ℝ) * (9 / 8 : ℝ) * (u (e₂ i) + u (e₃ i)) ^ 2 +
          (9 / 8 : ℝ) * (1 / 24 : ℝ) * (u (e₂ i) - u (e₄ i)) ^ 2 +
          (9 / 8 : ℝ) * (1 / 24 : ℝ) * (u (e₃ i) + u (e₄ i)) ^ 2 := by positivity
    linarith [hsq, hnn]
  have hsum_inner :
      ∑ i : α, ((1 / 24 : ℝ) * u (e₁ i) - (9 / 8 : ℝ) * u (e₂ i) +
        (9 / 8 : ℝ) * u (e₃ i) - (1 / 24 : ℝ) * u (e₄ i)) ^ 2 ≤
        (7 / 3 : ℝ) ^ 2 * ∑ i : α, u i ^ 2 := by
    calc ∑ i : α, ((1 / 24 : ℝ) * u (e₁ i) - (9 / 8 : ℝ) * u (e₂ i) +
          (9 / 8 : ℝ) * u (e₃ i) - (1 / 24 : ℝ) * u (e₄ i)) ^ 2
        ≤ ∑ i : α, (7 / 3 : ℝ) * ((1 / 24 : ℝ) * u (e₁ i) ^ 2 +
            (9 / 8 : ℝ) * u (e₂ i) ^ 2 + (9 / 8 : ℝ) * u (e₃ i) ^ 2 +
            (1 / 24 : ℝ) * u (e₄ i) ^ 2) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (7 / 3 : ℝ) * ((1 / 24 : ℝ) * (∑ i : α, u (e₁ i) ^ 2) +
            (9 / 8 : ℝ) * (∑ i : α, u (e₂ i) ^ 2) +
            (9 / 8 : ℝ) * (∑ i : α, u (e₃ i) ^ 2) +
            (1 / 24 : ℝ) * (∑ i : α, u (e₄ i) ^ 2)) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (7 / 3 : ℝ) ^ 2 * ∑ i : α, u i ^ 2 := by
          rw [Equiv.sum_comp e₁ (fun i ↦ u i ^ 2), Equiv.sum_comp e₂ (fun i ↦ u i ^ 2),
            Equiv.sum_comp e₃ (fun i ↦ u i ^ 2), Equiv.sum_comp e₄ (fun i ↦ u i ^ 2)]
          ring
  have hfactor :
      ∑ i : α, (s * ((1 / 24 : ℝ) * u (e₁ i) - (9 / 8 : ℝ) * u (e₂ i) +
        (9 / 8 : ℝ) * u (e₃ i) - (1 / 24 : ℝ) * u (e₄ i))) ^ 2 =
        s ^ 2 * ∑ i : α, ((1 / 24 : ℝ) * u (e₁ i) - (9 / 8 : ℝ) * u (e₂ i) +
          (9 / 8 : ℝ) * u (e₃ i) - (1 / 24 : ℝ) * u (e₄ i)) ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
  rw [hfactor, show (7 / 3 * |s|) ^ 2 = s ^ 2 * (7 / 3 : ℝ) ^ 2 by rw [mul_pow, sq_abs]; ring,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_inner (sq_nonneg s)

/-- Sharp $\ell^2$ norm bound for `PaperLib.Matrix.staggered4DiffPlus`:
`∑ i, (staggered4DiffPlus N h *ᵥ u) i ^ 2 ≤ (7 / 3 * |h⁻¹|) ^ 2 * ∑ i, u i ^ 2`. -/
theorem sum_sq_staggered4DiffPlus_mulVec_le (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℝ) :
    ∑ i : ZMod N, (staggered4DiffPlus N h *ᵥ u) i ^ 2 ≤
      (7 / 3 * |h⁻¹|) ^ 2 * ∑ i : ZMod N, u i ^ 2 := by
  simp_rw [staggered4DiffPlus_mulVec]
  exact sum_sq_four_shift_le (Equiv.subRight 1) (Equiv.refl _)
    (Equiv.addRight 1) (Equiv.addRight 2) h⁻¹ u

/-- Sharp $\ell^2$ norm bound for `PaperLib.Matrix.staggered4DiffMinus`:
`∑ i, (staggered4DiffMinus N h *ᵥ u) i ^ 2 ≤ (7 / 3 * |h⁻¹|) ^ 2 * ∑ i, u i ^ 2`. -/
theorem sum_sq_staggered4DiffMinus_mulVec_le (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℝ) :
    ∑ i : ZMod N, (staggered4DiffMinus N h *ᵥ u) i ^ 2 ≤
      (7 / 3 * |h⁻¹|) ^ 2 * ∑ i : ZMod N, u i ^ 2 := by
  simp_rw [staggered4DiffMinus_mulVec]
  exact sum_sq_four_shift_le (Equiv.subRight 2) (Equiv.subRight 1)
    (Equiv.refl _) (Equiv.addRight 1) h⁻¹ u

end Periodic1D

/-! ### 3. Two-Dimensional Periodic Staggered Fourth-Order Operators -/

section Periodic2D

/-- Forward 2D periodic staggered fourth-order difference matrix in the first (`x`) coordinate on
`ZMod Nx × ZMod Ny`: `staggered4DiffPlus Nx hx ⊗ₖ 1`. -/
@[expose] noncomputable def staggered4DiffPlusX (Nx Ny : ℕ) (hx : ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  staggered4DiffPlus Nx hx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)

/-- Definitional expansion of `PaperLib.Matrix.staggered4DiffPlusX`. -/
theorem staggered4DiffPlusX_def (Nx Ny : ℕ) (hx : ℝ) :
    staggered4DiffPlusX Nx Ny hx =
      staggered4DiffPlus Nx hx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) := rfl

/-- Entrywise formula for `PaperLib.Matrix.staggered4DiffPlusX`. -/
@[simp, grind =]
theorem staggered4DiffPlusX_apply (Nx Ny : ℕ) (hx : ℝ) (p q : ZMod Nx × ZMod Ny) :
    staggered4DiffPlusX Nx Ny hx p q =
      if p.2 = q.2 then staggered4DiffPlus Nx hx p.1 q.1 else 0 := by
  rw [staggered4DiffPlusX_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Forward 2D periodic staggered fourth-order difference matrix in the second (`y`) coordinate on
`ZMod Nx × ZMod Ny`: `1 ⊗ₖ staggered4DiffPlus Ny hy`. -/
@[expose] noncomputable def staggered4DiffPlusY (Nx Ny : ℕ) (hy : ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ staggered4DiffPlus Ny hy

/-- Definitional expansion of `PaperLib.Matrix.staggered4DiffPlusY`. -/
theorem staggered4DiffPlusY_def (Nx Ny : ℕ) (hy : ℝ) :
    staggered4DiffPlusY Nx Ny hy =
      (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ staggered4DiffPlus Ny hy := rfl

/-- Entrywise formula for `PaperLib.Matrix.staggered4DiffPlusY`. -/
@[simp, grind =]
theorem staggered4DiffPlusY_apply (Nx Ny : ℕ) (hy : ℝ) (p q : ZMod Nx × ZMod Ny) :
    staggered4DiffPlusY Nx Ny hy p q =
      if p.1 = q.1 then staggered4DiffPlus Ny hy p.2 q.2 else 0 := by
  rw [staggered4DiffPlusY_def, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

/-- Backward 2D periodic staggered fourth-order difference matrix in the first (`x`) coordinate on
`ZMod Nx × ZMod Ny`: `staggered4DiffMinus Nx hx ⊗ₖ 1`. -/
@[expose] noncomputable def staggered4DiffMinusX (Nx Ny : ℕ) (hx : ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  staggered4DiffMinus Nx hx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)

/-- Definitional expansion of `PaperLib.Matrix.staggered4DiffMinusX`. -/
theorem staggered4DiffMinusX_def (Nx Ny : ℕ) (hx : ℝ) :
    staggered4DiffMinusX Nx Ny hx =
      staggered4DiffMinus Nx hx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ) := rfl

/-- Entrywise formula for `PaperLib.Matrix.staggered4DiffMinusX`. -/
@[simp, grind =]
theorem staggered4DiffMinusX_apply (Nx Ny : ℕ) (hx : ℝ) (p q : ZMod Nx × ZMod Ny) :
    staggered4DiffMinusX Nx Ny hx p q =
      if p.2 = q.2 then staggered4DiffMinus Nx hx p.1 q.1 else 0 := by
  rw [staggered4DiffMinusX_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Backward 2D periodic staggered fourth-order difference matrix in the second (`y`) coordinate on
`ZMod Nx × ZMod Ny`: `1 ⊗ₖ staggered4DiffMinus Ny hy`. -/
@[expose] noncomputable def staggered4DiffMinusY (Nx Ny : ℕ) (hy : ℝ) :
    Matrix (ZMod Nx × ZMod Ny) (ZMod Nx × ZMod Ny) ℝ :=
  (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ staggered4DiffMinus Ny hy

/-- Definitional expansion of `PaperLib.Matrix.staggered4DiffMinusY`. -/
theorem staggered4DiffMinusY_def (Nx Ny : ℕ) (hy : ℝ) :
    staggered4DiffMinusY Nx Ny hy =
      (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ staggered4DiffMinus Ny hy := rfl

/-- Entrywise formula for `PaperLib.Matrix.staggered4DiffMinusY`. -/
@[simp, grind =]
theorem staggered4DiffMinusY_apply (Nx Ny : ℕ) (hy : ℝ) (p q : ZMod Nx × ZMod Ny) :
    staggered4DiffMinusY Nx Ny hy p q =
      if p.1 = q.1 then staggered4DiffMinus Ny hy p.2 q.2 else 0 := by
  rw [staggered4DiffMinusY_def, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

/-- Negative-transpose relation `staggered4DiffMinusX Nx Ny hx = -(staggered4DiffPlusX Nx Ny hx)ᵀ`,
uniformly for all `Nx, Ny : ℕ` and `hx : ℝ`. -/
theorem staggered4DiffMinusX_eq_neg_transpose (Nx Ny : ℕ) (hx : ℝ) :
    staggered4DiffMinusX Nx Ny hx = -(staggered4DiffPlusX Nx Ny hx)ᵀ := by
  ext p q
  rw [staggered4DiffMinusX_apply, Matrix.neg_apply, Matrix.transpose_apply,
    staggered4DiffPlusX_apply, staggered4DiffMinus_eq_neg_transpose, Matrix.neg_apply,
    Matrix.transpose_apply]
  by_cases h2 : p.2 = q.2
  · simp [h2]
  · have h2' : q.2 ≠ p.2 := Ne.symm h2
    simp [h2, h2']

/-- Negative-transpose relation `staggered4DiffMinusY Nx Ny hy = -(staggered4DiffPlusY Nx Ny hy)ᵀ`,
uniformly for all `Nx, Ny : ℕ` and `hy : ℝ`. -/
theorem staggered4DiffMinusY_eq_neg_transpose (Nx Ny : ℕ) (hy : ℝ) :
    staggered4DiffMinusY Nx Ny hy = -(staggered4DiffPlusY Nx Ny hy)ᵀ := by
  ext p q
  rw [staggered4DiffMinusY_apply, Matrix.neg_apply, Matrix.transpose_apply,
    staggered4DiffPlusY_apply, staggered4DiffMinus_eq_neg_transpose, Matrix.neg_apply,
    Matrix.transpose_apply]
  by_cases h1 : p.1 = q.1
  · simp [h1]
  · have h1' : q.1 ≠ p.1 := Ne.symm h1
    simp [h1, h1']

/-- Matrix-vector action of `PaperLib.Matrix.staggered4DiffPlusX`: fourth-order forward staggered
difference along the first (`x`) coordinate. -/
theorem staggered4DiffPlusX_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (staggered4DiffPlusX Nx Ny hx *ᵥ u) (i, j) =
      hx⁻¹ * ((1 / 24 : ℝ) * u (i - 1, j) - (9 / 8 : ℝ) * u (i, j) +
        (9 / 8 : ℝ) * u (i + 1, j) - (1 / 24 : ℝ) * u (i + 2, j)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, staggered4DiffPlusX_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa only [mulVec, dotProduct] using staggered4DiffPlus_mulVec Nx hx (fun r ↦ u (r, j)) i

/-- Matrix-vector action of `PaperLib.Matrix.staggered4DiffPlusY`: fourth-order forward staggered
difference along the second (`y`) coordinate. -/
theorem staggered4DiffPlusY_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (staggered4DiffPlusY Nx Ny hy *ᵥ u) (i, j) =
      hy⁻¹ * ((1 / 24 : ℝ) * u (i, j - 1) - (9 / 8 : ℝ) * u (i, j) +
        (9 / 8 : ℝ) * u (i, j + 1) - (1 / 24 : ℝ) * u (i, j + 2)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, staggered4DiffPlusY_apply, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa only [mulVec, dotProduct] using staggered4DiffPlus_mulVec Ny hy (fun s ↦ u (i, s)) j

/-- Matrix-vector action of `PaperLib.Matrix.staggered4DiffMinusX`: fourth-order backward staggered
difference along the first (`x`) coordinate. -/
theorem staggered4DiffMinusX_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (staggered4DiffMinusX Nx Ny hx *ᵥ u) (i, j) =
      hx⁻¹ * ((1 / 24 : ℝ) * u (i - 2, j) - (9 / 8 : ℝ) * u (i - 1, j) +
        (9 / 8 : ℝ) * u (i, j) - (1 / 24 : ℝ) * u (i + 1, j)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, staggered4DiffMinusX_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa only [mulVec, dotProduct] using staggered4DiffMinus_mulVec Nx hx (fun r ↦ u (r, j)) i

/-- Matrix-vector action of `PaperLib.Matrix.staggered4DiffMinusY`: fourth-order backward staggered
difference along the second (`y`) coordinate. -/
theorem staggered4DiffMinusY_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    (staggered4DiffMinusY Nx Ny hy *ᵥ u) (i, j) =
      hy⁻¹ * ((1 / 24 : ℝ) * u (i, j - 2) - (9 / 8 : ℝ) * u (i, j - 1) +
        (9 / 8 : ℝ) * u (i, j) - (1 / 24 : ℝ) * u (i, j + 1)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, staggered4DiffMinusY_apply, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simpa only [mulVec, dotProduct] using staggered4DiffMinus_mulVec Ny hy (fun s ↦ u (i, s)) j

/-- Constant fields on `ZMod Nx × ZMod Ny` lie in the kernel of `staggered4DiffPlusX`. -/
@[simp]
theorem staggered4DiffPlusX_mulVec_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx c : ℝ) :
    staggered4DiffPlusX Nx Ny hx *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩
  rw [staggered4DiffPlusX_mulVec, Pi.zero_apply]
  ring

/-- Constant fields on `ZMod Nx × ZMod Ny` lie in the kernel of `staggered4DiffPlusY`. -/
@[simp]
theorem staggered4DiffPlusY_mulVec_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy c : ℝ) :
    staggered4DiffPlusY Nx Ny hy *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩
  rw [staggered4DiffPlusY_mulVec, Pi.zero_apply]
  ring

/-- Constant fields on `ZMod Nx × ZMod Ny` lie in the kernel of `staggered4DiffMinusX`. -/
@[simp]
theorem staggered4DiffMinusX_mulVec_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx c : ℝ) :
    staggered4DiffMinusX Nx Ny hx *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩
  rw [staggered4DiffMinusX_mulVec, Pi.zero_apply]
  ring

/-- Constant fields on `ZMod Nx × ZMod Ny` lie in the kernel of `staggered4DiffMinusY`. -/
@[simp]
theorem staggered4DiffMinusY_mulVec_const (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy c : ℝ) :
    staggered4DiffMinusY Nx Ny hy *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩
  rw [staggered4DiffMinusY_mulVec, Pi.zero_apply]
  ring

/-- Commutativity of 2D forward staggered operators in `x` and `y`. -/
theorem staggered4DiffPlusX_mul_staggered4DiffPlusY_comm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) :
    staggered4DiffPlusX Nx Ny hx * staggered4DiffPlusY Nx Ny hy =
      staggered4DiffPlusY Nx Ny hy * staggered4DiffPlusX Nx Ny hx := by
  rw [staggered4DiffPlusX_def, staggered4DiffPlusY_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of 2D backward staggered operators in `x` and `y`. -/
theorem staggered4DiffMinusX_mul_staggered4DiffMinusY_comm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) :
    staggered4DiffMinusX Nx Ny hx * staggered4DiffMinusY Nx Ny hy =
      staggered4DiffMinusY Nx Ny hy * staggered4DiffMinusX Nx Ny hx := by
  rw [staggered4DiffMinusX_def, staggered4DiffMinusY_def, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of `staggered4DiffPlusX` and `staggered4DiffMinusY`. -/
theorem staggered4DiffPlusX_mul_staggered4DiffMinusY_comm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) :
    staggered4DiffPlusX Nx Ny hx * staggered4DiffMinusY Nx Ny hy =
      staggered4DiffMinusY Nx Ny hy * staggered4DiffPlusX Nx Ny hx := by
  rw [staggered4DiffPlusX_def, staggered4DiffMinusY_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of `staggered4DiffMinusX` and `staggered4DiffPlusY`. -/
theorem staggered4DiffMinusX_mul_staggered4DiffPlusY_comm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) :
    staggered4DiffMinusX Nx Ny hx * staggered4DiffPlusY Nx Ny hy =
      staggered4DiffPlusY Nx Ny hy * staggered4DiffMinusX Nx Ny hx := by
  rw [staggered4DiffMinusX_def, staggered4DiffPlusY_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of `staggered4DiffPlusX` and `staggered4DiffMinusX`. -/
theorem staggered4DiffPlusX_mul_staggered4DiffMinusX_comm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx₁ hx₂ : ℝ) :
    staggered4DiffPlusX Nx Ny hx₁ * staggered4DiffMinusX Nx Ny hx₂ =
      staggered4DiffMinusX Nx Ny hx₂ * staggered4DiffPlusX Nx Ny hx₁ := by
  rw [staggered4DiffPlusX_def, staggered4DiffMinusX_def, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, staggered4DiffPlus_mul_staggered4DiffMinus_comm]

/-- Commutativity of `staggered4DiffPlusY` and `staggered4DiffMinusY`. -/
theorem staggered4DiffPlusY_mul_staggered4DiffMinusY_comm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hy₁ hy₂ : ℝ) :
    staggered4DiffPlusY Nx Ny hy₁ * staggered4DiffMinusY Nx Ny hy₂ =
      staggered4DiffMinusY Nx Ny hy₂ * staggered4DiffPlusY Nx Ny hy₁ := by
  rw [staggered4DiffPlusY_def, staggered4DiffMinusY_def, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, staggered4DiffPlus_mul_staggered4DiffMinus_comm]

/-- Sharp $\ell^2$ norm bound for `PaperLib.Matrix.staggered4DiffPlusX`. -/
theorem sum_sq_staggered4DiffPlusX_mulVec_le (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) :
    ∑ p : ZMod Nx × ZMod Ny, (staggered4DiffPlusX Nx Ny hx *ᵥ u) p ^ 2 ≤
      (7 / 3 * |hx⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2 := by
  have hcongr : ∀ p : ZMod Nx × ZMod Ny,
      (staggered4DiffPlusX Nx Ny hx *ᵥ u) p ^ 2 =
        (hx⁻¹ * ((1 / 24 : ℝ) * u (p.1 - 1, p.2) - (9 / 8 : ℝ) * u p +
          (9 / 8 : ℝ) * u (p.1 + 1, p.2) - (1 / 24 : ℝ) * u (p.1 + 2, p.2))) ^ 2 := by
    rintro ⟨i, j⟩
    rw [staggered4DiffPlusX_mulVec]
  simp_rw [hcongr]
  exact sum_sq_four_shift_le
    (Equiv.prodCongr (Equiv.subRight 1) (Equiv.refl _))
    (Equiv.refl _)
    (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))
    (Equiv.prodCongr (Equiv.addRight 2) (Equiv.refl _))
    hx⁻¹ u

/-- Sharp $\ell^2$ norm bound for `PaperLib.Matrix.staggered4DiffPlusY`. -/
theorem sum_sq_staggered4DiffPlusY_mulVec_le (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) :
    ∑ p : ZMod Nx × ZMod Ny, (staggered4DiffPlusY Nx Ny hy *ᵥ u) p ^ 2 ≤
      (7 / 3 * |hy⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2 := by
  have hcongr : ∀ p : ZMod Nx × ZMod Ny,
      (staggered4DiffPlusY Nx Ny hy *ᵥ u) p ^ 2 =
        (hy⁻¹ * ((1 / 24 : ℝ) * u (p.1, p.2 - 1) - (9 / 8 : ℝ) * u p +
          (9 / 8 : ℝ) * u (p.1, p.2 + 1) - (1 / 24 : ℝ) * u (p.1, p.2 + 2))) ^ 2 := by
    rintro ⟨i, j⟩
    rw [staggered4DiffPlusY_mulVec]
  simp_rw [hcongr]
  exact sum_sq_four_shift_le
    (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight 1))
    (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 2))
    hy⁻¹ u

/-- Sharp $\ell^2$ norm bound for `PaperLib.Matrix.staggered4DiffMinusX`. -/
theorem sum_sq_staggered4DiffMinusX_mulVec_le (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) :
    ∑ p : ZMod Nx × ZMod Ny, (staggered4DiffMinusX Nx Ny hx *ᵥ u) p ^ 2 ≤
      (7 / 3 * |hx⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2 := by
  have hcongr : ∀ p : ZMod Nx × ZMod Ny,
      (staggered4DiffMinusX Nx Ny hx *ᵥ u) p ^ 2 =
        (hx⁻¹ * ((1 / 24 : ℝ) * u (p.1 - 2, p.2) - (9 / 8 : ℝ) * u (p.1 - 1, p.2) +
          (9 / 8 : ℝ) * u p - (1 / 24 : ℝ) * u (p.1 + 1, p.2))) ^ 2 := by
    rintro ⟨i, j⟩
    rw [staggered4DiffMinusX_mulVec]
  simp_rw [hcongr]
  exact sum_sq_four_shift_le
    (Equiv.prodCongr (Equiv.subRight 2) (Equiv.refl _))
    (Equiv.prodCongr (Equiv.subRight 1) (Equiv.refl _))
    (Equiv.refl _)
    (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))
    hx⁻¹ u

/-- Sharp $\ell^2$ norm bound for `PaperLib.Matrix.staggered4DiffMinusY`. -/
theorem sum_sq_staggered4DiffMinusY_mulVec_le (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hy : ℝ)
    (u : ZMod Nx × ZMod Ny → ℝ) :
    ∑ p : ZMod Nx × ZMod Ny, (staggered4DiffMinusY Nx Ny hy *ᵥ u) p ^ 2 ≤
      (7 / 3 * |hy⁻¹|) ^ 2 * ∑ p : ZMod Nx × ZMod Ny, u p ^ 2 := by
  have hcongr : ∀ p : ZMod Nx × ZMod Ny,
      (staggered4DiffMinusY Nx Ny hy *ᵥ u) p ^ 2 =
        (hy⁻¹ * ((1 / 24 : ℝ) * u (p.1, p.2 - 2) - (9 / 8 : ℝ) * u (p.1, p.2 - 1) +
          (9 / 8 : ℝ) * u p - (1 / 24 : ℝ) * u (p.1, p.2 + 1))) ^ 2 := by
    rintro ⟨i, j⟩
    rw [staggered4DiffMinusY_mulVec]
  simp_rw [hcongr]
  exact sum_sq_four_shift_le
    (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight 2))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight 1))
    (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))
    hy⁻¹ u

end Periodic2D

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem staggered4DiffPlus_four_alternating_witness :
    let u : ZMod 4 → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
    (staggered4DiffPlus 4 1 *ᵥ u) 0 = -(7 / 3 : ℝ) ∧
      ∑ i : ZMod 4, (staggered4DiffPlus 4 1 *ᵥ u) i ^ 2 =
        (7 / 3 * |(1 : ℝ)⁻¹|) ^ 2 * ∑ i : ZMod 4, u i ^ 2 := by
  intro u
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = -1 := by simp [u, hv1]
  have hu2 : u 2 = 1 := by simp [u, hv2]
  have hu3 : u 3 = -1 := by simp only [u, hv3]; norm_num
  have hz0a : (0 : ZMod 4) - 1 = 3 := by decide
  have hz0b : (0 : ZMod 4) + 1 = 1 := by decide
  have hz0c : (0 : ZMod 4) + 2 = 2 := by decide
  have hz1a : (1 : ZMod 4) - 1 = 0 := by decide
  have hz1b : (1 : ZMod 4) + 1 = 2 := by decide
  have hz1c : (1 : ZMod 4) + 2 = 3 := by decide
  have hz2a : (2 : ZMod 4) - 1 = 1 := by decide
  have hz2b : (2 : ZMod 4) + 1 = 3 := by decide
  have hz2c : (2 : ZMod 4) + 2 = 0 := by decide
  have hz3a : (3 : ZMod 4) - 1 = 2 := by decide
  have hz3b : (3 : ZMod 4) + 1 = 0 := by decide
  have hz3c : (3 : ZMod 4) + 2 = 1 := by decide
  have hw0 : (staggered4DiffPlus 4 1 *ᵥ u) 0 = -(7 / 3 : ℝ) := by
    rw [staggered4DiffPlus_mulVec, hz0a, hz0b, hz0c, hu0, hu1, hu2, hu3]
    norm_num
  have hw1 : (staggered4DiffPlus 4 1 *ᵥ u) 1 = (7 / 3 : ℝ) := by
    rw [staggered4DiffPlus_mulVec, hz1a, hz1b, hz1c, hu0, hu1, hu2, hu3]
    norm_num
  have hw2 : (staggered4DiffPlus 4 1 *ᵥ u) 2 = -(7 / 3 : ℝ) := by
    rw [staggered4DiffPlus_mulVec, hz2a, hz2b, hz2c, hu0, hu1, hu2, hu3]
    norm_num
  have hw3 : (staggered4DiffPlus 4 1 *ᵥ u) 3 = (7 / 3 : ℝ) := by
    rw [staggered4DiffPlus_mulVec, hz3a, hz3b, hz3c, hu0, hu1, hu2, hu3]
    norm_num
  refine ⟨hw0, ?_⟩
  have hsum_lhs :
      ∑ i : ZMod 4, (staggered4DiffPlus 4 1 *ᵥ u) i ^ 2 =
        (staggered4DiffPlus 4 1 *ᵥ u) 0 ^ 2 + (staggered4DiffPlus 4 1 *ᵥ u) 1 ^ 2 +
          (staggered4DiffPlus 4 1 *ᵥ u) 2 ^ 2 + (staggered4DiffPlus 4 1 *ᵥ u) 3 ^ 2 := by
    change ∑ i : Fin 4, (staggered4DiffPlus 4 1 *ᵥ u) i ^ 2 = _
    rw [Fin.sum_univ_four]
    rfl
  have hsum_rhs : ∑ i : ZMod 4, u i ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    change ∑ i : Fin 4, u i ^ 2 = _
    rw [Fin.sum_univ_four]
    rfl
  rw [hsum_lhs, hsum_rhs, hw0, hw1, hw2, hw3, hu0, hu1, hu2, hu3]
  norm_num

private theorem staggered4DiffMinusX_four_sign_witness :
    staggered4DiffMinusX 4 4 1 = -(staggered4DiffPlusX 4 4 1)ᵀ ∧
      staggered4DiffMinusX 4 4 1 ≠ (staggered4DiffPlusX 4 4 1)ᵀ := by
  refine ⟨staggered4DiffMinusX_eq_neg_transpose 4 4 1, fun heq ↦ ?_⟩
  have h00 := congrArg (fun M ↦ M (0, 0) (0, 0)) heq
  simp only [staggered4DiffMinusX_apply, staggered4DiffPlusX_apply, Matrix.transpose_apply,
    ite_true] at h00
  have hL : staggered4DiffMinus 4 1 0 0 = 9 / 8 := by
    rw [staggered4DiffMinus_apply]
    have h2 : (0 : ZMod 4) - 2 = 2 := by decide
    have h1m : (0 : ZMod 4) - 1 = 3 := by decide
    have h1p : (0 : ZMod 4) + 1 = 1 := by decide
    rw [h2, h1m, h1p]
    have hd1 : (0 : ZMod 4) ≠ 2 := by decide
    have hd2 : (0 : ZMod 4) ≠ 3 := by decide
    have hd3 : (0 : ZMod 4) ≠ 1 := by decide
    simp [hd1, hd2, hd3]
  have hR : staggered4DiffPlus 4 1 0 0 = -(9 / 8) := by
    rw [staggered4DiffPlus_apply]
    have h1m : (0 : ZMod 4) - 1 = 3 := by decide
    have h1p : (0 : ZMod 4) + 1 = 1 := by decide
    have h2p : (0 : ZMod 4) + 2 = 2 := by decide
    rw [h1m, h1p, h2p]
    have hd1 : (0 : ZMod 4) ≠ 3 := by decide
    have hd2 : (0 : ZMod 4) ≠ 1 := by decide
    have hd3 : (0 : ZMod 4) ≠ 2 := by decide
    simp [hd1, hd2, hd3]
  rw [hL, hR] at h00
  norm_num at h00

end Witnesses

end PaperLib.Matrix
