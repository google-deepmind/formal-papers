/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ZTransform.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Two-Dimensional Separable Bilateral Z-Transforms and Bicircle Stability

This module develops the two-dimensional separable bilateral Z-transform
`Complex.zTransform2D X z₁ z₂ = ∑' p : ℤ × ℤ, X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2)` for
`X : ℤ → ℤ → ℂ` at `(z₁, z₂) : ℂ × ℂ`:

1. **Definition, summability, and linearity**: `Complex.zTransform2D`,
   `Complex.zTransform2DSummable`, linearity, unit impulses, and finite-support sums.
2. **Fubini iterated sums and separability**: row/column slice summability, Fubini iterated-sum
   reductions in both orders, and `Complex.zTransform2D_outerSeq2D`.
3. **2D bilateral shifting and reflected finite-support transform**: shift invariance and shift
   laws on `z₁ ≠ 0, z₂ ≠ 0`, plus positive-exponent evaluation of reflected finite-support maps.
4. **2D finite-stencil operators and rational transfer theorems**: `Complex.stencilApply2D`,
   `Complex.stencilSymbol2D`, `Complex.outerStencil2D`, convolution, and rational transfer laws.
5. **2D causal geometric modes and unit-bicircle stability**: `Complex.causalGeom2D`, exact product
   ROC `‖a‖ < ‖z₁‖ ∧ ‖b‖ < ‖z₂‖` on `(ℂ \ {0}) × (ℂ \ {0})`, cofinite/diagonal decay for
   `‖a‖ < 1 ∧ ‖b‖ < 1`, boundary oscillation and non-summability at `a = -1`, and witnesses.

## Main declarations

* `Complex.zTransform2D`, `Complex.zTransform2DSummable`, `Complex.zTransform2D_zero`,
  `Complex.zTransform2D_neg`, `Complex.zTransform2D_add`, `Complex.zTransform2D_sub`,
  `Complex.zTransform2D_const_mul`, `Complex.zTransform2D_single`,
  `Complex.zTransform2DSummable_of_finite_support`.
* `Complex.zTransform2DSummable.row`, `Complex.zTransform2DSummable.col`,
  `Complex.zTransform2D_eq_tsum_tsum`, `Complex.zTransform2D_eq_tsum_tsum_swap`,
  `Complex.zTransform2D_eq_zTransform1D`, `Complex.outerSeq2D`,
  `Complex.zTransform2DSummable_outerSeq2D`, `Complex.zTransform2D_outerSeq2D`.
* `Complex.zTransform2DSummable_shift_iff`, `Complex.zTransform2D_shift_add`,
  `Complex.zTransform2D_shift_sub`, `Complex.zTransform2D_reflect_eq_sum_of_finite_support`.
* `Complex.stencilApply2D`, `Complex.stencilSymbol2D`, `Complex.outerStencil2D`,
  `Complex.zTransform2DSummable_stencilApply2D`, `Complex.zTransform2D_stencilApply2D`,
  `Complex.stencilSymbol2D_outerStencil2D`, `Complex.zTransform2D_div_eq_of_stencilApply2D_eq`,
  `Complex.zTransform2D_div_eq_of_stencilApply2D_outerStencil2D_eq`.
* `Complex.causalGeom2D`, `Complex.zTransform2DSummable_causalGeom2D_iff`,
  `Complex.zTransform2D_causalGeom2D`, `Complex.tendsto_causalGeom2D_cofinite_nhds_zero`,
  `Complex.tendsto_causalGeom2D_diag_atTop_nhds_zero`,
  `Complex.not_tendsto_causalGeom2D_neg_one_slice`,
  `Complex.not_zTransform2DSummable_causalGeom2D_neg_one`, `Complex.causalGeom2D_half_witness`,
  `Complex.causalGeom2D_neg_one_half_witness`, `Complex.causalGeom2D_neg_one_neg_one_witness`.

## References

* Sethupathy Subramanian, Udaya Kumar, *Stable Galerkin Finite Element Scheme for the Simulation
  of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields*, arXiv:1608.01185
  (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Complex

/-! ### Bilateral 2D Z-transform, summability, and linearity -/

section Basic2D

/-- The bilateral 2D Z-transform of `X : ℤ → ℤ → ℂ` at `(z₁, z₂)`. -/
noncomputable def zTransform2D (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2)

/-- Definitional unfolding of `zTransform2D`. -/
theorem zTransform2D_def (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) :
    zTransform2D X z₁ z₂ = ∑' p : ℤ × ℤ, X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2) := rfl

/-- Extensionality of `zTransform2D` under pointwise sequence equality. -/
theorem zTransform2D_congr {X Y : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ} (h : ∀ m n : ℤ, X m n = Y m n) :
    zTransform2D X z₁ z₂ = zTransform2D Y z₁ z₂ := tsum_congr fun p ↦ by rw [h p.1 p.2]

/-- Summability predicate for the bilateral 2D Z-transform of `X : ℤ → ℤ → ℂ` at `(z₁, z₂)`. -/
def zTransform2DSummable (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) : Prop :=
  Summable (fun p : ℤ × ℤ ↦ X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2))

/-- Definitional equality for `zTransform2DSummable`. -/
theorem zTransform2DSummable_def (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) :
    zTransform2DSummable X z₁ z₂ =
      Summable (fun p : ℤ × ℤ ↦ X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2)) := rfl

/-- Unfolding equivalence for `zTransform2DSummable`. -/
@[simp]
theorem zTransform2DSummable_iff (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) :
    zTransform2DSummable X z₁ z₂ ↔
      Summable (fun p : ℤ × ℤ ↦ X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2)) := Iff.rfl

/-- `zTransform2DSummable` respects pointwise equality of sequences. -/
theorem zTransform2DSummable_congr {X Y : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ} (h : ∀ m n : ℤ, X m n = Y m n) :
    zTransform2DSummable X z₁ z₂ ↔ zTransform2DSummable Y z₁ z₂ :=
  summable_congr fun p ↦ by rw [h p.1 p.2]

/-- The zero bivariate sequence is 2D Z-transform summable at every `(z₁, z₂)`. -/
theorem zTransform2DSummable_zero (z₁ z₂ : ℂ) : zTransform2DSummable 0 z₁ z₂ := by simp

/-- Negation preserves 2D Z-transform summability. -/
theorem zTransform2DSummable.neg {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) : zTransform2DSummable (-X) z₁ z₂ := by
  rw [zTransform2DSummable_iff] at hX ⊢; simpa only [Pi.neg_apply, neg_mul] using hX.neg

/-- Negation preserves 2D Z-transform summability in both directions. -/
theorem zTransform2DSummable_neg_iff (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) :
    zTransform2DSummable (-X) z₁ z₂ ↔ zTransform2DSummable X z₁ z₂ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Addition of 2D Z-transform summable sequences is 2D Z-transform summable. -/
theorem zTransform2DSummable.add {X Y : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (hY : zTransform2DSummable Y z₁ z₂) :
    zTransform2DSummable (X + Y) z₁ z₂ := by
  rw [zTransform2DSummable_iff] at hX hY ⊢; simpa only [Pi.add_apply, add_mul] using hX.add hY

/-- Subtraction of 2D Z-transform summable sequences is 2D Z-transform summable. -/
theorem zTransform2DSummable.sub {X Y : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (hY : zTransform2DSummable Y z₁ z₂) :
    zTransform2DSummable (X - Y) z₁ z₂ := by
  rw [zTransform2DSummable_iff] at hX hY ⊢; simpa only [Pi.sub_apply, sub_mul] using hX.sub hY

/-- Left scalar multiplication preserves 2D Z-transform summability. -/
theorem zTransform2DSummable.const_mul {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (c : ℂ) :
    zTransform2DSummable (fun m n ↦ c * X m n) z₁ z₂ := by
  rw [zTransform2DSummable_iff] at hX ⊢; simpa only [mul_assoc] using hX.mul_left c

/-- Pointwise scalar multiplication preserves 2D Z-transform summability. -/
theorem zTransform2DSummable.smul {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (c : ℂ) : zTransform2DSummable (c • X) z₁ z₂ :=
  hX.const_mul c

/-- Finite sums of 2D Z-transform summable sequences are 2D Z-transform summable. -/
theorem zTransform2DSummable_finset_sum {ι : Type*} {s : Finset ι} {X : ι → ℤ → ℤ → ℂ}
    {z₁ z₂ : ℂ} (hX : ∀ i ∈ s, zTransform2DSummable (X i) z₁ z₂) :
    zTransform2DSummable (fun m n ↦ ∑ i ∈ s, X i m n) z₁ z₂ := by
  rw [zTransform2DSummable_iff]; simp_rw [Finset.sum_mul]
  exact summable_sum fun i hi ↦ (zTransform2DSummable_iff (X i) z₁ z₂).1 (hX i hi)

/-- Every finitely supported bivariate sequence is 2D Z-transform summable everywhere. -/
theorem zTransform2DSummable_of_finite_support {X : ℤ → ℤ → ℂ}
    (hX : (Function.support (Function.uncurry X)).Finite) (z₁ z₂ : ℂ) :
    zTransform2DSummable X z₁ z₂ := by
  rw [zTransform2DSummable_iff]
  refine summable_of_hasFiniteSupport (hX.subset fun p hp ↦ ?_)
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp ⊢; exact hp.1.1

/-- Every 2D unit impulse is 2D Z-transform summable at every `(z₁, z₂)`. -/
theorem zTransform2DSummable_single (m₀ n₀ : ℤ) (a z₁ z₂ : ℂ) :
    zTransform2DSummable (fun m n ↦ (Pi.single (m₀, n₀) a : ℤ × ℤ → ℂ) (m, n)) z₁ z₂ :=
  zTransform2DSummable_of_finite_support ((Set.finite_singleton (m₀, n₀)).subset
    Pi.support_single_subset) z₁ z₂

/-- The 2D Z-transform of the zero sequence vanishes identically. -/
@[simp]
theorem zTransform2D_zero (z₁ z₂ : ℂ) : zTransform2D 0 z₁ z₂ = 0 := by simp [zTransform2D_def]

/-- The 2D Z-transform commutes with negation unconditionally. -/
@[simp]
theorem zTransform2D_neg (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) :
    zTransform2D (-X) z₁ z₂ = -zTransform2D X z₁ z₂ := by simp [zTransform2D_def, tsum_neg]

/-- Additivity of `zTransform2D` on 2D Z-transform summable sequences. -/
theorem zTransform2D_add {X Y : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (hY : zTransform2DSummable Y z₁ z₂) :
    zTransform2D (X + Y) z₁ z₂ = zTransform2D X z₁ z₂ + zTransform2D Y z₁ z₂ := by
  simp only [zTransform2D_def, Pi.add_apply, add_mul]; exact hX.tsum_add hY

/-- Subtractivity of `zTransform2D` on 2D Z-transform summable sequences. -/
theorem zTransform2D_sub {X Y : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (hY : zTransform2DSummable Y z₁ z₂) :
    zTransform2D (X - Y) z₁ z₂ = zTransform2D X z₁ z₂ - zTransform2D Y z₁ z₂ := by
  simp only [zTransform2D_def, Pi.sub_apply, sub_mul]; exact hX.tsum_sub hY

/-- The 2D Z-transform commutes with left scalar multiplication unconditionally. -/
@[simp]
theorem zTransform2D_const_mul (c : ℂ) (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) :
    zTransform2D (fun m n ↦ c * X m n) z₁ z₂ = c * zTransform2D X z₁ z₂ := by
  simp_rw [zTransform2D_def, mul_assoc]; exact tsum_mul_left

/-- The 2D Z-transform commutes with pointwise scalar multiplication unconditionally. -/
@[simp]
theorem zTransform2D_smul (c : ℂ) (X : ℤ → ℤ → ℂ) (z₁ z₂ : ℂ) :
    zTransform2D (c • X) z₁ z₂ = c * zTransform2D X z₁ z₂ := zTransform2D_const_mul c X z₁ z₂

/-- Linearity of `zTransform2D` over finite sums of 2D Z-transform summable sequences. -/
theorem zTransform2D_finset_sum {ι : Type*} {s : Finset ι} {X : ι → ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : ∀ i ∈ s, zTransform2DSummable (X i) z₁ z₂) :
    zTransform2D (fun m n ↦ ∑ i ∈ s, X i m n) z₁ z₂ = ∑ i ∈ s, zTransform2D (X i) z₁ z₂ := by
  simp only [zTransform2D_def]; simp_rw [Finset.sum_mul]
  exact Summable.tsum_finsetSum fun i hi ↦ (zTransform2DSummable_iff (X i) z₁ z₂).1 (hX i hi)

/-- The 2D Z-transform of a single impulse at `(m₀, n₀)` equals `a * z₁ ^ (-m₀) * z₂ ^ (-n₀)`. -/
@[simp]
theorem zTransform2D_single (m₀ n₀ : ℤ) (a z₁ z₂ : ℂ) :
    zTransform2D (fun m n ↦ (Pi.single (m₀, n₀) a : ℤ × ℤ → ℂ) (m, n)) z₁ z₂ =
      a * z₁ ^ (-m₀) * z₂ ^ (-n₀) := by
  rw [zTransform2D_def, tsum_eq_single (m₀, n₀) (fun p hp ↦ by simp [Pi.single_eq_of_ne hp])]
  simp

/-- The 2D Z-transform of nested `Pi.single` equals `a * z₁ ^ (-m₀) * z₂ ^ (-n₀)`. -/
@[simp]
theorem zTransform2D_pi_single (m₀ n₀ : ℤ) (a z₁ z₂ : ℂ) :
    zTransform2D (Pi.single m₀ (Pi.single n₀ a)) z₁ z₂ = a * z₁ ^ (-m₀) * z₂ ^ (-n₀) := by
  rw [← zTransform2D_single m₀ n₀ a z₁ z₂]
  refine zTransform2D_congr fun m n ↦ ?_
  by_cases hm : m = m₀ <;> by_cases hn : n = n₀ <;> simp [hm, hn]

/-- When `Function.support (Function.uncurry X) ⊆ s`, `zTransform2D X z₁ z₂` reduces to a finite
sum over `s`. -/
theorem zTransform2D_eq_sum_of_support_subset {X : ℤ → ℤ → ℂ} {s : Finset (ℤ × ℤ)}
    (hs : Function.support (Function.uncurry X) ⊆ s) (z₁ z₂ : ℂ) :
    zTransform2D X z₁ z₂ = ∑ p ∈ s, X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2) := by
  rw [zTransform2D_def]
  refine tsum_eq_sum fun p hp ↦ ?_
  have hXp : X p.1 p.2 = 0 := Function.notMem_support.mp fun hmem ↦ hp (hs hmem)
  simp [hXp]

/-- When `X` has finite support, `zTransform2D X z₁ z₂` equals the finite sum over
`hX.toFinset`. -/
theorem zTransform2D_eq_sum_of_finite_support {X : ℤ → ℤ → ℂ}
    (hX : (Function.support (Function.uncurry X)).Finite) (z₁ z₂ : ℂ) :
    zTransform2D X z₁ z₂ = ∑ p ∈ hX.toFinset, X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2) :=
  zTransform2D_eq_sum_of_support_subset (fun _ hn ↦ hX.mem_toFinset.2 hn) z₁ z₂

end Basic2D

/-! ### Fubini iterated sums and separable tensor-product factorization -/

section FubiniAndSeparable

/-- For `z₁ ≠ 0`, 2D Z-transform summability implies 1D Z-transform summability of every row
slice `n ↦ X m n` at `z₂`. -/
theorem zTransform2DSummable.row {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (hz₁ : z₁ ≠ 0) (m : ℤ) :
    zTransform1DSummable (fun n ↦ X m n) z₂ := by
  rw [zTransform2DSummable_iff] at hX; rw [zTransform1DSummable_iff]
  have hrow := hX.prod_factor m
  have hterm : (fun n : ℤ ↦ X m n * z₁ ^ (-m) * z₂ ^ (-n)) =
      fun n : ℤ ↦ (X m n * z₂ ^ (-n)) * z₁ ^ (-m) := by ext n; ring
  rw [hterm, summable_mul_right_iff (zpow_ne_zero (-m) hz₁)] at hrow; exact hrow

/-- Unconditionally, 2D Z-transform summability implies 1D Z-transform summability of the
`m = 0` row slice `n ↦ X 0 n` at `z₂`. -/
theorem zTransform2DSummable.row_zero {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) : zTransform1DSummable (fun n ↦ X 0 n) z₂ := by
  rw [zTransform2DSummable_iff] at hX; rw [zTransform1DSummable_iff]; simpa using hX.prod_factor 0

/-- For `z₂ ≠ 0`, 2D Z-transform summability implies 1D Z-transform summability of every column
slice `m ↦ X m n` at `z₁`. -/
theorem zTransform2DSummable.col {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) (hz₂ : z₂ ≠ 0) (n : ℤ) :
    zTransform1DSummable (fun m ↦ X m n) z₁ := by
  rw [zTransform2DSummable_iff] at hX; rw [zTransform1DSummable_iff]
  have hcol : Summable fun m : ℤ ↦ (X m n * z₁ ^ (-m)) * z₂ ^ (-n) := hX.prod_symm.prod_factor n
  exact (summable_mul_right_iff (zpow_ne_zero (-n) hz₂)).mp hcol

/-- Unconditionally, 2D Z-transform summability implies 1D Z-transform summability of the
`n = 0` column slice `m ↦ X m 0` at `z₁`. -/
theorem zTransform2DSummable.col_zero {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) : zTransform1DSummable (fun m ↦ X m 0) z₁ := by
  rw [zTransform2DSummable_iff] at hX; rw [zTransform1DSummable_iff]
  simpa using hX.prod_symm.prod_factor 0

/-- If `X` is 2D Z-transform summable at `(z₁, z₂)`, then `m ↦ zTransform1D (fun n ↦ X m n) z₂`
is 1D Z-transform summable at `z₁`. -/
theorem zTransform2DSummable.iterated_row {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) :
    zTransform1DSummable (fun m ↦ zTransform1D (fun n ↦ X m n) z₂) z₁ := by
  rw [zTransform2DSummable_iff] at hX; rw [zTransform1DSummable_iff]
  refine hX.prod.congr fun m ↦ ?_
  rw [zTransform1D_def, ← tsum_mul_right]; exact tsum_congr fun n ↦ by ring

/-- If `X` is 2D Z-transform summable at `(z₁, z₂)`, then `n ↦ zTransform1D (fun m ↦ X m n) z₁`
is 1D Z-transform summable at `z₂`. -/
theorem zTransform2DSummable.iterated_col {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) :
    zTransform1DSummable (fun n ↦ zTransform1D (fun m ↦ X m n) z₁) z₂ := by
  rw [zTransform2DSummable_iff] at hX; rw [zTransform1DSummable_iff]
  refine hX.prod_symm.prod.congr fun n ↦ ?_
  rw [zTransform1D_def, ← tsum_mul_right]; rfl

/-- **Fubini iterated-sum reduction (row-first order)**: for any 2D Z-transform summable sequence
`X`, `zTransform2D X z₁ z₂ = ∑' m : ℤ, zTransform1D (fun n ↦ X m n) z₂ * z₁ ^ (-m)`. -/
theorem zTransform2D_eq_tsum_tsum {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) :
    zTransform2D X z₁ z₂ = ∑' m : ℤ, zTransform1D (fun n ↦ X m n) z₂ * z₁ ^ (-m) := by
  rw [zTransform2D_def, hX.tsum_prod]
  refine tsum_congr fun m ↦ ?_
  rw [zTransform1D_def, ← tsum_mul_right]; exact tsum_congr fun n ↦ by ring

/-- **Fubini iterated-sum reduction (column-first order)**: for any 2D Z-transform summable
sequence `X`, `zTransform2D X z₁ z₂ = ∑' n : ℤ, zTransform1D (fun m ↦ X m n) z₁ * z₂ ^ (-n)`. -/
theorem zTransform2D_eq_tsum_tsum_swap {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) :
    zTransform2D X z₁ z₂ = ∑' n : ℤ, zTransform1D (fun m ↦ X m n) z₁ * z₂ ^ (-n) := by
  have hswap : Summable fun p : ℤ × ℤ ↦ X p.2 p.1 * z₁ ^ (-p.2) * z₂ ^ (-p.1) := hX.prod_symm
  rw [zTransform2D_def, ← (Equiv.prodComm ℤ ℤ).tsum_eq
    (fun p : ℤ × ℤ ↦ X p.1 p.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2))]
  change ∑' p : ℤ × ℤ, X p.2 p.1 * z₁ ^ (-p.2) * z₂ ^ (-p.1) = _
  rw [hswap.tsum_prod]
  refine tsum_congr fun n ↦ ?_
  rw [zTransform1D_def, ← tsum_mul_right]

/-- Nested 1D Z-transform evaluation (row-first order) of a 2D Z-transform summable sequence. -/
theorem zTransform2D_eq_zTransform1D {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) :
    zTransform2D X z₁ z₂ = zTransform1D (fun m ↦ zTransform1D (fun n ↦ X m n) z₂) z₁ := by
  rw [zTransform2D_eq_tsum_tsum hX, zTransform1D_def]

/-- Nested 1D Z-transform evaluation (column-first order) of a 2D Z-transform summable sequence. -/
theorem zTransform2D_eq_zTransform1D_swap {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hX : zTransform2DSummable X z₁ z₂) :
    zTransform2D X z₁ z₂ = zTransform1D (fun n ↦ zTransform1D (fun m ↦ X m n) z₁) z₂ := by
  rw [zTransform2D_eq_tsum_tsum_swap hX, zTransform1D_def]

/-- The separable tensor product of `X₁, X₂ : ℤ → ℂ`: `outerSeq2D X₁ X₂ m n = X₁ m * X₂ n`. -/
def outerSeq2D (X₁ X₂ : ℤ → ℂ) (m n : ℤ) : ℂ := X₁ m * X₂ n

/-- Definitional unfolding of `outerSeq2D`. -/
theorem outerSeq2D_def (X₁ X₂ : ℤ → ℂ) : outerSeq2D X₁ X₂ = fun m n ↦ X₁ m * X₂ n := rfl

/-- Pointwise evaluation of `outerSeq2D`. -/
@[simp, grind =]
theorem outerSeq2D_apply (X₁ X₂ : ℤ → ℂ) (m n : ℤ) : outerSeq2D X₁ X₂ m n = X₁ m * X₂ n := rfl

/-- The separable tensor product of two 1D Z-transform summable sequences is 2D Z-transform
summable at `(z₁, z₂)`. -/
theorem zTransform2DSummable_outerSeq2D {X₁ X₂ : ℤ → ℂ} {z₁ z₂ : ℂ}
    (h₁ : zTransform1DSummable X₁ z₁) (h₂ : zTransform1DSummable X₂ z₂) :
    zTransform2DSummable (outerSeq2D X₁ X₂) z₁ z₂ := by
  rw [zTransform1DSummable_iff] at h₁ h₂; rw [zTransform2DSummable_iff]
  refine (summable_mul_of_summable_norm h₁.norm h₂.norm).congr fun p ↦ ?_
  simp only [outerSeq2D_apply]; ring

/-- **Separable product factorization**: if `X₁` is 1D Z-transform summable at `z₁` and `X₂` is
1D Z-transform summable at `z₂`, then `zTransform2D (outerSeq2D X₁ X₂) z₁ z₂` equals
`zTransform1D X₁ z₁ * zTransform1D X₂ z₂`. -/
theorem zTransform2D_outerSeq2D {X₁ X₂ : ℤ → ℂ} {z₁ z₂ : ℂ}
    (h₁ : zTransform1DSummable X₁ z₁) (h₂ : zTransform1DSummable X₂ z₂) :
    zTransform2D (outerSeq2D X₁ X₂) z₁ z₂ = zTransform1D X₁ z₁ * zTransform1D X₂ z₂ := by
  rw [zTransform1DSummable_iff] at h₁ h₂
  rw [zTransform2D_def, zTransform1D_def, zTransform1D_def,
    tsum_mul_tsum_of_summable_norm h₁.norm h₂.norm]
  refine tsum_congr fun p ↦ ?_; simp only [outerSeq2D_apply]; ring

end FubiniAndSeparable

/-! ### 2D bilateral shifting and reflected finite-support transform -/

section Shift2D

private lemma shift2D_term_eq (X : ℤ → ℤ → ℂ) {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (j k : ℤ) :
    (fun p : ℤ × ℤ ↦ X (p.1 + j) (p.2 + k) * z₁ ^ (-p.1) * z₂ ^ (-p.2)) =
      fun p : ℤ × ℤ ↦
        (z₁ ^ j * z₂ ^ k) * (X (p.1 + j) (p.2 + k) * z₁ ^ (-(p.1 + j)) * z₂ ^ (-(p.2 + k))) := by
  ext p
  have hz1 : z₁ ^ (-p.1) = z₁ ^ j * z₁ ^ (-(p.1 + j)) := by rw [← zpow_add₀ hz₁]; congr 1; ring
  have hz2 : z₂ ^ (-p.2) = z₂ ^ k * z₂ ^ (-(p.2 + k)) := by rw [← zpow_add₀ hz₂]; congr 1; ring
  rw [hz1, hz2]; ring

/-- Shifting a bivariate sequence preserves 2D Z-transform summability for `z₁ ≠ 0` and
`z₂ ≠ 0`. -/
theorem zTransform2DSummable_shift_iff {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (j k : ℤ) :
    zTransform2DSummable (fun m n ↦ X (m + j) (n + k)) z₁ z₂ ↔ zTransform2DSummable X z₁ z₂ := by
  rw [zTransform2DSummable_iff, zTransform2DSummable_iff, shift2D_term_eq X hz₁ hz₂ j k,
    summable_mul_left_iff (mul_ne_zero (zpow_ne_zero j hz₁) (zpow_ne_zero k hz₂))]
  exact (Equiv.prodCongr (Equiv.addRight j) (Equiv.addRight k)).summable_iff
    (f := fun q : ℤ × ℤ ↦ X q.1 q.2 * z₁ ^ (-q.1) * z₂ ^ (-q.2))

/-- Subtracting integer index offsets preserves 2D Z-transform summability for `z₁ ≠ 0` and
`z₂ ≠ 0`. -/
theorem zTransform2DSummable_shift_sub_iff {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (j k : ℤ) :
    zTransform2DSummable (fun m n ↦ X (m - j) (n - k)) z₁ z₂ ↔ zTransform2DSummable X z₁ z₂ := by
  simpa only [sub_eq_add_neg] using zTransform2DSummable_shift_iff (X := X) hz₁ hz₂ (-j) (-k)

/-- Bilateral forward-shift property of `zTransform2D` for `z₁ ≠ 0` and `z₂ ≠ 0`. -/
theorem zTransform2D_shift_add (X : ℤ → ℤ → ℂ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (j k : ℤ) :
    zTransform2D (fun m n ↦ X (m + j) (n + k)) z₁ z₂ =
      z₁ ^ j * z₂ ^ k * zTransform2D X z₁ z₂ := by
  rw [zTransform2D_def, zTransform2D_def, shift2D_term_eq X hz₁ hz₂ j k, tsum_mul_left]
  congr 1
  exact (Equiv.prodCongr (Equiv.addRight j) (Equiv.addRight k)).tsum_eq
    (fun q : ℤ × ℤ ↦ X q.1 q.2 * z₁ ^ (-q.1) * z₂ ^ (-q.2))

/-- Bilateral backward-shift property of `zTransform2D` for `z₁ ≠ 0` and `z₂ ≠ 0`. -/
theorem zTransform2D_shift_sub (X : ℤ → ℤ → ℂ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (j k : ℤ) :
    zTransform2D (fun m n ↦ X (m - j) (n - k)) z₁ z₂ =
      z₁ ^ (-j) * z₂ ^ (-k) * zTransform2D X z₁ z₂ := by
  simpa only [sub_eq_add_neg] using zTransform2D_shift_add X hz₁ hz₂ (-j) (-k)

/-- The reflected sequence `(m, n) ↦ C (-m) (-n)` of any finitely supported bivariate sequence `C`
is 2D Z-transform summable everywhere. -/
theorem zTransform2DSummable_reflect_of_finite_support {C : ℤ → ℤ → ℂ}
    (hC : (Function.support (Function.uncurry C)).Finite) (z₁ z₂ : ℂ) :
    zTransform2DSummable (fun m n ↦ C (-m) (-n)) z₁ z₂ := by
  refine zTransform2DSummable_of_finite_support ?_ z₁ z₂
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (-p.1, -p.2)) := by
    intro p q h; ext <;> simp only [Prod.mk.injEq] at h <;> omega
  exact (hC.preimage hinj.injOn).subset fun _ hp ↦ hp

/-- When `Function.support (Function.uncurry C) ⊆ s`, `zTransform2D (fun m n ↦ C (-m) (-n))`
equals the positive-exponent bivariate sum over `s`. -/
theorem zTransform2D_reflect_eq_sum_of_support_subset {C : ℤ → ℤ → ℂ} {s : Finset (ℤ × ℤ)}
    (hs : Function.support (Function.uncurry C) ⊆ s) (z₁ z₂ : ℂ) :
    zTransform2D (fun m n ↦ C (-m) (-n)) z₁ z₂ = ∑ p ∈ s, C p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2 := by
  rw [zTransform2D_def]
  have hneg :
      (∑' p : ℤ × ℤ, C (-p.1) (-p.2) * z₁ ^ (-p.1) * z₂ ^ (-p.2)) =
        ∑' q : ℤ × ℤ, C q.1 q.2 * z₁ ^ q.1 * z₂ ^ q.2 := by
    have heq := (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)).tsum_eq
      (fun q : ℤ × ℤ ↦ C q.1 q.2 * z₁ ^ q.1 * z₂ ^ q.2)
    simpa [Equiv.prodCongr_apply, Equiv.neg_apply, neg_neg] using heq
  rw [hneg]
  refine tsum_eq_sum fun q hq ↦ ?_
  have hCq : C q.1 q.2 = 0 := Function.notMem_support.mp fun hmem ↦ hq (hs hmem)
  simp [hCq]

/-- For any finitely supported bivariate sequence `C`, `zTransform2D (fun m n ↦ C (-m) (-n)) z₁ z₂`
equals `∑ p ∈ hC.toFinset, C p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2`. -/
theorem zTransform2D_reflect_eq_sum_of_finite_support {C : ℤ → ℤ → ℂ}
    (hC : (Function.support (Function.uncurry C)).Finite) (z₁ z₂ : ℂ) :
    zTransform2D (fun m n ↦ C (-m) (-n)) z₁ z₂ =
      ∑ p ∈ hC.toFinset, C p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2 :=
  zTransform2D_reflect_eq_sum_of_support_subset (fun _ hn ↦ hC.mem_toFinset.2 hn) z₁ z₂

end Shift2D

/-! ### 2D finite-stencil difference operators and separable rational transfer functions -/

section Stencil2D

/-- Apply a finitely supported 2D stencil `c : (ℤ × ℤ) →₀ ℂ` to `X : ℤ → ℤ → ℂ`. -/
def stencilApply2D (c : (ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℂ) (m n : ℤ) : ℂ :=
  ∑ p ∈ c.support, c p * X (m + p.1) (n + p.2)

/-- Definitional equality for `stencilApply2D`. -/
theorem stencilApply2D_def (c : (ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℂ) :
    stencilApply2D c X = fun m n ↦ ∑ p ∈ c.support, c p * X (m + p.1) (n + p.2) := rfl

/-- Pointwise evaluation of `stencilApply2D` as a finite sum over `c.support`. -/
@[simp, grind =]
theorem stencilApply2D_apply (c : (ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℂ) (m n : ℤ) :
    stencilApply2D c X m n = ∑ p ∈ c.support, c p * X (m + p.1) (n + p.2) := rfl

/-- Applying any finite 2D stencil to the zero sequence yields the zero sequence. -/
theorem stencilApply2D_zero_seq (c : (ℤ × ℤ) →₀ ℂ) : stencilApply2D c 0 = 0 := by ext m n; simp

/-- Applying the zero 2D stencil to any sequence yields the zero sequence. -/
theorem stencilApply2D_zero_coeff (X : ℤ → ℤ → ℂ) : stencilApply2D 0 X = 0 := by ext m n; simp

/-- Finite 2D stencil application commutes with negation of the input sequence. -/
theorem stencilApply2D_neg_seq (c : (ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℂ) :
    stencilApply2D c (-X) = -stencilApply2D c X := by ext m n; simp [Finset.sum_neg_distrib]

/-- Finite 2D stencil application is additive in the input sequence. -/
theorem stencilApply2D_add_seq (c : (ℤ × ℤ) →₀ ℂ) (X Y : ℤ → ℤ → ℂ) :
    stencilApply2D c (X + Y) = stencilApply2D c X + stencilApply2D c Y := by
  ext m n; simp [mul_add, Finset.sum_add_distrib]

/-- Finite 2D stencil application is subtractive in the input sequence. -/
theorem stencilApply2D_sub_seq (c : (ℤ × ℤ) →₀ ℂ) (X Y : ℤ → ℤ → ℂ) :
    stencilApply2D c (X - Y) = stencilApply2D c X - stencilApply2D c Y := by
  ext m n; simp [mul_sub, Finset.sum_sub_distrib]

/-- Finite 2D stencil application commutes with left scalar multiplication of the sequence. -/
theorem stencilApply2D_const_mul_seq (c : (ℤ × ℤ) →₀ ℂ) (a : ℂ) (X : ℤ → ℤ → ℂ) (m n : ℤ) :
    stencilApply2D c (fun i j ↦ a * X i j) m n = a * stencilApply2D c X m n := by
  simp only [stencilApply2D_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Finite 2D stencil application commutes with pointwise scalar multiplication. -/
theorem stencilApply2D_smul_seq (c : (ℤ × ℤ) →₀ ℂ) (a : ℂ) (X : ℤ → ℤ → ℂ) :
    stencilApply2D c (a • X) = a • stencilApply2D c X := by
  ext m n; exact stencilApply2D_const_mul_seq c a X m n

/-- Finite 2D stencil application is additive in the stencil coefficients. -/
theorem stencilApply2D_add_coeff (c d : (ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℂ) :
    stencilApply2D (c + d) X = stencilApply2D c X + stencilApply2D d X := by
  ext m n; simp only [stencilApply2D_apply, Pi.add_apply]
  change (c + d).sum (fun p v ↦ v * X (m + p.1) (n + p.2)) =
      c.sum (fun p v ↦ v * X (m + p.1) (n + p.2)) +
        d.sum (fun p v ↦ v * X (m + p.1) (n + p.2))
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Applying a single-point 2D stencil evaluates the shifted sequence scaled by `a`. -/
theorem stencilApply2D_single (j k : ℤ) (a : ℂ) (X : ℤ → ℤ → ℂ) (m n : ℤ) :
    stencilApply2D (Finsupp.single (j, k) a) X m n = a * X (m + j) (n + k) := by
  by_cases ha : a = 0 <;> simp [ha, Finsupp.support_single]

/-- The bivariate Laurent symbol `∑ p ∈ c.support, c p * z₁ ^ p.1 * z₂ ^ p.2` of `c`. -/
noncomputable def stencilSymbol2D (c : (ℤ × ℤ) →₀ ℂ) (z₁ z₂ : ℂ) : ℂ :=
  ∑ p ∈ c.support, c p * z₁ ^ p.1 * z₂ ^ p.2

/-- Definitional unfolding of `stencilSymbol2D`. -/
theorem stencilSymbol2D_def (c : (ℤ × ℤ) →₀ ℂ) (z₁ z₂ : ℂ) :
    stencilSymbol2D c z₁ z₂ = ∑ p ∈ c.support, c p * z₁ ^ p.1 * z₂ ^ p.2 := rfl

/-- The bivariate Laurent symbol of the zero 2D stencil vanishes identically. -/
@[simp]
theorem stencilSymbol2D_zero (z₁ z₂ : ℂ) : stencilSymbol2D 0 z₁ z₂ = 0 := by
  simp [stencilSymbol2D_def]

/-- The bivariate Laurent symbol of a single-point stencil `(j, k) ↦ a` is `a * z₁ ^ j * z₂ ^ k`. -/
@[simp]
theorem stencilSymbol2D_single (j k : ℤ) (a z₁ z₂ : ℂ) :
    stencilSymbol2D (Finsupp.single (j, k) a) z₁ z₂ = a * z₁ ^ j * z₂ ^ k := by
  by_cases ha : a = 0 <;> simp [ha, stencilSymbol2D_def, Finsupp.support_single]

/-- Additivity of `stencilSymbol2D` in the 2D stencil coefficients. -/
theorem stencilSymbol2D_add (c d : (ℤ × ℤ) →₀ ℂ) (z₁ z₂ : ℂ) :
    stencilSymbol2D (c + d) z₁ z₂ = stencilSymbol2D c z₁ z₂ + stencilSymbol2D d z₁ z₂ := by
  simp only [stencilSymbol2D_def]
  change (c + d).sum (fun p v ↦ v * z₁ ^ p.1 * z₂ ^ p.2) =
      c.sum (fun p v ↦ v * z₁ ^ p.1 * z₂ ^ p.2) + d.sum (fun p v ↦ v * z₁ ^ p.1 * z₂ ^ p.2)
  exact Finsupp.sum_add_index'
    (fun _ ↦ by simp only [zero_mul]) (fun _ _ _ ↦ by simp only [add_mul])

/-- Negation commutes with `stencilSymbol2D`. -/
theorem stencilSymbol2D_neg (c : (ℤ × ℤ) →₀ ℂ) (z₁ z₂ : ℂ) :
    stencilSymbol2D (-c) z₁ z₂ = -stencilSymbol2D c z₁ z₂ := by
  simp [stencilSymbol2D_def, Finset.sum_neg_distrib]

/-- Subtractivity of `stencilSymbol2D` in the 2D stencil coefficients. -/
theorem stencilSymbol2D_sub (c d : (ℤ × ℤ) →₀ ℂ) (z₁ z₂ : ℂ) :
    stencilSymbol2D (c - d) z₁ z₂ = stencilSymbol2D c z₁ z₂ - stencilSymbol2D d z₁ z₂ := by
  rw [sub_eq_add_neg, stencilSymbol2D_add, stencilSymbol2D_neg, ← sub_eq_add_neg]

/-- Evaluating the 2D Z-transform of the reflected stencil `(m, n) ↦ c (-m, -n)` recovers
`stencilSymbol2D c z₁ z₂` unconditionally on `ℂ × ℂ`. -/
theorem zTransform2D_finsupp_reflect (c : (ℤ × ℤ) →₀ ℂ) (z₁ z₂ : ℂ) :
    zTransform2D (fun m n ↦ c (-m, -n)) z₁ z₂ = stencilSymbol2D c z₁ z₂ := by
  rw [stencilSymbol2D_def]
  refine zTransform2D_reflect_eq_sum_of_support_subset (C := fun m n ↦ c (m, n)) ?_ z₁ z₂
  intro p hp
  change c p ≠ 0 at hp
  exact Finsupp.mem_support_iff.mpr hp

/-- Applying a finite 2D stencil preserves 2D Z-transform summability for `z₁ ≠ 0`, `z₂ ≠ 0`. -/
theorem zTransform2DSummable_stencilApply2D (c : (ℤ × ℤ) →₀ ℂ) {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hX : zTransform2DSummable X z₁ z₂) :
    zTransform2DSummable (stencilApply2D c X) z₁ z₂ :=
  zTransform2DSummable_finset_sum fun p _ ↦
    ((zTransform2DSummable_shift_iff hz₁ hz₂ p.1 p.2).mpr hX).const_mul (c p)

/-- **2D finite-stencil convolution theorem**: for `z₁ ≠ 0`, `z₂ ≠ 0`, and 2D Z-transform
summable `X`, `zTransform2D (stencilApply2D c X) z₁ z₂` equals
`stencilSymbol2D c z₁ z₂ * zTransform2D X z₁ z₂`. -/
theorem zTransform2D_stencilApply2D (c : (ℤ × ℤ) →₀ ℂ) {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hX : zTransform2DSummable X z₁ z₂) :
    zTransform2D (stencilApply2D c X) z₁ z₂ =
      stencilSymbol2D c z₁ z₂ * zTransform2D X z₁ z₂ := by
  have hshift :
      ∀ p ∈ c.support, zTransform2DSummable (fun m n ↦ c p * X (m + p.1) (n + p.2)) z₁ z₂ :=
    fun p _ ↦ ((zTransform2DSummable_shift_iff hz₁ hz₂ p.1 p.2).mpr hX).const_mul (c p)
  rw [zTransform2D_congr (fun m n ↦ stencilApply2D_apply c X m n),
    zTransform2D_finset_sum hshift, stencilSymbol2D_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [zTransform2D_const_mul, zTransform2D_shift_add X hz₁ hz₂ p.1 p.2]; ring

/-- The separable tensor product `outerStencil2D c₁ c₂ : (ℤ × ℤ) →₀ ℂ` of two 1D stencils
`c₁, c₂ : ℤ →₀ ℂ`, with entries `(j, k) ↦ c₁ j * c₂ k`. -/
def outerStencil2D (c₁ c₂ : ℤ →₀ ℂ) : (ℤ × ℤ) →₀ ℂ where
  support := c₁.support ×ˢ c₂.support
  toFun p := c₁ p.1 * c₂ p.2
  mem_support_toFun p := by
    simp only [Finset.mem_product, Finsupp.mem_support_iff, ne_eq, mul_eq_zero, not_or]

/-- Definitional coercion formula for `outerStencil2D`. -/
theorem outerStencil2D_def (c₁ c₂ : ℤ →₀ ℂ) :
    (outerStencil2D c₁ c₂ : ℤ × ℤ → ℂ) = fun p ↦ c₁ p.1 * c₂ p.2 := rfl

/-- Pointwise evaluation of `outerStencil2D`. -/
@[simp, grind =]
theorem outerStencil2D_apply (c₁ c₂ : ℤ →₀ ℂ) (p : ℤ × ℤ) :
    outerStencil2D c₁ c₂ p = c₁ p.1 * c₂ p.2 := rfl

/-- Support of `outerStencil2D c₁ c₂` as the Cartesian product `c₁.support ×ˢ c₂.support`. -/
@[simp]
theorem outerStencil2D_support (c₁ c₂ : ℤ →₀ ℂ) :
    (outerStencil2D c₁ c₂).support = c₁.support ×ˢ c₂.support := rfl

/-- Applying `outerStencil2D c₁ c₂` to `outerSeq2D X₁ X₂` yields
`outerSeq2D (stencilApply1D c₁ X₁) (stencilApply1D c₂ X₂)`. -/
theorem stencilApply2D_outerStencil2D_outerSeq2D (c₁ c₂ : ℤ →₀ ℂ) (X₁ X₂ : ℤ → ℂ) :
    stencilApply2D (outerStencil2D c₁ c₂) (outerSeq2D X₁ X₂) =
      outerSeq2D (stencilApply1D c₁ X₁) (stencilApply1D c₂ X₂) := by
  ext m n
  simp only [stencilApply2D_apply, outerStencil2D_support, outerStencil2D_apply, outerSeq2D_apply,
    stencilApply1D_apply, Finset.sum_product]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Separable stencil symbol factorization**: the bivariate symbol of `outerStencil2D c₁ c₂`
factors as the product of the 1D symbols of `c₁` and `c₂`. -/
theorem stencilSymbol2D_outerStencil2D (c₁ c₂ : ℤ →₀ ℂ) (z₁ z₂ : ℂ) :
    stencilSymbol2D (outerStencil2D c₁ c₂) z₁ z₂ =
      (∑ j ∈ c₁.support, c₁ j * z₁ ^ j) * (∑ k ∈ c₂.support, c₂ k * z₂ ^ k) := by
  simp only [stencilSymbol2D_def, outerStencil2D_support, outerStencil2D_apply, Finset.sum_product]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- For `z₁ ≠ 0`, `z₂ ≠ 0`, and 2D Z-transform summable `X`, `zTransform2D` of
`stencilApply2D (outerStencil2D c₁ c₂) X` equals the product of the 1D symbols and
`zTransform2D X z₁ z₂`. -/
theorem zTransform2D_stencilApply2D_outerStencil2D (c₁ c₂ : ℤ →₀ ℂ) {X : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hX : zTransform2DSummable X z₁ z₂) :
    zTransform2D (stencilApply2D (outerStencil2D c₁ c₂) X) z₁ z₂ =
      (∑ j ∈ c₁.support, c₁ j * z₁ ^ j) * (∑ k ∈ c₂.support, c₂ k * z₂ ^ k) *
        zTransform2D X z₁ z₂ := by
  rw [zTransform2D_stencilApply2D (outerStencil2D c₁ c₂) hz₁ hz₂ hX,
    stencilSymbol2D_outerStencil2D]

/-- **2D difference-equation rational transfer theorem**: if
`stencilApply2D A U = stencilApply2D B V` at `(z₁, z₂)` with `z₁ ≠ 0`, `z₂ ≠ 0`, `U` and `V`
2D Z-transform summable, `zTransform2D V z₁ z₂ ≠ 0`, and `stencilSymbol2D A z₁ z₂ ≠ 0`, then
`zTransform2D U z₁ z₂ / zTransform2D V z₁ z₂` equals
`stencilSymbol2D B z₁ z₂ / stencilSymbol2D A z₁ z₂`. -/
theorem zTransform2D_div_eq_of_stencilApply2D_eq {A B : (ℤ × ℤ) →₀ ℂ} {U V : ℤ → ℤ → ℂ}
    {z₁ z₂ : ℂ} (hAB : stencilApply2D A U = stencilApply2D B V)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hU : zTransform2DSummable U z₁ z₂) (hV : zTransform2DSummable V z₁ z₂)
    (hVz : zTransform2D V z₁ z₂ ≠ 0) (hA : stencilSymbol2D A z₁ z₂ ≠ 0) :
    zTransform2D U z₁ z₂ / zTransform2D V z₁ z₂ =
      stencilSymbol2D B z₁ z₂ / stencilSymbol2D A z₁ z₂ := by
  have hzt := congrArg (fun X ↦ zTransform2D X z₁ z₂) hAB
  rw [zTransform2D_stencilApply2D A hz₁ hz₂ hU, zTransform2D_stencilApply2D B hz₁ hz₂ hV] at hzt
  rw [div_eq_div_iff hVz hA, mul_comm, hzt]

/-- **Separable 2D rational transfer theorem**: when the difference equation uses separable
stencils `outerStencil2D a₁ a₂` and `outerStencil2D b₁ b₂`, the transfer ratio factors into the
product of the two 1D rational transfer functions. -/
theorem zTransform2D_div_eq_of_stencilApply2D_outerStencil2D_eq {a₁ a₂ b₁ b₂ : ℤ →₀ ℂ}
    {U V : ℤ → ℤ → ℂ} {z₁ z₂ : ℂ}
    (hAB : stencilApply2D (outerStencil2D a₁ a₂) U = stencilApply2D (outerStencil2D b₁ b₂) V)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hU : zTransform2DSummable U z₁ z₂) (hV : zTransform2DSummable V z₁ z₂)
    (hVz : zTransform2D V z₁ z₂ ≠ 0)
    (ha₁ : ∑ j ∈ a₁.support, a₁ j * z₁ ^ j ≠ 0)
    (ha₂ : ∑ k ∈ a₂.support, a₂ k * z₂ ^ k ≠ 0) :
    zTransform2D U z₁ z₂ / zTransform2D V z₁ z₂ =
      ((∑ j ∈ b₁.support, b₁ j * z₁ ^ j) / (∑ j ∈ a₁.support, a₁ j * z₁ ^ j)) *
        ((∑ k ∈ b₂.support, b₂ k * z₂ ^ k) / (∑ k ∈ a₂.support, a₂ k * z₂ ^ k)) := by
  have hA : stencilSymbol2D (outerStencil2D a₁ a₂) z₁ z₂ ≠ 0 := by
    rw [stencilSymbol2D_outerStencil2D]; exact mul_ne_zero ha₁ ha₂
  rw [zTransform2D_div_eq_of_stencilApply2D_eq hAB hz₁ hz₂ hU hV hVz hA,
    stencilSymbol2D_outerStencil2D, stencilSymbol2D_outerStencil2D, div_mul_div_comm]

end Stencil2D

/-! ### 2D causal geometric modes, unit-bicircle stability, and oscillation at `-1` -/

section CausalGeometric2D

/-- The 2D causal geometric mode `causalGeom2D a b = outerSeq2D (causalGeom1D a) (causalGeom1D b)`,
equal to `a ^ m * b ^ n` for `0 ≤ m` and `0 ≤ n`, and `0` elsewhere. -/
def causalGeom2D (a b : ℂ) : ℤ → ℤ → ℂ := outerSeq2D (causalGeom1D a) (causalGeom1D b)

/-- Definitional unfolding of `causalGeom2D`. -/
theorem causalGeom2D_def (a b : ℂ) :
    causalGeom2D a b = outerSeq2D (causalGeom1D a) (causalGeom1D b) := rfl

/-- Pointwise evaluation of `causalGeom2D`. -/
theorem causalGeom2D_apply (a b : ℂ) (m n : ℤ) :
    causalGeom2D a b m n = causalGeom1D a m * causalGeom1D b n := rfl

/-- On nonnegative integers `(m, n) : ℕ × ℕ`, `causalGeom2D a b m n` equals `a ^ m * b ^ n`. -/
@[simp]
theorem causalGeom2D_natCast (a b : ℂ) (m n : ℕ) : causalGeom2D a b m n = a ^ m * b ^ n := by
  simp [causalGeom2D_apply]

/-- `causalGeom2D a b m n` vanishes for `m < 0`. -/
@[simp]
theorem causalGeom2D_of_neg_left (a b : ℂ) {m : ℤ} (hm : m < 0) (n : ℤ) :
    causalGeom2D a b m n = 0 := by simp [causalGeom2D_apply, causalGeom1D_of_neg a hm]

/-- `causalGeom2D a b m n` vanishes for `n < 0`. -/
@[simp]
theorem causalGeom2D_of_neg_right (a b : ℂ) (m : ℤ) {n : ℤ} (hn : n < 0) :
    causalGeom2D a b m n = 0 := by simp [causalGeom2D_apply, causalGeom1D_of_neg b hn]

/-- At the origin `(0, 0)`, `causalGeom2D a b 0 0` equals `1`. -/
theorem causalGeom2D_zero_zero (a b : ℂ) : causalGeom2D a b 0 0 = 1 := by simp [causalGeom2D_apply]

/-- Restricting `causalGeom2D a b` to column `n = 0` recovers `causalGeom1D a`. -/
@[simp]
theorem causalGeom2D_slice_zero_right (a b : ℂ) (m : ℤ) :
    causalGeom2D a b m 0 = causalGeom1D a m := by simp [causalGeom2D_apply]

/-- Restricting `causalGeom2D a b` to row `m = 0` recovers `causalGeom1D b`. -/
@[simp]
theorem causalGeom2D_slice_zero_left (a b : ℂ) (n : ℤ) :
    causalGeom2D a b 0 n = causalGeom1D b n := by simp [causalGeom2D_apply]

/-- For nonzero `z₁, z₂ : ℂ`, `causalGeom2D a b` is 2D Z-transform summable at `(z₁, z₂)` if and
only if `‖a‖ < ‖z₁‖ ∧ ‖b‖ < ‖z₂‖`. -/
theorem zTransform2DSummable_causalGeom2D_iff (a b : ℂ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    zTransform2DSummable (causalGeom2D a b) z₁ z₂ ↔ ‖a‖ < ‖z₁‖ ∧ ‖b‖ < ‖z₂‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · have hcol : zTransform1DSummable (causalGeom1D a) z₁ :=
      (zTransform1DSummable_congr fun m ↦ causalGeom2D_slice_zero_right a b m).mp h.col_zero
    have hrow : zTransform1DSummable (causalGeom1D b) z₂ :=
      (zTransform1DSummable_congr fun n ↦ causalGeom2D_slice_zero_left a b n).mp h.row_zero
    exact ⟨(zTransform1DSummable_causalGeom1D_iff a hz₁).mp hcol,
      (zTransform1DSummable_causalGeom1D_iff b hz₂).mp hrow⟩
  · exact zTransform2DSummable_outerSeq2D
      (zTransform1DSummable_causalGeom1D ha) (zTransform1DSummable_causalGeom1D hb)

/-- Whenever `‖a‖ < ‖z₁‖` and `‖b‖ < ‖z₂‖`, `causalGeom2D a b` is 2D Z-transform summable at
`(z₁, z₂)`. -/
theorem zTransform2DSummable_causalGeom2D {a b z₁ z₂ : ℂ}
    (ha : ‖a‖ < ‖z₁‖) (hb : ‖b‖ < ‖z₂‖) : zTransform2DSummable (causalGeom2D a b) z₁ z₂ :=
  zTransform2DSummable_outerSeq2D
    (zTransform1DSummable_causalGeom1D ha) (zTransform1DSummable_causalGeom1D hb)

/-- Closed-form 2D Z-transform `(z₁ / (z₁ - a)) * (z₂ / (z₂ - b))` of `causalGeom2D a b`
whenever `‖a‖ < ‖z₁‖` and `‖b‖ < ‖z₂‖`. -/
theorem zTransform2D_causalGeom2D {a b z₁ z₂ : ℂ}
    (ha : ‖a‖ < ‖z₁‖) (hb : ‖b‖ < ‖z₂‖) :
    zTransform2D (causalGeom2D a b) z₁ z₂ = (z₁ / (z₁ - a)) * (z₂ / (z₂ - b)) := by
  rw [causalGeom2D_def, zTransform2D_outerSeq2D (zTransform1DSummable_causalGeom1D ha)
    (zTransform1DSummable_causalGeom1D hb),
    zTransform1D_causalGeom1D ha, zTransform1D_causalGeom1D hb]

/-- If `‖a‖ < 1`, `‖b‖ < 1`, `1 ≤ ‖z₁‖`, and `1 ≤ ‖z₂‖`, then `causalGeom2D a b` is 2D Z-transform
summable at `(z₁, z₂)`. -/
theorem zTransform2DSummable_causalGeom2D_of_norm_lt_one {a b z₁ z₂ : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz₁ : 1 ≤ ‖z₁‖) (hz₂ : 1 ≤ ‖z₂‖) :
    zTransform2DSummable (causalGeom2D a b) z₁ z₂ :=
  zTransform2DSummable_causalGeom2D (ha.trans_le hz₁) (hb.trans_le hz₂)

/-- If `‖a‖ < 1`, `‖b‖ < 1`, `1 ≤ ‖z₁‖`, and `1 ≤ ‖z₂‖`, then
`zTransform2D (causalGeom2D a b) z₁ z₂ = (z₁ / (z₁ - a)) * (z₂ / (z₂ - b))`. -/
theorem zTransform2D_causalGeom2D_of_norm_lt_one {a b z₁ z₂ : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz₁ : 1 ≤ ‖z₁‖) (hz₂ : 1 ≤ ‖z₂‖) :
    zTransform2D (causalGeom2D a b) z₁ z₂ = (z₁ / (z₁ - a)) * (z₂ / (z₂ - b)) :=
  zTransform2D_causalGeom2D (ha.trans_le hz₁) (hb.trans_le hz₂)

/-- Along `z₁ = 0`, `zTransform2D (causalGeom2D a b) 0 z₂ = z₂ / (z₂ - b)` whenever
`‖b‖ < ‖z₂‖`. -/
theorem zTransform2D_causalGeom2D_zero_left (a : ℂ) {b z₂ : ℂ} (hb : ‖b‖ < ‖z₂‖) :
    zTransform2D (causalGeom2D a b) 0 z₂ = z₂ / (z₂ - b) := by
  rw [causalGeom2D_def, zTransform2D_outerSeq2D (zTransform1DSummable_causalGeom1D_at_zero a)
    (zTransform1DSummable_causalGeom1D hb),
    zTransform1D_causalGeom1D_at_zero a, one_mul, zTransform1D_causalGeom1D hb]

/-- Along `z₂ = 0`, `zTransform2D (causalGeom2D a b) z₁ 0 = z₁ / (z₁ - a)` whenever
`‖a‖ < ‖z₁‖`. -/
theorem zTransform2D_causalGeom2D_zero_right {a z₁ : ℂ} (b : ℂ) (ha : ‖a‖ < ‖z₁‖) :
    zTransform2D (causalGeom2D a b) z₁ 0 = z₁ / (z₁ - a) := by
  rw [causalGeom2D_def, zTransform2D_outerSeq2D (zTransform1DSummable_causalGeom1D ha)
    (zTransform1DSummable_causalGeom1D_at_zero b),
    zTransform1D_causalGeom1D ha, zTransform1D_causalGeom1D_at_zero b, mul_one]

/-- Every 2D causal geometric mode with `‖a‖ < 1` and `‖b‖ < 1` decays to `0` along `cofinite`
on `ℕ × ℕ`. -/
theorem tendsto_causalGeom2D_cofinite_nhds_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Tendsto (fun p : ℕ × ℕ ↦ causalGeom2D a b p.1 p.2) cofinite (𝓝 0) := by
  have ha_sum : Summable fun m : ℕ ↦ a ^ m := summable_geometric_of_norm_lt_one ha
  have hb_sum : Summable fun n : ℕ ↦ b ^ n := summable_geometric_of_norm_lt_one hb
  have hprod : Summable fun p : ℕ × ℕ ↦ a ^ p.1 * b ^ p.2 :=
    summable_mul_of_summable_norm ha_sum.norm hb_sum.norm
  exact hprod.tendsto_cofinite_zero.congr fun p ↦ (causalGeom2D_natCast a b p.1 p.2).symm

/-- Every 2D causal geometric mode with `‖a‖ < 1` and `‖b‖ < 1` decays to `0` along the diagonal
`(n, n)` as `n → ∞`. -/
theorem tendsto_causalGeom2D_diag_atTop_nhds_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Tendsto (fun n : ℕ ↦ causalGeom2D a b n n) atTop (𝓝 0) := by
  have hab : ‖a * b‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]
  refine (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hab).congr fun n ↦ ?_
  rw [causalGeom2D_natCast, mul_pow]

/-- Every 2D causal geometric mode with `‖a‖ < 1` and `‖b‖ < 1` decays to `0` along
`atTop ×ˢ atTop` on `ℕ × ℕ`. -/
theorem tendsto_causalGeom2D_prod_atTop_nhds_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Tendsto (fun p : ℕ × ℕ ↦ causalGeom2D a b p.1 p.2) (atTop ×ˢ atTop) (𝓝 0) := by
  refine (tendsto_causalGeom2D_cofinite_nhds_zero ha hb).mono_left ?_
  intro s hs
  rcases (Filter.mem_cofinite.mp hs).bddAbove with ⟨⟨M, N⟩, hMN⟩
  refine Filter.mem_prod_iff.mpr ⟨Set.Ioi M, Filter.Ioi_mem_atTop M,
    Set.Ioi N, Filter.Ioi_mem_atTop N, fun p hp ↦ ?_⟩
  by_contra hnot
  have hle : p ≤ (M, N) := hMN hnot
  rcases hp with ⟨hm, _⟩; simp only [Set.mem_Ioi] at hm
  exact (not_le_of_gt hm) hle.1

/-- When `‖b‖ = 1`, every nonnegative term of `causalGeom2D (-1) b` has unit modulus. -/
theorem norm_causalGeom2D_neg_one_natCast {b : ℂ} (hb : ‖b‖ = 1) (m n : ℕ) :
    ‖causalGeom2D (-1) b m n‖ = 1 := by simp [causalGeom2D_natCast, hb]

/-- Whenever `b ≠ 0`, every horizontal slice `m ↦ causalGeom2D (-1) b m n` fails to converge to
any limit `c` as `m → ∞`. -/
theorem not_tendsto_causalGeom2D_neg_one_slice {b : ℂ} (hb : b ≠ 0) (n : ℕ) (c : ℂ) :
    ¬ Tendsto (fun m : ℕ ↦ causalGeom2D (-1) b m n) atTop (𝓝 c) := by
  intro h
  have hbn : b ^ n ≠ 0 := pow_ne_zero n hb
  have hmul : Tendsto (fun m : ℕ ↦ causalGeom2D (-1) b m n * (b ^ n)⁻¹) atTop (𝓝 (c * (b ^ n)⁻¹)) :=
    h.mul_const (b ^ n)⁻¹
  have h1D : Tendsto (fun m : ℕ ↦ causalGeom1D (-1) m) atTop (𝓝 (c * (b ^ n)⁻¹)) := by
    refine hmul.congr fun m ↦ ?_
    rw [causalGeom2D_natCast, causalGeom1D_natCast, mul_inv_cancel_right₀ hbn]
  exact not_tendsto_causalGeom1D_neg_one (c * (b ^ n)⁻¹) h1D

/-- Whenever `b ≠ 0`, every horizontal slice `m ↦ causalGeom2D (-1) b m n` fails to converge to
`0` as `m → ∞`. -/
theorem not_tendsto_causalGeom2D_neg_one_slice_nhds_zero {b : ℂ} (hb : b ≠ 0) (n : ℕ) :
    ¬ Tendsto (fun m : ℕ ↦ causalGeom2D (-1) b m n) atTop (𝓝 0) :=
  not_tendsto_causalGeom2D_neg_one_slice hb n 0

/-- For every `b : ℂ` and every `(z₁, z₂)` with `z₁ ≠ 0`, `z₂ ≠ 0`, and `‖z₁‖ ≤ 1`,
`causalGeom2D (-1) b` fails to be 2D Z-transform summable at `(z₁, z₂)`. -/
theorem not_zTransform2DSummable_causalGeom2D_neg_one (b : ℂ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₁_le : ‖z₁‖ ≤ 1) :
    ¬ zTransform2DSummable (causalGeom2D (-1) b) z₁ z₂ := by
  rw [zTransform2DSummable_causalGeom2D_iff (-1) b hz₁ hz₂]
  intro ⟨h1, _⟩
  have h1' : (1 : ℝ) < ‖z₁‖ := by simpa using h1
  linarith

/-- Concrete convergent witness inside the unit bidisk (`a = 1 / 2`, `b = 1 / 2`, `z₁ = 1`,
`z₂ = 1`): `causalGeom2D (1 / 2) (1 / 2)` is 2D Z-transform summable at `(1, 1)` with value `4`
and decays to `0` along `cofinite`. -/
theorem causalGeom2D_half_witness :
    zTransform2DSummable (causalGeom2D (1 / 2) (1 / 2)) 1 1 ∧
      zTransform2D (causalGeom2D (1 / 2) (1 / 2)) 1 1 = 4 ∧
      Tendsto (fun p : ℕ × ℕ ↦ causalGeom2D (1 / 2) (1 / 2) p.1 p.2) cofinite (𝓝 0) := by
  have ha : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hz : (1 : ℝ) ≤ ‖(1 : ℂ)‖ := by norm_num
  refine ⟨zTransform2DSummable_causalGeom2D_of_norm_lt_one ha ha hz hz, ?_,
    tendsto_causalGeom2D_cofinite_nhds_zero ha ha⟩
  rw [zTransform2D_causalGeom2D_of_norm_lt_one ha ha hz hz]; norm_num

/-- Concrete boundary-oscillation witness (`a = -1`, `b = 1 / 2`, `z₁ = 1`, `z₂ = 1`):
`causalGeom2D (-1) (1 / 2)` fails to be 2D Z-transform summable at `(1, 1)` and every horizontal
slice fails to decay to `0`. -/
theorem causalGeom2D_neg_one_half_witness :
    ¬ zTransform2DSummable (causalGeom2D (-1) (1 / 2)) 1 1 ∧
      ∀ n : ℕ, ¬ Tendsto (fun m : ℕ ↦ causalGeom2D (-1) (1 / 2) m n) atTop (𝓝 0) :=
  ⟨not_zTransform2DSummable_causalGeom2D_neg_one (1 / 2) one_ne_zero one_ne_zero (by norm_num),
    fun n ↦ not_tendsto_causalGeom2D_neg_one_slice_nhds_zero (by norm_num) n⟩

/-- Concrete bicircle boundary-oscillation witness (`a = -1`, `b = -1`, `z₁ = 1`, `z₂ = 1`):
`causalGeom2D (-1) (-1)` fails to be 2D Z-transform summable at `(1, 1)`, every horizontal slice
fails to decay to `0`, and every nonnegative term has unit modulus `1`. -/
theorem causalGeom2D_neg_one_neg_one_witness :
    ¬ zTransform2DSummable (causalGeom2D (-1) (-1)) 1 1 ∧
      (∀ n : ℕ, ¬ Tendsto (fun m : ℕ ↦ causalGeom2D (-1) (-1) m n) atTop (𝓝 0)) ∧
      ∀ m n : ℕ, ‖causalGeom2D (-1) (-1) m n‖ = 1 :=
  ⟨not_zTransform2DSummable_causalGeom2D_neg_one (-1) one_ne_zero one_ne_zero (by norm_num),
    fun n ↦ not_tendsto_causalGeom2D_neg_one_slice_nhds_zero (by norm_num) n,
    norm_causalGeom2D_neg_one_natCast (by norm_num)⟩

/-- Concrete separable 2D difference-equation witness: applying `outerStencil2D c c` with
`c = Finsupp.single 0 1 - Finsupp.single (-1) (1 / 2)` to `causalGeom2D (1 / 2) (1 / 2)` yields
the 2D unit impulse at `(0, 0)`. -/
theorem causalGeom2D_half_difference_witness :
    stencilApply2D
        (outerStencil2D
          (Finsupp.single (0 : ℤ) (1 : ℂ) - Finsupp.single (-1) (1 / 2))
          (Finsupp.single (0 : ℤ) (1 : ℂ) - Finsupp.single (-1) (1 / 2)))
        (causalGeom2D (1 / 2) (1 / 2)) =
      fun m n : ℤ ↦ (Pi.single (0, 0) (1 : ℂ) : ℤ × ℤ → ℂ) (m, n) := by
  rw [causalGeom2D_def, stencilApply2D_outerStencil2D_outerSeq2D,
    causalGeom1D_half_difference_witness]
  ext m n
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [outerSeq2D_apply, hm, hn]

end CausalGeometric2D

end Complex
