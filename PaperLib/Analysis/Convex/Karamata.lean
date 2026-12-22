/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization

import PaperLib.Analysis.Convex.SchurConcave
import PaperLib.Analysis.Convex.StrictMajorization

/-!
# Karamata Product Inequality and Equality Characterization

Building on `PaperLib.Analysis.Convex.Majorization` (`TauCeti.MajorizedBy`,
`TauCeti.WeaklySupermajorizedBy`), `PaperLib.Analysis.Convex.SchurConcave`
(`TauCeti.prod_le_prod_of_weaklySupermajorizedBy_nonneg`), and
`PaperLib.Analysis.Convex.StrictMajorization`
(`TauCeti.MajorizedBy.sum_comp_gt_of_strictConcaveOn`),
this module establishes the multiplicative Karamata product inequality and its equality
characterizations for nonnegative and positive tuples:

1. **Product inequalities (`Convex.prod_le_prod_of_weaklySupermajorizedBy_nonneg`,
   `Convex.prod_le_prod_of_majorizedBy_nonneg`, `Convex.prod_le_prod_of_weaklySupermajorizedBy`,
   `Convex.prod_le_prod_of_majorizedBy`)**: if `x ≺^w y` (or `x ≺ y`) and `0 ≤ y i` (respectively
   `0 < y i`) for all `i`, then `∏ i, y i ≤ ∏ i, x i`, without requiring a separate nonnegativity
   hypothesis on `x`.
2. **Strict product inequality and equality criterion (`Convex.prod_lt_prod_of_majorizedBy`,
   `Convex.prod_eq_prod_iff_of_majorizedBy`,
   `Convex.prod_eq_prod_iff_of_weaklySupermajorizedBy`)**: applying strict concavity of
   `Real.log` on `(0, ∞)` (`strictConcaveOn_log_Ioi`), if `x ≺ y` with `0 < y i` for all `i` and
   `decSort x ≠ decSort y`, then `∏ i, y i < ∏ i, x i`; for both `x ≺ y` and `x ≺^w y` with
   `0 < y i`, equality `∏ i, y i = ∏ i, x i` holds if and only if `x` is a permutation of `y`
   (`decSort x = decSort y`, `incSort x = incSort y`, or `x = y` for antitone/monotone tuples).
3. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` and `Fin 3` witnesses exhibiting strict
   product inequality (`![1, 1] ≺ ![1 / 2, 3 / 2]`) and reversal of the product inequality when
   positivity fails (`![-2, -2, -2] ≺ ![-1, -1, -4]`).

## Main declarations

* `Convex.prod_le_prod_of_weaklySupermajorizedBy_nonneg`,
  `Convex.prod_le_prod_of_majorizedBy_nonneg`,
  `Convex.prod_le_prod_of_weaklySupermajorizedBy`,
  `Convex.prod_le_prod_of_majorizedBy`,
  `Convex.prod_lt_prod_of_majorizedBy`,
  `Convex.prod_eq_prod_iff_of_majorizedBy`,
  `Convex.prod_eq_prod_iff_incSort_eq_of_majorizedBy`,
  `Convex.prod_eq_prod_iff_exists_perm_of_majorizedBy`,
  `Convex.prod_eq_prod_iff_eq_of_antitone_of_majorizedBy`,
  `Convex.prod_eq_prod_iff_eq_of_monotone_of_majorizedBy`,
  `Convex.prod_eq_prod_iff_of_weaklySupermajorizedBy`
* `Convex.karamata_prod_strict_fin2_witness`,
  `Convex.karamata_prod_pos_sharpness_witness`

## References

* K. V. Chelpanov, *Alternative proof of upper bound for spanning trees in a graph*,
  arXiv:2103.00310 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Set TauCeti

namespace Convex

/-! ### 1. Karamata Product Inequalities and Equality Criterion -/

section KaramataProduct

private lemma exp_sum_log_eq_prod {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) :
    Real.exp (∑ i, Real.log (z i)) = ∏ i, z i := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun i _ ↦ Real.exp_log (hz i)

/-- **Karamata product inequality for weak supermajorization (nonnegative tuples):** if `x ≺^w y`
and every coordinate of `y` is nonnegative, then `0 ≤ x i` automatically and `∏ i, y i ≤ ∏ i, x i`.
-/
theorem prod_le_prod_of_weaklySupermajorizedBy_nonneg {n : ℕ} {x y : Fin n → ℝ}
    (hxy : WeaklySupermajorizedBy x y) (hy : ∀ i, 0 ≤ y i) :
    ∏ i, y i ≤ ∏ i, x i :=
  TauCeti.prod_le_prod_of_weaklySupermajorizedBy_nonneg
    (fun i ↦ hxy.le_of_forall_le hy i) hy hxy

/-- **Karamata product inequality for majorization (nonnegative tuples):** if `x ≺ y` and every
coordinate of `y` is nonnegative, then `∏ i, y i ≤ ∏ i, x i`. -/
theorem prod_le_prod_of_majorizedBy_nonneg {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hy : ∀ i, 0 ≤ y i) :
    ∏ i, y i ≤ ∏ i, x i :=
  prod_le_prod_of_weaklySupermajorizedBy_nonneg hxy.weaklySupermajorizedBy hy

/-- **Karamata product inequality for weak supermajorization:** if `x ≺^w y` and every
coordinate of `y` is positive, then `∏ i, y i ≤ ∏ i, x i`. -/
theorem prod_le_prod_of_weaklySupermajorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : WeaklySupermajorizedBy x y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i ≤ ∏ i, x i :=
  prod_le_prod_of_weaklySupermajorizedBy_nonneg hxy fun i ↦ (hy i).le

/-- **Karamata product inequality for majorization:** if `x ≺ y` and every coordinate of `y` is
positive, then `∏ i, y i ≤ ∏ i, x i`. -/
theorem prod_le_prod_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i ≤ ∏ i, x i :=
  prod_le_prod_of_weaklySupermajorizedBy hxy.weaklySupermajorizedBy hy

/-- **Strict Karamata product inequality for majorization:** if `x ≺ y`, `decSort x ≠ decSort y`,
and every coordinate of `y` is positive, then `∏ i, y i < ∏ i, x i`. -/
theorem prod_lt_prod_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hne : decSort x ≠ decSort y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i < ∏ i, x i := by
  have hx : ∀ i, 0 < x i := fun i ↦ hxy.weaklySupermajorizedBy.lt_of_forall_lt hy i
  have hsum : ∑ i, Real.log (y i) < ∑ i, Real.log (x i) :=
    hxy.sum_comp_gt_of_strictConcaveOn strictConcaveOn_log_Ioi hy hne
  rw [← exp_sum_log_eq_prod hy, ← exp_sum_log_eq_prod hx]
  exact Real.exp_lt_exp.mpr hsum

/-- **Karamata product equality criterion (decreasing rearrangement):** if `x ≺ y` and every
coordinate of `y` is positive, then `∏ i, y i = ∏ i, x i` if and only if
`decSort x = decSort y`. -/
theorem prod_eq_prod_iff_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i = ∏ i, x i ↔ decSort x = decSort y := by
  constructor
  · intro heq
    by_contra hne
    exact (prod_lt_prod_of_majorizedBy hxy hne hy).ne heq
  · intro hdec
    obtain ⟨σ, rfl⟩ := decSort_eq_iff_exists_perm.mp hdec
    exact (Equiv.prod_comp σ y).symm

/-- **Karamata product equality criterion (increasing rearrangement):** if `x ≺ y` and every
coordinate of `y` is positive, then `∏ i, y i = ∏ i, x i` if and only if
`incSort x = incSort y`. -/
theorem prod_eq_prod_iff_incSort_eq_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i = ∏ i, x i ↔ incSort x = incSort y := by
  rw [prod_eq_prod_iff_of_majorizedBy hxy hy, decSort_eq_iff_exists_perm,
    incSort_eq_iff_exists_perm]

/-- **Karamata product equality criterion (permutation):** if `x ≺ y` and every coordinate of
`y` is positive, then `∏ i, y i = ∏ i, x i` if and only if `x` is a permutation of `y`. -/
theorem prod_eq_prod_iff_exists_perm_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i = ∏ i, x i ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  rw [prod_eq_prod_iff_of_majorizedBy hxy hy, decSort_eq_iff_exists_perm]

/-- **Karamata product equality criterion for antitone tuples:** if `x ≺ y` with `x` and `y`
antitone and every coordinate of `y` positive, then `∏ i, y i = ∏ i, x i` if and only if
`x = y`. -/
theorem prod_eq_prod_iff_eq_of_antitone_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hx : Antitone x) (hy_anti : Antitone y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i = ∏ i, x i ↔ x = y := by
  rw [prod_eq_prod_iff_of_majorizedBy hxy hy, decSort_eq_self_of_antitone hx,
    decSort_eq_self_of_antitone hy_anti]

/-- **Karamata product equality criterion for monotone tuples:** if `x ≺ y` with `x` and `y`
monotone and every coordinate of `y` positive, then `∏ i, y i = ∏ i, x i` if and only if
`x = y`. -/
theorem prod_eq_prod_iff_eq_of_monotone_of_majorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : MajorizedBy x y) (hx : Monotone x) (hy_mono : Monotone y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i = ∏ i, x i ↔ x = y := by
  rw [prod_eq_prod_iff_incSort_eq_of_majorizedBy hxy hy, incSort_eq_self_of_monotone hx,
    incSort_eq_self_of_monotone hy_mono]

/-- **Karamata product equality criterion for weak supermajorization:** if `x ≺^w y` and every
coordinate of `y` is positive, then `∏ i, y i = ∏ i, x i` if and only if
`decSort x = decSort y`. -/
theorem prod_eq_prod_iff_of_weaklySupermajorizedBy {n : ℕ} {x y : Fin n → ℝ}
    (hxy : WeaklySupermajorizedBy x y) (hy : ∀ i, 0 < y i) :
    ∏ i, y i = ∏ i, x i ↔ decSort x = decSort y := by
  constructor
  · intro heq
    obtain ⟨u, hux, huy⟩ := hxy.exists_ge_majorizedBy
    have hu : ∀ i, 0 < u i := fun i ↦ huy.weaklySupermajorizedBy.lt_of_forall_lt hy i
    have hprod_yu : ∏ i, y i ≤ ∏ i, u i := prod_le_prod_of_majorizedBy huy hy
    have hx : ∀ i, 0 < x i := fun i ↦ (hu i).trans_le (hux i)
    have hprod_ux : ∏ i, u i ≤ ∏ i, x i := by
      rw [← exp_sum_log_eq_prod hu, ← exp_sum_log_eq_prod hx]
      exact Real.exp_le_exp.mpr (sum_le_sum fun i _ ↦ Real.log_le_log (hu i) (hux i))
    have hprod_eq_yu : ∏ i, y i = ∏ i, u i := le_antisymm hprod_yu (heq ▸ hprod_ux)
    have hprod_eq_ux : ∏ i, u i = ∏ i, x i := le_antisymm hprod_ux (heq.symm ▸ hprod_yu)
    have hux_eq : u = x := by
      ext i
      by_contra hne
      have hlt : u i < x i := lt_of_le_of_ne (hux i) hne
      have hlog_lt : ∑ j, Real.log (u j) < ∑ j, Real.log (x j) :=
        sum_lt_sum (fun j _ ↦ Real.log_le_log (hu j) (hux j))
          ⟨i, Finset.mem_univ i, Real.log_lt_log (hu i) hlt⟩
      have hprod_lt : ∏ j, u j < ∏ j, x j := by
        rw [← exp_sum_log_eq_prod hu, ← exp_sum_log_eq_prod hx]
        exact Real.exp_lt_exp.mpr hlog_lt
      exact hprod_lt.ne hprod_eq_ux
    rw [← hux_eq]
    exact (prod_eq_prod_iff_of_majorizedBy huy hy).mp hprod_eq_yu
  · intro hdec
    obtain ⟨σ, rfl⟩ := decSort_eq_iff_exists_perm.mp hdec
    exact (Equiv.prod_comp σ y).symm

end KaramataProduct

/-! ### 2. Concrete non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Active strict product witness on `Fin 2`: `![1, 1] ≺ ![1 / 2, 3 / 2]` with strictly positive
coordinates and strict product inequality `3 / 4 < 1`. -/
theorem karamata_prod_strict_fin2_witness :
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    MajorizedBy x y ∧ (∀ i, 0 < y i) ∧ ∏ i, y i < ∏ i, x i := by
  dsimp only
  refine ⟨by rw [majorizedBy_fin2_iff]; norm_num,
    fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Sharpness of positivity in Karamata's product inequality: `![-2, -2, -2] ≺ ![-1, -1, -4]`
holds on negative `Fin 3` tuples, yet `∏ i, x i = -8 < -4 = ∏ i, y i`, reversing the positive
product inequality. -/
theorem karamata_prod_pos_sharpness_witness :
    let x : Fin 3 → ℝ := ![-2, -2, -2]
    let y : Fin 3 → ℝ := ![-1, -1, -4]
    MajorizedBy x y ∧ ∏ i, x i < ∏ i, y i := by
  dsimp only
  let x₀ : Fin 3 → ℝ := ![-2, -2, -2]
  let y₀ : Fin 3 → ℝ := ![-1, -1, -4]
  change MajorizedBy x₀ y₀ ∧ ∏ i, x₀ i < ∏ i, y₀ i
  have hx_mono : Monotone x₀ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x₀]
  have hy_anti : Antitone y₀ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y₀]
  have hinc_x : incSort x₀ = x₀ := incSort_eq_self_of_monotone hx_mono
  have hinc_y : incSort y₀ = y₀ ∘ Fin.rev := by
    rw [incSort_eq_decSort_rev, decSort_eq_self_of_antitone hy_anti]
  refine ⟨majorizedBy_def.mpr ⟨weaklySupermajorizedBy_iff_forall_fin.mpr fun k ↦ ?_, ?_⟩, ?_⟩
  · rw [hinc_x, hinc_y]
    fin_cases k
    · change ∑ i ∈ Finset.Iic (0 : Fin 3), (y₀ ∘ Fin.rev) i ≤ ∑ i ∈ Finset.Iic (0 : Fin 3), x₀ i
      rw [show Finset.Iic (0 : Fin 3) = {0} by decide]
      simp only [sum_singleton, comp_apply]
      norm_num [x₀, y₀]
    · change ∑ i ∈ Finset.Iic (1 : Fin 3), (y₀ ∘ Fin.rev) i ≤ ∑ i ∈ Finset.Iic (1 : Fin 3), x₀ i
      rw [show Finset.Iic (1 : Fin 3) = {0, 1} by decide]
      simp only [sum_pair (by decide : (0 : Fin 3) ≠ 1), comp_apply]
      norm_num [x₀, y₀]
    · change ∑ i ∈ Finset.Iic (2 : Fin 3), (y₀ ∘ Fin.rev) i ≤ ∑ i ∈ Finset.Iic (2 : Fin 3), x₀ i
      rw [show Finset.Iic (2 : Fin 3) = Finset.univ by decide]
      simp only [Fin.sum_univ_three, comp_apply]
      norm_num [x₀, y₀]
  · simp only [Fin.sum_univ_three, x₀, y₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [Fin.prod_univ_three, x₀, y₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Witnesses

end Convex
