module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lattice Shell Counting, Schur's Test, and Supercritical Periodic Sobolev Products

This module extends `PeriodicBox` (`PaperLib.Analysis.Sobolev.PeriodicBox.Basic` and
`PaperLib.Analysis.Sobolev.PeriodicBox.Embedding`) with lattice shell counting on `ℤᵈ`,
discrete Schur kernel bounds, and supercritical bilinear product estimates on a `d`-dimensional
rectangular box (see `PaperLib.Analysis.Sobolev.PeriodicSubcriticalProduct` for `0 < s < d / 2`):

1. **Integer lattice weights & dyadic shell counting**: defines `intNormSq k = ∑ j, (k j : ℝ) ^ 2`
   and `peetreWeight k = √(1 + intNormSq k)`, proves two-sided comparability with `sobolevWeight`,
   establishes lattice cube and Peetre ball cardinality bounds, and proves dyadic shell sum bounds
   for `peetreWeight k ^ (-p)` when `p > d` and `p < d`.
2. **Schur's test on `Fin d → ℤ`**: proves
   `∑' k, (∑' m, K k m * a (k - m) * b m) ^ 2 ≤ M₁ * M₂ * (∑' k, a k ^ 2) * (∑' k, b k ^ 2)`
   for nonnegative kernels with uniform row and column sums `≤ M₁, M₂`, as well as the split-kernel
   `ℓ²` convolution estimate `tsum_sq_kernel_split_le`.
3. **Supercritical derivative products (`2 ≤ d`, `s > d / 2`)**: defines the spatial partial
   derivative `partialDerivDown L s j : Hˢ →L[ℂ] Hˢ⁻¹`, the tame product
   `mulWithLower : Hˢ × Hʳ → Hʳ` (`0 ≤ r ≤ s`), and the derivative product
   `mulPartial hd hs j u v : Hˢ⁻¹` with quadratic bound `‖mulPartial hd hs j u v‖ ≤ C * ‖u‖ * ‖v‖`.

## Main declarations

* Lattice weights & shell counting: `PeriodicBox.intNormSq`, `PeriodicBox.peetreWeight`,
  `PeriodicBox.peetreWeight_add_le_add`, `PeriodicBox.rpow_comparable`,
  `PeriodicBox.minFreqScale`, `PeriodicBox.maxFreqScale`,
  `PeriodicBox.exists_sobolevWeight_one_bounds`,
  `PeriodicBox.sobolevWeight_rpow_peetreWeight_bounds`, `PeriodicBox.latticeCube`,
  `PeriodicBox.peetreBall`, `PeriodicBox.card_peetreBall_le_floor`,
  `PeriodicBox.card_peetreBall_le`, `PeriodicBox.dyadicShell`, `PeriodicBox.peetreTailConst`,
  `PeriodicBox.summable_peetreWeight_rpow_neg`, `PeriodicBox.tsum_peetreWeight_rpow_neg_tail_le`,
  `PeriodicBox.peetreBallConst`, `PeriodicBox.sum_peetreBall_rpow_neg_le`.
* Schur's test: `PeriodicBox.summable_schur_inner`, `PeriodicBox.summable_schur_outer`,
  `PeriodicBox.schur_test_tsum`, `PeriodicBox.tsum_sq_kernel_split_le`.
* Supercritical products: `PeriodicBox.partialDerivDown`, `PeriodicBox.norm_partialDerivDown_le`,
  `PeriodicBox.mulWithLower`, `PeriodicBox.norm_mulWithLower_le`, `PeriodicBox.mulPartial`,
  `PeriodicBox.norm_mulPartial_le`, `PeriodicBox.exists_norm_mulPartial_le`.

## References

* Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes
  and Navier-Stokes Systems*, arXiv:2111.04170 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace PeriodicBox

/-! ### 1. Lattice Geometry, Weight Equivalence, and Dyadic Shell Counting -/

section LatticeCounting

variable {d : ℕ}

/-- Squared Euclidean norm `∑ j, (k j) ^ 2` of an integer lattice vector `k : Fin d → ℤ`. -/
def intNormSq (k : Fin d → ℤ) : ℝ := ∑ j : Fin d, (k j : ℝ) ^ 2

theorem intNormSq_def (k : Fin d → ℤ) : intNormSq k = ∑ j : Fin d, (k j : ℝ) ^ 2 := by rfl

/-- `intNormSq k` is nonnegative. -/
theorem intNormSq_nonneg (k : Fin d → ℤ) : 0 ≤ intNormSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem intNormSq_zero : intNormSq (0 : Fin d → ℤ) = 0 := by simp [intNormSq_def]

@[simp] theorem intNormSq_neg (k : Fin d → ℤ) : intNormSq (-k) = intNormSq k := by
  simp [intNormSq_def]

/-- Each squared coordinate `(k j : ℝ) ^ 2` is bounded by `intNormSq k`. -/
theorem coord_sq_le_intNormSq (k : Fin d → ℤ) (j : Fin d) : (k j : ℝ) ^ 2 ≤ intNormSq k := by
  rw [intNormSq_def]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ (k i : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Unit-scale Peetre bracket `⟨k⟩ = √(1 + ∑ j, (k j) ^ 2)` on `Fin d → ℤ`. -/
def peetreWeight (k : Fin d → ℤ) : ℝ := Real.sqrt (1 + intNormSq k)

theorem peetreWeight_def (k : Fin d → ℤ) : peetreWeight k = Real.sqrt (1 + intNormSq k) := by rfl

/-- The square of `peetreWeight k` equals `1 + intNormSq k`. -/
theorem peetreWeight_sq (k : Fin d → ℤ) : peetreWeight k ^ 2 = 1 + intNormSq k :=
  Real.sq_sqrt (by linarith [intNormSq_nonneg k])

/-- `1 ≤ peetreWeight k` for every `k : Fin d → ℤ`. -/
theorem one_le_peetreWeight (k : Fin d → ℤ) : 1 ≤ peetreWeight k :=
  Real.one_le_sqrt.2 (by linarith [intNormSq_nonneg k])

/-- `peetreWeight k` is strictly positive. -/
theorem peetreWeight_pos (k : Fin d → ℤ) : 0 < peetreWeight k :=
  zero_lt_one.trans_le (one_le_peetreWeight k)

/-- `peetreWeight k` is nonnegative. -/
theorem peetreWeight_nonneg (k : Fin d → ℤ) : 0 ≤ peetreWeight k :=
  (peetreWeight_pos k).le

@[simp] theorem peetreWeight_zero : peetreWeight (0 : Fin d → ℤ) = 1 := by simp [peetreWeight_def]

@[simp] theorem peetreWeight_neg (k : Fin d → ℤ) : peetreWeight (-k) = peetreWeight k := by
  simp [peetreWeight_def]

/-- Subadditivity of `peetreWeight`: `peetreWeight (k + m) ≤ peetreWeight k + peetreWeight m`. -/
theorem peetreWeight_add_le_add (k m : Fin d → ℤ) :
    peetreWeight (k + m) ≤ peetreWeight k + peetreWeight m := by
  have hcs :
      (∑ j : Fin d, (k j : ℝ) * (m j : ℝ)) ^ 2 ≤ intNormSq k * intNormSq m :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ (k j : ℝ)) (fun j ↦ (m j : ℝ))
  have hprod :
      ∑ j : Fin d, (k j : ℝ) * (m j : ℝ) ≤ peetreWeight k * peetreWeight m := by
    have h1 :
        ∑ j : Fin d, (k j : ℝ) * (m j : ℝ) ≤ Real.sqrt (intNormSq k * intNormSq m) :=
      Real.le_sqrt_of_sq_le hcs
    have h2 : intNormSq k * intNormSq m ≤ (1 + intNormSq k) * (1 + intNormSq m) := by
      nlinarith [intNormSq_nonneg k, intNormSq_nonneg m]
    exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq
      (Real.sqrt_mul (by linarith [intNormSq_nonneg k]) _))
  have hexp :
      intNormSq (k + m) =
        intNormSq k + intNormSq m + 2 * ∑ j : Fin d, (k j : ℝ) * (m j : ℝ) := by
    simp only [intNormSq_def, Pi.add_apply, Int.cast_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [peetreWeight_def]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (peetreWeight_nonneg k) (peetreWeight_nonneg m), ?_⟩
  have hsq1 := peetreWeight_sq k
  have hsq2 := peetreWeight_sq m
  nlinarith [peetreWeight_nonneg k, peetreWeight_nonneg m]

/-- Triangle inequality for differences:
`peetreWeight (k - m) ≤ peetreWeight k + peetreWeight m`. -/
theorem peetreWeight_sub_le_add (k m : Fin d → ℤ) :
    peetreWeight (k - m) ≤ peetreWeight k + peetreWeight m := by
  simpa only [sub_eq_add_neg, peetreWeight_neg] using peetreWeight_add_le_add k (-m)

/-- Power comparability: if `0 < a ≤ b`, `0 < x`, and `a * x ≤ y ≤ b * x`, then `y ^ r` is
comparable to `x ^ r` for every `r : ℝ`. -/
theorem rpow_comparable {a b x y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x)
    (h1 : a * x ≤ y) (h2 : y ≤ b * x) (r : ℝ) :
    min (a ^ r) (b ^ r) * x ^ r ≤ y ^ r ∧ y ^ r ≤ max (a ^ r) (b ^ r) * x ^ r := by
  have hy : 0 < y := lt_of_lt_of_le (mul_pos ha hx) h1
  rcases le_total 0 r with hr | hr
  · have hlo : a ^ r * x ^ r ≤ y ^ r := by
      rw [← Real.mul_rpow ha.le hx.le]; exact Real.rpow_le_rpow (by positivity) h1 hr
    have hhi : y ^ r ≤ b ^ r * x ^ r := by
      rw [← Real.mul_rpow (ha.trans_le hab).le hx.le]; exact Real.rpow_le_rpow hy.le h2 hr
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx.le r)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le r))⟩
  · have hlo : b ^ r * x ^ r ≤ y ^ r := by
      rw [← Real.mul_rpow (ha.trans_le hab).le hx.le]; exact Real.rpow_le_rpow_of_nonpos hy h2 hr
    have hhi : y ^ r ≤ a ^ r * x ^ r := by
      rw [← Real.mul_rpow ha.le hx.le]; exact Real.rpow_le_rpow_of_nonpos (mul_pos ha hx) h1 hr
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx.le r)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le r))⟩

/-- Lower frequency scaling factor comparing `peetreWeight` to `sobolevWeight L 1`. -/
def minFreqScale (L : Fin d → ℝ) : ℝ :=
  Finset.univ.fold min (1 : ℝ) fun j ↦ min 1 (2 * Real.pi / safeLen (L j))

theorem minFreqScale_def (L : Fin d → ℝ) :
    minFreqScale L = Finset.univ.fold min (1 : ℝ) fun j ↦ min 1 (2 * Real.pi / safeLen (L j)) := by
  rfl

/-- `minFreqScale L` is strictly positive. -/
theorem minFreqScale_pos (L : Fin d → ℝ) : 0 < minFreqScale L := by
  rw [minFreqScale_def]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    have := safeLen_pos (L a)
    exact lt_min (lt_min zero_lt_one (by positivity)) ih

/-- `minFreqScale L ≤ 1`. -/
theorem minFreqScale_le_one (L : Fin d → ℝ) : minFreqScale L ≤ 1 := by
  rw [minFreqScale_def]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact (min_le_right _ _).trans ih

/-- `minFreqScale L ≤ 2 * π / safeLen (L j)` for every coordinate `j`. -/
theorem minFreqScale_le_freq_ratio (L : Fin d → ℝ) (j : Fin d) :
    minFreqScale L ≤ 2 * Real.pi / safeLen (L j) := by
  rw [minFreqScale_def]
  have hmem : ∀ s : Finset (Fin d), j ∈ s →
      s.fold min (1 : ℝ) (fun i ↦ min 1 (2 * Real.pi / safeLen (L i))) ≤
        2 * Real.pi / safeLen (L j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hj
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (ih hjs)
  exact hmem Finset.univ (Finset.mem_univ j)

/-- Upper frequency scaling factor comparing `sobolevWeight L 1` to `peetreWeight`. -/
def maxFreqScale (L : Fin d → ℝ) : ℝ :=
  Finset.univ.fold max (1 : ℝ) fun j ↦ max 1 (2 * Real.pi / safeLen (L j))

theorem maxFreqScale_def (L : Fin d → ℝ) :
    maxFreqScale L = Finset.univ.fold max (1 : ℝ) fun j ↦ max 1 (2 * Real.pi / safeLen (L j)) := by
  rfl

/-- `1 ≤ maxFreqScale L`. -/
theorem one_le_maxFreqScale (L : Fin d → ℝ) : 1 ≤ maxFreqScale L := by
  rw [maxFreqScale_def]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

/-- `2 * π / safeLen (L j) ≤ maxFreqScale L` for every coordinate `j`. -/
theorem freq_ratio_le_maxFreqScale (L : Fin d → ℝ) (j : Fin d) :
    2 * Real.pi / safeLen (L j) ≤ maxFreqScale L := by
  rw [maxFreqScale_def]
  have hmem : ∀ s : Finset (Fin d), j ∈ s →
      2 * Real.pi / safeLen (L j) ≤
        s.fold max (1 : ℝ) (fun i ↦ max 1 (2 * Real.pi / safeLen (L i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hj
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact (le_max_right 1 _).trans (le_max_left _ _)
      · exact (ih hjs).trans (le_max_right _ _)
  exact hmem Finset.univ (Finset.mem_univ j)

/-- Lower comparison `minFreqScale L * peetreWeight k ≤ sobolevWeight L 1 k`. -/
theorem minFreqScale_mul_peetreWeight_le_sobolevWeight (L : Fin d → ℝ) (k : Fin d → ℤ) :
    minFreqScale L * peetreWeight k ≤ sobolevWeight L 1 k := by
  rw [sobolevWeight_def, ← Real.sqrt_eq_rpow, peetreWeight_def,
    ← Real.sqrt_sq (minFreqScale_pos L).le,
    ← Real.sqrt_mul (sq_nonneg _) (1 + intNormSq k)]
  refine Real.sqrt_le_sqrt ?_
  have hc1 : minFreqScale L ^ 2 ≤ 1 := by
    nlinarith [minFreqScale_pos L, minFreqScale_le_one L]
  have hsum : minFreqScale L ^ 2 * intNormSq k ≤ freqSq L k := by
    rw [intNormSq_def, freqSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [freq_def]
    have hr := minFreqScale_le_freq_ratio L j
    have hp := (minFreqScale_pos L).le
    have hsq : minFreqScale L ^ 2 ≤ (2 * Real.pi / safeLen (L j)) ^ 2 := by nlinarith
    calc
      minFreqScale L ^ 2 * (k j : ℝ) ^ 2 ≤
          (2 * Real.pi / safeLen (L j)) ^ 2 * (k j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (2 * Real.pi * (k j : ℝ) / safeLen (L j)) ^ 2 := by ring
  linarith

/-- Upper comparison `sobolevWeight L 1 k ≤ maxFreqScale L * peetreWeight k`. -/
theorem sobolevWeight_le_maxFreqScale_mul_peetreWeight (L : Fin d → ℝ) (k : Fin d → ℤ) :
    sobolevWeight L 1 k ≤ maxFreqScale L * peetreWeight k := by
  have hmax_pos : 0 < maxFreqScale L := zero_lt_one.trans_le (one_le_maxFreqScale L)
  rw [sobolevWeight_def, ← Real.sqrt_eq_rpow, peetreWeight_def,
    ← Real.sqrt_sq hmax_pos.le, ← Real.sqrt_mul (sq_nonneg _) (1 + intNormSq k)]
  refine Real.sqrt_le_sqrt ?_
  have hc1 : 1 ≤ maxFreqScale L ^ 2 := by nlinarith [one_le_maxFreqScale L]
  have hsum : freqSq L k ≤ maxFreqScale L ^ 2 * intNormSq k := by
    rw [intNormSq_def, freqSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [freq_def]
    have hr := freq_ratio_le_maxFreqScale L j
    have h0 : 0 ≤ 2 * Real.pi / safeLen (L j) := by
      have := safeLen_pos (L j); positivity
    have hsq : (2 * Real.pi / safeLen (L j)) ^ 2 ≤ maxFreqScale L ^ 2 := by nlinarith
    calc
      (2 * Real.pi * (k j : ℝ) / safeLen (L j)) ^ 2 =
          (2 * Real.pi / safeLen (L j)) ^ 2 * (k j : ℝ) ^ 2 := by ring
      _ ≤ maxFreqScale L ^ 2 * (k j : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  linarith

/-- For any positive side lengths `L : Fin d → ℝ`, there exist positive constants `c₁, c₂ > 0`
such that `c₁ * peetreWeight k ≤ sobolevWeight L 1 k ≤ c₂ * peetreWeight k` for all `k`. -/
theorem exists_sobolevWeight_one_bounds {L : Fin d → ℝ} (_hL : ∀ j, 0 < L j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k : Fin d → ℤ, c₁ * peetreWeight k ≤ sobolevWeight L 1 k ∧
        sobolevWeight L 1 k ≤ c₂ * peetreWeight k :=
  ⟨minFreqScale L, maxFreqScale L, minFreqScale_pos L,
    zero_lt_one.trans_le (one_le_maxFreqScale L),
    fun k ↦ ⟨minFreqScale_mul_peetreWeight_le_sobolevWeight L k,
      sobolevWeight_le_maxFreqScale_mul_peetreWeight L k⟩⟩

private theorem sobolevWeight_eq_one_rpow (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L s k = sobolevWeight L 1 k ^ s := by
  rw [sobolevWeight_def, sobolevWeight_def,
    ← Real.rpow_mul (by linarith [freqSq_nonneg L k]), one_div, inv_mul_eq_div]

/-- Explicit two-sided power comparability between `sobolevWeight L s k` and
`peetreWeight k ^ s`. -/
theorem sobolevWeight_rpow_peetreWeight_bounds (L : Fin d → ℝ) (s : ℝ) (k : Fin d → ℤ) :
    min (minFreqScale L ^ s) (maxFreqScale L ^ s) * peetreWeight k ^ s ≤ sobolevWeight L s k ∧
      sobolevWeight L s k ≤ max (minFreqScale L ^ s) (maxFreqScale L ^ s) * peetreWeight k ^ s := by
  have ha := minFreqScale_pos L
  have hab : minFreqScale L ≤ maxFreqScale L :=
    (minFreqScale_le_one L).trans (one_le_maxFreqScale L)
  rw [sobolevWeight_eq_one_rpow]
  exact rpow_comparable ha hab (peetreWeight_pos k)
    (minFreqScale_mul_peetreWeight_le_sobolevWeight L k)
    (sobolevWeight_le_maxFreqScale_mul_peetreWeight L k) s

/-- The symmetric integer lattice cube `{k : Fin d → ℤ | ∀ j, |k j| ≤ M}`. -/
def latticeCube (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)

theorem latticeCube_def (d M : ℕ) :
    latticeCube d M = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ) := by rfl

@[simp] theorem mem_latticeCube {M : ℕ} {k : Fin d → ℤ} :
    k ∈ latticeCube d M ↔ ∀ j, |k j| ≤ M := by
  simp only [latticeCube_def, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[simp] theorem card_latticeCube (d M : ℕ) : (latticeCube d M).card = (2 * M + 1) ^ d := by
  rw [latticeCube_def, Fintype.card_piFinset_const, Int.card_Icc]; congr 1; omega

/-- The finite set of integer lattice vectors with `peetreWeight k ≤ R`. -/
def peetreBall (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) :=
  (latticeCube d ⌊R⌋₊).filter fun k ↦ peetreWeight k ≤ R

theorem peetreBall_def (d : ℕ) (R : ℝ) :
    peetreBall d R = (latticeCube d ⌊R⌋₊).filter fun k ↦ peetreWeight k ≤ R := by rfl

private theorem mem_latticeCube_floor_of_peetreWeight_le {R : ℝ} {k : Fin d → ℤ}
    (hk : peetreWeight k ≤ R) : k ∈ latticeCube d ⌊R⌋₊ := by
  have hR : 0 ≤ R := (peetreWeight_nonneg k).trans hk
  rw [mem_latticeCube]; intro j
  have hsq : (k j : ℝ) ^ 2 ≤ R ^ 2 := by
    have h1 : (k j : ℝ) ^ 2 ≤ 1 + intNormSq k := by linarith [coord_sq_le_intNormSq k j]
    have h2 : 1 + intNormSq k ≤ R ^ 2 := by
      rw [← peetreWeight_sq]; exact pow_le_pow_left₀ (peetreWeight_nonneg k) hk 2
    exact h1.trans h2
  have habs : |(k j : ℝ)| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt hsq
  have hnat : (k j).natAbs ≤ ⌊R⌋₊ := by
    rw [Nat.le_floor_iff hR, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact habs
  rw [← Int.natCast_natAbs]; exact_mod_cast hnat

/-- Membership in `peetreBall d R` for `0 ≤ R` characterizes `peetreWeight k ≤ R`. -/
theorem mem_peetreBall {R : ℝ} (_hR : 0 ≤ R) {k : Fin d → ℤ} :
    k ∈ peetreBall d R ↔ peetreWeight k ≤ R := by
  rw [peetreBall_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨mem_latticeCube_floor_of_peetreWeight_le hk, hk⟩⟩

/-- Lattice ball cardinality bound in terms of `⌊R⌋₊`:
`(peetreBall d R).card ≤ (2 * ⌊R⌋₊ + 1) ^ d`. -/
theorem card_peetreBall_le_floor (d : ℕ) (R : ℝ) :
    (peetreBall d R).card ≤ (2 * ⌊R⌋₊ + 1) ^ d :=
  (Finset.card_filter_le _ _).trans_eq (card_latticeCube d ⌊R⌋₊)

/-- Lattice ball cardinality bound for `R ≥ 1`: `#(peetreBall d R) ≤ 3 ^ d * R ^ d`. -/
theorem card_peetreBall_le (d : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ((peetreBall d R).card : ℝ) ≤ 3 ^ d * R ^ d := by
  have hfloor : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (zero_le_one.trans hR)
  have hcard : ((peetreBall d R).card : ℝ) ≤ ((2 * ⌊R⌋₊ + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast card_peetreBall_le_floor d R
  calc
    ((peetreBall d R).card : ℝ) ≤ (2 * (⌊R⌋₊ : ℝ) + 1) ^ d := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcard
    _ ≤ (3 * R) ^ d := by gcongr; linarith
    _ = 3 ^ d * R ^ d := mul_pow 3 R d

/-- The `n`-th dyadic shell `{k : Fin d → ℤ | R * 2 ^ n ≤ peetreWeight k < R * 2 ^ (n + 1)}`. -/
def dyadicShell (d : ℕ) (R : ℝ) (n : ℕ) : Finset (Fin d → ℤ) :=
  (latticeCube d ⌊R * 2 ^ (n + 1)⌋₊).filter fun k ↦
    R * 2 ^ n ≤ peetreWeight k ∧ peetreWeight k < R * 2 ^ (n + 1)

theorem dyadicShell_def (d : ℕ) (R : ℝ) (n : ℕ) :
    dyadicShell d R n =
      (latticeCube d ⌊R * 2 ^ (n + 1)⌋₊).filter fun k ↦
        R * 2 ^ n ≤ peetreWeight k ∧ peetreWeight k < R * 2 ^ (n + 1) := by rfl

/-- Membership in `dyadicShell d R n` when `0 ≤ R`. -/
theorem mem_dyadicShell {R : ℝ} (_hR : 0 ≤ R) (n : ℕ) {k : Fin d → ℤ} :
    k ∈ dyadicShell d R n ↔ R * 2 ^ n ≤ peetreWeight k ∧ peetreWeight k < R * 2 ^ (n + 1) := by
  rw [dyadicShell_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun hk ↦ ⟨mem_latticeCube_floor_of_peetreWeight_le hk.2.le, hk⟩⟩

private theorem card_dyadicShell_le (d : ℕ) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ((dyadicShell d R n).card : ℝ) ≤ 6 ^ d * R ^ d * ((2 : ℝ) ^ d) ^ n := by
  have hsub : dyadicShell d R n ⊆ peetreBall d (R * 2 ^ (n + 1)) := by
    intro k hk
    rw [mem_dyadicShell (zero_le_one.trans hR)] at hk
    rw [mem_peetreBall (by positivity)]
    exact hk.2.le
  have hR2 : 1 ≤ R * (2 : ℝ) ^ (n + 1) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ one_le_two
    nlinarith
  have h6 : (6 : ℝ) ^ d = 3 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  calc
    ((dyadicShell d R n).card : ℝ) ≤ ((peetreBall d (R * 2 ^ (n + 1))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ 3 ^ d * (R * (2 : ℝ) ^ (n + 1)) ^ d := card_peetreBall_le d hR2
    _ = 6 ^ d * R ^ d * ((2 : ℝ) ^ d) ^ n := by
      rw [h6, mul_pow, pow_succ, mul_pow, ← pow_mul, _root_.mul_comm n d, pow_mul]
      ring

private theorem exists_dyadic_bracket {X : ℝ} (hX : 1 ≤ X) :
    ∃ N : ℕ, (2 : ℝ) ^ N ≤ X ∧ X < (2 : ℝ) ^ (N + 1) := by
  have hex : ∃ m : ℕ, X < (2 : ℝ) ^ m := pow_unbounded_of_one_lt X one_lt_two
  classical
  have hm_spec : X < (2 : ℝ) ^ (Nat.find hex) := Nat.find_spec hex
  have hm_pos : 0 < Nat.find hex := by
    by_contra h0
    have h0' : Nat.find hex = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', pow_zero] at hm_spec
    linarith
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [hN] at hm_spec
  refine ⟨N, ?_, hm_spec⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min hex (by omega) hlt

private theorem exists_mem_dyadicShell {R : ℝ} (hR : 1 ≤ R) {k : Fin d → ℤ}
    (hk : R ≤ peetreWeight k) : ∃ n : ℕ, k ∈ dyadicShell d R n := by
  obtain ⟨n, hn1, hn2⟩ := exists_dyadic_bracket
    ((one_le_div (zero_lt_one.trans_le hR)).2 hk)
  rw [le_div_iff₀ (zero_lt_one.trans_le hR), _root_.mul_comm _ R] at hn1
  rw [div_lt_iff₀ (zero_lt_one.trans_le hR), _root_.mul_comm _ R] at hn2
  exact ⟨n, (mem_dyadicShell (zero_le_one.trans hR) n).2 ⟨hn1, hn2⟩⟩

private theorem dyadicShell_pairwiseDisjoint {R : ℝ} (hR : 0 ≤ R) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dyadicShell d R) := by
  intro m _ n _ hmn
  refine Finset.disjoint_left.2 fun k hkm hkn ↦ ?_
  rw [mem_dyadicShell hR] at hkm hkn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hlt
    have : R * (2 : ℝ) ^ (m + 1) ≤ R * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow hR
    linarith [hkm.2, hkn.1]
  · have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hgt
    have : R * (2 : ℝ) ^ (n + 1) ≤ R * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hpow hR
    linarith [hkn.2, hkm.1]

/-- Dyadic tail constant `6 ^ d * (1 - 2 ^ (d - p))⁻¹` for `p > d`. -/
def peetreTailConst (d : ℕ) (p : ℝ) : ℝ :=
  6 ^ d * (1 - (2 : ℝ) ^ ((d : ℝ) - p))⁻¹

theorem peetreTailConst_def (d : ℕ) (p : ℝ) :
    peetreTailConst d p = 6 ^ d * (1 - (2 : ℝ) ^ ((d : ℝ) - p))⁻¹ := by rfl

/-- `peetreTailConst d p` is strictly positive whenever `p > d`. -/
theorem peetreTailConst_pos (d : ℕ) {p : ℝ} (hp : (d : ℝ) < p) : 0 < peetreTailConst d p := by
  have hlt : (2 : ℝ) ^ ((d : ℝ) - p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rw [peetreTailConst_def]; positivity

private theorem sum_dyadicShell_rpow_neg_le {p : ℝ} (hp : 0 ≤ p) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∑ k ∈ dyadicShell d R n, peetreWeight k ^ (-p) ≤
      6 ^ d * R ^ ((d : ℝ) - p) * ((2 : ℝ) ^ ((d : ℝ) - p)) ^ n := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hterm :
      ∑ k ∈ dyadicShell d R n, peetreWeight k ^ (-p) ≤
        ((dyadicShell d R n).card : ℝ) * (R * (2 : ℝ) ^ n) ^ (-p) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
    rw [mem_dyadicShell (zero_le_one.trans hR)] at hk
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hk.1 (by linarith)
  refine hterm.trans ?_
  calc
    ((dyadicShell d R n).card : ℝ) * (R * (2 : ℝ) ^ n) ^ (-p) ≤
        (6 ^ d * R ^ d * ((2 : ℝ) ^ d) ^ n) * (R * (2 : ℝ) ^ n) ^ (-p) :=
      mul_le_mul_of_nonneg_right (card_dyadicShell_le d hR n) (by positivity)
    _ = 6 ^ d * R ^ ((d : ℝ) - p) * ((2 : ℝ) ^ ((d : ℝ) - p)) ^ n := by
      rw [Real.mul_rpow hRpos.le (by positivity), ← pow_mul (2 : ℝ) d n,
        ← Real.rpow_natCast R d, ← Real.rpow_natCast (2 : ℝ) (d * n),
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - p)) n,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, Nat.cast_mul,
        sub_eq_add_neg, Real.rpow_add hRpos]
      calc
        6 ^ d * R ^ (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) * (n : ℝ)) *
            (R ^ (-p) * (2 : ℝ) ^ ((n : ℝ) * -p)) =
            6 ^ d * (R ^ (d : ℝ) * R ^ (-p)) *
              ((2 : ℝ) ^ ((d : ℝ) * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * -p)) := by ring
        _ = 6 ^ d * (R ^ (d : ℝ) * R ^ (-p)) * (2 : ℝ) ^ (((d : ℝ) + -p) * (n : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 2; ring

/-- Tail bound
`∑' k with R ≤ peetreWeight k, peetreWeight k ^ (-p) ≤ peetreTailConst d p * R ^ (d - p)`
for `p > d` and `R ≥ 1`. -/
theorem tsum_peetreWeight_rpow_neg_tail_le {p : ℝ} (hp : (d : ℝ) < p) {R : ℝ} (hR : 1 ≤ R) :
    (Summable fun k : {k : Fin d → ℤ // R ≤ peetreWeight k} ↦ peetreWeight k.val ^ (-p)) ∧
      ∑' k : {k : Fin d → ℤ // R ≤ peetreWeight k}, peetreWeight k.val ^ (-p) ≤
        peetreTailConst d p * R ^ ((d : ℝ) - p) := by
  have hp0 : 0 ≤ p := (Nat.cast_nonneg d).trans hp.le
  have hr_lt : (2 : ℝ) ^ ((d : ℝ) - p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable fun n : ℕ ↦ 6 ^ d * R ^ ((d : ℝ) - p) * ((2 : ℝ) ^ ((d : ℝ) - p)) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  let S (n : ℕ) : Finset {k : Fin d → ℤ // R ≤ peetreWeight k} :=
    (dyadicShell d R n).subtype fun k ↦ R ≤ peetreWeight k
  have hS_disj : (Set.univ : Set ℕ).PairwiseDisjoint S := by
    intro m _ n _ hmn
    refine Finset.disjoint_left.2 fun x hxm hxn ↦ ?_
    simp only [S, Finset.mem_subtype] at hxm hxn
    exact Finset.disjoint_left.1 (dyadicShell_pairwiseDisjoint (zero_le_one.trans hR)
      (Set.mem_univ m) (Set.mem_univ n) hmn) hxm hxn
  have hS_cover : ∀ x : {k : Fin d → ℤ // R ≤ peetreWeight k}, ∃ n : ℕ, x ∈ S n := by
    intro x
    obtain ⟨n, hn⟩ := exists_mem_dyadicShell hR x.property
    exact ⟨n, Finset.mem_subtype.2 hn⟩
  have hS_sum (n : ℕ) :
      ∑ x ∈ S n, peetreWeight x.val ^ (-p) ≤
        6 ^ d * R ^ ((d : ℝ) - p) * ((2 : ℝ) ^ ((d : ℝ) - p)) ^ n := by
    have hsub :
        ∑ x ∈ S n, peetreWeight x.val ^ (-p) ≤ ∑ k ∈ dyadicShell d R n, peetreWeight k ^ (-p) :=
      (Finset.sum_map (S n) (Function.Embedding.subtype _)
        (fun k ↦ peetreWeight k ^ (-p))).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ by
            rcases Finset.mem_map.1 hk with ⟨y, hy, rfl⟩
            exact (Finset.mem_subtype.1 hy : y.val ∈ dyadicShell d R n))
          (fun _ _ _ ↦ Real.rpow_nonneg (peetreWeight_nonneg _) _))
    exact hsub.trans (sum_dyadicShell_rpow_neg_le hp0 hR n)
  have hF_le (F : Finset {k : Fin d → ℤ // R ≤ peetreWeight k}) :
      ∑ x ∈ F, peetreWeight x.val ^ (-p) ≤
        ∑' n : ℕ, 6 ^ d * R ^ ((d : ℝ) - p) * ((2 : ℝ) ^ ((d : ℝ) - p)) ^ n := by
    classical
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ F, ∃ n < N, x ∈ S n := by
      induction F using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | @insert a F' _ ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        obtain ⟨n₀, hn₀⟩ := hS_cover a
        refine ⟨max N₁ (n₀ + 1), fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact ⟨n₀, lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _), hn₀⟩
        · obtain ⟨n, hn, hxn⟩ := hN₁ x hx'
          exact ⟨n, lt_of_lt_of_le hn (le_max_left _ _), hxn⟩
    have hF_sub : F ⊆ (Finset.range N).biUnion S := by
      intro x hx
      obtain ⟨n, hn, hxn⟩ := hN x hx
      exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 hn, hxn⟩
    calc
      ∑ x ∈ F, peetreWeight x.val ^ (-p) ≤
          ∑ x ∈ (Finset.range N).biUnion S, peetreWeight x.val ^ (-p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub
          fun _ _ _ ↦ Real.rpow_nonneg (peetreWeight_nonneg _) _
      _ = ∑ n ∈ Finset.range N, ∑ x ∈ S n, peetreWeight x.val ^ (-p) :=
        Finset.sum_biUnion fun m _ n _ hmn ↦ hS_disj (Set.mem_univ m) (Set.mem_univ n) hmn
      _ ≤ ∑ n ∈ Finset.range N, 6 ^ d * R ^ ((d : ℝ) - p) * ((2 : ℝ) ^ ((d : ℝ) - p)) ^ n :=
        Finset.sum_le_sum fun n _ ↦ hS_sum n
      _ ≤ ∑' n : ℕ, 6 ^ d * R ^ ((d : ℝ) - p) * ((2 : ℝ) ^ ((d : ℝ) - p)) ^ n :=
        hgeom.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  have hsum_all :
      Summable fun x : {k : Fin d → ℤ // R ≤ peetreWeight k} ↦ peetreWeight x.val ^ (-p) :=
    summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (peetreWeight_nonneg _) _) hF_le
  refine ⟨hsum_all, (hsum_all.tsum_le_of_sum_le hF_le).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt, peetreTailConst_def]
  ring

/-- For `p > d`, `peetreWeight k ^ (-p)` is summable over `Fin d → ℤ`. -/
theorem summable_peetreWeight_rpow_neg {p : ℝ} (hp : (d : ℝ) < p) :
    Summable fun k : Fin d → ℤ ↦ peetreWeight k ^ (-p) := by
  have h := (tsum_peetreWeight_rpow_neg_tail_le (d := d) hp le_rfl).1
  exact (Equiv.subtypeUnivEquiv one_le_peetreWeight).summable_iff.1 h

/-- Dyadic ball constant for `p < d`. -/
def peetreBallConst (d : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 0 then 3 ^ d
  else 6 ^ d * (2 : ℝ) ^ ((d : ℝ) - p) / ((2 : ℝ) ^ ((d : ℝ) - p) - 1)

theorem peetreBallConst_def (d : ℕ) (p : ℝ) :
    peetreBallConst d p =
      if p ≤ 0 then 3 ^ d
      else 6 ^ d * (2 : ℝ) ^ ((d : ℝ) - p) / ((2 : ℝ) ^ ((d : ℝ) - p) - 1) := by rfl

/-- `peetreBallConst d p` is strictly positive whenever `p < d`. -/
theorem peetreBallConst_pos (d : ℕ) {p : ℝ} (hp : p < (d : ℝ)) : 0 < peetreBallConst d p := by
  rw [peetreBallConst_def]
  split_ifs with hp0
  · positivity
  · have hgt : 1 < (2 : ℝ) ^ ((d : ℝ) - p) := Real.one_lt_rpow one_lt_two (by linarith)
    have hsub : 0 < (2 : ℝ) ^ ((d : ℝ) - p) - 1 := by linarith
    positivity

/-- Ball sum bound `∑ k ∈ peetreBall d R, peetreWeight k ^ (-p) ≤ peetreBallConst d p * R ^ (d - p)`
for `p < d` and `R ≥ 1`. -/
theorem sum_peetreBall_rpow_neg_le {p : ℝ} (hp : p < (d : ℝ)) {R : ℝ} (hR : 1 ≤ R) :
    ∑ k ∈ peetreBall d R, peetreWeight k ^ (-p) ≤ peetreBallConst d p * R ^ ((d : ℝ) - p) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  rw [peetreBallConst_def]
  split_ifs with hp0
  · have hle :
        ∑ k ∈ peetreBall d R, peetreWeight k ^ (-p) ≤
          ((peetreBall d R).card : ℝ) * R ^ (-p) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
      rw [mem_peetreBall (zero_le_one.trans hR)] at hk
      exact Real.rpow_le_rpow (peetreWeight_nonneg k) hk (by linarith)
    refine hle.trans ?_
    calc
      ((peetreBall d R).card : ℝ) * R ^ (-p) ≤ (3 ^ d * R ^ d) * R ^ (-p) :=
        mul_le_mul_of_nonneg_right (card_peetreBall_le d hR) (by positivity)
      _ = 3 ^ d * (R ^ (d : ℝ) * R ^ (-p)) := by rw [Real.rpow_natCast]; ring
      _ = 3 ^ d * R ^ ((d : ℝ) - p) := by rw [← Real.rpow_add hRpos, sub_eq_add_neg]
  · push Not at hp0
    obtain ⟨N, hN_le, hm_spec⟩ := exists_dyadic_bracket hR
    have hcov : peetreBall d R ⊆ (Finset.range (N + 1)).biUnion (dyadicShell d 1) := by
      intro k hk
      rw [mem_peetreBall (zero_le_one.trans hR)] at hk
      obtain ⟨n, hn⟩ := exists_mem_dyadicShell (d := d) le_rfl (one_le_peetreWeight k)
      refine Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 ?_, hn⟩
      rw [mem_dyadicShell zero_le_one, one_mul, one_mul] at hn
      by_contra hge
      push Not at hge
      have hpow : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hge
      linarith [hk, hm_spec, hn.1, hpow]
    set r : ℝ := (2 : ℝ) ^ ((d : ℝ) - p)
    have hr_gt : 1 < r := Real.one_lt_rpow one_lt_two (by linarith)
    have hr_sub : 0 < r - 1 := by linarith
    calc
      ∑ k ∈ peetreBall d R, peetreWeight k ^ (-p) ≤
          ∑ k ∈ (Finset.range (N + 1)).biUnion (dyadicShell d 1), peetreWeight k ^ (-p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov
          fun _ _ _ ↦ Real.rpow_nonneg (peetreWeight_nonneg _) _
      _ = ∑ n ∈ Finset.range (N + 1), ∑ k ∈ dyadicShell d 1 n, peetreWeight k ^ (-p) :=
        Finset.sum_biUnion fun a _ b _ hab ↦
          dyadicShell_pairwiseDisjoint zero_le_one (Set.mem_univ a) (Set.mem_univ b) hab
      _ ≤ ∑ n ∈ Finset.range (N + 1), 6 ^ d * 1 ^ ((d : ℝ) - p) * r ^ n :=
        Finset.sum_le_sum fun n _ ↦ sum_dyadicShell_rpow_neg_le hp0.le le_rfl n
      _ = 6 ^ d * ∑ n ∈ Finset.range (N + 1), r ^ n := by
        simp only [Real.one_rpow, mul_one, ← Finset.mul_sum]
      _ = 6 ^ d * ((r ^ (N + 1) - 1) / (r - 1)) := by
        rw [geom_sum_eq hr_gt.ne']
      _ ≤ 6 ^ d * (r * r ^ N / (r - 1)) := by
        gcongr
        rw [pow_succ']
        linarith
      _ = (6 ^ d * r / (r - 1)) * r ^ N := by ring
      _ ≤ (6 ^ d * r / (r - 1)) * R ^ ((d : ℝ) - p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hrN : r ^ N = ((2 : ℝ) ^ N) ^ ((d : ℝ) - p) := by
          simp only [r, ← Real.rpow_natCast _ N, ← Real.rpow_mul zero_le_two]
          congr 1; ring
        rw [hrN]
        exact Real.rpow_le_rpow (by positivity) hN_le (by linarith)

end LatticeCounting

/-! ### 2. Schur's Test on `Fin d → ℤ` -/

section SchurTest

variable {d : ℕ}

private theorem tsum_mul_le_sqrt_mul_sqrt {f g : (Fin d → ℤ) → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hg_nn : ∀ i, 0 ≤ g i)
    (hf2 : Summable fun i ↦ f i ^ 2) (hg2 : Summable fun i ↦ g i ^ 2) :
    ∑' i, f i * g i ≤ Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (f := f) (g := g) Real.HolderConjugate.two_two hf_nn hg_nn
    (by simpa only [Real.rpow_two] using hf2)
    (by simpa only [Real.rpow_two] using hg2)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hcs

private theorem tsum_mul_sq_le_tsum_sq_mul_tsum_sq {f g : (Fin d → ℤ) → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hg_nn : ∀ i, 0 ≤ g i)
    (hf2 : Summable fun i ↦ f i ^ 2) (hg2 : Summable fun i ↦ g i ^ 2) :
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  calc
    (∑' i, f i * g i) ^ 2 ≤
        (Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg fun i ↦ mul_nonneg (hf_nn i) (hg_nn i))
        (tsum_mul_le_sqrt_mul_sqrt hf_nn hg_nn hf2 hg2) 2
    _ = (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]

/-- Inner summability for Schur's test on `Fin d → ℤ`. -/
theorem summable_schur_inner {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {a b : (Fin d → ℤ) → ℝ} (hK_nn : ∀ k m, 0 ≤ K k m)
    (hK_row_sum : ∀ k, Summable fun m ↦ K k m)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) (k : Fin d → ℤ) :
    Summable fun m ↦ K k m * a (k - m) * b m := by
  let C := (∑' n, a n ^ 2 + ∑' n, b n ^ 2) / 2
  refine ((hK_row_sum k).mul_left C).of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nn k m)]
  have hab : |a (k - m)| * |b m| ≤ (a (k - m) ^ 2 + b m ^ 2) / 2 := by
    nlinarith [sq_nonneg (|a (k - m)| - |b m|), sq_abs (a (k - m)), sq_abs (b m)]
  have ha_le : a (k - m) ^ 2 ≤ ∑' n, a n ^ 2 :=
    ha.le_tsum (k - m) fun _ _ ↦ sq_nonneg _
  have hb_le : b m ^ 2 ≤ ∑' n, b n ^ 2 :=
    hb.le_tsum m fun _ _ ↦ sq_nonneg _
  have hle : |a (k - m)| * |b m| ≤ C := by dsimp only [C]; linarith
  calc
    K k m * |a (k - m)| * |b m| = K k m * (|a (k - m)| * |b m|) := by ring
    _ ≤ K k m * C := mul_le_mul_of_nonneg_left hle (hK_nn k m)
    _ = C * K k m := _root_.mul_comm _ _

private theorem schur_pointwise_sq_le {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {M₁ : ℝ}
    {a b : (Fin d → ℤ) → ℝ} (hK_nn : ∀ k m, 0 ≤ K k m)
    (hK_row_sum : ∀ k, Summable fun m ↦ K k m) (hK_row : ∀ k, ∑' m, K k m ≤ M₁)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) (k : Fin d → ℤ) :
    (∑' m, K k m * a (k - m) * b m) ^ 2 ≤ M₁ * ∑' m, K k m * a (k - m) ^ 2 * b m ^ 2 := by
  have hsq2 : (fun m ↦ (Real.sqrt (K k m) * |a (k - m)| * |b m|) ^ 2) =
      fun m ↦ K k m * a (k - m) ^ 2 * b m ^ 2 := by
    ext m; rw [mul_pow, mul_pow, Real.sq_sqrt (hK_nn k m), sq_abs, sq_abs]
  have hsum2 : Summable fun m ↦ K k m * a (k - m) ^ 2 * b m ^ 2 := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (mul_nonneg (hK_nn k m) (sq_nonneg _)) (sq_nonneg _))
      (fun m ↦ ?_) ((hK_row_sum k).mul_left ((∑' n, a n ^ 2) * (∑' n, b n ^ 2)))
    have ha_le : a (k - m) ^ 2 ≤ ∑' n, a n ^ 2 := ha.le_tsum (k - m) fun _ _ ↦ sq_nonneg _
    have hb_le : b m ^ 2 ≤ ∑' n, b n ^ 2 := hb.le_tsum m fun _ _ ↦ sq_nonneg _
    calc
      K k m * a (k - m) ^ 2 * b m ^ 2 = K k m * (a (k - m) ^ 2 * b m ^ 2) := by ring
      _ ≤ K k m * ((∑' n, a n ^ 2) * (∑' n, b n ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha_le hb_le (sq_nonneg _)
          (tsum_nonneg fun _ ↦ sq_nonneg _)) (hK_nn k m)
      _ = _ := _root_.mul_comm _ _
  have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq
    (fun m ↦ Real.sqrt_nonneg (K k m))
    (fun m ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg (K k m)) (abs_nonneg _)) (abs_nonneg _))
    (by simpa [Real.sq_sqrt (hK_nn k _)] using hK_row_sum k) (by rw [hsq2]; exact hsum2)
  have hprod : (fun m ↦ Real.sqrt (K k m) * (Real.sqrt (K k m) * |a (k - m)| * |b m|)) =
      fun m ↦ K k m * |a (k - m)| * |b m| := by
    ext m
    calc
      Real.sqrt (K k m) * (Real.sqrt (K k m) * |a (k - m)| * |b m|) =
          (Real.sqrt (K k m) * Real.sqrt (K k m)) * |a (k - m)| * |b m| := by ring
      _ = K k m * |a (k - m)| * |b m| := by rw [Real.mul_self_sqrt (hK_nn k m)]
  have hsq1 : (fun m ↦ Real.sqrt (K k m) ^ 2) = fun m ↦ K k m := by
    ext m; exact Real.sq_sqrt (hK_nn k m)
  rw [hprod, hsq1, hsq2] at hcs
  have htri : |∑' m, K k m * a (k - m) * b m| ≤ ∑' m, K k m * |a (k - m)| * |b m| := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn k _)] using
      norm_tsum_le_tsum_norm (summable_schur_inner hK_nn hK_row_sum ha hb k).norm
  have hsq_le : (∑' m, K k m * a (k - m) * b m) ^ 2 ≤ (∑' m, K k m * |a (k - m)| * |b m|) ^ 2 := by
    rw [← sq_abs (∑' m, K k m * a (k - m) * b m)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  exact hsq_le.trans (hcs.trans (mul_le_mul_of_nonneg_right (hK_row k)
    (tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (hK_nn k m) (sq_nonneg _)) (sq_nonneg _))))

private theorem schur_col_bound {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {M₂ : ℝ}
    {a b : (Fin d → ℤ) → ℝ} (hK_nn : ∀ k m, 0 ≤ K k m)
    (hK_col_sum : ∀ m, Summable fun k ↦ K k m) (hK_col : ∀ m, ∑' k, K k m ≤ M₂)
    (ha : Summable fun k ↦ a k ^ 2) (m : Fin d → ℤ) :
    Summable (fun k ↦ K k m * a (k - m) ^ 2 * b m ^ 2) ∧
      ∑' k, K k m * a (k - m) ^ 2 * b m ^ 2 ≤ M₂ * (∑' n, a n ^ 2) * b m ^ 2 := by
  have hpt (k : Fin d → ℤ) :
      K k m * a (k - m) ^ 2 * b m ^ 2 ≤ ((∑' n, a n ^ 2) * b m ^ 2) * K k m := by
    have ha_le : a (k - m) ^ 2 ≤ ∑' n, a n ^ 2 := ha.le_tsum (k - m) fun _ _ ↦ sq_nonneg _
    calc
      K k m * a (k - m) ^ 2 * b m ^ 2 = (a (k - m) ^ 2 * b m ^ 2) * K k m := by ring
      _ ≤ ((∑' n, a n ^ 2) * b m ^ 2) * K k m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le (sq_nonneg _)) (hK_nn k m)
  have hsum : Summable fun k ↦ K k m * a (k - m) ^ 2 * b m ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (hK_nn k m) (sq_nonneg _)) (sq_nonneg _))
      hpt ((hK_col_sum m).mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum hpt ((hK_col_sum m).mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  calc
    (∑' n, a n ^ 2) * b m ^ 2 * ∑' k, K k m ≤ (∑' n, a n ^ 2) * b m ^ 2 * M₂ :=
      mul_le_mul_of_nonneg_left (hK_col m) (by positivity)
    _ = M₂ * (∑' n, a n ^ 2) * b m ^ 2 := by ring

private theorem schur_test_aux {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {M₁ M₂ : ℝ}
    {a b : (Fin d → ℤ) → ℝ} (hK_nn : ∀ k m, 0 ≤ K k m) (hM₁ : 0 ≤ M₁)
    (hK_row_sum : ∀ k, Summable fun m ↦ K k m) (hK_row : ∀ k, ∑' m, K k m ≤ M₁)
    (hK_col_sum : ∀ m, Summable fun k ↦ K k m) (hK_col : ∀ m, ∑' k, K k m ≤ M₂)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    (Summable fun k ↦ (∑' m, K k m * a (k - m) * b m) ^ 2) ∧
      ∑' k, (∑' m, K k m * a (k - m) * b m) ^ 2 ≤
        M₁ * M₂ * (∑' k, a k ^ 2) * (∑' k, b k ^ 2) := by
  have hcol_outer : Summable fun m ↦ ∑' k, K k m * a (k - m) ^ 2 * b m ^ 2 :=
    Summable.of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (hK_nn k m) (sq_nonneg _)) (sq_nonneg _))
      (fun m ↦ (schur_col_bound hK_nn hK_col_sum hK_col ha m).2) (hb.mul_left _)
  have hswap : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      K p.2 p.1 * a (p.2 - p.1) ^ 2 * b p.1 ^ 2 :=
    (summable_prod_of_nonneg fun p ↦
      mul_nonneg (mul_nonneg (hK_nn p.2 p.1) (sq_nonneg _)) (sq_nonneg _)).2
      ⟨fun m ↦ (schur_col_bound hK_nn hK_col_sum hK_col ha m).1, hcol_outer⟩
  have hprod : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      K p.1 p.2 * a (p.1 - p.2) ^ 2 * b p.2 ^ 2 :=
    (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.1 hswap
  have hrow_outer : Summable fun k ↦ ∑' m, K k m * a (k - m) ^ 2 * b m ^ 2 :=
    ((summable_prod_of_nonneg fun p ↦
      mul_nonneg (mul_nonneg (hK_nn p.1 p.2) (sq_nonneg _)) (sq_nonneg _)).1 hprod).2
  have houter : Summable fun k ↦ (∑' m, K k m * a (k - m) * b m) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (schur_pointwise_sq_le hK_nn hK_row_sum hK_row ha hb) (hrow_outer.mul_left M₁)
  refine ⟨houter, ?_⟩
  calc
    ∑' k, (∑' m, K k m * a (k - m) * b m) ^ 2 ≤
        ∑' k, M₁ * ∑' m, K k m * a (k - m) ^ 2 * b m ^ 2 :=
      houter.tsum_le_tsum (schur_pointwise_sq_le hK_nn hK_row_sum hK_row ha hb)
        (hrow_outer.mul_left M₁)
    _ = M₁ * ∑' k, ∑' m, K k m * a (k - m) ^ 2 * b m ^ 2 := tsum_mul_left
    _ = M₁ * ∑' m, ∑' k, K k m * a (k - m) ^ 2 * b m ^ 2 := by
      rw [Summable.tsum_comm (f := fun k m ↦ K k m * a (k - m) ^ 2 * b m ^ 2) hprod]
    _ ≤ M₁ * ∑' m, M₂ * (∑' n, a n ^ 2) * b m ^ 2 :=
      mul_le_mul_of_nonneg_left (hcol_outer.tsum_le_tsum
        (fun m ↦ (schur_col_bound hK_nn hK_col_sum hK_col ha m).2) (hb.mul_left _)) hM₁
    _ = M₁ * M₂ * (∑' k, a k ^ 2) * (∑' k, b k ^ 2) := by rw [tsum_mul_left]; ring

/-- Outer summability for Schur's test on `Fin d → ℤ`. -/
theorem summable_schur_outer {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {M₁ M₂ : ℝ}
    {a b : (Fin d → ℤ) → ℝ} (hK_nn : ∀ k m, 0 ≤ K k m)
    (hK_row_sum : ∀ k, Summable fun m ↦ K k m) (hK_row : ∀ k, ∑' m, K k m ≤ M₁)
    (hK_col_sum : ∀ m, Summable fun k ↦ K k m) (hK_col : ∀ m, ∑' k, K k m ≤ M₂)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    Summable fun k ↦ (∑' m, K k m * a (k - m) * b m) ^ 2 :=
  (schur_test_aux hK_nn ((tsum_nonneg fun m ↦ hK_nn 0 m).trans (hK_row 0))
    hK_row_sum hK_row hK_col_sum hK_col ha hb).1

/-- **Schur's test on `Fin d → ℤ`**: for a nonnegative kernel `K` with uniform row sums `≤ M₁`
and column sums `≤ M₂`,
`∑' k, (∑' m, K k m * a (k - m) * b m) ^ 2 ≤ M₁ * M₂ * (∑' k, a k ^ 2) * (∑' k, b k ^ 2)`. -/
theorem schur_test_tsum {K : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {M₁ M₂ : ℝ}
    {a b : (Fin d → ℤ) → ℝ} (hK_nn : ∀ k m, 0 ≤ K k m) (hM₁ : 0 ≤ M₁)
    (hK_row_sum : ∀ k, Summable fun m ↦ K k m) (hK_row : ∀ k, ∑' m, K k m ≤ M₁)
    (hK_col_sum : ∀ m, Summable fun k ↦ K k m) (hK_col : ∀ m, ∑' k, K k m ≤ M₂)
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    ∑' k, (∑' m, K k m * a (k - m) * b m) ^ 2 ≤
      M₁ * M₂ * (∑' k, a k ^ 2) * (∑' k, b k ^ 2) :=
  (schur_test_aux hK_nn hM₁ hK_row_sum hK_row hK_col_sum hK_col ha hb).2

end SchurTest

/-! ### 3. Supercritical Derivative Product (`s > d / 2`, `2 ≤ d`) -/

section SupercriticalDerivativeProduct

variable {d : ℕ}

private theorem hasSum_sq_normWeight_mul_norm_coeff {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]

private theorem norm_le_of_forall_le {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {v : PeriodicBoxSobolev L t} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖v.coeff k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_mul_norm_coeff v)
      ((hasSum_sq_normWeight_mul_norm_coeff u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

private theorem memℓp_of_forall_le {L : Fin d → ℝ} {s t : ℝ}
    {u : PeriodicBoxSobolev L s} {c : (Fin d → ℤ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L t k * ‖c k‖ ≤ C * (normWeight L s k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ normWeight L t k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (normWeight_nonneg L t k), Real.norm_of_nonneg (normWeight_nonneg L s k),
    Real.norm_of_nonneg hC]
  exact h k

private theorem abs_freq_le_sobolevWeight_one (L : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    |freq L k j| ≤ sobolevWeight L 1 k := by
  rw [sobolevWeight_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs, freqSq_def]
  refine Real.sqrt_le_sqrt ?_
  have hle : freq L k j ^ 2 ≤ ∑ i : Fin d, freq L k i ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  linarith

private theorem normWeight_partialDerivDown_le (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    normWeight L (s - 1) k * ‖Complex.I * (freq L k j : ℂ) * u.coeff k‖ ≤
      1 * (normWeight L s k * ‖u.coeff k‖) := by
  rw [one_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have h1 : normWeight L (s - 1) k * |freq L k j| ≤ normWeight L s k := by
    simp only [normWeight_def]
    calc
      Real.sqrt (boxVol L) * sobolevWeight L (s - 1) k * |freq L k j| =
          Real.sqrt (boxVol L) * (sobolevWeight L (s - 1) k * |freq L k j|) := by ring
      _ ≤ Real.sqrt (boxVol L) * (sobolevWeight L (s - 1) k * sobolevWeight L 1 k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_freq_le_sobolevWeight_one L k j)
            (sobolevWeight_nonneg L (s - 1) k))
          (Real.sqrt_nonneg _)
      _ = Real.sqrt (boxVol L) * sobolevWeight L s k := by
        rw [← sobolevWeight_add]; congr 2; ring
  calc
    normWeight L (s - 1) k * (|freq L k j| * ‖u.coeff k‖) =
        (normWeight L (s - 1) k * |freq L k j|) * ‖u.coeff k‖ := by ring
    _ ≤ normWeight L s k * ‖u.coeff k‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The `j`-th spatial partial derivative
`∂_j : PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L (s - 1)`,
multiplying the `k`-th Fourier coefficient by `i * freq L k j`. -/
def partialDerivDown (L : Fin d → ℝ) (s : ℝ) (j : Fin d) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k,
        memℓp_of_forall_le zero_le_one (normWeight_partialDerivDown_le L s j u)⟩
      map_add' := fun u v ↦ by ext k; simp; ring
      map_smul' := fun c u ↦ by ext k; simp; ring }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (normWeight_partialDerivDown_le L s j u)

theorem partialDerivDown_def (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : PeriodicBoxSobolev L s) :
    (partialDerivDown L s j u).coeff = fun k ↦ Complex.I * (freq L k j : ℂ) * u.coeff k := by
  rfl

@[simp] theorem partialDerivDown_coeff (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (partialDerivDown L s j u).coeff k = Complex.I * (freq L k j : ℂ) * u.coeff k := by rfl

/-- The partial derivative operator `∂_j : Hˢ → Hˢ⁻¹` is a contraction. -/
theorem norm_partialDerivDown_le (L : Fin d → ℝ) (s : ℝ) (j : Fin d)
    (u : PeriodicBoxSobolev L s) :
    ‖partialDerivDown L s j u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le (u := u) (v := partialDerivDown L s j u) zero_le_one
    (normWeight_partialDerivDown_le L s j u)

/-- Square-summability of `(normWeight L s k * ‖c k‖) ^ 2` gives
`Memℓp (normWeight L s · • c ·) 2`. -/
theorem tsum_sq_normWeight_of_summable {L : Fin d → ℝ} {s : ℝ}
    {c : (Fin d → ℤ) → ℂ} (hsum : Summable fun k ↦ (normWeight L s k * ‖c k‖) ^ 2) :
    Memℓp (fun k ↦ normWeight L s k • c k) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  convert hsum using 1
  ext k
  simp [ENNReal.toReal_ofNat, Real.norm_of_nonneg (normWeight_nonneg L s k)]

/-- Bound `‖u‖ ≤ B` from `∑' k, (normWeight L s k * ‖u.coeff k‖) ^ 2 ≤ B ^ 2`. -/
theorem norm_of_coeff_sq_le {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∑' k, (normWeight L s k * ‖u.coeff k‖) ^ 2 ≤ B ^ 2) :
    ‖u‖ ≤ B :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero).1
    ((hasSum_sq_normWeight_mul_norm_coeff u).tsum_eq.symm.trans_le hle)

private theorem summable_conv_with_lower {L : Fin d → ℝ} {s r : ℝ} (hs : (d : ℝ) / 2 < s)
    (hr0 : 0 ≤ r) (u : PeriodicBoxSobolev L s) (w : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    Summable fun m ↦ u.coeff (k - m) * w.coeff m := by
  have hbound (m : Fin d → ℤ) : ‖w.coeff m‖ ≤ (Real.sqrt (boxVol L))⁻¹ * ‖w‖ := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (boxVol_pos L))]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (norm_coeff_le w m)
    rw [normWeight_def]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_sobolevWeight L hr0 m)
  have hu : Summable fun m ↦ ‖u.coeff (k - m)‖ :=
    (Equiv.subLeft k).summable_iff.2 (summable_norm_coeff hs u)
  exact (hu.mul_right ((Real.sqrt (boxVol L))⁻¹ * ‖w‖)).of_norm_bounded
    fun m ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _)

private theorem summable_kernel_split_prod {K₁ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {M : ℝ}
    {a : (Fin d → ℤ) → ℝ} (hcol_sum : ∀ n, Summable fun k ↦ K₁ k (k - n) ^ 2)
    (hcol : ∀ n, ∑' k, K₁ k (k - n) ^ 2 ≤ M) (ha : Summable fun n ↦ a n ^ 2) :
    Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ K₁ p.1 (p.1 - p.2) ^ 2 * a p.2 ^ 2) ∧
      Summable fun k ↦ ∑' m, K₁ k m ^ 2 * a (k - m) ^ 2 := by
  have hcol_k (n : Fin d → ℤ) :
      Summable (fun k ↦ K₁ k (k - n) ^ 2 * a n ^ 2) ∧
        ∑' k, K₁ k (k - n) ^ 2 * a n ^ 2 ≤ M * a n ^ 2 := by
    refine ⟨(hcol_sum n).mul_right _, ?_⟩
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hcol n) (sq_nonneg _)
  have hprod_n :
      Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ K₁ p.2 (p.2 - p.1) ^ 2 * a p.1 ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).2
      ⟨fun n ↦ (hcol_k n).1, Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun n ↦ (hcol_k n).2) (ha.mul_left M)⟩
  have hprod_kn :
      Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ K₁ p.1 (p.1 - p.2) ^ 2 * a p.2 ^ 2 :=
    hprod_n.prod_symm
  refine ⟨hprod_kn, ?_⟩
  have h1 : ∀ k, (∑' m, K₁ k m ^ 2 * a (k - m) ^ 2) = ∑' n, K₁ k (k - n) ^ 2 * a n ^ 2 := by
    intro k
    simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
      (Equiv.tsum_eq (Equiv.subLeft k) (fun m ↦ K₁ k m ^ 2 * a (k - m) ^ 2)).symm
  have hrow := (summable_prod_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).1 hprod_kn
  exact hrow.2.congr fun k ↦ (h1 k).symm

/-- Product-kernel Schur bound: if `K₁ ≥ 0` has column `ℓ²` sums `∑' k, K₁ k (k - n) ^ 2 ≤ M`
and `0 ≤ K₂ ≤ 1`, then `∑' k, (∑' m, K₁ k m * K₂ k m * a (k - m) * b m) ^ 2 ≤ M * ‖a‖₂² * ‖b‖₂²`. -/
theorem tsum_sq_kernel_split_le {K₁ K₂ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {M : ℝ}
    {a b : (Fin d → ℤ) → ℝ} (hK₁ : ∀ k m, 0 ≤ K₁ k m) (hK₂_nn : ∀ k m, 0 ≤ K₂ k m)
    (hK₂_le : ∀ k m, K₂ k m ≤ 1) (_hM : 0 ≤ M)
    (hcol_sum : ∀ n, Summable fun k ↦ K₁ k (k - n) ^ 2)
    (hcol : ∀ n, ∑' k, K₁ k (k - n) ^ 2 ≤ M)
    (ha_nn : ∀ n, 0 ≤ a n) (hb_nn : ∀ m, 0 ≤ b m)
    (ha : Summable fun n ↦ a n ^ 2) (hb : Summable fun m ↦ b m ^ 2) :
    (∀ k, Summable fun m ↦ K₁ k m * K₂ k m * a (k - m) * b m) ∧
      (Summable fun k ↦ (∑' m, K₁ k m * K₂ k m * a (k - m) * b m) ^ 2) ∧
      ∑' k, (∑' m, K₁ k m * K₂ k m * a (k - m) * b m) ^ 2 ≤
        M * (∑' n, a n ^ 2) * (∑' m, b m ^ 2) := by
  obtain ⟨hprod_kn, hrow_sum⟩ := summable_kernel_split_prod hcol_sum hcol ha
  have ha2_k (k : Fin d → ℤ) : Summable fun m ↦ K₁ k m ^ 2 * a (k - m) ^ 2 := by
    refine ((Equiv.subLeft k).summable_iff (f := fun m ↦ K₁ k m ^ 2 * a (k - m) ^ 2)).1 ?_
    simp only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel]
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right
        (((hcol_sum n).le_tsum k fun _ _ ↦ sq_nonneg _).trans (hcol n)) (sq_nonneg _))
      (ha.mul_left M)
  have hb2_k (k : Fin d → ℤ) :
      Summable (fun m ↦ K₂ k m ^ 2 * b m ^ 2) ∧ ∑' m, K₂ k m ^ 2 * b m ^ 2 ≤ ∑' m, b m ^ 2 := by
    have hpt (m : Fin d → ℤ) : K₂ k m ^ 2 * b m ^ 2 ≤ b m ^ 2 := by
      have hk2 : K₂ k m ^ 2 ≤ 1 := by nlinarith [hK₂_nn k m, hK₂_le k m]
      nlinarith [sq_nonneg (b m)]
    have hsum : Summable fun m ↦ K₂ k m ^ 2 * b m ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpt hb
    exact ⟨hsum, hsum.tsum_le_tsum hpt hb⟩
  have hinner (k : Fin d → ℤ) : Summable fun m ↦ K₁ k m * K₂ k m * a (k - m) * b m := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (mul_nonneg (mul_nonneg (hK₁ k m) (hK₂_nn k m)) (ha_nn _)) (hb_nn _))
      (fun m ↦ ?_) (((ha2_k k).add (hb2_k k).1).mul_right ((2 : ℝ)⁻¹))
    have h := two_mul_le_add_sq (K₁ k m * a (k - m)) (K₂ k m * b m)
    have hprod : 2 * (K₁ k m * K₂ k m * a (k - m) * b m) ≤
        K₁ k m ^ 2 * a (k - m) ^ 2 + K₂ k m ^ 2 * b m ^ 2 := by
      linarith [show (K₁ k m * a (k - m)) ^ 2 + (K₂ k m * b m) ^ 2 =
        K₁ k m ^ 2 * a (k - m) ^ 2 + K₂ k m ^ 2 * b m ^ 2 by ring,
        show 2 * (K₁ k m * a (k - m) * (K₂ k m * b m)) =
          2 * (K₁ k m * K₂ k m * a (k - m) * b m) by ring]
    linarith
  have hpt (k : Fin d → ℤ) :
      (∑' m, K₁ k m * K₂ k m * a (k - m) * b m) ^ 2 ≤
        (∑' m, K₁ k m ^ 2 * a (k - m) ^ 2) * ∑' m, b m ^ 2 := by
    have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq
      (fun m ↦ mul_nonneg (hK₁ k m) (ha_nn _)) (fun m ↦ mul_nonneg (hK₂_nn k m) (hb_nn _))
      (by simpa only [mul_pow] using ha2_k k) (by simpa only [mul_pow] using (hb2_k k).1)
    have hprod : (fun m ↦ K₁ k m * a (k - m) * (K₂ k m * b m)) =
        fun m ↦ K₁ k m * K₂ k m * a (k - m) * b m := by ext m; ring
    rw [hprod] at hcs
    simp only [mul_pow] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (hb2_k k).2
      (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have houter : Summable fun k ↦ (∑' m, K₁ k m * K₂ k m * a (k - m) * b m) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hrow_sum.mul_right _)
  refine ⟨hinner, houter, ?_⟩
  have hsum_km :
      ∑' k, ∑' m, K₁ k m ^ 2 * a (k - m) ^ 2 = ∑' n, ∑' k, K₁ k (k - n) ^ 2 * a n ^ 2 := by
    have h1 : ∀ k, (∑' m, K₁ k m ^ 2 * a (k - m) ^ 2) = ∑' n, K₁ k (k - n) ^ 2 * a n ^ 2 := by
      intro k
      simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
        (Equiv.tsum_eq (Equiv.subLeft k) (fun m ↦ K₁ k m ^ 2 * a (k - m) ^ 2)).symm
    simp_rw [h1]
    exact (Summable.tsum_comm (f := fun k n ↦ K₁ k (k - n) ^ 2 * a n ^ 2) hprod_kn).symm
  have hcol_le (n : Fin d → ℤ) : ∑' k, K₁ k (k - n) ^ 2 * a n ^ 2 ≤ M * a n ^ 2 := by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (hcol n) (sq_nonneg _)
  calc
    ∑' k, (∑' m, K₁ k m * K₂ k m * a (k - m) * b m) ^ 2 ≤
        ∑' k, (∑' m, K₁ k m ^ 2 * a (k - m) ^ 2) * ∑' m, b m ^ 2 :=
      houter.tsum_le_tsum hpt (hrow_sum.mul_right _)
    _ = (∑' k, ∑' m, K₁ k m ^ 2 * a (k - m) ^ 2) * ∑' m, b m ^ 2 := tsum_mul_right
    _ = (∑' n, ∑' k, K₁ k (k - n) ^ 2 * a n ^ 2) * ∑' m, b m ^ 2 := by rw [hsum_km]
    _ ≤ (∑' n, M * a n ^ 2) * ∑' m, b m ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ ↦ sq_nonneg _)
      have hnsum : Summable fun n ↦ ∑' k, K₁ k (k - n) ^ 2 * a n ^ 2 :=
        Summable.of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          hcol_le (ha.mul_left M)
      exact hnsum.tsum_le_tsum hcol_le (ha.mul_left M)
    _ = M * (∑' n, a n ^ 2) * ∑' m, b m ^ 2 := by rw [tsum_mul_left]

private theorem tsum_sq_conv_l2_l1_le {f g : (Fin d → ℤ) → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    (hf2 : Summable fun n ↦ f n ^ 2) (hg1 : Summable g) :
    (∀ k, Summable fun m ↦ f (k - m) * g m) ∧
      (Summable fun k ↦ (∑' m, f (k - m) * g m) ^ 2) ∧
      ∑' k, (∑' m, f (k - m) * g m) ^ 2 ≤ (∑' m, g m) ^ 2 * ∑' n, f n ^ 2 := by
  have h := tsum_sq_kernel_split_le (K₁ := fun _ m ↦ Real.sqrt (g m)) (K₂ := fun _ _ ↦ 1)
    (M := ∑' m, g m) (a := f) (b := fun m ↦ Real.sqrt (g m))
    (fun _ m ↦ Real.sqrt_nonneg (g m)) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
    (tsum_nonneg hg_nn)
    (fun n ↦ by
      simpa only [Real.sq_sqrt (hg_nn _), Function.comp_def, Equiv.subRight_apply] using
        (Equiv.subRight n).summable_iff.2 hg1)
    (fun n ↦ by
      simp only [Real.sq_sqrt (hg_nn _)]
      exact (Equiv.tsum_eq (Equiv.subRight n) g).le)
    hf_nn (fun m ↦ Real.sqrt_nonneg (g m)) hf2
    (by simpa only [Real.sq_sqrt (hg_nn _)] using hg1)
  have hterm : ∀ k m, Real.sqrt (g m) * 1 * f (k - m) * Real.sqrt (g m) = f (k - m) * g m := by
    intro k m
    calc
      Real.sqrt (g m) * 1 * f (k - m) * Real.sqrt (g m) =
          f (k - m) * (Real.sqrt (g m) * Real.sqrt (g m)) := by ring
      _ = f (k - m) * g m := by rw [Real.mul_self_sqrt (hg_nn m)]
  simp only [hterm, Real.sq_sqrt (hg_nn _)] at h
  refine ⟨h.1, h.2.1, h.2.2.trans_eq (by ring)⟩

private theorem sobolevWeight_le_rpow_split (L : Fin d → ℝ) {s r : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (k m : Fin d → ℤ) :
    sobolevWeight L r k ≤
      (2 : ℝ) ^ r *
        (sobolevWeight L s (k - m) * sobolevWeight L (r - s) m + 2 * sobolevWeight L r m) := by
  have h1 : sobolevWeight L r k ≤
      (2 : ℝ) ^ r * (sobolevWeight L r (k - m) + sobolevWeight L r m) := by
    have hk : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
    have hfreq : 1 + freqSq L k ≤ 4 * max (1 + freqSq L (k - m)) (1 + freqSq L m) := by
      have htri : freqSq L k ≤ 2 * freqSq L (k - m) + 2 * freqSq L m := by
        rw [freqSq_def, freqSq_def, freqSq_def, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfj : freq L k j = freq L (k - m) j + freq L m j := by
          simpa using freq_add L (k - m) m j
        rw [hfj]; nlinarith [sq_nonneg (freq L (k - m) j - freq L m j)]
      linarith [le_max_left (1 + freqSq L (k - m)) (1 + freqSq L m),
        le_max_right (1 + freqSq L (k - m)) (1 + freqSq L m)]
    have h4 : (4 : ℝ) ^ (r / 2) = (2 : ℝ) ^ r := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hmax_le :
        (max (1 + freqSq L (k - m)) (1 + freqSq L m)) ^ (r / 2) ≤
          sobolevWeight L r (k - m) + sobolevWeight L r m := by
      rcases le_total (1 + freqSq L (k - m)) (1 + freqSq L m) with hle | hle
      · rw [max_eq_right hle, ← sobolevWeight_def]
        exact le_add_of_nonneg_left (sobolevWeight_nonneg L r _)
      · rw [max_eq_left hle, ← sobolevWeight_def]
        exact le_add_of_nonneg_right (sobolevWeight_nonneg L r _)
    calc
      sobolevWeight L r k ≤ (4 * max (1 + freqSq L (k - m)) (1 + freqSq L m)) ^ (r / 2) := by
        rw [sobolevWeight_def]; exact Real.rpow_le_rpow hk.le hfreq (by linarith)
      _ = (2 : ℝ) ^ r * (max (1 + freqSq L (k - m)) (1 + freqSq L m)) ^ (r / 2) := by
        rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (by linarith [freqSq_nonneg L (k - m)])),
          h4]
      _ ≤ (2 : ℝ) ^ r * (sobolevWeight L r (k - m) + sobolevWeight L r m) := by gcongr
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (1 + freqSq L (k - m)) (1 + freqSq L m) with hle | hle
  · have hwr : sobolevWeight L r (k - m) ≤ sobolevWeight L r m := by
      rw [sobolevWeight_def, sobolevWeight_def]
      exact Real.rpow_le_rpow (by linarith [freqSq_nonneg L (k - m)]) hle (by linarith)
    linarith [mul_nonneg (sobolevWeight_nonneg L s (k - m)) (sobolevWeight_nonneg L (r - s) m)]
  · have hwrs : sobolevWeight L (r - s) (k - m) ≤ sobolevWeight L (r - s) m := by
      rw [sobolevWeight_def, sobolevWeight_def]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [freqSq_nonneg L m]) hle (by linarith)
    have hsplit : sobolevWeight L r (k - m) =
        sobolevWeight L s (k - m) * sobolevWeight L (r - s) (k - m) := by
      rw [← sobolevWeight_add]; congr 1; ring
    have hprod := mul_le_mul_of_nonneg_left hwrs (sobolevWeight_nonneg L s (k - m))
    linarith [sobolevWeight_nonneg L r m]

/-- Weighted Fourier coefficient `sobolevWeight L s n * ‖u.coeff n‖` in `ℓ²(ℤᵈ)`. -/
def weightedCoeff (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s)
    (n : Fin d → ℤ) : ℝ :=
  sobolevWeight L s n * ‖u.coeff n‖

theorem weightedCoeff_def (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    weightedCoeff L s u = fun n ↦ sobolevWeight L s n * ‖u.coeff n‖ := by rfl

@[simp] theorem weightedCoeff_apply (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s)
    (n : Fin d → ℤ) :
    weightedCoeff L s u n = sobolevWeight L s n * ‖u.coeff n‖ := by rfl

/-- Nonnegativity of `weightedCoeff L s u n`. -/
theorem weightedCoeff_nonneg (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s)
    (n : Fin d → ℤ) : 0 ≤ weightedCoeff L s u n :=
  mul_nonneg (sobolevWeight_nonneg L s n) (norm_nonneg _)

/-- Square-summability of `weightedCoeff L s u`. -/
theorem summable_weightedCoeff_sq {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) : Summable fun n ↦ weightedCoeff L s u n ^ 2 := by
  have h := (hasSum_norm_sq u).summable.mul_left (boxVol L)⁻¹
  refine h.congr fun n ↦ ?_
  simp only [weightedCoeff_apply, mul_pow, sobolevWeight_sq]
  field_simp [(boxVol_pos L).ne']

/-- Identity `∑' n, weightedCoeff L s u n ^ 2 = (boxVol L)⁻¹ * ‖u‖ ^ 2`. -/
theorem tsum_weightedCoeff_sq {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) :
    ∑' n, weightedCoeff L s u n ^ 2 = (boxVol L)⁻¹ * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum, inv_mul_cancel_left₀ (boxVol_pos L).ne']
  refine tsum_congr fun n ↦ ?_
  simp only [weightedCoeff_apply, mul_pow, sobolevWeight_sq]

private theorem tsum_sq_conv_with_lower_le {L : Fin d → ℝ} {s r : ℝ} (hs : (d : ℝ) / 2 < s)
    (hr0 : 0 ≤ r) (hrs : r ≤ s) (u : PeriodicBoxSobolev L s) (w : PeriodicBoxSobolev L r) :
    Summable (fun k ↦ (normWeight L r k * ‖∑' m, u.coeff (k - m) * w.coeff m‖) ^ 2) ∧
      ∑' k, (normWeight L r k * ‖∑' m, u.coeff (k - m) * w.coeff m‖) ^ 2 ≤
        ((2 : ℝ) ^ (r + 3) * embeddingConst L s * ‖u‖ * ‖w‖) ^ 2 := by
  have hf₂_sum : Summable fun m ↦ (normWeight L r m * ‖w.coeff m‖) ^ 2 := by
    convert (hasSum_norm_sq w).summable using 1 with m
    simp only [mul_pow, normWeight_sq]
  have hf₂_tsum : ∑' m, (normWeight L r m * ‖w.coeff m‖) ^ 2 = ‖w‖ ^ 2 := by
    rw [← (hasSum_norm_sq w).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [mul_pow, normWeight_sq]
  have hneg_s_sq (m : Fin d → ℤ) : sobolevWeight L (-s) m ^ 2 = (1 + freqSq L m) ^ (-s) :=
    sobolevWeight_sq L (-s) m
  have hg₁_sum :
      Summable fun m ↦ sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (sobolevWeight_nonneg L (-s) m)
        (mul_nonneg (normWeight_nonneg L r m) (norm_nonneg _)))
      (fun m ↦ ?_)
      (((summable_inv_one_add_freqSq_rpow L hs).add hf₂_sum).mul_right ((2 : ℝ)⁻¹))
    have h := two_mul_le_add_sq (sobolevWeight L (-s) m) (normWeight L r m * ‖w.coeff m‖)
    rw [hneg_s_sq m] at h
    linarith
  have hg₁_tsum :
      ∑' m, sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖) ≤
        Real.sqrt (boxVol L) * embeddingConst L s * ‖w‖ := by
    have hcs := tsum_mul_le_sqrt_mul_sqrt
      (fun m ↦ sobolevWeight_nonneg L (-s) m)
      (fun m ↦ mul_nonneg (normWeight_nonneg L r m) (norm_nonneg _))
      (by simp only [hneg_s_sq]; exact summable_inv_one_add_freqSq_rpow L hs) hf₂_sum
    simp only [hneg_s_sq, hf₂_tsum] at hcs
    have h1 : Real.sqrt (∑' m, (1 + freqSq L m) ^ (-s)) =
        Real.sqrt (boxVol L) * embeddingConst L s := by
      rw [embeddingConst_def, ← Real.sqrt_mul (boxVol_pos L).le,
        mul_inv_cancel_left₀ (boxVol_pos L).ne']
    rw [h1, Real.sqrt_sq (norm_nonneg w)] at hcs
    exact hcs
  obtain ⟨hconv1, houter1, hbound1⟩ :=
    tsum_sq_conv_l2_l1_le (weightedCoeff_nonneg L s u)
      (fun m ↦ mul_nonneg (sobolevWeight_nonneg L (-s) m)
        (mul_nonneg (normWeight_nonneg L r m) (norm_nonneg _)))
      (summable_weightedCoeff_sq u) hg₁_sum
  obtain ⟨hconv2, houter2, hbound2⟩ :=
    tsum_sq_conv_l2_l1_le
      (fun m ↦ mul_nonneg (normWeight_nonneg L r m) (norm_nonneg _))
      (fun _ ↦ norm_nonneg _) hf₂_sum (summable_norm_coeff hs u)
  have hpt (k : Fin d → ℤ) :
      (normWeight L r k * ‖∑' m, u.coeff (k - m) * w.coeff m‖) ^ 2 ≤
        ((2 : ℝ) ^ r) ^ 2 * 2 *
          ((∑' m, weightedCoeff L s u (k - m) *
              (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) ^ 2 +
            4 * (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖) ^ 2) := by
    have hconv2' : Summable fun m ↦ (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖ := by
      refine ((Equiv.subLeft k).summable_iff (f := fun m ↦
        (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖)).1 ?_
      simpa only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel] using hconv2 k
    have htri : normWeight L r k * ‖∑' m, u.coeff (k - m) * w.coeff m‖ ≤
        (2 : ℝ) ^ r *
          ((∑' m, weightedCoeff L s u (k - m) *
              (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) +
            2 * (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖)) := by
      have h1 : ‖∑' m, u.coeff (k - m) * w.coeff m‖ ≤
          ∑' m, ‖u.coeff (k - m)‖ * ‖w.coeff m‖ := by
        simpa only [norm_mul] using
          norm_tsum_le_tsum_norm (summable_conv_with_lower hs hr0 u w k).norm
      have h2 :
          ∑' m, normWeight L r k * (‖u.coeff (k - m)‖ * ‖w.coeff m‖) ≤
            ∑' m, (2 : ℝ) ^ r *
              (weightedCoeff L s u (k - m) *
                  (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖)) +
                2 * ((normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖)) := by
        have hsum_lhs : Summable fun m ↦ normWeight L r k * (‖u.coeff (k - m)‖ * ‖w.coeff m‖) := by
          simpa only [norm_mul] using
            (summable_conv_with_lower hs hr0 u w k).norm.mul_left (normWeight L r k)
        refine hsum_lhs.tsum_le_tsum (fun m ↦ ?_) (((hconv1 k).add (hconv2'.mul_left 2)).mul_left _)
        have hw := sobolevWeight_le_rpow_split L hr0 hrs k m
        have hws : sobolevWeight L (-s) m * sobolevWeight L r m = sobolevWeight L (r - s) m := by
          rw [← sobolevWeight_add]; congr 1; ring
        simp only [normWeight_def, weightedCoeff_apply]
        calc
          Real.sqrt (boxVol L) * sobolevWeight L r k * (‖u.coeff (k - m)‖ * ‖w.coeff m‖) ≤
              Real.sqrt (boxVol L) *
                ((2 : ℝ) ^ r *
                  (sobolevWeight L s (k - m) * sobolevWeight L (r - s) m +
                    2 * sobolevWeight L r m)) *
                (‖u.coeff (k - m)‖ * ‖w.coeff m‖) := by gcongr
          _ = (2 : ℝ) ^ r *
                (sobolevWeight L s (k - m) * ‖u.coeff (k - m)‖ *
                    (Real.sqrt (boxVol L) * (sobolevWeight L (-s) m * sobolevWeight L r m) *
                      ‖w.coeff m‖) +
                  2 * (Real.sqrt (boxVol L) * sobolevWeight L r m * ‖w.coeff m‖ *
                    ‖u.coeff (k - m)‖)) := by rw [hws]; ring
          _ = _ := by ring
      calc
        normWeight L r k * ‖∑' m, u.coeff (k - m) * w.coeff m‖ ≤
            normWeight L r k * ∑' m, ‖u.coeff (k - m)‖ * ‖w.coeff m‖ :=
          mul_le_mul_of_nonneg_left h1 (normWeight_nonneg L r k)
        _ = ∑' m, normWeight L r k * (‖u.coeff (k - m)‖ * ‖w.coeff m‖) := tsum_mul_left.symm
        _ ≤ _ := h2
        _ = (2 : ℝ) ^ r *
              ((∑' m, weightedCoeff L s u (k - m) *
                  (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) +
                2 * (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖)) := by
          rw [tsum_mul_left, (hconv1 k).tsum_add (hconv2'.mul_left 2), tsum_mul_left]
    have hsq := pow_le_pow_left₀
      (mul_nonneg (normWeight_nonneg L r k) (norm_nonneg _)) htri 2
    refine hsq.trans ?_
    rw [mul_pow, _root_.mul_assoc (((2 : ℝ) ^ r) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg
      ((∑' m, weightedCoeff L s u (k - m) *
          (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) -
        2 * ∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖)]
  have houter2'_eq :
      ∀ k, (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖) =
        ∑' m, (normWeight L r (k - m) * ‖w.coeff (k - m)‖) * ‖u.coeff m‖ := by
    intro k
    simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
      (Equiv.tsum_eq (Equiv.subLeft k)
        (fun m ↦ (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖)).symm
  have houter2' :
      Summable fun k ↦ (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖) ^ 2 :=
    houter2.congr fun k ↦ by rw [houter2'_eq k]
  have hrhs_sum :
      Summable fun k ↦ ((2 : ℝ) ^ r) ^ 2 * 2 *
        ((∑' m, weightedCoeff L s u (k - m) *
            (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) ^ 2 +
          4 * (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖) ^ 2) :=
    (houter1.add (houter2'.mul_left 4)).mul_left _
  have hmain_sum :
      Summable fun k ↦ (normWeight L r k * ‖∑' m, u.coeff (k - m) * w.coeff m‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hrhs_sum
  refine ⟨hmain_sum, ?_⟩
  have hb1 :
      ∑' k, (∑' m, weightedCoeff L s u (k - m) *
          (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) ^ 2 ≤
        (embeddingConst L s * ‖u‖ * ‖w‖) ^ 2 := by
    refine hbound1.trans ?_
    have h1 := pow_le_pow_left₀ (tsum_nonneg fun m ↦ mul_nonneg (sobolevWeight_nonneg L (-s) m)
      (mul_nonneg (normWeight_nonneg L r m) (norm_nonneg _))) hg₁_tsum 2
    rw [tsum_weightedCoeff_sq u]
    calc
      (∑' m, sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖)) ^ 2 *
          ((boxVol L)⁻¹ * ‖u‖ ^ 2) ≤
          (Real.sqrt (boxVol L) * embeddingConst L s * ‖w‖) ^ 2 * ((boxVol L)⁻¹ * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by have := (boxVol_pos L).le; positivity)
      _ = (embeddingConst L s * ‖u‖ * ‖w‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (boxVol_pos L).le]; field_simp [(boxVol_pos L).ne']
  have hb2 :
      ∑' k, (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖) ^ 2 ≤
        (embeddingConst L s * ‖u‖ * ‖w‖) ^ 2 := by
    simp_rw [houter2'_eq]
    refine hbound2.trans ?_
    have h2 := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_norm_coeff_le hs u) 2
    rw [hf₂_tsum]
    calc
      (∑' n, ‖u.coeff n‖) ^ 2 * ‖w‖ ^ 2 ≤ (embeddingConst L s * ‖u‖) ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (embeddingConst L s * ‖u‖ * ‖w‖) ^ 2 := by ring
  calc
    ∑' k, (normWeight L r k * ‖∑' m, u.coeff (k - m) * w.coeff m‖) ^ 2 ≤
        ∑' k, ((2 : ℝ) ^ r) ^ 2 * 2 *
          ((∑' m, weightedCoeff L s u (k - m) *
              (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) ^ 2 +
            4 * (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖) ^ 2) :=
      hmain_sum.tsum_le_tsum hpt hrhs_sum
    _ = ((2 : ℝ) ^ r) ^ 2 * 2 *
          ((∑' k, (∑' m, weightedCoeff L s u (k - m) *
              (sobolevWeight L (-s) m * (normWeight L r m * ‖w.coeff m‖))) ^ 2) +
            4 * ∑' k, (∑' m, (normWeight L r m * ‖w.coeff m‖) * ‖u.coeff (k - m)‖) ^ 2) := by
      rw [tsum_mul_left, houter1.tsum_add (houter2'.mul_left 4), tsum_mul_left]
    _ ≤ ((2 : ℝ) ^ r) ^ 2 * 2 *
          ((embeddingConst L s * ‖u‖ * ‖w‖) ^ 2 + 4 * (embeddingConst L s * ‖u‖ * ‖w‖) ^ 2) := by
      gcongr
    _ ≤ ((2 : ℝ) ^ (r + 3) * embeddingConst L s * ‖u‖ * ‖w‖) ^ 2 := by
      rw [show (2 : ℝ) ^ (r + 3) = (2 : ℝ) ^ r * 8 by rw [Real.rpow_add two_pos]; norm_num]
      nlinarith [sq_nonneg ((2 : ℝ) ^ r), sq_nonneg (embeddingConst L s * ‖u‖ * ‖w‖)]

/-- Tame bilinear product `Hˢ × Hʳ → Hʳ` for `s > d / 2` and `0 ≤ r ≤ s`. -/
def mulWithLower {L : Fin d → ℝ} {s r : ℝ} (hs : (d : ℝ) / 2 < s) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (u : PeriodicBoxSobolev L s) (w : PeriodicBoxSobolev L r) : PeriodicBoxSobolev L r where
  coeff k := ∑' m : Fin d → ℤ, u.coeff (k - m) * w.coeff m
  memℓp := tsum_sq_normWeight_of_summable (tsum_sq_conv_with_lower_le hs hr0 hrs u w).1

theorem mulWithLower_def {L : Fin d → ℝ} {s r : ℝ} (hs : (d : ℝ) / 2 < s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (u : PeriodicBoxSobolev L s) (w : PeriodicBoxSobolev L r) :
    (mulWithLower hs hr0 hrs u w).coeff =
      fun k ↦ ∑' m : Fin d → ℤ, u.coeff (k - m) * w.coeff m := by rfl

@[simp] theorem mulWithLower_coeff {L : Fin d → ℝ} {s r : ℝ} (hs : (d : ℝ) / 2 < s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (u : PeriodicBoxSobolev L s) (w : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    (mulWithLower hs hr0 hrs u w).coeff k = ∑' m : Fin d → ℤ, u.coeff (k - m) * w.coeff m := by rfl

/-- Norm estimate for `mulWithLower : Hˢ × Hʳ → Hʳ` (`0 ≤ r ≤ s`, `s > d / 2`). -/
theorem norm_mulWithLower_le {L : Fin d → ℝ} {s r : ℝ} (hs : (d : ℝ) / 2 < s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (u : PeriodicBoxSobolev L s) (w : PeriodicBoxSobolev L r) :
    ‖mulWithLower hs hr0 hrs u w‖ ≤ (2 : ℝ) ^ (r + 3) * embeddingConst L s * ‖u‖ * ‖w‖ :=
  norm_of_coeff_sq_le _ (by have := embeddingConst_nonneg L s; positivity)
    (tsum_sq_conv_with_lower_le hs hr0 hrs u w).2

/-- Supercritical derivative product `∂_j(u v) = u ∂_j v + (∂_j u) v` in `Hˢ⁻¹` for `2 ≤ d`
and `s > d / 2`. -/
def mulPartial {L : Fin d → ℝ} {s : ℝ} (hd : 2 ≤ d) (hs : (d : ℝ) / 2 < s) (j : Fin d)
    (u v : PeriodicBoxSobolev L s) : PeriodicBoxSobolev L (s - 1) :=
  have hs1 : 1 ≤ s := by have hd2 : (2 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
  mulWithLower hs (by linarith) (by linarith) u (partialDerivDown L s j v) +
    mulWithLower hs (by linarith) (by linarith) v (partialDerivDown L s j u)

theorem mulPartial_def {L : Fin d → ℝ} {s : ℝ} (hd : 2 ≤ d) (hs : (d : ℝ) / 2 < s) (j : Fin d)
    (u v : PeriodicBoxSobolev L s) :
    mulPartial hd hs j u v =
      have hs1 : 1 ≤ s := by have hd2 : (2 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
      mulWithLower hs (by linarith) (by linarith) u (partialDerivDown L s j v) +
        mulWithLower hs (by linarith) (by linarith) v (partialDerivDown L s j u) := by rfl

/-- Quadratic bound `‖mulPartial hd hs j u v‖ ≤ (2 ^ (s + 3) * embeddingConst L s) * ‖u‖ * ‖v‖`
for `2 ≤ d` and `s > d / 2`. -/
theorem norm_mulPartial_le {L : Fin d → ℝ} {s : ℝ} (hd : 2 ≤ d) (hs : (d : ℝ) / 2 < s)
    (j : Fin d) (u v : PeriodicBoxSobolev L s) :
    ‖mulPartial hd hs j u v‖ ≤ (2 : ℝ) ^ (s + 3) * embeddingConst L s * ‖u‖ * ‖v‖ := by
  have hs1 : 1 ≤ s := by have hd2 : (2 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
  have h1 := (norm_mulWithLower_le hs (by linarith) (by linarith) u
    (partialDerivDown L s j v)).trans
    (mul_le_mul_of_nonneg_left (norm_partialDerivDown_le L s j v)
      (by have := embeddingConst_nonneg L s; positivity))
  have h2 := (norm_mulWithLower_le hs (by linarith) (by linarith) v
    (partialDerivDown L s j u)).trans
    (mul_le_mul_of_nonneg_left (norm_partialDerivDown_le L s j u)
      (by have := embeddingConst_nonneg L s; positivity))
  have hpow : 2 * (2 : ℝ) ^ (s - 1 + 3) = (2 : ℝ) ^ (s + 3) := by
    rw [show s - 1 + 3 = s + 2 by ring, show s + 3 = (s + 2) + 1 by ring,
      Real.rpow_add two_pos (s + 2) 1, Real.rpow_one]; ring
  calc
    ‖mulPartial hd hs j u v‖ ≤
        ‖mulWithLower hs (by linarith) (by linarith) u (partialDerivDown L s j v)‖ +
          ‖mulWithLower hs (by linarith) (by linarith) v (partialDerivDown L s j u)‖ :=
      norm_add_le _ _
    _ ≤ (2 : ℝ) ^ (s - 1 + 3) * embeddingConst L s * ‖u‖ * ‖v‖ +
          (2 : ℝ) ^ (s - 1 + 3) * embeddingConst L s * ‖v‖ * ‖u‖ := add_le_add h1 h2
    _ = (2 * (2 : ℝ) ^ (s - 1 + 3)) * embeddingConst L s * ‖u‖ * ‖v‖ := by ring
    _ = (2 : ℝ) ^ (s + 3) * embeddingConst L s * ‖u‖ * ‖v‖ := by rw [hpow]

/-- Existential quadratic bound for `mulPartial` (`2 ≤ d`, `s > d / 2`). -/
theorem exists_norm_mulPartial_le (L : Fin d → ℝ) {s : ℝ} (hd : 2 ≤ d) (hs : (d : ℝ) / 2 < s)
    (j : Fin d) :
    ∃ C > 0, ∀ u v : PeriodicBoxSobolev L s, ‖mulPartial hd hs j u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨(2 : ℝ) ^ (s + 3) * embeddingConst L s,
    mul_pos (by positivity) (embeddingConst_pos L hs), fun u v ↦ norm_mulPartial_le hd hs j u v⟩

end SupercriticalDerivativeProduct

end PeriodicBox
