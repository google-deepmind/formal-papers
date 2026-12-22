/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DifferenceEquation.FractionalDifference.BinomialKernel
public import Mathlib.Algebra.Group.ForwardDiff

import PaperLib.Analysis.DifferenceEquation.FractionalDifference.CausalWiener

/-!
# Discrete Fractional Calculus, Volterra Equivalence, and Unilateral Z-Transforms

This module develops discrete fractional sums and Caputo-like fractional differences on shifted
grids, proves the Fulai–Xiannan–Yong discrete Volterra summation equivalence on $(0, 1]$,
develops the operational calculus and Cauchy convolution / binomial-kernel laws for the unilateral
Z-transform, and establishes the root-of-unity $T$-decimation Z-transform identity together with
explicit period-$2$ and period-$3$ binomial memory kernel decimation formulas.

## Main declarations

* **Shifted grids and forward differences**: `shiftedGrid`, `unitGrid`,
  `unitGrid_eq_shiftedGrid_one`, `add_natCast_mul_mem_shiftedGrid`, `add_natCast_mem_unitGrid`,
  `fwdStepDiff`, `fwdStepDiff_one`, `iterFwdDiff`, `iterFwdDiff_eq_sum`.
* **Discrete fractional sums and Caputo-like fractional differences**: `fractionalSum`,
  `fractionalSum_eq_addRingConvolution`, `fractionalSum_fractionalSum`, `caputoDiffOfOrder`,
  `caputoDiffOfOrder_eq_addRingConvolution`, `caputoDiff`, `caputoDiff_eq_caputoDiffOfOrder`,
  `caputoDiff_of_mem_Ioo`, `caputoDiff_one`, `caputoDiff_eq_addRingConvolution`,
  `caputoDiff_const`, `caputoDiff_natCast_id`.
* **Fulai–Xiannan–Yong Volterra summation equivalence**: `caputoDiff_eq_iff_addRingConvolution`,
  `caputoDiff_eq_iff_volterra_range`, `caputoDiff_eq_iff_volterra`,
  `caputoDiff_coord_eq_iff_volterra`.
* **Unilateral Z-transform, operational rules, convolution, and binomial kernel**:
  `HasZTransformAt`, `zTransformROC`, `zTransform`, `HasRealZTransformAt`, `realZTransform`,
  `hasZTransformAt_of_norm_le_mul_pow`, `zTransform_add`, `zTransform_sub`, `zTransform_smul`,
  `zTransform_const_mul`, `hasZTransformAt_shift_one`, `zTransform_shift_one`, `zTransform_shift`,
  `hasZTransformAt_const`, `zTransform_const`, `hasZTransformAt_addRingConvolution`,
  `zTransform_addRingConvolution`, `realZTransform_addRingConvolution`,
  `hasRealZTransformAt_binomSeq`, `realZTransform_binomSeq`,
  `realZTransform_binomSeq_eq_cpow_neg`, `realZTransform_binomSeq_neg_of_one_le_norm`,
  `not_hasZTransformAt_one_of_norm_le_one`, `not_hasRealZTransformAt_binomSeq_one`.
* **$T$-decimation Z-transform identity and period-$2$ / period-$3$ specializations**:
  `unitRoot`, `sum_exp_two_pi_I_sub_div_eq_ite`, `sum_unitRoot_zpow_mul_pow_eq_ite`,
  `hasZTransformAt_decimation`, `zTransform_decimation`, `zTransform_decimation_shift`,
  `zTransform_decimation_shift_one`, `realZTransform_binomSeq_decimation`,
  `realZTransform_binomSeq_two_mul`, `realZTransform_binomSeq_two_mul_add_one`,
  `realZTransform_binomSeq_two_mul_add_two`, `realZTransform_binomSeq_three_mul`,
  `realZTransform_binomSeq_three_mul_add_one`, `realZTransform_binomSeq_three_mul_add_two`,
  `realZTransform_binomSeq_three_mul_add_three`, `realZTransform_binomSeq_three_mul_add_four`.

## References

* Prashant M. Gade, Sachin Bhalekar, Janardhan Chevala, *Analysis of the maps with variable
  fractional order*, arXiv:2502.07290 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped DiscreteConvolution Topology

namespace PaperLib.FractionalDifference

/-! ### Shifted time grids and forward difference operators -/

/-- The shifted step-$h$ discrete time grid $(h\mathbb{N})_a := \{a + n h : n \in \mathbb{N}\}$
in $\mathbb{R}$. -/
def shiftedGrid (h a : ℝ) : Set ℝ := {t : ℝ | ∃ n : ℕ, t = a + (n : ℝ) * h}

/-- Definitional expansion of `PaperLib.FractionalDifference.shiftedGrid`. -/
theorem shiftedGrid_def (h a : ℝ) :
    shiftedGrid h a = {t : ℝ | ∃ n : ℕ, t = a + (n : ℝ) * h} := (rfl)

theorem mem_shiftedGrid_iff {h a t : ℝ} :
    t ∈ shiftedGrid h a ↔ ∃ n : ℕ, t = a + (n : ℝ) * h := Iff.rfl

/-- The base point $a$ lies in `shiftedGrid h a`. -/
theorem left_mem_shiftedGrid (h a : ℝ) : a ∈ shiftedGrid h a := ⟨0, by simp⟩

/-- Every point $a + n h$ ($n \in \mathbb{N}$) lies in `shiftedGrid h a`. -/
theorem add_natCast_mul_mem_shiftedGrid (h a : ℝ) (n : ℕ) :
    a + (n : ℝ) * h ∈ shiftedGrid h a := ⟨n, rfl⟩

/-- `shiftedGrid h a` is closed under forward translation by $h$. -/
theorem add_step_mem_shiftedGrid {h a t : ℝ} (ht : t ∈ shiftedGrid h a) :
    t + h ∈ shiftedGrid h a := by
  rcases ht with ⟨n, rfl⟩; exact ⟨n + 1, by push_cast; ring⟩

/-- The unit-step shifted discrete time grid $\mathbb{N}_a := \{a + n : n \in \mathbb{N}\}$
in $\mathbb{R}$. -/
def unitGrid (a : ℝ) : Set ℝ := {t : ℝ | ∃ n : ℕ, t = a + (n : ℝ)}

/-- Definitional expansion of `PaperLib.FractionalDifference.unitGrid`. -/
theorem unitGrid_def (a : ℝ) : unitGrid a = {t : ℝ | ∃ n : ℕ, t = a + (n : ℝ)} := (rfl)

theorem mem_unitGrid_iff {a t : ℝ} : t ∈ unitGrid a ↔ ∃ n : ℕ, t = a + (n : ℝ) := Iff.rfl

/-- The unit grid $\mathbb{N}_a$ coincides with the step-$1$ shifted grid `shiftedGrid 1 a`. -/
theorem unitGrid_eq_shiftedGrid_one (a : ℝ) : unitGrid a = shiftedGrid 1 a := by
  ext t; simp [mem_unitGrid_iff, mem_shiftedGrid_iff]

/-- The base point $a$ lies in `unitGrid a`. -/
theorem left_mem_unitGrid (a : ℝ) : a ∈ unitGrid a := ⟨0, by simp⟩

/-- Every point $a + n$ ($n \in \mathbb{N}$) lies in `unitGrid a`. -/
theorem add_natCast_mem_unitGrid (a : ℝ) (n : ℕ) : a + (n : ℝ) ∈ unitGrid a := ⟨n, rfl⟩

/-- `unitGrid a` is closed under forward unit translation $t \mapsto t + 1$. -/
theorem add_one_mem_unitGrid {a t : ℝ} (ht : t ∈ unitGrid a) : t + 1 ∈ unitGrid a := by
  rcases ht with ⟨n, rfl⟩; exact ⟨n + 1, by push_cast; ring⟩

/-- Universal quantification over `unitGrid a` reduces to quantification over the index
$n \in \mathbb{N}$ via $t = a + n$. -/
theorem forall_mem_unitGrid_iff {a : ℝ} {P : ℝ → Prop} :
    (∀ t ∈ unitGrid a, P t) ↔ ∀ n : ℕ, P (a + (n : ℝ)) :=
  ⟨fun h n ↦ h _ (add_natCast_mem_unitGrid a n), by rintro h _ ⟨n, rfl⟩; exact h n⟩

/-- The forward $h$-difference operator $(\Delta_h x)(t) := (x(t + h) - x(t)) / h$ on
$\mathbb{R} \to \mathbb{R}$. -/
noncomputable def fwdStepDiff (h : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ := (x (t + h) - x t) / h

/-- Definitional expansion of `PaperLib.FractionalDifference.fwdStepDiff`. -/
theorem fwdStepDiff_def (h : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    fwdStepDiff h x t = (x (t + h) - x t) / h := (rfl)

/-- For unit step $h = 1$, `fwdStepDiff 1` agrees with Mathlib's `fwdDiff 1`. -/
@[simp]
theorem fwdStepDiff_one (x : ℝ → ℝ) (t : ℝ) : fwdStepDiff 1 x t = fwdDiff 1 x t := by
  rw [fwdStepDiff_def, div_one]; rfl

@[simp]
theorem fwdStepDiff_const (h c : ℝ) (t : ℝ) : fwdStepDiff h (fun _ ↦ c) t = 0 := by
  simp [fwdStepDiff_def]

/-- Additivity of `fwdStepDiff`. -/
theorem fwdStepDiff_add (h : ℝ) (x y : ℝ → ℝ) (t : ℝ) :
    fwdStepDiff h (x + y) t = fwdStepDiff h x t + fwdStepDiff h y t := by
  simp only [fwdStepDiff_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `fwdStepDiff`. -/
theorem fwdStepDiff_const_mul (h c : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    fwdStepDiff h (fun s ↦ c * x s) t = c * fwdStepDiff h x t := by
  simp only [fwdStepDiff_def]; ring

/-- The $m$-th iterated unit forward difference $(\Delta^m x)(n) := ((fwdDiff\, 1)^{[m]} x)(n)$ of
a discrete sequence $x : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def iterFwdDiff (m : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ := ((fwdDiff 1)^[m] x) n

/-- Definitional expansion of `PaperLib.FractionalDifference.iterFwdDiff`. -/
theorem iterFwdDiff_def (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    iterFwdDiff m x n = ((fwdDiff 1)^[m] x) n := (rfl)

@[simp]
theorem iterFwdDiff_zero (x : ℕ → ℝ) (n : ℕ) : iterFwdDiff 0 x n = x n := (rfl)

@[simp]
theorem iterFwdDiff_one (x : ℕ → ℝ) (n : ℕ) : iterFwdDiff 1 x n = x (n + 1) - x n := (rfl)

/-- As functions on $\mathbb{N}$, `iterFwdDiff 1 x` equals `fwdDiff 1 x`. -/
theorem iterFwdDiff_one_eq_fwdDiff (x : ℕ → ℝ) : iterFwdDiff 1 x = fwdDiff 1 x := (rfl)

/-- Step recurrence for `iterFwdDiff`:
$(\Delta^{m + 1} x)(n) = (\Delta^m x)(n + 1) - (\Delta^m x)(n)$. -/
theorem iterFwdDiff_succ (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    iterFwdDiff (m + 1) x n = iterFwdDiff m x (n + 1) - iterFwdDiff m x n := by
  rw [iterFwdDiff_def, Function.iterate_succ_apply']; rfl

/-- Additivity of `iterFwdDiff`. -/
@[simp]
theorem iterFwdDiff_add (m : ℕ) (x y : ℕ → ℝ) (n : ℕ) :
    iterFwdDiff m (x + y) n = iterFwdDiff m x n + iterFwdDiff m y n := by simp [iterFwdDiff_def]

/-- Scalar homogeneity of `iterFwdDiff`. -/
@[simp]
theorem iterFwdDiff_smul (m : ℕ) (c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    iterFwdDiff m (c • x) n = c * iterFwdDiff m x n := by simp [iterFwdDiff_def]

/-- For $m \ge 1$, the $m$-th forward difference of a constant sequence vanishes. -/
theorem iterFwdDiff_const_of_pos {m : ℕ} (hm : 0 < m) (c : ℝ) (n : ℕ) :
    iterFwdDiff m (fun _ ↦ c) n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [iterFwdDiff_def, Function.iterate_succ_apply, fwdDiff_const]
  clear hm; revert n
  induction k with
  | zero => intro n; rfl
  | succ j ih => intro n; rw [Function.iterate_succ_apply', fwdDiff, ih, ih, sub_self]

/-- Binomial alternating-shift expansion of the $m$-th iterated forward difference:
$$(\Delta^m x)(n) = \sum_{k=0}^m \binom{m}{k} (-1)^{m - k} x(n + k).$$ -/
theorem iterFwdDiff_eq_sum (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    iterFwdDiff m x n =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-1) ^ (m - k) * x (n + k) := by
  rw [iterFwdDiff_def, fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, mul_one]; ring

/-! ### Discrete fractional sums and Caputo-like fractional differences -/

/-- The discrete fractional sum $(\Delta^{-\beta} x)(\beta + n)$ of order $\beta \in \mathbb{R}$,
indexed by $n \in \mathbb{N}$ (representing the grid point $\beta + n \in \mathbb{N}_\beta$):
$$(\Delta^{-\beta} x)(\beta + n) := \frac{1}{\Gamma(\beta)} \sum_{s=0}^n
  \frac{\Gamma(\beta + n - s)}{\Gamma(n - s + 1)}\, x(s).$$ -/
noncomputable def fractionalSum (β : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.Gamma β) *
    ∑ s ∈ Finset.range (n + 1),
      (Real.Gamma (β + (n - s : ℕ)) / Real.Gamma ((n - s : ℕ) + 1)) * x s

/-- Definitional expansion of `PaperLib.FractionalDifference.fractionalSum`. -/
theorem fractionalSum_def (β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    fractionalSum β x n =
      (1 / Real.Gamma β) *
        ∑ s ∈ Finset.range (n + 1),
          (Real.Gamma (β + (n - s : ℕ)) / Real.Gamma ((n - s : ℕ) + 1)) * x s := (rfl)

/-- Additivity of `fractionalSum` in the input sequence. -/
theorem fractionalSum_add (β : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    fractionalSum β (x + y) n = fractionalSum β x n + fractionalSum β y n := by
  simp only [fractionalSum_def, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_add]

/-- Subtraction preservation of `fractionalSum`. -/
theorem fractionalSum_sub (β : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    fractionalSum β (x - y) n = fractionalSum β x n - fractionalSum β y n := by
  simp only [fractionalSum_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `fractionalSum`. -/
@[simp]
theorem fractionalSum_smul (β c : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    fractionalSum β (c • x) n = c * fractionalSum β x n := by
  simp only [fractionalSum_def, Pi.smul_apply, smul_eq_mul, ← mul_left_comm c, ← Finset.mul_sum]

/-- For every $\beta > 0$, the discrete fractional sum `fractionalSum β x` coincides with the
causal Cauchy convolution `binomSeq β ⋆ᵣ₊ x`. -/
theorem fractionalSum_eq_addRingConvolution {β : ℝ} (hβ : 0 < β) (x : ℕ → ℝ) (n : ℕ) :
    fractionalSum β x n = (binomSeq β ⋆ᵣ₊ x) n := by
  rw [fractionalSum_def, DiscreteConvolution.nat_addRingConvolution_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [binomSeq_eq_gamma_div hβ (n - s), add_comm β]; ring

/-- Function-level causal convolution representation of `fractionalSum β x` for $\beta > 0$. -/
theorem fractionalSum_eq_addRingConvolution_fn {β : ℝ} (hβ : 0 < β) (x : ℕ → ℝ) :
    fractionalSum β x = binomSeq β ⋆ᵣ₊ x := funext (fractionalSum_eq_addRingConvolution hβ x)

/-- At index $n = 0$, the fractional sum of order $\beta > 0$ evaluates to $x(0)$. -/
@[simp]
theorem fractionalSum_apply_zero {β : ℝ} (hβ : 0 < β) (x : ℕ → ℝ) :
    fractionalSum β x 0 = x 0 := by
  rw [fractionalSum_eq_addRingConvolution hβ,
    DiscreteConvolution.nat_addRingConvolution_apply_zero, binomSeq_zero, one_mul]

/-- Semigroup law for discrete fractional sums: for $\alpha > 0$ and $\beta > 0$,
$\Delta^{-\alpha}(\Delta^{-\beta} x) = \Delta^{-(\alpha + \beta)} x$. -/
theorem fractionalSum_fractionalSum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℕ → ℝ) (n : ℕ) :
    fractionalSum α (fractionalSum β x) n = fractionalSum (α + β) x n := by
  rw [fractionalSum_eq_addRingConvolution_fn hβ, fractionalSum_eq_addRingConvolution hα,
    ← DiscreteConvolution.nat_addRingConvolution_assoc, binomSeq_addRingConvolution,
    ← fractionalSum_eq_addRingConvolution (add_pos hα hβ)]

/-- Caputo-like fractional difference of order $\mu \in \mathbb{R}$ relative to integer order
$m \in \mathbb{N}$: equal to `fractionalSum (m - μ) (iterFwdDiff m x) n` when $\mu \ne m$, and
smoothly reducing to `iterFwdDiff m x n` when $\mu = m$. -/
noncomputable def caputoDiffOfOrder (m : ℕ) (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if μ = m then iterFwdDiff m x n else fractionalSum ((m : ℝ) - μ) (iterFwdDiff m x) n

/-- Definitional expansion of `PaperLib.FractionalDifference.caputoDiffOfOrder`. -/
theorem caputoDiffOfOrder_def (m : ℕ) (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOfOrder m μ x n =
      if μ = m then iterFwdDiff m x n
      else fractionalSum ((m : ℝ) - μ) (iterFwdDiff m x) n := (rfl)

/-- At integer order $\mu = m$, `caputoDiffOfOrder m m` equals `iterFwdDiff m`. -/
@[simp]
theorem caputoDiffOfOrder_natCast (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOfOrder m (m : ℝ) x n = iterFwdDiff m x n := by simp [caputoDiffOfOrder_def]

/-- For $\mu < m$, `caputoDiffOfOrder m μ x n` equals
`fractionalSum (m - μ) (iterFwdDiff m x) n`. -/
theorem caputoDiffOfOrder_of_lt {m : ℕ} {μ : ℝ} (hμ : μ < m) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOfOrder m μ x n = fractionalSum ((m : ℝ) - μ) (iterFwdDiff m x) n := by
  rw [caputoDiffOfOrder_def, ite_eq_right hμ.ne]

private lemma binomSeq_zero_addRingConvolution (g : ℕ → ℝ) (n : ℕ) :
    (binomSeq 0 ⋆ᵣ₊ g) n = g n := by
  rw [DiscreteConvolution.nat_addRingConvolution_apply_swap,
    Finset.sum_eq_single 0 (fun s _ hs ↦ by rw [binomSeq_zero_left, ite_eq_right hs, zero_mul])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0),
    binomSeq_zero, Nat.sub_zero, one_mul]

/-- Unified causal convolution formula for `caputoDiffOfOrder`: for all $\mu \le m$,
`caputoDiffOfOrder m μ x n = (binomSeq (m - μ) ⋆ᵣ₊ iterFwdDiff m x) n`. -/
theorem caputoDiffOfOrder_eq_addRingConvolution {m : ℕ} {μ : ℝ} (hμ : μ ≤ m)
    (x : ℕ → ℝ) (n : ℕ) :
    caputoDiffOfOrder m μ x n = (binomSeq ((m : ℝ) - μ) ⋆ᵣ₊ iterFwdDiff m x) n := by
  rcases eq_or_lt_of_le hμ with rfl | hlt
  · rw [caputoDiffOfOrder_natCast, sub_self, binomSeq_zero_addRingConvolution]
  · rw [caputoDiffOfOrder_of_lt hlt, fractionalSum_eq_addRingConvolution (sub_pos.mpr hlt)]

/-- The Caputo-like fractional difference $(\Delta^\mu x)(m - \mu + n)$ of order
$\mu \in \mathbb{R}$ with canonical ceiling integer order $m = \lceil \mu \rceil_+$. -/
noncomputable def caputoDiff (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  caputoDiffOfOrder (Nat.ceil μ) μ x n

/-- Definitional expansion of `PaperLib.FractionalDifference.caputoDiff`. -/
theorem caputoDiff_def (μ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n = caputoDiffOfOrder (Nat.ceil μ) μ x n := (rfl)

/-- Whenever $m \ge 1$ and $m - 1 < \mu \le m$, $\lceil \mu \rceil_+ = m$ and `caputoDiff μ`
coincides with `caputoDiffOfOrder m μ`. -/
theorem caputoDiff_eq_caputoDiffOfOrder {m : ℕ} {μ : ℝ} (hm : 1 ≤ m)
    (hμ₀ : (m : ℝ) - 1 < μ) (hμ₁ : μ ≤ m) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n = caputoDiffOfOrder m μ x n := by
  rw [caputoDiff_def, show Nat.ceil μ = m from
    (Nat.ceil_eq_iff (by omega)).mpr ⟨by rw [Nat.cast_sub hm, Nat.cast_one]; exact hμ₀, hμ₁⟩]

/-- At any nonnegative integer cast $(m : \mathbb{R})$, `caputoDiff m` equals `iterFwdDiff m`. -/
@[simp]
theorem caputoDiff_natCast (m : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff (m : ℝ) x n = iterFwdDiff m x n := by
  rw [caputoDiff_def, Nat.ceil_natCast, caputoDiffOfOrder_natCast]

/-- At $\mu = 1$, `caputoDiff 1 x n` reduces to the first forward difference $x(n + 1) - x(n)$. -/
@[simp]
theorem caputoDiff_one (x : ℕ → ℝ) (n : ℕ) : caputoDiff 1 x n = x (n + 1) - x n := by
  simpa using caputoDiff_natCast 1 x n

/-- For $0 < \mu \le 1$, `caputoDiff μ` equals `caputoDiffOfOrder 1 μ`. -/
theorem caputoDiff_eq_caputoDiffOfOrder_one {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n = caputoDiffOfOrder 1 μ x n :=
  caputoDiff_eq_caputoDiffOfOrder le_rfl (by simpa using hμ₀) (by simpa using hμ₁) x n

/-- For $0 < \mu < 1$, the Caputo-like fractional difference equals the fractional sum of order
$1 - \mu$ applied to the first forward difference `fwdDiff 1 x`. -/
theorem caputoDiff_of_mem_Ioo {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n = fractionalSum (1 - μ) (fwdDiff 1 x) n := by
  rw [caputoDiff_eq_caputoDiffOfOrder_one hμ₀ hμ₁.le,
    caputoDiffOfOrder_of_lt (by exact_mod_cast hμ₁), Nat.cast_one, iterFwdDiff_one_eq_fwdDiff]

/-- Unified causal convolution representation of `caputoDiff μ` across the entire interval
$0 < \mu \le 1$: `caputoDiff μ x n = (binomSeq (1 - μ) ⋆ᵣ₊ fwdDiff 1 x) n`. -/
theorem caputoDiff_eq_addRingConvolution {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (x : ℕ → ℝ) (n : ℕ) :
    caputoDiff μ x n = (binomSeq (1 - μ) ⋆ᵣ₊ fwdDiff 1 x) n := by
  rw [caputoDiff_eq_caputoDiffOfOrder_one hμ₀ hμ₁,
    caputoDiffOfOrder_eq_addRingConvolution (by exact_mod_cast hμ₁), Nat.cast_one,
    iterFwdDiff_one_eq_fwdDiff]

/-- For every $\mu > 0$, the Caputo-like fractional difference of a constant sequence vanishes. -/
@[simp]
theorem caputoDiff_const {μ : ℝ} (hμ : 0 < μ) (c : ℝ) (n : ℕ) :
    caputoDiff μ (fun _ ↦ c) n = 0 := by
  rw [caputoDiff_def, caputoDiffOfOrder_eq_addRingConvolution (Nat.le_ceil μ),
    show iterFwdDiff (Nat.ceil μ) (fun _ ↦ c) = 0 from
      funext (iterFwdDiff_const_of_pos (Nat.ceil_pos.mpr hμ) c),
    DiscreteConvolution.addRingConvolution_zero, Pi.zero_apply]

/-- Non-vacuity benchmark: for $0 < \mu \le 1$, the Caputo-like fractional difference of the unit
ramp $k \mapsto (k : \mathbb{R})$ equals $k^{2 - \mu}(n)$ (in particular $1$ at $n = 0$). -/
theorem caputoDiff_natCast_id {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (n : ℕ) :
    caputoDiff μ (fun k : ℕ ↦ (k : ℝ)) n = binomSeq (2 - μ) n := by
  have hfd : fwdDiff 1 (fun k : ℕ ↦ (k : ℝ)) = binomSeq 1 := by ext k; simp [fwdDiff]
  rw [caputoDiff_eq_addRingConvolution hμ₀ hμ₁, hfd, binomSeq_addRingConvolution,
    show 1 - μ + 1 = 2 - μ by ring]

/-! ### Fulai–Xiannan–Yong Volterra summation equivalence -/

private lemma binomSeq_one_addRingConvolution_fwdDiff (x : ℕ → ℝ) (t : ℕ) :
    (binomSeq 1 ⋆ᵣ₊ fwdDiff 1 x) t = x (t + 1) - x 0 := by
  rw [DiscreteConvolution.nat_addRingConvolution_apply,
    Finset.sum_congr rfl fun s _ ↦ by rw [binomSeq_one_left, one_mul]]
  exact Finset.sum_range_sub x (t + 1)

private lemma caputoDiff_eq_iff_addRingConvolution_aux {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (x g : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = g n) ↔
      ∀ t : ℕ, x (t + 1) = x 0 + (binomSeq α ⋆ᵣ₊ g) t := by
  have hinj := DiscreteConvolution.nat_addRingConvolution_right_injective (f := binomSeq α)
    (by rw [binomSeq_zero]; exact isUnit_one)
  have hlhs : (∀ n : ℕ, caputoDiff α x n = g n) ↔ binomSeq (1 - α) ⋆ᵣ₊ fwdDiff 1 x = g := by
    simp_rw [caputoDiff_eq_addRingConvolution hα₀ hα₁, funext_iff]
  rw [hlhs, ← hinj.eq_iff, ← DiscreteConvolution.nat_addRingConvolution_assoc,
    binomSeq_addRingConvolution, add_sub_cancel, funext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [binomSeq_one_addRingConvolution_fwdDiff, sub_eq_iff_eq_add, add_comm _ (x 0)]

/-- Convolution form of the **Fulai–Xiannan–Yong Volterra summation equivalence**: for
$0 < \alpha \le 1$, $f : \mathbb{R} \to \mathbb{R}$, and $x : \mathbb{N} \to \mathbb{R}$,
$(\Delta^\alpha x)(1 - \alpha + n) = f(x(n)) - x(n)$ holds for all $n \in \mathbb{N}$ if and only
if $x(t + 1) = x(0) + (\tilde{\phi}_\alpha * (f \circ x - x))(t)$ holds for all
$t \in \mathbb{N}$. -/
theorem caputoDiff_eq_iff_addRingConvolution {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (f : ℝ → ℝ) (x : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = f (x n) - x n) ↔
      ∀ t : ℕ, x (t + 1) = x 0 + (binomSeq α ⋆ᵣ₊ fun j ↦ f (x j) - x j) t :=
  caputoDiff_eq_iff_addRingConvolution_aux hα₀ hα₁ x (fun j ↦ f (x j) - x j)

private lemma caputoDiff_eq_iff_volterra_range_aux {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (x g : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = g n) ↔
      ∀ t : ℕ, x (t + 1) = x 0 + (1 / Real.Gamma α) *
        ∑ j ∈ Finset.range (t + 1),
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) * g j := by
  rw [caputoDiff_eq_iff_addRingConvolution_aux hα₀ hα₁]
  refine forall_congr' fun t ↦ ?_
  rw [DiscreteConvolution.nat_addRingConvolution_apply, Finset.mul_sum]
  refine iff_of_eq (congrArg (x (t + 1) = x 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [binomSeq_eq_gamma_div hα₀ (t - j)]; ring

/-- Zero-indexed (`Finset.range (t + 1)`) Gamma-kernel form of the **Fulai–Xiannan–Yong Volterra
summation equivalence** for $0 < \alpha \le 1$. -/
theorem caputoDiff_eq_iff_volterra_range {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (f : ℝ → ℝ) (x : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = f (x n) - x n) ↔
      ∀ t : ℕ, x (t + 1) = x 0 + (1 / Real.Gamma α) *
        ∑ j ∈ Finset.range (t + 1),
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
            (f (x j) - x j) :=
  caputoDiff_eq_iff_volterra_range_aux hα₀ hα₁ x (fun j ↦ f (x j) - x j)

private lemma caputoDiff_eq_iff_volterra_aux {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (x g : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = g n) ↔
      ∀ t : ℕ, x t = x 0 + (1 / Real.Gamma α) *
        ∑ j ∈ Finset.Icc 1 t,
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) * g (j - 1) := by
  rw [caputoDiff_eq_iff_volterra_range_aux hα₀ hα₁]
  have hbij (t : ℕ) :
      ∑ j ∈ Finset.range (t + 1),
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) * g j =
        ∑ k ∈ Finset.Icc 1 (t + 1),
          (Real.Gamma ((t + 1 - k : ℕ) + α) / Real.Gamma ((t + 1 - k : ℕ) + 1)) * g (k - 1) :=
    Finset.sum_nbij' (fun j ↦ j + 1) (fun k ↦ k - 1)
      (fun _ hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩)
      (fun _ hk ↦ Finset.mem_range.mpr (Nat.sub_lt_right_of_lt_add (Finset.mem_Icc.mp hk).1
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)))
      (fun _ _ ↦ rfl) (fun _ hk ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1)
      fun j _ ↦ by rw [Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel]
  exact ⟨fun h t ↦ match t with | 0 => by simp | s + 1 => by rw [← hbij s]; exact h s,
    fun h s ↦ by rw [hbij s]; exact h (s + 1)⟩

/-- **Fulai–Xiannan–Yong Volterra Summation Equivalence**: for $0 < \alpha \le 1$,
$f : \mathbb{R} \to \mathbb{R}$, and $x : \mathbb{N} \to \mathbb{R}$, the Caputo-like fractional
difference equation `∀ n, caputoDiff α x n = f (x n) - x n` holds if and only if $x$ satisfies the
discrete Volterra summation equation
$$x(t) = x(0) + \frac{1}{\Gamma(\alpha)} \sum_{j=1}^t
  \frac{\Gamma(t - j + \alpha)}{\Gamma(t - j + 1)}\bigl(f(x(j - 1)) - x(j - 1)\bigr)$$
for every $t \in \mathbb{N}$. -/
theorem caputoDiff_eq_iff_volterra {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (f : ℝ → ℝ) (x : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = f (x n) - x n) ↔
      ∀ t : ℕ, x t = x 0 + (1 / Real.Gamma α) *
        ∑ j ∈ Finset.Icc 1 t,
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
            (f (x (j - 1)) - x (j - 1)) :=
  caputoDiff_eq_iff_volterra_aux hα₀ hα₁ x (fun j ↦ f (x j) - x j)

/-- Componentwise vector-valued **Fulai–Xiannan–Yong Volterra summation equivalence** on
`ℕ → ι → ℝ` for any index type `ι` and $0 < \alpha \le 1$. -/
theorem caputoDiff_coord_eq_iff_volterra {ι : Type*} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (F : (ι → ℝ) → (ι → ℝ)) (X : ℕ → ι → ℝ) :
    (∀ (n : ℕ) (i : ι), caputoDiff α (fun k ↦ X k i) n = F (X n) i - X n i) ↔
      ∀ (t : ℕ) (i : ι), X t i = X 0 i + (1 / Real.Gamma α) *
        ∑ j ∈ Finset.Icc 1 t,
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
            (F (X (j - 1)) i - X (j - 1) i) := by
  rw [forall_comm (α := ℕ), forall_comm (α := ℕ)]
  exact forall_congr' fun i ↦
    caputoDiff_eq_iff_volterra_aux hα₀ hα₁ (fun k ↦ X k i) (fun k ↦ F (X k) i - X k i)

/-! ### Unilateral Z-transform, operational calculus, convolution, and binomial laws -/

/-- Absolute convergence predicate `Summable (fun k ↦ ‖y k * (z⁻¹) ^ k‖)` for the unilateral
Z-transform of $y : \mathbb{N} \to \mathbb{C}$ at $z \in \mathbb{C}$. -/
def HasZTransformAt (y : ℕ → ℂ) (z : ℂ) : Prop :=
  Summable (fun k : ℕ ↦ ‖y k * (z⁻¹) ^ k‖)

/-- Definitional expansion of `PaperLib.FractionalDifference.HasZTransformAt`. -/
theorem hasZTransformAt_def (y : ℕ → ℂ) (z : ℂ) :
    HasZTransformAt y z = Summable (fun k : ℕ ↦ ‖y k * (z⁻¹) ^ k‖) := (rfl)

/-- Iff characterization of `HasZTransformAt`. -/
theorem hasZTransformAt_iff {y : ℕ → ℂ} {z : ℂ} :
    HasZTransformAt y z ↔ Summable (fun k : ℕ ↦ ‖y k * (z⁻¹) ^ k‖) := Iff.rfl

/-- Factored norm characterization $\sum_{k=0}^\infty \|y(k)\|\,\|z\|^{-k} < \infty$ of
`HasZTransformAt`. -/
theorem hasZTransformAt_iff_norm_mul_inv_pow {y : ℕ → ℂ} {z : ℂ} :
    HasZTransformAt y z ↔ Summable (fun k : ℕ ↦ ‖y k‖ * (‖z‖⁻¹) ^ k) := by
  simp_rw [hasZTransformAt_iff, norm_mul, norm_pow, norm_inv]

/-- The region of absolute convergence
$\mathcal{D}_Z(y) := \{z \in \mathbb{C} \setminus \{0\} :
\sum_{k=0}^\infty |y(k)|\,|z|^{-k} < \infty\}$
of the unilateral Z-transform of $y : \mathbb{N} \to \mathbb{C}$. -/
def zTransformROC (y : ℕ → ℂ) : Set ℂ := {z : ℂ | z ≠ 0 ∧ HasZTransformAt y z}

/-- Definitional expansion of `PaperLib.FractionalDifference.zTransformROC`. -/
theorem zTransformROC_def (y : ℕ → ℂ) :
    zTransformROC y = {z : ℂ | z ≠ 0 ∧ HasZTransformAt y z} := (rfl)

@[simp]
theorem mem_zTransformROC_iff {y : ℕ → ℂ} {z : ℂ} :
    z ∈ zTransformROC y ↔ z ≠ 0 ∧ HasZTransformAt y z := Iff.rfl

/-- The unilateral Z-transform $Z[y](z) := \sum_{k=0}^\infty y(k)\,z^{-k}$ of a complex sequence
$y : \mathbb{N} \to \mathbb{C}$ at $z \in \mathbb{C}$. -/
noncomputable def zTransform (y : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k : ℕ, y k * (z⁻¹) ^ k

/-- Definitional expansion of `PaperLib.FractionalDifference.zTransform`. -/
theorem zTransform_def (y : ℕ → ℂ) (z : ℂ) :
    zTransform y z = ∑' k : ℕ, y k * (z⁻¹) ^ k := (rfl)

/-- Absolute Z-transform convergence implies unconditional summability of
$k \mapsto y(k) z^{-k}$. -/
theorem HasZTransformAt.summable {y : ℕ → ℂ} {z : ℂ} (hy : HasZTransformAt y z) :
    Summable (fun k : ℕ ↦ y k * (z⁻¹) ^ k) := Summable.of_norm hy

/-- Under `HasZTransformAt y z`, the Z-transform series has unconditional sum `zTransform y z`. -/
theorem HasZTransformAt.hasSum {y : ℕ → ℂ} {z : ℂ} (hy : HasZTransformAt y z) :
    HasSum (fun k : ℕ ↦ y k * (z⁻¹) ^ k) (zTransform y z) := hy.summable.hasSum

/-- Absolute convergence predicate for the unilateral Z-transform of a real sequence
$y : \mathbb{N} \to \mathbb{R}$ at $z \in \mathbb{C}$. -/
def HasRealZTransformAt (y : ℕ → ℝ) (z : ℂ) : Prop := HasZTransformAt (fun k ↦ (y k : ℂ)) z

/-- Definitional expansion of `PaperLib.FractionalDifference.HasRealZTransformAt`. -/
theorem hasRealZTransformAt_def (y : ℕ → ℝ) (z : ℂ) :
    HasRealZTransformAt y z = HasZTransformAt (fun k ↦ (y k : ℂ)) z := (rfl)

/-- Real-norm characterization $\sum_{k=0}^\infty |y(k)|\,\|z\|^{-k} < \infty$ of
`HasRealZTransformAt`. -/
theorem hasRealZTransformAt_iff {y : ℕ → ℝ} {z : ℂ} :
    HasRealZTransformAt y z ↔ Summable (fun k : ℕ ↦ |y k| * (‖z‖⁻¹) ^ k) := by
  simp_rw [hasRealZTransformAt_def, hasZTransformAt_iff_norm_mul_inv_pow, Complex.norm_real,
    Real.norm_eq_abs]

/-- The unilateral Z-transform $Z[y](z) := \sum_{k=0}^\infty y(k)\,z^{-k}$ of a real sequence
$y : \mathbb{N} \to \mathbb{R}$ at $z \in \mathbb{C}$. -/
noncomputable def realZTransform (y : ℕ → ℝ) (z : ℂ) : ℂ := zTransform (fun k ↦ (y k : ℂ)) z

/-- Definitional expansion of `PaperLib.FractionalDifference.realZTransform`. -/
theorem realZTransform_def (y : ℕ → ℝ) (z : ℂ) :
    realZTransform y z = zTransform (fun k ↦ (y k : ℂ)) z := (rfl)

@[simp]
theorem hasZTransformAt_zero (z : ℂ) : HasZTransformAt 0 z := by simp [hasZTransformAt_def]

@[simp]
theorem zTransform_zero (z : ℂ) : zTransform 0 z = 0 := by simp [zTransform_def]

@[simp]
theorem hasRealZTransformAt_zero (z : ℂ) : HasRealZTransformAt 0 z := by
  simp [hasRealZTransformAt_def, hasZTransformAt_def]

@[simp]
theorem realZTransform_zero (z : ℂ) : realZTransform 0 z = 0 := by
  simp [realZTransform_def, zTransform_def]

/-- Every finitely supported point mass `Pi.single n c` has an absolutely convergent Z-transform
at every $z \in \mathbb{C}$. -/
theorem hasZTransformAt_single (n : ℕ) (c z : ℂ) : HasZTransformAt (Pi.single n c) z :=
  summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
    rw [Finset.mem_singleton] at hk; simp [Pi.single_eq_of_ne hk]

/-- Z-transform of a point mass `Pi.single n c`: $Z[c \delta_n](z) = c z^{-n}$. -/
@[simp]
theorem zTransform_single (n : ℕ) (c z : ℂ) :
    zTransform (Pi.single n c) z = c * (z⁻¹) ^ n := by
  rw [zTransform_def, tsum_eq_single n fun k hk ↦ by simp [Pi.single_eq_of_ne hk]]; simp

/-- `HasZTransformAt y z` depends on $z$ only through $\|z\|$. -/
theorem HasZTransformAt.of_norm_eq {y : ℕ → ℂ} {z₁ z₂ : ℂ}
    (hy : HasZTransformAt y z₁) (hz : ‖z₂‖ = ‖z₁‖) : HasZTransformAt y z₂ := by
  rw [hasZTransformAt_iff_norm_mul_inv_pow, hz]; exact hasZTransformAt_iff_norm_mul_inv_pow.mp hy

/-- Exponential growth criterion for Z-transform convergence: if $\|y(k)\| \le C R^k$ for all
$k \in \mathbb{N}$ with $R \ge 0$, then `HasZTransformAt y z` holds whenever $R < \|z\|$. -/
theorem hasZTransformAt_of_norm_le_mul_pow {y : ℕ → ℂ} {C R : ℝ} {z : ℂ}
    (hR : 0 ≤ R) (hRz : R < ‖z‖) (hy : ∀ k : ℕ, ‖y k‖ ≤ C * R ^ k) :
    HasZTransformAt y z := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR hRz
  have hratio_lt : R * ‖z‖⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hz_pos]
  rw [hasZTransformAt_iff_norm_mul_inv_pow]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left C)
  calc ‖y k‖ * (‖z‖⁻¹) ^ k ≤ C * R ^ k * (‖z‖⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right (hy k) (by positivity)
    _ = C * (R * ‖z‖⁻¹) ^ k := by rw [mul_pow, mul_assoc]

/-- Real exponential growth criterion: if $|y(k)| \le C R^k$ ($R \ge 0$) and $R < \|z\|$, then
`HasRealZTransformAt y z` holds. -/
theorem hasRealZTransformAt_of_abs_le_mul_pow {y : ℕ → ℝ} {C R : ℝ} {z : ℂ}
    (hR : 0 ≤ R) (hRz : R < ‖z‖) (hy : ∀ k : ℕ, |y k| ≤ C * R ^ k) :
    HasRealZTransformAt y z :=
  hasZTransformAt_of_norm_le_mul_pow hR hRz fun k ↦ by simpa using hy k

/-- Closure of `HasZTransformAt` under pointwise addition. -/
theorem HasZTransformAt.add {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (hy₁ : HasZTransformAt y₁ z) (hy₂ : HasZTransformAt y₂ z) :
    HasZTransformAt (y₁ + y₂) z := by
  rw [hasZTransformAt_def] at hy₁ hy₂ ⊢
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [Pi.add_apply, add_mul]; exact norm_add_le _ _) (hy₁.add hy₂)

/-- Closure of `HasZTransformAt` under negation. -/
theorem HasZTransformAt.neg {y : ℕ → ℂ} {z : ℂ} (hy : HasZTransformAt y z) :
    HasZTransformAt (-y) z := by simpa [hasZTransformAt_def, neg_mul] using hy

/-- Closure of `HasZTransformAt` under pointwise subtraction. -/
theorem HasZTransformAt.sub {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (hy₁ : HasZTransformAt y₁ z) (hy₂ : HasZTransformAt y₂ z) :
    HasZTransformAt (y₁ - y₂) z := by rw [sub_eq_add_neg]; exact hy₁.add hy₂.neg

/-- Closure of `HasZTransformAt` under complex scalar multiplication. -/
theorem HasZTransformAt.smul (c : ℂ) {y : ℕ → ℂ} {z : ℂ} (hy : HasZTransformAt y z) :
    HasZTransformAt (c • y) z := by
  have h : (fun k : ℕ ↦ ‖(c • y) k * (z⁻¹) ^ k‖) = fun k : ℕ ↦ ‖c‖ * ‖y k * (z⁻¹) ^ k‖ := by
    ext k; rw [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul]
  rw [hasZTransformAt_def, h]; exact hy.mul_left ‖c‖

/-- Closure of `HasZTransformAt` under left multiplication by a constant $c \in \mathbb{C}$. -/
theorem HasZTransformAt.const_mul (c : ℂ) {y : ℕ → ℂ} {z : ℂ} (hy : HasZTransformAt y z) :
    HasZTransformAt (fun k ↦ c * y k) z := hy.smul c

/-- Additivity of the unilateral Z-transform:
$Z[y_1 + y_2](z) = Z[y_1](z) + Z[y_2](z)$. -/
theorem zTransform_add {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (hy₁ : HasZTransformAt y₁ z) (hy₂ : HasZTransformAt y₂ z) :
    zTransform (y₁ + y₂) z = zTransform y₁ z + zTransform y₂ z := by
  simp only [zTransform_def, Pi.add_apply, add_mul]; exact hy₁.summable.tsum_add hy₂.summable

/-- Negation commutes with `zTransform`. -/
@[simp]
theorem zTransform_neg (y : ℕ → ℂ) (z : ℂ) : zTransform (-y) z = -zTransform y z := by
  simp [zTransform_def, neg_mul, tsum_neg]

/-- Subtraction preservation of the unilateral Z-transform:
$Z[y_1 - y_2](z) = Z[y_1](z) - Z[y_2](z)$. -/
theorem zTransform_sub {y₁ y₂ : ℕ → ℂ} {z : ℂ}
    (hy₁ : HasZTransformAt y₁ z) (hy₂ : HasZTransformAt y₂ z) :
    zTransform (y₁ - y₂) z = zTransform y₁ z - zTransform y₂ z := by
  rw [sub_eq_add_neg, zTransform_add hy₁ hy₂.neg, zTransform_neg, ← sub_eq_add_neg]

/-- Complex scalar homogeneity of `zTransform`. -/
@[simp]
theorem zTransform_smul (c : ℂ) (y : ℕ → ℂ) (z : ℂ) :
    zTransform (c • y) z = c * zTransform y z := by
  simp only [zTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Pointwise constant-factor homogeneity of `zTransform`. -/
theorem zTransform_const_mul (c : ℂ) (y : ℕ → ℂ) (z : ℂ) :
    zTransform (fun k ↦ c * y k) z = c * zTransform y z := zTransform_smul c y z

/-- Finite-sum linearity of `zTransform`. -/
theorem zTransform_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, HasZTransformAt (f i) z) :
    zTransform (fun k ↦ ∑ i ∈ s, f i k) z = ∑ i ∈ s, zTransform (f i) z := by
  simp only [zTransform_def, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun i hi ↦ (hf i hi).summable

/-- Closure of `HasRealZTransformAt` under pointwise addition. -/
theorem HasRealZTransformAt.add {y₁ y₂ : ℕ → ℝ} {z : ℂ}
    (hy₁ : HasRealZTransformAt y₁ z) (hy₂ : HasRealZTransformAt y₂ z) :
    HasRealZTransformAt (y₁ + y₂) z := by
  simpa [hasRealZTransformAt_def, Pi.add_def] using HasZTransformAt.add hy₁ hy₂

/-- Closure of `HasRealZTransformAt` under pointwise subtraction. -/
theorem HasRealZTransformAt.sub {y₁ y₂ : ℕ → ℝ} {z : ℂ}
    (hy₁ : HasRealZTransformAt y₁ z) (hy₂ : HasRealZTransformAt y₂ z) :
    HasRealZTransformAt (y₁ - y₂) z := by
  simpa [hasRealZTransformAt_def, Pi.sub_def] using HasZTransformAt.sub hy₁ hy₂

/-- Closure of `HasRealZTransformAt` under real scalar multiplication. -/
theorem HasRealZTransformAt.const_mul (c : ℝ) {y : ℕ → ℝ} {z : ℂ}
    (hy : HasRealZTransformAt y z) : HasRealZTransformAt (fun k ↦ c * y k) z := by
  simpa [hasRealZTransformAt_def] using HasZTransformAt.const_mul (c : ℂ) hy

/-- Additivity of `realZTransform`. -/
theorem realZTransform_add {y₁ y₂ : ℕ → ℝ} {z : ℂ}
    (hy₁ : HasRealZTransformAt y₁ z) (hy₂ : HasRealZTransformAt y₂ z) :
    realZTransform (y₁ + y₂) z = realZTransform y₁ z + realZTransform y₂ z := by
  simpa [realZTransform_def, Pi.add_def] using zTransform_add hy₁ hy₂

/-- Subtraction preservation of `realZTransform`. -/
theorem realZTransform_sub {y₁ y₂ : ℕ → ℝ} {z : ℂ}
    (hy₁ : HasRealZTransformAt y₁ z) (hy₂ : HasRealZTransformAt y₂ z) :
    realZTransform (y₁ - y₂) z = realZTransform y₁ z - realZTransform y₂ z := by
  simpa [realZTransform_def, Pi.sub_def] using zTransform_sub hy₁ hy₂

/-- Real constant-factor homogeneity of `realZTransform`. -/
theorem realZTransform_const_mul (c : ℝ) (y : ℕ → ℝ) (z : ℂ) :
    realZTransform (fun k ↦ c * y k) z = (c : ℂ) * realZTransform y z := by
  simpa [realZTransform_def] using zTransform_const_mul (c : ℂ) (fun k ↦ (y k : ℂ)) z

/-- Equivalence of absolute Z-transform convergence under a $1$-step forward shift for $z \ne 0$:
`HasZTransformAt (fun t ↦ y (t + 1)) z ↔ HasZTransformAt y z`. -/
theorem hasZTransformAt_shift_one_iff {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    HasZTransformAt (fun t ↦ y (t + 1)) z ↔ HasZTransformAt y z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hshift : (Summable fun k : ℕ ↦ ‖y (k + 1) * (z⁻¹) ^ (k + 1)‖) ↔ HasZTransformAt y z :=
    summable_nat_add_iff (f := fun k : ℕ ↦ ‖y k * (z⁻¹) ^ k‖) 1
  rw [← hshift]
  have hcongr : (fun k : ℕ ↦ ‖y (k + 1) * (z⁻¹) ^ k‖) =
      fun k : ℕ ↦ ‖z‖ * ‖y (k + 1) * (z⁻¹) ^ (k + 1)‖ := by
    ext k
    rw [pow_succ, ← mul_assoc, norm_mul (y (k + 1) * (z⁻¹) ^ k), norm_inv,
      mul_comm _ ‖z‖⁻¹, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
  rw [hasZTransformAt_def, hcongr]
  exact ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hnorm_pos.ne'] using h.mul_left ‖z‖⁻¹,
    fun h ↦ h.mul_left ‖z‖⟩

/-- Forward $1$-step shift preserves `HasZTransformAt` for $z \ne 0$. -/
theorem hasZTransformAt_shift_one {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (hy : HasZTransformAt y z) :
    HasZTransformAt (fun t ↦ y (t + 1)) z := (hasZTransformAt_shift_one_iff hz).mpr hy

/-- **Forward $1$-step shift rule** for the unilateral Z-transform: for $z \ne 0$ and
`HasZTransformAt y z`,
$$Z[t \mapsto y(t + 1)](z) = z\,Z[y](z) - z\,y(0).$$ -/
theorem zTransform_shift_one {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (hy : HasZTransformAt y z) :
    zTransform (fun t ↦ y (t + 1)) z = z * zTransform y z - z * y 0 := by
  have hdecomp : zTransform y z = y 0 + z⁻¹ * zTransform (fun t ↦ y (t + 1)) z := by
    rw [zTransform_def, hy.summable.tsum_eq_zero_add, pow_zero, mul_one]
    congr 1
    have hpow : (fun k : ℕ ↦ y (k + 1) * (z⁻¹) ^ (k + 1)) =
        fun k : ℕ ↦ z⁻¹ * (y (k + 1) * (z⁻¹) ^ k) := by ext k; rw [pow_succ]; ring
    rw [hpow, tsum_mul_left, ← zTransform_def]
  rw [hdecomp, mul_add, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]; ring

/-- Forward $m$-step shift preserves `HasZTransformAt` for $z \ne 0$. -/
theorem hasZTransformAt_shift (m : ℕ) {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hy : HasZTransformAt y z) :
    HasZTransformAt (fun t ↦ y (t + m)) z := by
  induction m with
  | zero => simpa using hy
  | succ k ih => simpa [Nat.add_assoc, Nat.add_comm 1 k] using hasZTransformAt_shift_one hz ih

/-- **Forward $m$-step shift rule** for the unilateral Z-transform: for $z \ne 0$,
$m \in \mathbb{N}$, and `HasZTransformAt y z`,
$$Z[t \mapsto y(t + m)](z) = z^m Z[y](z) - \sum_{\ell=0}^{m-1} z^{m - \ell} y(\ell).$$ -/
theorem zTransform_shift (m : ℕ) {y : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (hy : HasZTransformAt y z) :
    zTransform (fun t ↦ y (t + m)) z =
      z ^ m * zTransform y z - ∑ l ∈ Finset.range m, z ^ (m - l) * y l := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hfun : (fun t : ℕ ↦ y (t + (k + 1))) = fun t : ℕ ↦ (fun s ↦ y (s + k)) (t + 1) := by
      ext t; simp [Nat.add_assoc, Nat.add_comm 1 k]
    rw [hfun, zTransform_shift_one hz (hasZTransformAt_shift k hz hy), Nat.zero_add, ih,
      Finset.sum_range_succ, Nat.add_sub_self_left, pow_one, mul_sub, Finset.mul_sum]
    have hsum : ∑ x ∈ Finset.range k, z * (z ^ (k - x) * y x) =
        ∑ x ∈ Finset.range k, z ^ (k + 1 - x) * y x :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_range] at hx
        rw [← mul_assoc, ← pow_succ', show k - x + 1 = k + 1 - x by omega]
    rw [hsum, pow_succ']; ring

/-- Real-sequence $1$-step shift rule for `realZTransform`. -/
theorem realZTransform_shift_one {y : ℕ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hy : HasRealZTransformAt y z) :
    realZTransform (fun t ↦ y (t + 1)) z = z * realZTransform y z - z * (y 0 : ℂ) :=
  zTransform_shift_one hz hy

/-- Real-sequence $m$-step shift rule for `realZTransform`. -/
theorem realZTransform_shift (m : ℕ) {y : ℕ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hy : HasRealZTransformAt y z) :
    realZTransform (fun t ↦ y (t + m)) z =
      z ^ m * realZTransform y z - ∑ l ∈ Finset.range m, z ^ (m - l) * (y l : ℂ) :=
  zTransform_shift m hz hy

/-- For every $c \in \mathbb{C}$ and $\|z\| > 1$, the constant sequence `fun _ ↦ c` has an
absolutely convergent Z-transform at $z$. -/
theorem hasZTransformAt_const (c : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasZTransformAt (fun _ ↦ c) z :=
  hasZTransformAt_of_norm_le_mul_pow (C := ‖c‖) (R := 1) zero_le_one hz fun _ ↦ by simp

/-- **Constant-sequence Z-transform**: for $c \in \mathbb{C}$ and $\|z\| > 1$,
$$Z[c](z) = \frac{c}{1 - z^{-1}}.$$ -/
theorem zTransform_const (c : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    zTransform (fun _ ↦ c) z = c / (1 - z⁻¹) := by
  have hinv_lt : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  rw [zTransform_def, tsum_mul_left, tsum_geometric_of_norm_lt_one hinv_lt, div_eq_mul_inv]

/-- Real constant-sequence Z-transform convergence for $\|z\| > 1$. -/
theorem hasRealZTransformAt_const (c : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasRealZTransformAt (fun _ ↦ c) z := hasZTransformAt_const (c : ℂ) hz

/-- Real constant-sequence Z-transform formula for $\|z\| > 1$. -/
theorem realZTransform_const (c : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    realZTransform (fun _ ↦ c) z = (c : ℂ) / (1 - z⁻¹) := zTransform_const (c : ℂ) hz

/-- **Cauchy Convolution Convergence Theorem** for the unilateral Z-transform: if
`HasZTransformAt φ z` and `HasZTransformAt x z`, then `HasZTransformAt (φ ⋆ᵣ₊ x) z`. -/
theorem hasZTransformAt_addRingConvolution {φ x : ℕ → ℂ} {z : ℂ}
    (hφ : HasZTransformAt φ z) (hx : HasZTransformAt x z) :
    HasZTransformAt (φ ⋆ᵣ₊ x) z := by
  let w : ℂ := z⁻¹
  have hφ' : Summable fun i : ℕ ↦ ‖‖φ i * w ^ i‖‖ := by
    simpa only [norm_norm] using hasZTransformAt_def φ z ▸ hφ
  have hx' : Summable fun j : ℕ ↦ ‖‖x j * w ^ j‖‖ := by
    simpa only [norm_norm] using hasZTransformAt_def x z ▸ hx
  have hprod :
      HasSum (fun p : ℕ × ℕ ↦ ‖φ p.1 * w ^ p.1‖ * ‖x p.2 * w ^ p.2‖)
        ((∑' i : ℕ, ‖φ i * w ^ i‖) * (∑' j : ℕ, ‖x j * w ^ j‖)) :=
    (hasZTransformAt_def φ z ▸ hφ).hasSum.mul (hasZTransformAt_def x z ▸ hx).hasSum
      (summable_mul_of_summable_norm hφ' hx')
  have hsigma :
      HasSum (fun q : Σ n : ℕ, Finset.antidiagonal n ↦
          ‖φ q.2.val.1 * w ^ q.2.val.1‖ * ‖x q.2.val.2 * w ^ q.2.val.2‖)
        ((∑' i : ℕ, ‖φ i * w ^ i‖) * (∑' j : ℕ, ‖x j * w ^ j‖)) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hprod
  have hdom :
      Summable fun n : ℕ ↦
        ∑ p ∈ Finset.antidiagonal n, ‖φ p.1 * w ^ p.1‖ * ‖x p.2 * w ^ p.2‖ := by
    refine (hsigma.sigma fun n ↦ ?_).summable
    have hsum := Finset.sum_attach (Finset.antidiagonal n)
      (fun p ↦ ‖φ p.1 * w ^ p.1‖ * ‖x p.2 * w ^ p.2‖)
    simpa only [Finset.univ_eq_attach, hsum] using hasSum_fintype
      (fun y : Finset.antidiagonal n ↦ ‖φ y.val.1 * w ^ y.val.1‖ * ‖x y.val.2 * w ^ y.val.2‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  change ‖(φ ⋆ᵣ₊ x) n * w ^ n‖ ≤
    ∑ p ∈ Finset.antidiagonal n, ‖φ p.1 * w ^ p.1‖ * ‖x p.2 * w ^ p.2‖
  rw [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hpow : w ^ n = w ^ p.1 * w ^ p.2 := by rw [← pow_add, Finset.mem_antidiagonal.mp hp]
  rw [hpow, show φ p.1 * x p.2 * (w ^ p.1 * w ^ p.2) =
      (φ p.1 * w ^ p.1) * (x p.2 * w ^ p.2) by ring, norm_mul]

/-- **Cauchy Convolution Theorem** for the unilateral Z-transform: if `HasZTransformAt φ z` and
`HasZTransformAt x z`, then
$$Z[\varphi * x](z) = Z[\varphi](z)\,Z[x](z).$$ -/
theorem zTransform_addRingConvolution {φ x : ℕ → ℂ} {z : ℂ}
    (hφ : HasZTransformAt φ z) (hx : HasZTransformAt x z) :
    zTransform (φ ⋆ᵣ₊ x) z = zTransform φ z * zTransform x z := by
  let w : ℂ := z⁻¹
  have hprod :
      HasSum (fun p : ℕ × ℕ ↦ (φ p.1 * w ^ p.1) * (x p.2 * w ^ p.2))
        (zTransform φ z * zTransform x z) :=
    hφ.hasSum.mul hx.hasSum (summable_mul_of_summable_norm hφ hx)
  have hsigma :
      HasSum (fun q : Σ n : ℕ, Finset.antidiagonal n ↦ (φ q.2.val.1 * x q.2.val.2) * w ^ q.1)
        (zTransform φ z * zTransform x z) := by
    refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hprod).congr_fun ?_
    rintro ⟨n, ⟨i, j⟩, hij⟩
    have hpow : w ^ i * w ^ j = w ^ n := by rw [← pow_add, Finset.mem_antidiagonal.mp hij]
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [← hpow]; ring
  have hfiber : HasSum (fun n : ℕ ↦ (φ ⋆ᵣ₊ x) n * w ^ n) (zTransform φ z * zTransform x z) := by
    refine hsigma.sigma fun n ↦ ?_
    have hsum : (∑ y : Finset.antidiagonal n, (φ y.val.1 * x y.val.2) * w ^ n) =
        (φ ⋆ᵣ₊ x) n * w ^ n := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ (φ p.1 * x p.2) * w ^ n),
        ← Finset.sum_mul, DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal]
    simpa only [hsum] using
      hasSum_fintype (fun y : Finset.antidiagonal n ↦ (φ y.val.1 * x y.val.2) * w ^ n)
  rw [zTransform_def]; exact hfiber.tsum_eq

private lemma ofReal_nat_addRingConvolution (φ x : ℕ → ℝ) :
    (fun n : ℕ ↦ (((φ ⋆ᵣ₊ x) n : ℝ) : ℂ)) =
      (fun k : ℕ ↦ (φ k : ℂ)) ⋆ᵣ₊ (fun k : ℕ ↦ (x k : ℂ)) := by
  ext n
  rw [DiscreteConvolution.nat_addRingConvolution_apply,
    DiscreteConvolution.nat_addRingConvolution_apply]
  push_cast; rfl

/-- Real-sequence Cauchy convolution convergence for `HasRealZTransformAt`. -/
theorem hasRealZTransformAt_addRingConvolution {φ x : ℕ → ℝ} {z : ℂ}
    (hφ : HasRealZTransformAt φ z) (hx : HasRealZTransformAt x z) :
    HasRealZTransformAt (φ ⋆ᵣ₊ x) z := by
  rw [hasRealZTransformAt_def, ofReal_nat_addRingConvolution]
  exact hasZTransformAt_addRingConvolution hφ hx

/-- Real-sequence **Cauchy Convolution Theorem** for `realZTransform`:
`realZTransform (φ ⋆ᵣ₊ x) z = realZTransform φ z * realZTransform x z`. -/
theorem realZTransform_addRingConvolution {φ x : ℕ → ℝ} {z : ℂ}
    (hφ : HasRealZTransformAt φ z) (hx : HasRealZTransformAt x z) :
    realZTransform (φ ⋆ᵣ₊ x) z = realZTransform φ z * realZTransform x z := by
  rw [realZTransform_def, ofReal_nat_addRingConvolution]
  exact zTransform_addRingConvolution hφ hx

/-- For every $\alpha \in \mathbb{R}$ and every $z \in \mathbb{C}$ in the open exterior disk
$\|z\| > 1$, the generalized binomial memory sequence `binomSeq α` has an absolutely convergent
Z-transform at $z$. -/
theorem hasRealZTransformAt_binomSeq (α : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    HasRealZTransformAt (binomSeq α) z := by
  rw [hasRealZTransformAt_def, hasZTransformAt_def, summable_norm_iff]
  exact (hasSum_binomSeq_mul_pow (α := α)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)).summable

/-- Negative-exponent **Binomial Kernel Z-Transform** on $\|z\| > 1$: for all
$\alpha \in \mathbb{R}$ and $\|z\| > 1$,
$$Z[\tilde{\phi}_\alpha](z) = (1 - z^{-1})^{-\alpha}.$$ -/
theorem realZTransform_binomSeq_eq_cpow_neg (α : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    realZTransform (binomSeq α) z = (1 - z⁻¹) ^ (-(α : ℂ)) :=
  (hasSum_binomSeq_mul_pow (α := α) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)).tsum_eq

/-- Reciprocal-power **Binomial Kernel Z-Transform** on $\|z\| > 1$: for all
$\alpha \in \mathbb{R}$ and $\|z\| > 1$,
$$Z[\tilde{\phi}_\alpha](z) = \frac{1}{(1 - z^{-1})^\alpha}.$$ -/
theorem realZTransform_binomSeq (α : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    realZTransform (binomSeq α) z = 1 / (1 - z⁻¹) ^ (α : ℂ) := by
  rw [realZTransform_binomSeq_eq_cpow_neg α hz, Complex.cpow_neg, one_div]

/-- Closed-exterior Z-transform convergence for negative-order binomial kernels `binomSeq (-γ)`
($0 \le \gamma \le 1$) on $\|z\| \ge 1$. -/
theorem hasRealZTransformAt_binomSeq_neg_of_one_le_norm {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    HasRealZTransformAt (binomSeq (-γ)) z := by
  rw [hasRealZTransformAt_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ ?_)
    (summable_abs_binomSeq_neg hγ₀ hγ₁)
  exact mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz))

/-- Closed-exterior Z-transform of negative-order binomial kernels `binomSeq (-γ)` for
$0 \le \gamma \le 1$ and $\|z\| \ge 1$:
$$Z[\tilde{\phi}_{-\gamma}](z) = (1 - z^{-1})^\gamma.$$ -/
theorem realZTransform_binomSeq_neg_of_one_le_norm {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    realZTransform (binomSeq (-γ)) z = (1 - z⁻¹) ^ (γ : ℂ) :=
  (hasSum_binomSeq_neg_mul_pow_closedBall hγ₀ hγ₁
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)).tsum_eq

/-- Boundary sharpness for `zTransform_const`: at any $z \ne 0$ with $\|z\| \le 1$, the constant
unit sequence `fun _ ↦ (1 : ℂ)` fails `HasZTransformAt`. -/
theorem not_hasZTransformAt_one_of_norm_le_one {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : ‖z‖ ≤ 1) :
    ¬ HasZTransformAt (fun _ ↦ (1 : ℂ)) z := by
  rw [hasZTransformAt_iff_norm_mul_inv_pow]
  have hge : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hz₀)).mpr hz₁
  intro hsum
  exact absurd (Summable.of_nonneg_of_le (fun _ ↦ zero_le_one)
    (fun k ↦ by rw [norm_one, one_mul]; exact one_le_pow₀ hge) hsum).tendsto_atTop_zero
    (by norm_num)

/-- Boundary sharpness for `hasRealZTransformAt_binomSeq`: for $\alpha > 0$, `binomSeq α` does not
have an absolutely convergent Z-transform at $z = 1$. -/
theorem not_hasRealZTransformAt_binomSeq_one {α : ℝ} (hα : 0 < α) :
    ¬ HasRealZTransformAt (binomSeq α) 1 := by
  rw [hasRealZTransformAt_iff]
  intro hsum
  exact not_summable_binomSeq_of_pos hα
    (Summable.of_nonneg_of_le (binomSeq_nonneg hα.le)
      (fun k ↦ by simp [abs_of_pos (binomSeq_pos hα k)]) hsum)

/-! ### Root-of-unity discrete Fourier filter and $T$-decimation Z-transform theorem -/

/-- The canonical $T$-th root of unity $\zeta_T := \exp(2 \pi i / T) \in \mathbb{C}$. -/
noncomputable def unitRoot (T : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (T : ℂ))

/-- Definitional expansion of `PaperLib.FractionalDifference.unitRoot`. -/
theorem unitRoot_def (T : ℕ) :
    unitRoot T = Complex.exp (2 * Real.pi * Complex.I / (T : ℂ)) := (rfl)

/-- Every `unitRoot T` is nonzero. -/
theorem unitRoot_ne_zero (T : ℕ) : unitRoot T ≠ 0 := Complex.exp_ne_zero _

/-- Every `unitRoot T` lies on the unit circle: `‖unitRoot T‖ = 1`. -/
@[simp]
theorem norm_unitRoot (T : ℕ) : ‖unitRoot T‖ = 1 := by
  rw [unitRoot_def, show (2 : ℂ) * Real.pi * Complex.I / (T : ℂ) =
    ((2 * Real.pi / (T : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- At $T = 1$, `unitRoot 1 = 1`. -/
@[simp]
theorem unitRoot_one : unitRoot 1 = 1 := by
  rw [unitRoot_def, Nat.cast_one, div_one]; exact Complex.exp_eq_one_iff.mpr ⟨1, by ring⟩

/-- At $T = 2$, `unitRoot 2 = -1`. -/
@[simp]
theorem unitRoot_two : unitRoot 2 = -1 := by
  rw [unitRoot_def, Nat.cast_ofNat,
    show (2 : ℂ) * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

/-- For $T > 0$, `(unitRoot T) ^ T = 1`. -/
theorem unitRoot_pow_self {T : ℕ} (hT : 0 < T) : unitRoot T ^ T = 1 := by
  rw [unitRoot_def, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hT.ne')]
  exact Complex.exp_eq_one_iff.mpr ⟨1, by ring⟩

private lemma dvd_sub_iff_mod_eq {T : ℕ} (hT : 0 < T) (k : ℕ) {r : ℕ} (hr : r < T) :
    ((T : ℤ) ∣ (k : ℤ) - (r : ℤ)) ↔ k % T = r := by
  constructor
  · rintro ⟨q, hq⟩
    have hq0 : 0 ≤ q := by
      by_contra hlt
      have hqle : q ≤ -1 := by linarith
      have hTpos : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr hT
      have : (T : ℤ) * q ≤ (T : ℤ) * (-1) := mul_le_mul_of_nonneg_left hqle hTpos.le
      linarith [show (r : ℤ) < (T : ℤ) from Int.ofNat_lt.mpr hr,
        show (0 : ℤ) ≤ (k : ℤ) from Int.natCast_nonneg k]
    lift q to ℕ using hq0
    have hk : k = T * q + r := by
      exact_mod_cast (show (k : ℤ) = ((T * q + r : ℕ) : ℤ) by push_cast; linarith)
    rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · intro hmod
    refine ⟨(k / T : ℕ), ?_⟩
    have hdiv := Nat.div_add_mod k T; rw [hmod] at hdiv
    exact_mod_cast (show (k : ℤ) - (r : ℤ) = (T : ℤ) * ((k / T : ℕ) : ℤ) by
      have : (k : ℤ) = (T : ℤ) * ((k / T : ℕ) : ℤ) + (r : ℤ) := by exact_mod_cast hdiv.symm
      linarith)

/-- **Discrete roots-of-unity orthogonality filter**: for $T > 0$, $k \in \mathbb{N}$, and
$r < T$,
$$\frac{1}{T} \sum_{j=0}^{T-1} \exp\!\left(\frac{2\pi i (k - r) j}{T}\right)
  = \begin{cases} 1, & k \bmod T = r, \\ 0, & \text{otherwise.} \end{cases}$$ -/
theorem sum_exp_two_pi_I_sub_div_eq_ite {T : ℕ} (hT : 0 < T) (k : ℕ) {r : ℕ} (hr : r < T) :
    (1 / (T : ℂ)) * ∑ j ∈ Finset.range T,
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (r : ℤ)) * (j : ℂ) / (T : ℂ)) =
      if k % T = r then 1 else 0 := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  set m : ℤ := (k : ℤ) - (r : ℤ)
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (T : ℂ))
  have hw_pow (j : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (r : ℤ)) * (j : ℂ) / (T : ℂ)) =
        w ^ j := by
    simp only [w, m, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  simp_rw [hw_pow]
  by_cases hkr : k % T = r
  · obtain ⟨q, hq⟩ := (dvd_sub_iff_mod_eq hT k hr).mpr hkr
    have hw1 : w = 1 := Complex.exp_eq_one_iff.mpr ⟨q, by
      have hm : (m : ℂ) = (T : ℂ) * (q : ℂ) := by
        rw [show m = (T : ℤ) * q from hq]; push_cast; rfl
      simp only [hm]; field_simp [hT_ne]⟩
    simp [hkr, hw1, hT_ne]
  · have hw_ne : w ≠ 1 := by
      intro hw1; apply hkr; rw [← dvd_sub_iff_mod_eq hT k hr]
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hw1
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmq : (m : ℂ) = (T : ℂ) * (q : ℂ) := mul_left_cancel₀ h2pi_ne (by
        have hq' : 2 * Real.pi * Complex.I * (m : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) * (T : ℂ) := (div_eq_iff hT_ne).mp hq
        linear_combination hq')
      exact ⟨q, Int.cast_injective (α := ℂ) (by simpa [m] using hmq)⟩
    have hwT : w ^ T = 1 := by
      simp only [w, ← Complex.exp_natCast_mul]
      exact Complex.exp_eq_one_iff.mpr ⟨m, by field_simp [hT_ne]⟩
    rw [ite_eq_right hkr, geom_sum_eq hw_ne T, hwT, sub_self, zero_div, mul_zero]

private lemma unitRoot_zpow_neg_mul_pow_eq_exp (T k r j : ℕ) :
    (unitRoot T ^ j) ^ (-(r : ℤ)) * (unitRoot T ^ j) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (r : ℤ)) * (j : ℂ) / (T : ℂ)) := by
  rw [unitRoot_def, zpow_neg, zpow_natCast, ← pow_mul, ← pow_mul, ← Complex.exp_natCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Root-of-unity power form of the discrete Fourier orthogonality filter: for $T > 0$,
$k \in \mathbb{N}$, and $r < T$,
$$\frac{1}{T} \sum_{j=0}^{T-1} (\zeta_T^j)^{-r} (\zeta_T^j)^k
  = \begin{cases} 1, & k \bmod T = r, \\ 0, & \text{otherwise.} \end{cases}$$ -/
theorem sum_unitRoot_zpow_mul_pow_eq_ite {T : ℕ} (hT : 0 < T) (k : ℕ) {r : ℕ} (hr : r < T) :
    (1 / (T : ℂ)) * ∑ j ∈ Finset.range T, (unitRoot T ^ j) ^ (-(r : ℤ)) * (unitRoot T ^ j) ^ k =
      if k % T = r then 1 else 0 := by
  simp_rw [unitRoot_zpow_neg_mul_pow_eq_exp]; exact sum_exp_two_pi_I_sub_div_eq_ite hT k hr

/-- Modulated Z-transform convergence at rotated points $u (\zeta_T^j)^{-1}$ whenever
`HasZTransformAt y u`. -/
theorem HasZTransformAt.mul_unitRoot_pow_inv {y : ℕ → ℂ} {u : ℂ} (hy : HasZTransformAt y u)
    (T j : ℕ) :
    HasZTransformAt y (u * (unitRoot T ^ j)⁻¹) :=
  hy.of_norm_eq (by rw [norm_mul, norm_inv, norm_pow, norm_unitRoot, one_pow, inv_one, mul_one])

/-- **Decimated Z-Transform Convergence**: if $u \ne 0$, $T > 0$, and `HasZTransformAt y u`, then
for every $r \in \mathbb{N}$ the decimated sequence $n \mapsto y(T n + r)$ satisfies
`HasZTransformAt (fun n ↦ y (T * n + r)) (u ^ T)`. -/
theorem hasZTransformAt_decimation {T : ℕ} (hT : 0 < T) (r : ℕ) {y : ℕ → ℂ} {u : ℂ}
    (hu : u ≠ 0) (hy : HasZTransformAt y u) :
    HasZTransformAt (fun n ↦ y (T * n + r)) (u ^ T) := by
  have hinj : Function.Injective (fun n : ℕ ↦ T * n + r) :=
    fun a b hab ↦ mul_left_cancel₀ hT.ne' (Nat.add_right_cancel hab)
  have hcomp : Summable fun n : ℕ ↦ ‖y (T * n + r) * (u⁻¹) ^ (T * n + r)‖ :=
    (hasZTransformAt_def y u ▸ hy).comp_injective hinj
  have hnorm : (fun n : ℕ ↦ ‖y (T * n + r) * ((u ^ T)⁻¹) ^ n‖) =
      fun n : ℕ ↦ ‖u ^ r‖ * ‖y (T * n + r) * (u⁻¹) ^ (T * n + r)‖ := by
    ext n; rw [← norm_mul]; congr 1
    calc y (T * n + r) * ((u ^ T)⁻¹) ^ n
        = (u * u⁻¹) ^ r * (y (T * n + r) * ((u ^ T)⁻¹) ^ n) := by
          rw [mul_inv_cancel₀ hu, one_pow, one_mul]
      _ = u ^ r * (y (T * n + r) * (u⁻¹) ^ (T * n + r)) := by
          rw [pow_add, pow_mul, ← inv_pow u T, mul_pow]; ring
  rw [hasZTransformAt_def, hnorm]
  exact hcomp.mul_left ‖u ^ r‖

/-- **$T$-Decimation Z-Transform Theorem**: for every integer $T > 0$, residue $r < T$, nonzero
$u \in \mathbb{C}$, and sequence $y : \mathbb{N} \to \mathbb{C}$ with `HasZTransformAt y u`,
$$Z[n \mapsto y(T n + r)](u^T)
  = \frac{u^r}{T} \sum_{j=0}^{T-1} (\zeta_T^j)^{-r}\, Z[y]\bigl(u (\zeta_T^j)^{-1}\bigr).$$ -/
theorem zTransform_decimation {T : ℕ} (hT : 0 < T) {r : ℕ} (hr : r < T) {y : ℕ → ℂ} {u : ℂ}
    (hu : u ≠ 0) (hy : HasZTransformAt y u) :
    zTransform (fun n ↦ y (T * n + r)) (u ^ T) =
      (u ^ r / (T : ℂ)) * ∑ j ∈ Finset.range T,
        (unitRoot T ^ j) ^ (-(r : ℤ)) * zTransform y (u * (unitRoot T ^ j)⁻¹) := by
  have hj_sum (j : ℕ) :
      Summable fun k : ℕ ↦
        (unitRoot T ^ j) ^ (-(r : ℤ)) * (y k * ((u * (unitRoot T ^ j)⁻¹)⁻¹) ^ k) :=
    (hy.mul_unitRoot_pow_inv T j).summable.mul_left _
  have hinner (k : ℕ) :
      (u ^ r / (T : ℂ)) * ∑ j ∈ Finset.range T,
          (unitRoot T ^ j) ^ (-(r : ℤ)) * (y k * ((u * (unitRoot T ^ j)⁻¹)⁻¹) ^ k) =
        (u ^ r * y k * (u⁻¹) ^ k) *
          ((1 / (T : ℂ)) * ∑ j ∈ Finset.range T,
            (unitRoot T ^ j) ^ (-(r : ℤ)) * (unitRoot T ^ j) ^ k) := by
    rw [div_eq_mul_one_div]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_inv_rev, inv_inv, mul_pow]; ring
  have hrhs :
      (u ^ r / (T : ℂ)) * ∑ j ∈ Finset.range T,
          (unitRoot T ^ j) ^ (-(r : ℤ)) * zTransform y (u * (unitRoot T ^ j)⁻¹) =
        ∑' k : ℕ, (if k % T = r then u ^ r * y k * (u⁻¹) ^ k else 0) := by
    simp_rw [zTransform_def, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun j _ ↦ hj_sum j), ← tsum_mul_left]
    congr 1; ext k
    rw [hinner k, sum_unitRoot_zpow_mul_pow_eq_ite hT k hr]
    split_ifs <;> ring
  rw [hrhs]
  let g : ℕ → ℕ := fun n ↦ T * n + r
  have hg : Function.Injective g := fun a b hab ↦
    mul_left_cancel₀ hT.ne' (Nat.add_right_cancel hab)
  let F : ℕ → ℂ := fun k ↦ if k % T = r then u ^ r * y k * (u⁻¹) ^ k else 0
  have hsupp : Function.support F ⊆ Set.range g := fun k hk ↦ by
    by_contra hmem; apply hk
    have hne : k % T ≠ r := fun hmod ↦
      hmem ⟨k / T, by dsimp [g]; rw [← hmod]; exact Nat.div_add_mod k T⟩
    simp [F, hne]
  rw [← hg.tsum_eq hsupp, zTransform_def]
  congr 1; ext n
  have hmod : (T * n + r) % T = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  dsimp [F, g]; rw [ite_eq_left hmod]
  calc y (T * n + r) * ((u ^ T)⁻¹) ^ n
      = (u * u⁻¹) ^ r * y (T * n + r) * (((u ^ T)⁻¹) ^ n) := by
        rw [mul_inv_cancel₀ hu, one_pow, one_mul]
    _ = u ^ r * y (T * n + r) * (u⁻¹) ^ (T * n + r) := by
        rw [pow_add, pow_mul, ← inv_pow u T, mul_pow]; ring

/-- **Shifted $T$-Decimation Z-Transform Theorem**: for $T > 0$, $r < T$, $q \in \mathbb{N}$,
$u \ne 0$, and `HasZTransformAt y u`,
$$Z[n \mapsto y(T(n + q) + r)](u^T)
  = \frac{u^{q T + r}}{T} \sum_{j=0}^{T-1} (\zeta_T^j)^{-r} Z[y]\bigl(u (\zeta_T^j)^{-1}\bigr)
    - \sum_{\ell=0}^{q-1} u^{(q - \ell) T} y(T \ell + r).$$ -/
theorem zTransform_decimation_shift {T : ℕ} (hT : 0 < T) {r : ℕ} (hr : r < T) (q : ℕ)
    {y : ℕ → ℂ} {u : ℂ} (hu : u ≠ 0) (hy : HasZTransformAt y u) :
    zTransform (fun n ↦ y (T * (n + q) + r)) (u ^ T) =
      (u ^ (q * T + r) / (T : ℂ)) * ∑ j ∈ Finset.range T,
          (unitRoot T ^ j) ^ (-(r : ℤ)) * zTransform y (u * (unitRoot T ^ j)⁻¹) -
        ∑ l ∈ Finset.range q, u ^ ((q - l) * T) * y (T * l + r) := by
  rw [zTransform_shift q (pow_ne_zero T hu) (hasZTransformAt_decimation hT r hu hy),
    zTransform_decimation hT hr hu hy, ← mul_assoc, ← pow_mul, mul_comm T q, ← mul_div_assoc,
    ← pow_add]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [← pow_mul, mul_comm T]

/-- One-period shifted $T$-decimation Z-transform ($q = 1$):
$$Z[n \mapsto y(T(n + 1) + r)](u^T)
  = \frac{u^{T + r}}{T} \sum_{j=0}^{T-1} (\zeta_T^j)^{-r} Z[y]\bigl(u (\zeta_T^j)^{-1}\bigr)
    - u^T y(r).$$ -/
theorem zTransform_decimation_shift_one {T : ℕ} (hT : 0 < T) {r : ℕ} (hr : r < T)
    {y : ℕ → ℂ} {u : ℂ} (hu : u ≠ 0) (hy : HasZTransformAt y u) :
    zTransform (fun n ↦ y (T * (n + 1) + r)) (u ^ T) =
      (u ^ (T + r) / (T : ℂ)) * ∑ j ∈ Finset.range T,
          (unitRoot T ^ j) ^ (-(r : ℤ)) * zTransform y (u * (unitRoot T ^ j)⁻¹) -
        u ^ T * y r := by
  simpa using zTransform_decimation_shift hT hr 1 hu hy

/-- **$T$-Decimation of the Binomial Memory Kernel**: for $T > 0$, $r < T$,
$\alpha \in \mathbb{R}$, and $\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(T n + r)](u^T)
  = \frac{u^r}{T} \sum_{j=0}^{T-1} (\zeta_T^j)^{-r} (1 - \zeta_T^j / u)^{-\alpha}.$$ -/
theorem realZTransform_binomSeq_decimation {T : ℕ} (hT : 0 < T) {r : ℕ} (hr : r < T) (α : ℝ)
    {u : ℂ} (hu : 1 < ‖u‖) :
    realZTransform (fun n ↦ binomSeq α (T * n + r)) (u ^ T) =
      (u ^ r / (T : ℂ)) * ∑ j ∈ Finset.range T,
        (unitRoot T ^ j) ^ (-(r : ℤ)) * (1 - unitRoot T ^ j / u) ^ (-(α : ℂ)) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu)
  rw [realZTransform_def, zTransform_decimation hT hr hu0 (hasRealZTransformAt_binomSeq α hu)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_norm : 1 < ‖u * (unitRoot T ^ j)⁻¹‖ := by
    rw [norm_mul, norm_inv, norm_pow, norm_unitRoot, one_pow, inv_one, mul_one]; exact hu
  rw [← realZTransform_def, realZTransform_binomSeq_eq_cpow_neg α hj_norm, mul_inv_rev, inv_inv,
    div_eq_mul_inv]

/-! ### Explicit Period-$2$ and Period-$3$ binomial kernel decimation formulas -/

private lemma sum_range_two_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 2, f j = f 0 + f 1 := by rw [Finset.sum_range_succ, Finset.sum_range_one]

private lemma sum_range_three_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 3, f j = f 0 + f 1 + f 2 := by rw [Finset.sum_range_succ, sum_range_two_eq]

/-- Absolute Z-transform convergence of the even-indexed binomial kernel
$n \mapsto \tilde{\phi}_\alpha(2 n)$ at $u^2$ for $\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_two_mul (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (2 * n)) (u ^ 2) :=
  hasZTransformAt_decimation two_pos 0
    (norm_pos_iff.mp (zero_lt_one.trans hu)) (hasRealZTransformAt_binomSeq α hu)

/-- **Period-$2$ even-index binomial decimation**: for $\alpha \in \mathbb{R}$ and $\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(2 n)](u^2)
  = \frac{(1 - u^{-1})^{-\alpha} + (1 + u^{-1})^{-\alpha}}{2}.$$ -/
theorem realZTransform_binomSeq_two_mul (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    realZTransform (fun n ↦ binomSeq α (2 * n)) (u ^ 2) =
      ((1 - u⁻¹) ^ (-(α : ℂ)) + (1 + u⁻¹) ^ (-(α : ℂ))) / 2 := by
  have h := realZTransform_binomSeq_decimation two_pos (show 0 < 2 by decide) α hu
  simp only [Nat.add_zero] at h
  rw [h, sum_range_two_eq]
  simp only [pow_zero, pow_one, Nat.cast_ofNat, Nat.cast_zero, neg_zero, zpow_zero, one_mul,
    unitRoot_two, one_div, neg_div, sub_neg_eq_add]
  ring

/-- Absolute Z-transform convergence of the odd-indexed binomial kernel
$n \mapsto \tilde{\phi}_\alpha(2 n + 1)$ at $u^2$ for $\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_two_mul_add_one (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (2 * n + 1)) (u ^ 2) :=
  hasZTransformAt_decimation two_pos 1
    (norm_pos_iff.mp (zero_lt_one.trans hu)) (hasRealZTransformAt_binomSeq α hu)

/-- **Period-$2$ odd-index binomial decimation**: for $\alpha \in \mathbb{R}$ and $\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(2 n + 1)](u^2)
  = \frac{u \bigl((1 - u^{-1})^{-\alpha} - (1 + u^{-1})^{-\alpha}\bigr)}{2}.$$ -/
theorem realZTransform_binomSeq_two_mul_add_one (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    realZTransform (fun n ↦ binomSeq α (2 * n + 1)) (u ^ 2) =
      u * ((1 - u⁻¹) ^ (-(α : ℂ)) - (1 + u⁻¹) ^ (-(α : ℂ))) / 2 := by
  have h := realZTransform_binomSeq_decimation two_pos (show 1 < 2 by decide) α hu
  rw [h, sum_range_two_eq]
  simp only [pow_zero, pow_one, Nat.cast_ofNat, Nat.cast_one, zpow_neg_one, inv_one, one_mul,
    unitRoot_two, inv_neg, one_div, neg_div, sub_neg_eq_add]
  ring

/-- Absolute Z-transform convergence of the shifted even-indexed binomial kernel
$n \mapsto \tilde{\phi}_\alpha(2 n + 2)$ at $u^2$ for $\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_two_mul_add_two (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (2 * n + 2)) (u ^ 2) := by
  have hfun : (fun n : ℕ ↦ ((binomSeq α (2 * n + 2) : ℝ) : ℂ)) =
      fun n : ℕ ↦ ((fun k ↦ (binomSeq α (2 * k) : ℂ)) (n + 1)) := by
    ext n; simp [Nat.mul_add]
  rw [hasRealZTransformAt_def, hfun]
  exact hasZTransformAt_shift_one (pow_ne_zero 2 (norm_pos_iff.mp (zero_lt_one.trans hu)))
    (hasRealZTransformAt_binomSeq_two_mul α hu)

/-- **Period-$2$ shifted even-index binomial decimation**: for $\alpha \in \mathbb{R}$ and
$\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(2 n + 2)](u^2)
  = \frac{u^2 \bigl((1 - u^{-1})^{-\alpha} + (1 + u^{-1})^{-\alpha}\bigr)}{2} - u^2.$$ -/
theorem realZTransform_binomSeq_two_mul_add_two (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    realZTransform (fun n ↦ binomSeq α (2 * n + 2)) (u ^ 2) =
      u ^ 2 * ((1 - u⁻¹) ^ (-(α : ℂ)) + (1 + u⁻¹) ^ (-(α : ℂ))) / 2 - u ^ 2 := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mp (zero_lt_one.trans hu))
  have hfun : (fun n : ℕ ↦ binomSeq α (2 * n + 2)) =
      fun n : ℕ ↦ (fun k ↦ binomSeq α (2 * k)) (n + 1) := by ext n; simp [Nat.mul_add]
  rw [hfun, realZTransform_shift_one hu2 (hasRealZTransformAt_binomSeq_two_mul α hu),
    realZTransform_binomSeq_two_mul α hu, Nat.mul_zero, binomSeq_zero, Complex.ofReal_one,
    mul_one, mul_div_assoc]

private lemma unitRoot_three_cubed : unitRoot 3 ^ 3 = 1 := unitRoot_pow_self (by decide)

private lemma unitRoot_three_inv : (unitRoot 3)⁻¹ = unitRoot 3 ^ 2 := by
  apply mul_left_cancel₀ (unitRoot_ne_zero 3)
  rw [mul_inv_cancel₀ (unitRoot_ne_zero 3), ← pow_succ', unitRoot_three_cubed]

private lemma unitRoot_three_sq_inv : (unitRoot 3 ^ 2)⁻¹ = unitRoot 3 := by
  rw [← inv_pow, unitRoot_three_inv, ← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_add,
    unitRoot_three_cubed, one_mul, pow_one]

/-- Absolute Z-transform convergence of $n \mapsto \tilde{\phi}_\alpha(3 n)$ at $u^3$ for
$\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_three_mul (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (3 * n)) (u ^ 3) :=
  hasZTransformAt_decimation (by decide : 0 < 3) 0
    (norm_pos_iff.mp (zero_lt_one.trans hu)) (hasRealZTransformAt_binomSeq α hu)

/-- **Period-$3$ residue-$0$ binomial decimation**: with $\omega = \exp(2\pi i / 3)$ and
$\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(3 n)](u^3)
  = \frac{(1 - u^{-1})^{-\alpha} + (1 - \omega / u)^{-\alpha}
    + (1 - \omega^2 / u)^{-\alpha}}{3}.$$ -/
theorem realZTransform_binomSeq_three_mul (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    realZTransform (fun n ↦ binomSeq α (3 * n)) (u ^ 3) =
      ((1 - u⁻¹) ^ (-(α : ℂ)) + (1 - ω / u) ^ (-(α : ℂ)) +
        (1 - ω ^ 2 / u) ^ (-(α : ℂ))) / 3 := by
  intro ω; have hω : unitRoot 3 = ω := by simp [unitRoot_def, ω]
  have h := realZTransform_binomSeq_decimation (by decide : 0 < 3) (show 0 < 3 by decide) α hu
  simp only [Nat.add_zero] at h
  rw [h, sum_range_three_eq]
  simp only [pow_zero, pow_one, Nat.cast_ofNat, Nat.cast_zero, neg_zero, zpow_zero, one_mul, hω,
    one_div]; ring

/-- Absolute Z-transform convergence of $n \mapsto \tilde{\phi}_\alpha(3 n + 1)$ at $u^3$ for
$\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_three_mul_add_one (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (3 * n + 1)) (u ^ 3) :=
  hasZTransformAt_decimation (by decide : 0 < 3) 1
    (norm_pos_iff.mp (zero_lt_one.trans hu)) (hasRealZTransformAt_binomSeq α hu)

/-- **Period-$3$ residue-$1$ binomial decimation**: with $\omega = \exp(2\pi i / 3)$ and
$\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(3 n + 1)](u^3)
  = \frac{u \bigl((1 - u^{-1})^{-\alpha} + \omega^2 (1 - \omega / u)^{-\alpha}
    + \omega (1 - \omega^2 / u)^{-\alpha}\bigr)}{3}.$$ -/
theorem realZTransform_binomSeq_three_mul_add_one (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    realZTransform (fun n ↦ binomSeq α (3 * n + 1)) (u ^ 3) =
      u * ((1 - u⁻¹) ^ (-(α : ℂ)) + ω ^ 2 * (1 - ω / u) ^ (-(α : ℂ)) +
        ω * (1 - ω ^ 2 / u) ^ (-(α : ℂ))) / 3 := by
  intro ω; have hω : unitRoot 3 = ω := by simp [unitRoot_def, ω]
  have h := realZTransform_binomSeq_decimation (by decide : 0 < 3) (show 1 < 3 by decide) α hu
  rw [h, sum_range_three_eq]
  simp only [pow_zero, pow_one, Nat.cast_ofNat, Nat.cast_one, zpow_neg_one, inv_one, one_mul,
    unitRoot_three_inv, unitRoot_three_sq_inv, one_div]
  rw [hω]; ring

/-- Absolute Z-transform convergence of $n \mapsto \tilde{\phi}_\alpha(3 n + 2)$ at $u^3$ for
$\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_three_mul_add_two (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (3 * n + 2)) (u ^ 3) :=
  hasZTransformAt_decimation (by decide : 0 < 3) 2
    (norm_pos_iff.mp (zero_lt_one.trans hu)) (hasRealZTransformAt_binomSeq α hu)

/-- **Period-$3$ residue-$2$ binomial decimation**: with $\omega = \exp(2\pi i / 3)$ and
$\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(3 n + 2)](u^3)
  = \frac{u^2 \bigl((1 - u^{-1})^{-\alpha} + \omega (1 - \omega / u)^{-\alpha}
    + \omega^2 (1 - \omega^2 / u)^{-\alpha}\bigr)}{3}.$$ -/
theorem realZTransform_binomSeq_three_mul_add_two (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    realZTransform (fun n ↦ binomSeq α (3 * n + 2)) (u ^ 3) =
      u ^ 2 * ((1 - u⁻¹) ^ (-(α : ℂ)) + ω * (1 - ω / u) ^ (-(α : ℂ)) +
        ω ^ 2 * (1 - ω ^ 2 / u) ^ (-(α : ℂ))) / 3 := by
  intro ω; have hω : unitRoot 3 = ω := by simp [unitRoot_def, ω]
  have h := realZTransform_binomSeq_decimation (by decide : 0 < 3) (show 2 < 3 by decide) α hu
  have hz1 : (unitRoot 3) ^ (-(2 : ℤ)) = ω := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, unitRoot_three_inv, ← pow_mul,
      show 2 * 2 = 3 + 1 by decide, pow_add, unitRoot_three_cubed, one_mul, pow_one, hω]
  have hz2 : (unitRoot 3 ^ 2) ^ (-(2 : ℤ)) = ω ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, unitRoot_three_sq_inv, hω]
  rw [h, sum_range_three_eq]
  simp only [pow_zero, pow_one, one_zpow, one_mul, Nat.cast_ofNat]
  rw [hz1, hz2, hω, one_div]; ring

/-- Absolute Z-transform convergence of $n \mapsto \tilde{\phi}_\alpha(3 n + 3)$ at $u^3$ for
$\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_three_mul_add_three (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (3 * n + 3)) (u ^ 3) := by
  have hfun : (fun n : ℕ ↦ ((binomSeq α (3 * n + 3) : ℝ) : ℂ)) =
      fun n : ℕ ↦ ((fun k ↦ (binomSeq α (3 * k) : ℂ)) (n + 1)) := by ext n; simp [Nat.mul_add]
  rw [hasRealZTransformAt_def, hfun]
  exact hasZTransformAt_shift_one (pow_ne_zero 3 (norm_pos_iff.mp (zero_lt_one.trans hu)))
    (hasRealZTransformAt_binomSeq_three_mul α hu)

/-- **Period-$3$ shifted residue-$0$ binomial decimation** ($3 n + 3$): with
$\omega = \exp(2\pi i / 3)$ and $\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(3 n + 3)](u^3)
  = \frac{u^3 \bigl((1 - u^{-1})^{-\alpha} + (1 - \omega / u)^{-\alpha}
    + (1 - \omega^2 / u)^{-\alpha}\bigr)}{3} - u^3.$$ -/
theorem realZTransform_binomSeq_three_mul_add_three (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    realZTransform (fun n ↦ binomSeq α (3 * n + 3)) (u ^ 3) =
      u ^ 3 * ((1 - u⁻¹) ^ (-(α : ℂ)) + (1 - ω / u) ^ (-(α : ℂ)) +
        (1 - ω ^ 2 / u) ^ (-(α : ℂ))) / 3 - u ^ 3 := by
  intro ω
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 (norm_pos_iff.mp (zero_lt_one.trans hu))
  have hfun : (fun n : ℕ ↦ binomSeq α (3 * n + 3)) =
      fun n : ℕ ↦ (fun k ↦ binomSeq α (3 * k)) (n + 1) := by ext n; simp [Nat.mul_add]
  have h0 := realZTransform_binomSeq_three_mul α hu; dsimp only at h0
  rw [hfun, realZTransform_shift_one hu3 (hasRealZTransformAt_binomSeq_three_mul α hu), h0,
    Nat.mul_zero, binomSeq_zero, Complex.ofReal_one, mul_one]
  dsimp only [ω]; ring

/-- Absolute Z-transform convergence of $n \mapsto \tilde{\phi}_\alpha(3 n + 4)$ at $u^3$ for
$\|u\| > 1$. -/
theorem hasRealZTransformAt_binomSeq_three_mul_add_four (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    HasRealZTransformAt (fun n ↦ binomSeq α (3 * n + 4)) (u ^ 3) := by
  have hfun : (fun n : ℕ ↦ ((binomSeq α (3 * n + 4) : ℝ) : ℂ)) =
      fun n : ℕ ↦ ((fun k ↦ (binomSeq α (3 * k + 1) : ℂ)) (n + 1)) := by ext n; congr 1
  rw [hasRealZTransformAt_def, hfun]
  exact hasZTransformAt_shift_one (pow_ne_zero 3 (norm_pos_iff.mp (zero_lt_one.trans hu)))
    (hasRealZTransformAt_binomSeq_three_mul_add_one α hu)

/-- **Period-$3$ shifted residue-$1$ binomial decimation** ($3 n + 4$): with
$\omega = \exp(2\pi i / 3)$ and $\|u\| > 1$,
$$Z[n \mapsto \tilde{\phi}_\alpha(3 n + 4)](u^3)
  = \frac{u^4 \bigl((1 - u^{-1})^{-\alpha} + \omega^2 (1 - \omega / u)^{-\alpha}
    + \omega (1 - \omega^2 / u)^{-\alpha}\bigr)}{3} - \alpha u^3.$$ -/
theorem realZTransform_binomSeq_three_mul_add_four (α : ℝ) {u : ℂ} (hu : 1 < ‖u‖) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    realZTransform (fun n ↦ binomSeq α (3 * n + 4)) (u ^ 3) =
      u ^ 4 * ((1 - u⁻¹) ^ (-(α : ℂ)) + ω ^ 2 * (1 - ω / u) ^ (-(α : ℂ)) +
        ω * (1 - ω ^ 2 / u) ^ (-(α : ℂ))) / 3 - (α : ℂ) * u ^ 3 := by
  intro ω
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 (norm_pos_iff.mp (zero_lt_one.trans hu))
  have hfun : (fun n : ℕ ↦ binomSeq α (3 * n + 4)) =
      fun n : ℕ ↦ (fun k ↦ binomSeq α (3 * k + 1)) (n + 1) := by ext n; congr 1
  have h1 := realZTransform_binomSeq_three_mul_add_one α hu; dsimp only at h1
  rw [hfun, realZTransform_shift_one hu3 (hasRealZTransformAt_binomSeq_three_mul_add_one α hu),
    h1, Nat.mul_zero, Nat.zero_add, binomSeq_one_right]
  dsimp only [ω]; ring

end PaperLib.FractionalDifference
